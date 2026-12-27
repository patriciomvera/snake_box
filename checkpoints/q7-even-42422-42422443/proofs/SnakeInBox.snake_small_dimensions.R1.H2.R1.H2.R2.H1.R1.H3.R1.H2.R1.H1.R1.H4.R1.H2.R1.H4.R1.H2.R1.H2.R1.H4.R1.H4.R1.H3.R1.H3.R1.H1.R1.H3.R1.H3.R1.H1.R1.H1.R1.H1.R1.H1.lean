import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37398 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8117414165925346115632) (lf 155653)) (node (lf 7046897705) (lf 1026938371710943318) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 94564040310828) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 1022438074846249028) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 126455380754476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 927840486801653812) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 8191093037137563779086) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 1089566) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 139651667968076) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836805) (lf 1144039658134208576) (lf 14832836805) (lf 14832836805)) (node (lf 8121147495) (lf 7674692293861860409366) (lf 8121147495) (lf 8121147495))) (node (node (lf 52231030431771) (lf 95666437570606) (lf 52231030431771) (lf 52231030431771)) (node (lf 16912982188) (lf 98963563118622) (lf 16912982188) (lf 16912982188)) (node (lf 68725987057741) (lf 1044959917650018318) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304358953183) (lf 891817190561988670) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1204363) (lf 3178809) (lf 1153035865627951152) (lf 1204363)) (node (lf 3020251147) (lf 138547391594592) (lf 3020251147) (lf 3020251147)) (node (lf 14564335817) (lf 1144008871808598060) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227497) (lf 140752723869788) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715651750) (lf 136351119769646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 9372062981116543303732) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927759) (lf 720660612706942996) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 13691314252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577405079) (lf 138552827412566) (lf 16577405079) (lf 16577405079)) (node (lf 103367511405016791359471638) (lf 8486529206778466173004) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 66528306077785) (lf 8191147086930162090010) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 11476967587) (lf 98964972503092) (lf 11476967587) (lf 11476967587)) (node (lf 35738356260921) (lf 7516717086) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364451415) (lf 124805711134758) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249059068) (lf 140750777221190) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 122887) (lf 3547567) (lf 7969849227131725791292) (lf 122887)) (node (lf 33538393350157) (lf 1144040758115811430) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388921869) (lf 7600977388355065577518) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 6493992581253686394892) (lf 893003) (lf 893003))) (node (node (lf 81604190059559036492267526) (lf 3359091) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62126769446929) (lf 524346) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434513) (lf 117654187327546) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 7674584206371291693076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910037) (lf 1106032) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710483300376) (lf 15301738596) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 9076798002144061571222) (lf 1144031961552732246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315186392) (lf 1044925284241702948) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125905692598437) (lf 112159112134720) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 1144031961552699422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 17181925536) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293449) (lf 6936768495413189017636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187975) (lf 3408207) (lf 1153035866970128452) (lf 1187975)) (node (lf 130304007577741) (lf 15301640222) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 1026919677798334516) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958091) (lf 1153042460281896972) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 786496) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1144027563506122816) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 1153049057888632852) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 138547391594526) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 94562295316510) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885001) (lf 9298276031209849946212) (lf 16711885001) (lf 16711885001)) (node (lf 114852565098911132447113276) (lf 846777895753318456) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338443943) (lf 1026932874152804428) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 783720899605282860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 1022418282294476848) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 6789194543922755797030) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 7969849220534656024624) (lf 286731)) (node (lf 15637749927) (lf 1135024762768031830) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1144008871808335916) (lf 5973286981) (lf 5973286981)) (node (lf 9076870068535266394278) (lf 972891875365814352) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812062219) (lf 3277149) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 139649520484396) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 1026919677798596660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 6936768483318561112078) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094675) (lf 11543814188) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571364) (lf 125358150811726) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120960776290500) (lf 138546787516480) (lf 120960776290500) (lf 120960776290500)) (node (lf 7986798679) (lf 792721505682587674) (lf 7986798679) (lf 7986798679))) (node (node (lf 52231030431759) (lf 927837189676056622) (lf 52231030431759) (lf 52231030431759)) (node (lf 35738356244527) (lf 113254932627486) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 1022420479438716948) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 999903581619077182) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8560280138883256778800) (lf 1597587)) (node (lf 11745468587) (lf 1035953267681312868) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1135001672419770412) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 720657313635139596) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797121270329483268) (lf 3342697) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8781505959233624260750) (lf 12080119860) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 6442975290) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 828750302298963988) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147957909) (lf 1089626) (lf 12147957909) (lf 12147957909)) (node (lf 12819161239) (lf 15435874394) (lf 12819161239) (lf 12819161239)) (node (lf 122610110881991) (lf 9371981929517390020684) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466033208) (lf 7674692296060883664922) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 98964972765236) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 927853678659469342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 69825364451359) (lf 124807187529788) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 1044949473497514064) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1171591) (lf 3293509) (lf 8117504244514963456060) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 1135043454465704056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 9150512897748741242926) (lf 51132727140365) (lf 51132727140365)) (node (lf 909355) (lf 7231916387398939181068) (lf 909355) (lf 909355))) (node (node (lf 113811198713999) (lf 3506547) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524526737) (lf 737338) (lf 97318524526737) (lf 97318524526737)) (node (lf 62128917192777) (lf 139646433181754) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 7674638249566820237332) (lf 958563) (lf 958563))) (node (node (lf 5972893717) (lf 16912523388) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 15435956326) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 9150621006130030886998) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 999890387479543846) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 126452763508800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 139646433181726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 12986944728738600517712) (lf 1022420480512458788) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 8191147092427720228900) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1187973) (lf 3178833) (lf 8560289158177139441734) (lf 1187973)) (node (lf 130304812884109) (lf 16912449566) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 98962489475124) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056395) (lf 720658413281001486) (lf 2056395) (lf 2056395))) (node (node (lf 11879456911) (lf 3473789) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286629) (lf 16643981376) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 126450683035712) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 846764700942696470) (lf 2056371) (lf 2056371))) (node (node (lf 10404224882845061103626) (lf 810742499852582956) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 68723839311931) (lf 95661404307486) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398278171) (lf 1022398488668962828) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104127525053) (lf 990893083829436472) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503581351) (lf 1135019265209892940) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 9371729710346070769708) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227927) (lf 1153022670817132582) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 126452763508826) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 9298077842039919706156) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 1044959922079203408) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 112161863598126) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 1026919677798645812) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906480301) (lf 7674674275065304383502) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 11678048302) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163456660) (lf 138552290541646) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960776175764) (lf 9371873843126332932172) (lf 120960776175764) (lf 120960776175764)) (node (lf 2040055) (lf 936836693758705690) (lf 2040055) (lf 2040055))) (node (node (lf 10805772432) (lf 95666437881902) (lf 10805772432) (lf 10805772432)) (node (lf 69823350956079) (lf 138546787074078) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034719) (lf 1022407285433204758) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881521099734106302) (lf 936856485370658884) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 106501) (lf 3506491) (lf 8191201146618365050936) (lf 106501)) (node (lf 11745452171) (lf 1135032459349426276) (lf 11745452171) (lf 11745452171)) (node (lf 6107521035) (lf 1026916379263451182) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 828750301762093068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552868493) (lf 3285391) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688745) (lf 12080332852) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781587041621250719886) (lf 927853678659469370) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718415) (lf 891800697082265620) (lf 17114718415) (lf 17114718415))) (node (node (lf 47830836371475) (lf 1089632) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974287270038) (lf 17046683738) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 119311441649815) (lf 9371909873022863589454) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299993) (lf 8191210137324945391642) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88255274378863047984037892) (lf 1116991672560844852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187618913452080) (lf 1117004865827602462) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 69825364353055) (lf 124807858618438) (lf 69825364353055) (lf 69825364353055)) (node (lf 3416479) (lf 140751985180760) (lf 3416479) (lf 3416479)))) (node (node (node (lf 204805) (lf 3260743) (lf 8117504245614475083838) (lf 204805)) (node (lf 103915460059301) (lf 12080021534) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 95665028595758) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133264657432618) (lf 1153018271025725452) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318457409680) (lf 917562) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901350691461164236816) (lf 927853678659469376) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 7674674278363839266836) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 17046757502) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280857) (lf 16643981424) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769417) (lf 139646433362010) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 855780696961564720) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 139646432968709) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 1117018059967332382) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401323098192) (lf 1044959919126413348) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253521) (lf 3490135) (lf 1153040265822011472) (lf 1253521)) (node (lf 8707709976289488486540) (lf 11543199788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 7600977391653600460852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 846764700405825550) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3383707) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 117661435084876) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 126450683084864) (lf 1728659) (lf 1728659)) (node (lf 1126035161941164210) (lf 936836693490270230) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1269898) (lf 963864887183458348) (lf 1269898) (lf 1269898)) (node (lf 35738221977645) (lf 95663551791134) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357961242) (lf 1022418279878557708) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548160517701820) (lf 855787294031331388) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3288670247) (lf 113258623926350) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 7600869300864496861228) (lf 127008023109831) (lf 127008023109831)) (node (lf 8707908163813707907236) (lf 140752723509296) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3359007) (lf 7010591507102250238000) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1153030368069730352) (lf 1138823)) (node (lf 1400875) (lf 139647037456474) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9371909854331165917228) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642343) (lf 999917871176597592) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3375461) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 11677728814) (lf 105015105872015) (lf 105015105872015)) (node (lf 131406606508239) (lf 1144013269855109172) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523751535) (lf 1153030365788028942) (lf 8523751535) (lf 8523751535))) (node (node (lf 7748434236364146507923) (lf 475143) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 125358687682646) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 963882477960216652) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 1044923084815794202) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805772432) (lf 1116988374025961518) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705567) (lf 6040322078) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701903) (lf 1022431474689376278) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304359002361) (lf 140750643003460) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1155205) (lf 3375425) (lf 8560145035292481929272) (lf 1155205)) (node (lf 24741897609229) (lf 126451354222599) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 95663954591790) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 990879888347725836) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918828891447050372) (lf 3457393) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 12080513076) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 113255738097722) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 999887088139354132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429659287) (lf 15301927012) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 16643981408) (lf 1515577) (lf 1515577)) (node (lf 135804653068487) (lf 1144027563506270286) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956185305) (lf 828752502127525924) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 99517413499043) (lf 125353251864634) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1144027563506122782) (lf 13356277955) (lf 13356277955)) (node (lf 14967029966) (lf 124809469231198) (lf 14967029966) (lf 14967029966)) (node (lf 3178761) (lf 1044957170078908510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3391821) (lf 8560262132181328658494) (lf 598033)) (node (lf 97318390243469) (lf 13825064990) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1144009971320356910) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 8191210129628363997196) (lf 1941707) (lf 1941707))) (node (node (lf 1140973581) (lf 3506553) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 13690830912) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 112157702848576) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 679987) (lf 8560136008302017871892) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 8926216222) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 139654620758136) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384969) (lf 126451354222688) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347548) (lf 990888685782925360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10847144904496058220550) (lf 112156226453509) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 7527055302971760164908) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195)) (node (lf 3178773) (lf 1153024869706203172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646745) (lf 3277145) (lf 1153049061915164752) (lf 1646745)) (node (lf 34637904994347) (lf 117659287601196) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 8486421107193269551156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 990879888481943566) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3506559) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 126457528238156) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564352197) (lf 1035953265466703936) (lf 14564352197) (lf 14564352197)) (node (lf 8389566565) (lf 1044923084547358742) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636696870935) (lf 1026915281966759980) (lf 34636696870935) (lf 34636696870935)) (node (lf 11658630518499585720364) (lf 98959939239966) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1810525) (lf 1022438071088152588) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902398014) (lf 999902482107449404) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3825541157) (lf 1117005966212005966) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 9371756731943835041836) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 1044959920737026108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 1153022671488221232) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 8191201142220318539824) (lf 90119)) (node (lf 11342766245) (lf 1035945570965700694) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 94564442964012) (lf 5973286983) (lf 5973286983)) (node (lf 131407143297191) (lf 140752723673156) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812045835) (lf 3473755) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 11543642156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 9298086853637220974644) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973))) (node (node (lf 3422773267) (lf 245767) (lf 3422773267) (lf 3422773267)) (node (lf 103916265447573) (lf 117661569302606) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832836757) (lf 126451354222656) (lf 14832836757) (lf 14832836757)) (node (lf 8121147479) (lf 7674737329858134196246) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696838159) (lf 95666437619758) (lf 34636696838159) (lf 34636696838159)) (node (lf 138551150149804) (lf 1135006070465789982) (lf 138551150149804) (lf 138551150149804)) (node (lf 1567320846489067596) (lf 124805308383252) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 141304358953151) (lf 936853186835775550) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1335435) (lf 3227961) (lf 8117540266714912718896) (lf 1335435)) (node (lf 3959808043) (lf 139646903238752) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 1026915280557473836) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 140754334498910) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9887797105876965343236) (lf 3424615) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609439694991) (lf 112155286831162) (lf 122609439694991) (lf 122609439694991)) (node (lf 7449927727) (lf 6493947549655459119124) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022086067363844) (lf 13825531982) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 12819259559) (lf 139652339056726) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038389123694614) (lf 9150611993433217990732) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66527500640313) (lf 1153018271965249562) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013838499) (lf 918833288956182580) (lf 12013838499) (lf 12013838499)) (node (lf 35738356260913) (lf 136347495432222) (lf 35738356260913) (lf 35738356260913)) (node (lf 52232909938719) (lf 124806382223408) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249059064) (lf 972891879459455056) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 188423) (lf 3178821) (lf 7674737350748855124028) (lf 188423)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 33538124849165) (lf 33538124849165)) (node (lf 42336231399437) (lf 918829987938271278) (lf 42336231399437) (lf 42336231399437)) (node (lf 892971) (lf 7674584201973245181964) (lf 892971) (lf 892971))) (node (node (lf 81605370651179753903570950) (lf 3391859) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91880723694654925561987088) (lf 13690830906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62127843418185) (lf 117655261069370) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312604388730732592) (lf 8191093040436098662420) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410071) (lf 16644087928) (lf 3825410071) (lf 3825410071)) (node (lf 11511308765289616048152) (lf 136354743648356) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076770979996205891734) (lf 1035945568885276758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058410315186360) (lf 140748495519780) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125906229469349) (lf 117656670355520) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 6443188254) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 1022408385884373028) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326217) (lf 7231916400593078714404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253511) (lf 3440975) (lf 1153042464039993412) (lf 1253511)) (node (lf 103915460010125) (lf 15435874334) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 98963563167796) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 720657313769357326) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 15301640256) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 117654187327552) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 720660612841160726) (lf 2023603) (lf 2023603))) (node (node (lf 50029859659795) (lf 139646903238686) (lf 50029859659795) (lf 50029859659795)) (node (lf 1548349) (lf 1135001672419213342) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 9372063007504822370404) (lf 16711884953) (lf 16711884953)) (node (lf 141304224653533) (lf 855785095008075832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503532199) (lf 1035940073407561804) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 8412499018511429255212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139018789) (lf 1022420481317765168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326229) (lf 8560081975002093977638) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548875) (lf 3375405) (lf 8191210149419573297200) (lf 548875)) (node (lf 11879653541) (lf 8926265434) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 7896125292435443646508) (lf 7047028805) (lf 7047028805)) (node (lf 8781695141208057757862) (lf 1022435876628267088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9597722763) (lf 3277151) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 98967723868206) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 98963563429940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 7674638246268285353998) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 11543085063) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571348) (lf 126457662455886) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 120960776290452) (lf 927853679867445324) (lf 120960776290452) (lf 120960776290452)) (node (lf 17114800375) (lf 828750302701617178) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960982613777399822) (lf 927837185984806919) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244511) (lf 6040272926) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034775) (lf 1044959918052671508) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310257855) (lf 1044939577892864062) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3391803) (lf 1153042462697816112) (lf 1597603)) (node (lf 11611234467) (lf 125353251962980) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 1144008871808729132) (lf 6107537483) (lf 6107537483)) (node (lf 128108608659625) (lf 7231790286609372577804) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 95117487743115) (lf 3359083) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 131406606491791) (lf 7516717114) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718439) (lf 846764700808478740) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 737287) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577454231) (lf 917594) (lf 16577454231) (lf 16577454231)) (node (lf 135804653084887) (lf 1144026463994773580) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543862660726840) (lf 8191201130125690634266) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894275619) (lf 1026919680013271092) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047702584) (lf 112156629106718) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 69825364418639) (lf 138001327063100) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227907) (lf 140751448309840) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1237127) (lf 3342661) (lf 8191291220809935880252) (lf 1237127)) (node (lf 97318390292645) (lf 1144052852743716988) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 963865983809404974) (lf 51132458639373) (lf 51132458639373)) (node (lf 811083) (lf 7674638245168773726220) (lf 811083) (lf 811083))) (node (node (lf 113811198697611) (lf 3539315) (lf 113811198697611) (lf 113811198697611)) (node (lf 797232803100295312) (lf 786490) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192721) (lf 7516979258) (lf 62128917192721) (lf 62128917192721)) (node (lf 958547) (lf 8117360107336654782484) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 16912449543) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 136354877866086) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 139646433230938) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040507) (lf 140748629737510) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 8926396480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512800755716) (lf 7516979230) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1585320401457348696) (lf 1022425978070679588) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260685) (lf 8560081973902582349860) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253509) (lf 3244369) (lf 1153043563685855302) (lf 1253509)) (node (lf 6936768500368374268044) (lf 17046683678) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 98963563216948) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056363) (lf 720660612304289806) (lf 2056363) (lf 2056363))) (node (node (lf 14026940559) (lf 3506557) (lf 14026940559) (lf 14026940559)) (node (lf 33538930286613) (lf 16912449600) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 7516930112) (lf 6107586579) (lf 6107586579)) (node (lf 1859795) (lf 855771900197453846) (lf 1859795) (lf 1859795))) (node (node (lf 10403070090) (lf 94566925942828) (lf 10403070090) (lf 10403070090)) (node (lf 33539064504365) (lf 95661806960670) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398212635) (lf 124805308317708) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606910172) (lf 999900283084193848) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8486285992611741450374) (lf 1144026464464650316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 810742494819418156) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474179749) (lf 1022438073504071728) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277079) (lf 8191201136722760400934) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 8117450194722365145136) (lf 1138821)) (node (lf 15637815465) (lf 8926396506) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 9371864818334892130348) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243941) (lf 140751447810128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3473761) (lf 10403045515) (lf 10403045515)) (node (lf 131403519221903) (lf 113261375242286) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609573945543) (lf 1035926877187604532) (lf 122609573945543) (lf 122609573945543)) (node (lf 1135037413527748780) (lf 7674692289463813898254) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 12080685108) (lf 14161207443) (lf 14161207443)) (node (lf 12819308723) (lf 139651802185806) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 963882476483821644) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 972865490777735194) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319064) (lf 1026916381478387758) (lf 1319064) (lf 1319064)) (node (lf 69823350956063) (lf 112155286831134) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001999) (lf 1022408384944848918) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445881521099733975230) (lf 990899680899203140) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 172037) (lf 3522875) (lf 8560136028093227171896) (lf 172037)) (node (lf 783720904639398026) (lf 1144039658604183652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893214411) (lf 95665028284462) (lf 13893214411) (lf 13893214411)) (node (lf 1117020816129425608) (lf 855771899526365196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774698310208405636) (lf 3375473) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446959) (lf 12080382004) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092566125297806) (lf 112156226453562) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718383) (lf 936836693356052500) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256524826167014998022) (lf 786439) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107986675349635222) (lf 15301640288) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 135804250415255) (lf 113256140849230) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956299961) (lf 1153035864151556122) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274414891845003001860) (lf 1135006071070359604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 113255738097694) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 124808529707088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 999920074293493852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598021) (lf 3293511) (lf 8191291221909447508030) (lf 598021)) (node (lf 95119232770189) (lf 475166) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 1144009971320225838) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958125) (lf 7674674273965792755724) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 3424633) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318457376912) (lf 16643981370) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858316945) (lf 112156629106752) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 8560117993903508357140) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 95666437472286) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 16912449648) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691792317210438467608) (lf 1035953265466703968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089211) (lf 882802294725836848) (lf 2089211) (lf 2089211))) (node (node (lf 56628003282983) (lf 139646903238720) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758963909) (lf 1135032458745249822) (lf 13758963909) (lf 13758963909)) (node (lf 1859683) (lf 140752723410980) (lf 1859683) (lf 1859683)) (node (lf 3211535) (lf 7674692301558441803812) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384593) (lf 3178841) (lf 8191345275000580702288) (lf 1384593)) (node (lf 8707709974640019669132) (lf 11543248940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 918833286070501428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194661) (lf 855771899660582926) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 13690945612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134467) (lf 7516979264) (lf 14430134467) (lf 14430134467)) (node (lf 8389599349) (lf 972865490509299734) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403070090) (lf 94566926204972) (lf 10403070090) (lf 10403070090)) (node (lf 68723839311925) (lf 95665028186142) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608357357895706) (lf 1022420478901846028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 936852087324147772) (lf 2089087) (lf 2089087))) (node (node (lf 3825541159) (lf 1026933973664432206) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 7896017206044386557996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1044961022799544484) (lf 1022420481854636088) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408159) (lf 8117396151526836600880) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 7969930285327948841008) (lf 1204359)) (node (lf 3154485291) (lf 125353251864672) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1035922479141044268) (lf 14027399365) (lf 14027399365)) (node (lf 66527500754985) (lf 1044959922616074328) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3391845) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 125356003328046) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609573945487) (lf 9371972909123995729972) (lf 122609573945487) (lf 122609573945487)) (node (lf 7584211023) (lf 1153035863346249742) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 1105978) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 126458199326806) (lf 12819308695) (lf 12819308695)) (node (lf 52232641372183) (lf 9371909871923351961676) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023655) (lf 140748227035162) (lf 2023655) (lf 2023655))) (node (node (lf 1335331) (lf 1135002772535476270) (lf 1335331) (lf 1335331)) (node (lf 69823216607263) (lf 6442975262) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332689936415) (lf 1044959918186889238) (lf 53332689936415) (lf 53332689936415)) (node (lf 141304291885304) (lf 936857584882286662) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1220741) (lf 3408193) (lf 8191246182614638837816) (lf 1220741)) (node (lf 33538124898317) (lf 1117019160351539302) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197963) (lf 95665028333614) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129196200) (lf 999887087602483212) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446957) (lf 136351522422836) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 113256140750906) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 1044923084413141012) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 15436144742) (lf 14429642899) (lf 14429642899)) (node (lf 35737953542185) (lf 16912449632) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 9371981930616901648462) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956185273) (lf 846766900637040676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 125905692565667) (lf 8926396474) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 117653784674334) (lf 13624713411) (lf 13624713411)) (node (lf 17047478486) (lf 138003608764510) (lf 17047478486) (lf 17047478486)) (node (lf 3211529) (lf 140752387833950) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598041) (lf 3457357) (lf 1153040264614051902) (lf 598041)) (node (lf 130304007577765) (lf 14362001438) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 98960341942324) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 8191237151226128269324) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3539321) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 13825065024) (lf 3959840803) (lf 3959840803)) (node (lf 114912791199888) (lf 1135019264605519936) (lf 114912791199888) (lf 114912791199888)) (node (lf 111830139851395718072385586) (lf 1153024868632461332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 9060433950) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 139654889193596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 1144040757645852768) (lf 16711885015) (lf 16711885015)) (node (lf 14020088513050675347516) (lf 999895885037682736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10847144907794660253702) (lf 112159112249420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 47834058006599) (lf 7600842279266732589100) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 1022431475763118118) (lf 1892579) (lf 1892579)) (node (lf 3195157) (lf 8191210142822503530532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646761) (lf 3293529) (lf 8560289170271767347292) (lf 1646761)) (node (lf 26941189349391) (lf 11543461932) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 918833287546896436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 999887087736700942) (lf 8389501029) (lf 8389501029))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 13691125836) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564352149) (lf 125351842578496) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 140748227002390) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 94566926385196) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100905971885) (lf 98960341893150) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555817037) (lf 140752723214348) (lf 53332555817037) (lf 53332555817037)) (node (lf 14093884496544365527102) (lf 1044938478381236284) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7046766629) (lf 117656670388310) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 94562295431212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798918) (lf 936853182742134846) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260709) (lf 7010609521500759752752) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 8560136023695180660784) (lf 548871)) (node (lf 11879653543) (lf 117656670568534) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 94565516705836) (lf 7047028807) (lf 7047028807)) (node (lf 135805189808295) (lf 1044959921408114758) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155307) (lf 136350985551916) (lf 105015240155307) (lf 105015240155307)) (node (lf 52232104534087) (lf 9371873829932193398836) (lf 52232104534087) (lf 52232104534087)) (node (lf 7315497005) (lf 8191102044336818536462) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570256915) (lf 1105950) (lf 5570256915) (lf 5570256915)) (node (lf 101716973625493) (lf 13825163342) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564237461) (lf 1117019159478976576) (lf 14564237461) (lf 14564237461)) (node (lf 8523800679) (lf 8117504223624242528278) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882882575) (lf 918829990421299246) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150149804) (lf 4295442462) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 1022407285298987028) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887647) (lf 972881983854805054) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8191327243009885143088) (lf 1597579)) (node (lf 3959775267) (lf 139647037456480) (lf 3959775267) (lf 3959775267)) (node (lf 15638143177) (lf 9371972904725949218860) (lf 15638143177) (lf 15638143177)) (node (lf 108807751456828358694338600) (lf 140753059471464) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017446539126980612) (lf 3457383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 139649654702126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491847) (lf 117653516058682) (lf 131406606491847) (lf 131406606491847)) (node (lf 8523735119) (lf 738678309751390228) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268876947) (lf 14362386518) (lf 10268876947) (lf 10268876947)) (node (lf 12819259543) (lf 786522) (lf 12819259543) (lf 12819259543)) (node (lf 122610110882003) (lf 9371972922318135263308) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466164312) (lf 7674674281662374150170) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013854883) (lf 963869285229969460) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228145) (lf 138546787123230) (lf 35738356228145) (lf 35738356228145)) (node (lf 69825364451407) (lf 124806919094328) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249042680) (lf 990906277968969808) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 319495) (lf 3195205) (lf 8117459208518689669180) (lf 319495)) (node (lf 90673421238059478307651620) (lf 138547391594608) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 7896134300734210031662) (lf 51132727140421) (lf 51132727140421)) (node (lf 909411) (lf 8191093036038052151308) (lf 909411) (lf 909411))) (node (node (lf 81605370723237347941498886) (lf 3424627) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91882494582086001678942224) (lf 13825065018) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 6443188282) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 1153012774004375572) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 16644104312) (lf 5972893719) (lf 5972893719)) (node (lf 11511308769138242289688) (lf 138553766936676) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 9076798002144061472918) (lf 1144031961552781398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315055288) (lf 792724804620124198) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 125906229502117) (lf 8926265408) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953832472922519257092) (lf 126450683035678) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690018385) (lf 1022413883442593828) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 7674638258362913259556) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384583) (lf 3457359) (lf 1153043563551637572) (lf 1384583)) (node (lf 130304812884133) (lf 917534) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 963869282075672628) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859787) (lf 6493920524759159963662) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 15435874368) (lf 1466515) (lf 1466515)) (node (lf 5839151171) (lf 6443188288) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 792721505414152214) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 139647037456414) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 1144008871808172062) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117012018962432152) (lf 9298276032309361573990) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304224653501) (lf 936849888300892216) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745419427) (lf 112159112429644) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 9150368781461153497132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076773038304280644) (lf 855780692867924016) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162391) (lf 1153018272770555942) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 8560145030894435418160) (lf 286739)) (node (lf 12416524453) (lf 125353251864666) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 918828888023990316) (lf 5973352521) (lf 5973352521)) (node (lf 9076843046387410583718) (lf 972891876976427088) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221927) (lf 11677417518) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 1135006070466101300) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484301) (lf 8560081961807954444302) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161191059) (lf 11543830572) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 13825343566) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118761350267028) (lf 8412643151291691417676) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712130791) (lf 846764701211131930) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777367054) (lf 927837189810274350) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956091) (lf 6442926110) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034767) (lf 140752723279892) (lf 53332690034767) (lf 53332690034767)) (node (lf 140203773386943) (lf 140750240350270) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1153043562209460272) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 125351842578439) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 810743597954924590) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 720658413146783756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112709673787531) (lf 3391851) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622125) (lf 113261777895476) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 138546787123258) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 855771900063236116) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 1106010) (lf 1237015) (lf 1237015)) (node (lf 855785096216887446) (lf 16643981402) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610110881943) (lf 963883575995449422) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496542763149099064) (lf 1153024869035114522) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 55528894341157) (lf 1035926879268028468) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441187619047702576) (lf 1035940071326973982) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232641437727) (lf 124807321747518) (lf 52232641437727) (lf 52232641437727)) (node (lf 3260675) (lf 990910676015480920) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1368199) (lf 3211591) (lf 8560226102284798001212) (lf 1368199)) (node (lf 103915728511147) (lf 11543085086) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 95665028546606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 8117360102938608271372) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 3252619) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318457409704) (lf 15301640250) (lf 97318457409704) (lf 97318457409704)) (node (lf 101553310987325458780586000) (lf 138546787385402) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958515) (lf 8191147083631627206676) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 16912539772) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 138553901154406) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 1035953265466703962) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007707) (lf 828759099197292592) (lf 1007707) (lf 1007707))) (node (node (lf 8412526040113556504708) (lf 136348368306240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 139646433230878) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457348688) (lf 1022435873675477028) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 1153018272636338212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1384581) (lf 3342673) (lf 8117540284307098763344) (lf 1384581)) (node (lf 8707709976289488486564) (lf 95669054717996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 1135006070465888308) (lf 130305886822541) (lf 130305886822541)) (node (lf 1663147) (lf 792721504877281294) (lf 1663147) (lf 1663147))) (node (node (lf 10805715085) (lf 3539325) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 17046683712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 139646433181760) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 882793497961725974) (lf 1859763) (lf 1859763))) (node (node (lf 10403070090) (lf 94566925991980) (lf 10403070090) (lf 10403070090)) (node (lf 68723570860085) (lf 927837185984806942) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909840411) (lf 1022407284762116108) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153060609606910140) (lf 1044936279357980728) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1384489) (lf 963883578881130574) (lf 1384489) (lf 1384489)) (node (lf 127007486173379) (lf 810742495222071340) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062977070778040516) (lf 1044959919931719728) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326231) (lf 8191210143922015158310) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8560172052492199690288) (lf 1204357)) (node (lf 15637881001) (lf 136348368306266) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 9371873825534146887724) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755045) (lf 140752723771472) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 117659421818926) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 98963563479092) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8191201123528620867598) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 12080701492) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 14362034262) (lf 12416606375) (lf 12416606375)) (node (lf 52232775721031) (lf 8412679180088710447180) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783959) (lf 990879889287249946) (lf 17114783959) (lf 17114783959))) (node (node (lf 1319056) (lf 1035923580733145134) (lf 1319056) (lf 1319056)) (node (lf 34638576082975) (lf 113254932676638) (lf 34638576082975) (lf 34638576082975)) (node (lf 69825498701911) (lf 1022413882503069718) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099197104318) (lf 999906880153960516) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 303109) (lf 3309885) (lf 1153024871048380472) (lf 303109)) (node (lf 1417261) (lf 1144039658738401380) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1144009971319914542) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425576) (lf 882793497290637324) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 918813498284261508) (lf 3408241) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605737) (lf 125356405981236) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125265038) (lf 112156629106746) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 972865490375082004) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517438318590189256710) (lf 1106016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974287171734) (lf 15435874400) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122609976631495) (lf 1144027563506221134) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775456473) (lf 8191345245313766752282) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414894044227608580) (lf 8926003258) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 113256140750878) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 124809066578008) (lf 140202699579599) (lf 140202699579599)) (node (lf 3547567) (lf 1044956070567280732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 204817) (lf 3342663) (lf 1153035866567475262) (lf 204817)) (node (lf 103915460059277) (lf 524318) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 9371981913024715604014) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941731) (lf 7674692288364302270476) (lf 1941731) (lf 1941731))) (node (node (lf 927837190347636870) (lf 3449251) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318323159184) (lf 16912449594) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199944) (lf 1026932871938015296) (lf 114912791199944) (lf 114912791199944)) (node (lf 811091) (lf 7674692292762348781588) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 8926003230) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399019) (lf 17046683760) (lf 34638710399019) (lf 34638710399019)) (node (lf 12691900403601495359512) (lf 125351842578528) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 936845490254381104) (lf 2072701) (lf 2072701))) (node (node (lf 10846892702916925472774) (lf 139646432968711) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369609413) (lf 1117019159478976542) (lf 15369609413) (lf 15369609413)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (node (lf 3244303) (lf 8191201135623248773156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646737) (lf 3211609) (lf 1153042464845299792) (lf 1646737)) (node (lf 8707709976289488437388) (lf 112161729380396) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 918833286473154612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389533805) (lf 882793497424855054) (lf 8389533805) (lf 8389533805))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 13690994764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 138546787385408) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 990879889018814486) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403070090) (lf 94564040146951) (lf 10403070090) (lf 10403070090)) (node (lf 68723839311917) (lf 1116988373152940062) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584816600607743361050) (lf 1022431474018287628) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529118) (lf 972880884343177276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7046766631) (lf 1035941172919189582) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 810742496966901804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 140752723574840) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178789) (lf 8191183127821809025072) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 8117504237917893689392) (lf 1335431)) (node (lf 3020251171) (lf 126452763508832) (lf 3020251171) (lf 3020251171)) (node (lf 14564270277) (lf 94565516918828) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642341) (lf 140752723837016) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3424613) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 126455514972206) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967695) (lf 9298194940028278063156) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584210991) (lf 1153043559927758862) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 1089600) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454265) (lf 14362214486) (lf 16577454265) (lf 16577454265)) (node (lf 103367511432038939215151174) (lf 1026932871938129996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023639) (lf 6789194537325686030362) (lf 2023639) (lf 2023639))) (node (node (lf 2617548835) (lf 1144009971790233646) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 125351036977182) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701855) (lf 124805308432410) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304291885304) (lf 999907979665588294) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1351813) (lf 3473729) (lf 8117504242315940200504) (lf 1351813)) (node (lf 33538393350181) (lf 1135033558861054054) (lf 33538393350181) (lf 33538393350181)) (node (lf 927853687049044106) (lf 1135002771931004974) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020815994978472) (lf 1044923083876270092) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1171471) (lf 3506545) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 138550545711156) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 113257214492730) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 140748226986004) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963853893275631750) (lf 917509) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737953542169) (lf 17046683744) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571270) (lf 117654187360342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 936838893184614436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 125906229436579) (lf 136348368306234) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 117654187327518) (lf 13624729795) (lf 13624729795)) (node (lf 17047478478) (lf 127558583844968) (lf 17047478478) (lf 17047478478)) (node (lf 3227913) (lf 140753058922600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598057) (lf 3490125) (lf 8191345265104976052286) (lf 598057)) (node (lf 103915728511117) (lf 737310) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 963869282075623476) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958115) (lf 1153029266142167052) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 14362001472) (lf 1482931) (lf 1482931)) (node (lf 114912791167120) (lf 113256140750912) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056439) (lf 8191210134026410508308) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 8926265374) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 783720896249823262) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 9298194966416557129828) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675216444) (lf 1044931881311469616) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 96218610196643) (lf 112156226453511) (lf 96218610196643) (lf 96218610196643)) (node (lf 56630151012419) (lf 7895990184446622285868) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779)) (node (lf 3227925) (lf 1153035864822644772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7379454317793767374980) (lf 3359067) (lf 1153049062720471132) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 11543511084) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 9371864822732938641460) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1044923084010487822) (lf 7315693645) (lf 7315693645))) (node (node (lf 1543675923) (lf 8926265351) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 136353133035596) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832787605) (lf 1117018059967332416) (lf 14832787605) (lf 14832787605)) (node (lf 7852564533) (lf 8191093041535610290198) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636696870927) (lf 1116987274514333740) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685050028) (lf 98962086723614) (lf 12685050028) (lf 12685050028)) (node (lf 68725987057755) (lf 1022399588314824718) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457101795695841518534718) (lf 140750106132540) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3825606697) (lf 117656804606038) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 94564040261676) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 972881979761164350) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309861) (lf 7674692308155511570480) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155659) (lf 3309863) (lf 1153024870511509552) (lf 155659)) (node (lf 12416524455) (lf 1117010364258517078) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 1135001672419377196) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394310) (lf 140752723689542) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033271307) (lf 3539291) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 138550008840236) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 9298122882434240004148) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 6789194530728616263694) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 11543085061) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 13825212494) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 1144040757645852736) (lf 14832672917) (lf 14832672917)) (node (lf 8523800663) (lf 1153049058022850582) (lf 8523800663) (lf 8523800663))) (node (node (lf 52231030431767) (lf 927837185984806917) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564735) (lf 112155286781982) (lf 1564735) (lf 1564735)) (node (lf 16913244364) (lf 1022418280415428628) (lf 16913244364) (lf 16913244364)) (node (lf 141304358887615) (lf 990896382364319806) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3309881) (lf 8191345257408394657840) (lf 1335443)) (node (lf 3959775243) (lf 1035953267547095140) (lf 3959775243) (lf 3959775243)) (node (lf 1663051) (lf 9371981911925203976236) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487591464) (lf 720654015100207116) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797121270128132100) (lf 3309929) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8781505959783715618958) (lf 12080070708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439662223) (lf 6040322106) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 792721505279934484) (lf 8523735087) (lf 8523735087))) (node (node (lf 12147925139) (lf 737285) (lf 12147925139) (lf 12147925139)) (node (lf 12013854871) (lf 15301640282) (lf 12013854871) (lf 12013854871)) (node (lf 119311441748119) (lf 9150621000632472748108) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164280) (lf 7010609509406131847194) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8338730055520019054755) (lf 98964972716084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738222010417) (lf 139646432968734) (lf 35738222010417) (lf 35738222010417)) (node (lf 52232909873183) (lf 103364831240252) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162371) (lf 999913477223727184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3227973) (lf 7969930291925018607676) (lf 581639)) (node (lf 90673421238059478307651596) (lf 139646903238768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 927837187193028654) (lf 44535388872717) (lf 44535388872717)) (node (lf 909387) (lf 1153011673955860492) (lf 909387) (lf 909387))) (node (node (lf 113809185431691) (lf 3473779) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524526761) (lf 14362001466) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843418129) (lf 7516930106) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007733) (lf 6936768486617095995412) (lf 1007733) (lf 1007733))) (node (node (lf 3825410069) (lf 16912449541) (lf 3825410069) (lf 3825410069)) (node (lf 94300641436780481642561560) (lf 139653278580836) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9076798001593970114710) (lf 8486529212276024311894) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531562716496056) (lf 936839992696242214) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6641602578041397330052) (lf 125353251864640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 138546787336222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555800657) (lf 1022418281489170468) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195149) (lf 8117360116132747804708) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646727) (lf 3490127) (lf 1153035867104346182) (lf 1646727)) (node (lf 130303739076749) (lf 16643981342) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 98962086821940) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859755) (lf 1153002877996924942) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 3441021) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 917568) (lf 1482805) (lf 1482805)) (node (lf 5839151123) (lf 125351037190208) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 828750302433181718) (lf 2056403) (lf 2056403))) (node (node (lf 50031738707987) (lf 783720902088310828) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026797) (lf 810743593928343582) (lf 35738222026797) (lf 35738222026797)) (node (lf 52233044189211) (lf 9372063008604333998182) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304224522429) (lf 972878685319921720) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515811) (lf 1117004866700378188) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 9297942734051098345516) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280612) (lf 1022431476434206768) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211543) (lf 8560118003799113007142) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 1153025970023153712) (lf 548899)) (node (lf 15637749925) (lf 125353386082394) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 918828888426643500) (lf 7047094345) (lf 7047094345)) (node (lf 9076870067985174806694) (lf 990906273875329104) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 11677466670) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609573945547) (lf 1144013269855060020) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980484269) (lf 1153018271159943182) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403111059) (lf 11678031918) (lf 10403111059) (lf 10403111059)) (node (lf 846776247694688404) (lf 136353267253326) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 120960373522580) (lf 9150512914241415659596) (lf 120960373522580) (lf 120960373522580)) (node (lf 16712130775) (lf 855771900465889306) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805772432) (lf 963865986695086126) (lf 10805772432) (lf 10805772432)) (node (lf 35738356146207) (lf 7516667934) (lf 35738356146207) (lf 35738356146207)) (node (lf 69825498701915) (lf 124805308399638) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099734106334) (lf 891820489096872004) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3473723) (lf 7674692312553558081592) (lf 1089541)) (node (lf 11745452195) (lf 1117018060839911524) (lf 11745452195) (lf 11745452195)) (node (lf 6107521091) (lf 95661807058990) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 792721504743063564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835723) (lf 3457387) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688749) (lf 117659824472116) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191291231262545068174) (lf 139646432968762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 882793497827508244) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836387863) (lf 786437) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287270054) (lf 16912449626) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804250415303) (lf 963883576398102606) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956300009) (lf 7674701303260138422298) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88253503491431971867082756) (lf 98964972896308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047669808) (lf 112157702848542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 69825364418591) (lf 124807724400708) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293443) (lf 999917875270238296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1630343) (lf 3227975) (lf 1153035866433257532) (lf 1630343)) (node (lf 97318390292621) (lf 11677319198) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 1116988373153300526) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 614443) (lf 8560081960708442816524) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 3375481) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 797232803100295312) (lf 15435874362) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901283135817486237712) (lf 138546787516474) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974947) (lf 1153018271562596372) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 17046741118) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280873) (lf 139653412798566) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332287348761) (lf 1144039658134208602) (lf 53332287348761) (lf 53332287348761)) (node (lf 1007675) (lf 846773497706807344) (lf 1007675) (lf 1007675))) (node (node (lf 8412526040113757855876) (lf 138547391594560) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 1035953265466703902) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 1022438072698765348) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 7674674287159932289060) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1646725) (lf 3424599) (lf 8191327260602071187536) (lf 1646725)) (node (lf 8707655931444491223180) (lf 98967589650476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 1144013269854847028) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023323630321834) (lf 828750301896310798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3359103) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 113263388508236) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 125351037239360) (lf 1728707) (lf 1728707)) (node (lf 1728691) (lf 891800697216483350) (lf 1728691) (lf 1728691))) (node (node (lf 1269906) (lf 918828890909671468) (lf 1269906) (lf 1269906)) (node (lf 68723570860077) (lf 963865983540641822) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357961290) (lf 1022413881831981068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606779068) (lf 140749837697080) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2751782949) (lf 113258623877198) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 7527082324569524437036) (lf 127008023044291) (lf 127008023044291)) (node (lf 1062977070778040484) (lf 140749300326448) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277083) (lf 6936804530807277813808) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1153029268558086192) (lf 1597573)) (node (lf 8560118009301034123428) (lf 139646903238746) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 963864884297777196) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 140751448006736) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 11677679662) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 1135006070466150452) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 7674701296663068655630) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 1089594) (lf 14161240211) (lf 14161240211)) (node (lf 12416606359) (lf 14362083414) (lf 12416606359) (lf 12416606359)) (node (lf 65426915254343) (lf 8486466156383682871372) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089207) (lf 999887088542007322) (lf 2089207) (lf 2089207))) (node (node (lf 10805772432) (lf 95666438012974) (lf 10805772432) (lf 10805772432)) (node (lf 69823216705583) (lf 117653516058654) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690001951) (lf 1022425977131155478) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 1044942876427747396) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 565253) (lf 3350935) (lf 8191210153817619808312) (lf 565253)) (node (lf 26941055131661) (lf 126452763590758) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 95663551938606) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 936836692819181580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7527046280383705464964) (lf 3441009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 126455917625396) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 112157702848570) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712428351662) (lf 990879888884596756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256777027746147745798) (lf 15301910628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1107989973884518550) (lf 917600) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122609976631447) (lf 1026933971449806926) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456441) (lf 792723705108496420) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 95119098552483) (lf 112159112134714) (lf 95119098552483) (lf 95119098552483)) (node (lf 5570601027) (lf 113257214492702) (lf 5570601027) (lf 5570601027)) (node (lf 139652943757518) (lf 124809335013468) (lf 139652943757518) (lf 139652943757518)) (node (lf 3383707) (lf 140752253616220) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3375437) (lf 8191327250706466537534) (lf 335889)) (node (lf 103915728511141) (lf 13690830878) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301387) (lf 1135002771931398190) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 1153024868095590412) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 17046683706) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1035940071326974016) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 8191201126827155750932) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 117656804573214) (lf 12416393365) (lf 12416393365)) (node (lf 34638710399003) (lf 138555109113976) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691900407449987383320) (lf 1144039658134208608) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727329366109) (lf 972874287273410608) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811084653856798556166) (lf 963882479369502796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 138546787516446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 3260687) (lf 8560136017098110894116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1384601) (lf 3227993) (lf 1153043564356943952) (lf 1384601)) (node (lf 1433647) (lf 113261241024556) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 8412634130898297126964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 936836692953399310) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447603) (lf 125358016593996) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832836819) (lf 139646433230912) (lf 14832836819) (lf 14832836819)) (node (lf 8121131061) (lf 999887088273571862) (lf 8121131061) (lf 8121131061))) (node (node (lf 17044242358287) (lf 94566926254124) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570810925) (lf 1135002771930857502) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 1022435872064864268) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529086) (lf 990895282852692028) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288670245) (lf 113258624057422) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 8486313016404165951532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1022438074309378108) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8560118009296671146032) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 8191291214212866113584) (lf 1597575)) (node (lf 3959791659) (lf 8926396512) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 1144008871808548908) (lf 15638012101) (lf 15638012101)) (node (lf 62129454227529) (lf 1044959922884509788) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 11677859886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439695047) (lf 9371981916323250487348) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735143) (lf 720658413683654676) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243006692703223812) (lf 1105984) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416508055) (lf 136353804124246) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151126) (lf 1026932871938179148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2039929) (lf 6936768489915630878746) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 98964972453940) (lf 11208532131) (lf 11208532131)) (node (lf 17047216302) (lf 126450682822686) (lf 17047216302) (lf 17047216302)) (node (lf 52232909938767) (lf 124805576917028) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885304) (lf 1044943975939375174) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1613957) (lf 3522881) (lf 8191327247407931654200) (lf 1613957)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1144009971319963694) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 140748226920460) (lf 909421) (lf 909421))) (node (node (lf 43433863667727) (lf 3539313) (lf 43433863667727) (lf 43433863667727)) (node (lf 62126769446953) (lf 139650057355316) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 117653784674362) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 7231862348601457147924) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 1089648) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 126459138850916) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191327264458147414166) (lf 117655261102166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136904835801273) (lf 999889287967916068) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99517413531813) (lf 138547391594554) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161600707) (lf 117655261069342) (lf 14161600707) (lf 14161600707)) (node (lf 139652943757518) (lf 17181728928) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260681) (lf 6789194542823244169252) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3359055) (lf 8560289153779092930622) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 786462) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 98962489425972) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 1153035863212032012) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 737344) (lf 12148170915) (lf 12148170915)) (node (lf 114912656949392) (lf 113257214492736) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023651) (lf 8117504222524730900500) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 8926396446) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 94561892663326) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136903762043033) (lf 9371981942711529554020) (lf 136903762043033) (lf 136903762043033)) (node (lf 14020088513050138345532) (lf 140749300826160) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745435815) (lf 112159112298572) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 783720899202629676) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859747) (lf 140752723427366) (lf 1859747) (lf 1859747)) (node (lf 3277077) (lf 1153043561404153892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1153049062854688862) (lf 1138699)) (node (lf 34637770711055) (lf 125355869110316) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 927840485727911988) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 140748226936846) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 245765) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 138552156323916) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 1135032458745249856) (lf 14161584277) (lf 14161584277)) (node (lf 8523817079) (lf 7674674279463350894614) (lf 8523817079) (lf 8523817079))) (node (node (lf 52228882915343) (lf 1135001673023848492) (lf 52228882915343) (lf 52228882915343)) (node (lf 16912982196) (lf 1026919677798285342) (lf 16912982196) (lf 16912982196)) (node (lf 68725718605901) (lf 124805308334094) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953199) (lf 882809991307231294) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046832169) (lf 117656670437462) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 1144008871808286764) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1022425980218163268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162407) (lf 7969840213335401267248) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p37398 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10446e87d10185476e3a9828f073d476634f85fa8f7b23343de805ea37746ec02f51c180be47040d751d7a21a0cca8eac89d11aa239a8e9c28903d521ce43987e591ba1f92461c8e511861b6a8a7c57d229d2fee62d8bfb06da2fb262dc36f06ee316a43ac8750fb7237c3ed51d18f8e1eea698c0fd026934be697858b0b1a163c6984d2f9a5e34e42cf8d449a5f16842d28d2ea39f34cc2d58d3c9a6b35042c98d349a5b16542cc8d2ca39b0fdc25b51cb8096013419b51c98dfa231646a88c50db521de4668876a38f23743e847c791be1f1a8e2c04b009a0cca630c37306d231828e1c7c711be1f9a507ca0f141a01f28e0c7f70f7546fe07a81988f7f017c3df8878a37746ec3de51bd81e6431a8ddc8cd10d51fe646687f8a37303ac03e51b782be01f20b8c55b0a8105be0b8802102dd46d610f836f06b9147e0a1814b0a3d46ce1ae91ab0aed46c61df83b90a1146be07a819700f213728d6c68306ea1d7a8d5c8331082221a8d4c7530e261aac3c850b7a16e21f2437c8d510dd469e44b88669fbf41942f18fdea1231a642d087072121469607b807c91df210441948a591762292414c8ef10521dde3a587770da60d628d1d0bb11c1466635f82ab0541430e3a7838b02ca46641ad864f21854686271858b0add467e3a781650b2215ca8cec0f709be466e03d82d4a3330e2c8455197832636fa8cac8e51121464e470885f91e2217a8c8c7050d3e1dd28c7c0e9019d46361ef85faa2871edc8a1518b8c261afa8c4c21106a5461e2198470a30b107c03e51838f7e017a411c8cd10454606107863a90f721ec413c88d104d45fe271851e915f1a643ba4651915e19428bec7150f1d1ec63d888e2a2f712f436051358e9a10ac3409134a2f3452c337517787aa11c28bac6ef0a1545ce19c83b0a2e323c443e51438e9a15cc2b8864722851dee3a5877aa2df01d403c8190a2db13142e6516b87e206528b4c6a50ef5459e3a4868306ea0ab43af9165875a238c472883a912b42dc42f47b78e9223bc47987b70f62238443f91648f671ecc44a51658ae615c432086cb0eb1458e43e87b722c3223c2e651598d0645643ba42d189de13c401642cd85a201cc166454591661b020eec1dd055114fe2a286e10a7d457e21d8439005945763a587050d3e1dda8adc5db0d5a0fc438c860ea2b344a43af5157873a1e428aac209040617ba8a9c5db0bbe07aa848d0910ee922ae3db88ab0ca122163d98884a2a31a042bf914f8b4a1d2c8a7875911c21edc43e88ef2161453e2d2842d0d4a1d2c36286cb0eea136c2b7514d91ca21fa8a5c437086a00b226dc4db10fd4526014816ca28f0a241695145a24e23d28a1c6d10ee945062ee85df005944fe38385ab0ee9216e45d885aa27b1afc89dc8e311ca22d289cd087116544de215874b226b23cc3d8887f11de1edc470857f0eb21b2c2b751338d3244c63a58776a25f0aec360512d8d1219ba895c5d90d0e17ba894d11711dd449e46a88a2915b22b4328512582ca3c5a891c0ef05a54486321864f0d8209ec24547758e961dd288fc4ed0de144762b7845110fa23c442b511b82be0d4a88cc87d222f23c447048139176204a88ac813117623da889c34500be20943dfc8b10f7d444617286f102260cc2887c3b907e9443601e8203033e072a885c0f3033102ce01c825d01650436086810b0de1442638e813ca20f0b74198510580760b74172812a832b1c6c0ca5103882a125426c51018a4a14ac37850ffa1fe3d341008f5ca1ff07f40ff8f6ca1fb00ec0ab807c8c07176c301866ea1f7067c0e450f9809e0ef421983f2a1ef123c26b50f58bb217741eb50eba1d63e5c2038fa89f1f3e3c20083ff1f213e3e7cd84071f1d43ce3448636a1e336c42008db2a1df43bc7cf83ff1f2d43be202840b1f1d43b624f83bd07e543ae207840b1f2143a6209841508e1439e35690e5886619ba871c04d040e01f229cc109025514d629c85350de1438620a849309b9437e027841900f943767de86bb1f55436e12e82d4a1b33cfc3c48f42a1af3d6c3c48f5ea1ab045c0b650d38bb61d4c38986f0a1a3098c86450cfa19202d4348826ca19b03b40c750cb88461cec31d50c9807202ca3fbc8df0fed431e0ad8196a18b1d2441488310f6e1ecc47088850ae215cc36586410ec1062e1ca80bf0315430e36c8574a1831d44343876ca17f108c03e50bd8d6a12da85dc8f1105142e685685c8a16f23c444744db8f6223ca26ac4d500ea136a85ac4bb0b9942762ea86fd0cfe42722f6c5d90bd942ce38e86f0a1631d2c352842d0eea1b442b7483f91f60eb43dac7b5107d42be0b28360a15b421c44750ab838a42a62ec83d50be9429e37d868306ee1d6a850c7670f4120ae3a590a10f6e238484c882b0f6223cc3bc877b0d8a18fc3ad509986b61b3484c50a591e6428e472882aa1431d2c41488ef06b61b4c3bc509f85b20d6284ec1ad0bd1426e25d85c8a1330d74321875aa12f107c31d50958e9621f443f87b70f62238447987590c7e1dd2849c165044615c436c8360a123194447988ad91ca22b2847c54d0e06423637b833f0e51422e3a6816506b9422641c908791e223ba842c7b311f106562ed86af03d2183a0c9c19300e206521fdc3bd07f5420e38b8796a103164c21483df091118d6038807705a918ce319807b0c69) (ReplayFast.packedGroup 6 0x85431b52558dea18543935253842a18ea928c7bb100e0752927c51d10de2202926c1570255492e1cc883310fd4926086812a8f531ea43e95247826e1f963f287aca48b1c3c2af8744a2ef1a248bb52438d1a1daa920c57b085622ea91fc6b322a948f62bd9200a47742dc2e552398b0248de3408758a46b1a241ea85eca46744643ae4d31897634c2918c6810afe486c88c8758a45f03ac069522d8d624552915c68d0b0a1daa911c5290ac9487e3d985c8a437138c2bf9201885615ba8f3c20b039d47761098636a3b310b42b751d38cf61d828e6c54d0e4946d61118360a367084c31d51ad8e164686358878e90c7218c437851ca31b03a406944af8cc212ba8acc3b907ed455e3d387aca26f00c48f351218e9e46ca848c74b212144763549120a22f1d3488e50f78e924562849c395212530f60248c3ca1b7176490d50d580324732867c74923b942c601c90cea1331d2484c50af8e12463284fc675226d42162d290b0a1031d3c8574d318d42420262dc45721ed23c62eb908491cb0dd462d48df8dc2480246ec75322ad23563a7909e91a7010c69848cd8bae4762465c04d23a523263a59116918f1d3c8da48bb8e9a468245cc7492359077611781dc916302340b548a1811a435244dc0ef21b50d763a7835c8bcb17542f245fb8bae17ea0d8c035036106ce01a81b2835f00d40d743c7806e0f1a1e2c03707890f2601b83c8814b00c405240a78062029a050c0310141028e01880a2815300c40544137808604da09ac043026904ce0218132824300cc09040c180820302062c0410189030e02080c283af01140eb41d9808a07620eac04503a9048e0198122879700dc1e541b5806a06d20edc04503b5047e019811e87c7011c1f143e5808e0f921f0c04707c10f9e02383e68ef31d2c3bc45fd8bae17f242cc8e510b1225e472889a8f8323c43e0485191e222823f8c8f10fe100464588010900b22c440247fb91621fea3e5c8b10f951f5e45887d6909f22c442847ab919a1eaa423c8cd108d200e46688028fd323343f447dd919a1f72420c8cd109d2046420881090e3225c438485d912e2172328c8bb0ca122a645d88b8913b2354469481d91aa2072425c8d5113920de41b884a914f20dc454486d906e21b242ac83710a9223644688a6906b223441a4819911a2062403c88d100d1ff644687fc8f53237c3d4484591be21123d3c8dd0f4d1ffe46e87fe8db7232c36d48c191921b6a3e1c8c70db51f0646086da80bf1f0c02f47bb8f82017a3dcc7bb00bd1eb63dc805e80231eb400847af8f5e00423d5c7ab00211ea63d48010906720cc42088fb0ef921fe2d4839902ca0d6c36c874b06ba193c36986490efa23cc472887f0aed45a63a5916886b31d3c1ac43618e9e0d821adc74f06b50d7e3a7835e8eb31d243ac47618e921d823afc7490ebd1df63a5877c8ae71d342b945778e9a15da2b7c74d0add15c63a685708aeb1d342ba45e78baa179a2f4c5d50bd1463e024921ea2fb01248c751558ea645f2884c04b221102ce07780b2a2a717648aa510f809e443a89fc6a5227d43b602790eca1f7080c87d4539807614e2865c215219507ae02681ea87ef013c1fb43f5809e0fd21f9c04f07e50fe602783f887f7013c1fd47938ea61e4a3c8c7530f211e563a987948f1f1d4c3c747978ea61e5a841c7532105072601e81c88edf1d443b740b9807202e205ac0390169069e2ef81a6878317741e0412b807604aa068c04901a1035602480d48c1f176c307413d809604f2069c04901a5033602480cc819f012406740b7807202da05dc039017517be2ec85ee8be717642f9460d8bb61832305c5db0c1518262ed86088c0f176c30341c7807a071a0e7c03d039d072e01e81ca839b00f40e643d7807e0f5a853c749214d17c62ec85f08beb17642fa47718ea21dc23b6c7510ed91dae3a8876aa1eb0124911401d807a0072723c04d22a5342601f90f498af090411e8e468f4f1e9c0084c3d819a0254614c0970cdd047602f811d0fb61eea5f3cc2917ce30f41578c0697cf0acc15d8be69853342462b82ad185148a61fb85dd077e1bc2913c6f10232489227ac4f309ea00b2912c6670cca02748a050858d3e17f2433c74b0d4a122c3be908510cd488e0758491243d488636f8740a43f025c067521d8cfe06b4122521b8bbe199c0e5826ea43310a425d848aa41b0d3490652178e1e156c3a251cd804a10ec8e6521589da1432909c15d033148460a981510e89483e21984b2a41b0d2c03e520b9e7e3ae41768f6a803b019400e81caa4133c5477a81771cf1481e00c801b02d948168438898a32b088c414c397105117462e888e3a32a238a414c6a70e9220a2901c147222548062938744a06b1be433d875b8e921d6a40fc81f101f22ec4074edb9fb23b6c1769034a3ff42241d5475d8e921d7284fc223213d47f6126866ea3f701ac8fcc0690331445e27185a10ae120a63ad91171051219645d8864a3ef16843ba51f590760eb28f9c8ed0f6a0ea28f8c2d905e1227e178889f1176207a406c89d11aa20328f7c03b007a47b616e8349061947ae2f18e24a3d307bc6ee51d1a3a2017a8f3c05f23a202a28f2d0bb1071478e01d803f0a1a143c2a485790b9121f643e88f1111e1722451c8a311aa218a8f0c55b0a79477e45d889ea3bb15f42c791588fa3)) (q (ReplayFast.packedGroup 6 0x1acc147879496db31142cb8b6c9a93145439185f91a91483e358920e989f1b842854c4982ba4aec4c54bdb8ca6198423b498d8d224b9a3f1c8370fc5262e0ae856483a7064c0e94989a176261e41c83aa83a7074c91f922d1892262416082bf05663eac7dd83e721ba12fc26485c5042a0824107898713163ec47b78f4b1e8606749d39250931331240e982b3247e48b49488bdb1f563eec86e84bf0b8a26244c68fb1084a210403e92450c752f6e62481d305760acc8aa86610cc6194c91f922d252201d41558fab21ba12fc262863717b6310405884750bd609ba624c1d305760b0415987150f2648fc91684d5087e3eec62484dd01d603c473f8e3f010202943e291c70182166c9b44c499f76108c20a84211f7a3ec429f874106363dbc3918c4f0b1a31228d7c07b00e61372420c73f0c75074e91f922d03a64e848d741d3a47e4e940e984cb1081074e91f93a5257a074c26288408fa302243e852bd897e210695e8faa83a748fc9d287150f26074c95e83e79f763eac2e18fb683a74af47dd8fab257a0b3411a8513099217147d893ab05a603bc0748e3f1cfe00c40208081014a1f243e28841238e030c9b481851df614c47d0831b06520f9c7b78f4b03a64e9c3de53ab83da0844109820b040a3dbc7de8f431e9600d40ce8045274e1ee43d687f70ffe4ea60d8861303b14e9e0a385031d794af607992bd05a54e960c98f5ea74703b490953578cea4d5a8d7d1af1ebd4e8607b84dd00f60b4a9cfc6750df60dcc3ad539d85ba4d529cdc71b0d5e07a430453998cb219b413653978d1e1dc29cac45908d219ba19ac1f9006a010c0a19182865b0cd4371832ca7270854212873f0c794e4627c86f0a71f125c0684115822a1bc29c6c0fd023d4e2e16e86f0a713068c0e5538785fe04aa9c2c5eb0c794e0e3e480a48f9b016c02c805d035e1ff43f087cd2703048400380a0a6fb016c02c8009001a4df29bfc321062e1bc29bec0a12646047a9bdc0ff023d222e3eb888aa6f3023405a47f583b21ffc3fa53778ffa1f829bac0810186028c9b9c7c70fa54dc6345866f04a617ba9b7c1210fce04d29b6c2e500594dae3e380a2a6d302040625367900e076a9b2c08b01ca033a3bbd08721761dda9b1c83b1072428c8438776a6c31bb436f8332a6bf1d3c9ae8651105e23dc3bb535d8d9e1b5c9add131214a0d629acc20b03954d5e89e8758a65b457c99653558e220cba968c57d0b1e4b428c2c57f15e932b601f918498db31b4603836b19594d4e44e8726a53b168494e4c4b8b1e312a9a8c7030a9a162c28e534f85a214329a6c25521914d2e3698358a693036c7aa534782ae0c0c1a9534581ba39b275fc033006e00d475f534383e2076a8edc0e9051e476c61e534181ba1ff43dd48cd8e0a45748a288cca2b3104c8ac533f913a23d299ec19d035d4cee12c81c8a673362c1778dd097f72fec1b2836b14e52fee538837115812fae5fd88e506d20dcc5f553378ef64cd685685cca6671a0c3af533181da02ea997c6ad03ce183a3f3c7db0fcd4cb6356866ea657039405d532982ee39ca993c81d05e54c96379875ca6471f2c3ef532185b20d941ad531f80e20b4a98cd18326314c7637f8778a637224c2e6531990f2155298bc7070ef14c56340875ea6270e3c8b3461783da185c31b8dbc8d530e3c10d86a8a6230b741a481c506194c3e1a492f6a61b05941c59098996f32f425d8cb6a617064c0b78f1aa1330da484c53098d1e1db2978c71125e14c1e0d483c30be94bfe443888511de23e497f53058d5a1c641f88606a607109431e5301835a1bf42f352ff87321dec3bc86490da60d8297ec39b25f14bee1b688d4a5f31a9c3bd52f785ba0c2a97ac6110bcd237638b86b311b94bce17181eaa5e30d243a252ef872a088c44388ef21014bb616e834906114bae1148270a5d308a415252e7845219ba972c16506bd4b8e0d682f0984719ec3418c22a5c3071418752df98f612ec64048238856467a40bc81710460d1a96ec433252b1ab494a52db8e161e4a96cc08b00594b5e3418758a5ab1c3430752d3838a17ba968c7b70ef14b3e3088608a59b07142fa52cb8df61d72354c0bf0d520a0a964c7c111c14b1e05f86a924314b163799238a58719b413852c1886616e295fc073257b01dc0c852bb80ea065a95cc64f0aed4ade276850aa56b0f3428448d98f662362959c07109bd4ac6132866ea55f1f6c3dc52ad838a4aae34585f4a5530d9c10f835ca54f1de4952d0ad0b9549de1c59276a377238c2e544cfa376133a951c33f05e54a861c98778a53f221447c8778a53b1bfc3799094a53719ec37c8758a47748ec9205299812a035294bc08f21914a561f884aca52718a491a52918e261aac3c7528f8d060dd43ad5095a12a15bc32086470eb244a43ba528d8a9a172a945c84110d54a26448888f0f62421c3ac863f0ee94a1e843856f0c8e1dd2942c61107b2181a941c5490e494a06894875aa4ff1abc303527d8346071a93dc0eb054949e61dc83f2a43f160491c84bb243e23aa93bc75b23460d6a93ac6ab0e26105c2128606a4e71aac389860f0c0e49c6104863ca4df13b4284526d91d61d62935c10d24d30be40955267a29a15ba932c3c5106e017a931c6870ed5498661e84b0a4bf0ce4184525d8d0e17b292dc093019949663d888d0a4af) (q (ReplayFast.packedGroup 6 0x19e415d86bea80722ac40547c38ca21f0aa00c20f039d4ffe92687448387070c54c53fd883e0f5a9fdc699071a4d7a966c6290e8d44f61ef913f0b5623dc43284888387070c55186f30df21bec5508a9b15162a7c5478a970afa44f454892cd27f544f633a90ab246a4a4c5368611153a22e415d869722794fee0e18aa30df21bec5458a970afa2a7c33a8a8f15361b2c91e842b098a220c442885b11d6113445c83c3255a29b29fcc3c308994fde2be91d927eb2214475875ea7e70aec7af46c78b0e3eda0e1c6c7154a070c329868f0d0e29b454d8a9f0dea2a8438587990f221e3c2c48a8f059a0aec0c990d683871b1c55281c315421e645468a97149e064c408c16f02ca3c6a390c4f7260d070e3638aa5121e244437a86f715362a2c2ec81c30ee20d8c1bd8a9f059a2a3c5468a6d057619e410f930709e22a5c3908a91246a0f5430885f5035206f4122914b102211c445f84b90d854f968f283a8a60f1d4c38b938a8e432a7c262843f043e19e415d86c7154a1b34365857b0856407426a86b10e4220bc4418359247a0e1c2c490828e43216c407844d260e09120e1c6f715161bd454d87210ece0dec0e18a6d151e17d42f783c30c222a7c2c28a910d0a131415d93e50d86217445e47218b0a2a4454b8579153e2a3c39092cd8b22293a390c4c50cee10ac37b8a8b0d9648f4441917111524b344478a6d0b920aec39086c28d8f1b1c36286cb152e163c91e888511f222bc54f53f18af62a5a9f2c579089a10ac54b529f8d3219dc26286bc97c7087c1ac46c78d8e23cc3628a9f0d324f92363ca91229a2a5c3d890a30b1e1b2c5f18aa30d1a1b1c9f88aa10dea4a7c8548a9aa7e31a343b8836324561d442c786cd0d8a243c4888a8f153e2a341c686990ef20d6447b8643043e22a4536837b15161bf454d85d9246a0f54308872f0e7217d435e85110376098c25c810d229611da5f1cbe3153d4f7630892348d8f15e4363529f8dea1bdc54d8a8b038a29b494f8a8ca7a31c6c378529f843e4f7454b86f315461bd454d86870d9a1b14365858f0ef223cc8a690a306b20d8c9e887710d8f15bc2c2842b1521070e3798aa30dea2a6c34386c50d9648ac3b58a910af22a3c54b842b151a070c552858f071a4a7c2b741c38dea2a6c37b8a8b038a29b43798aa321822a3410f8687152e48ac548842b0d0a1dac2bc83630d9a1b2436386cb03860e1c1ac882f106219444428695248215bc54a858922a9070e37b8a8b0de62a8c37a8a9b21820c0417d81c3037a46a40f58717065d4f963ba858f152d4b368ef885b1152113422883c3013e4b3454d861d0dea1b0c9f285e6a7a30d8c2bc93d115461dc43478a6d06ce2a3a855c6912155497e44e85e70e4e06a492f53ef8dc60c229f1d3e311ed4fb61ea86890bea0c1c28753d5860e144244bc89711694d4e9a988f497c719d45f186f327aa1d629f5c61d0bce4f843934be397c62a829f4c4ed0ac94f9e30e85e4a7c3225c4684c4b82ba46fa5f1cbe324721bec62593e11515427e34c858f213e1dd29f2c1a9055609d29e9c68908e211e42f680f10c6218bc03e4be397c62a5a618c27504e206e4116802c97c719d42be875f0eb21be437d8a9127ca2f8c1ea93d297c730c41b78be2a7cb2a2c9f283d515354f9634892cd15354f8e45486bea7c31d543b993df8f424bc2883c7110692441a625cc4b151a4f761c68a8ea7b71bec1b6875aa54b44e43ba4c4ba7aa15242ad8c4b0d324a943bd53d98f66172a9ebc4c50b0217229e9ca8b15364f4c34492cc9897165462553d58afa2a5a9e9ca8d06de29b29e8c369151d4f3e1ea850ea5a71a2c96953cda2721af29e5c4d509be03ac25b47358222044c02ec7350de1016e02d805d06864ee409053c985da06ba9e3c11302221bc29e2c08b01ca432405a9365019a4f0e21986b5131944260a69109220a1bc29e0d3b10f594efe0a9853102794b56329866108e911ee31b92d50c7911ce23d865908e54ef6237845d0cdd4eee09083412773209c3f047e387fe0ed408f87e307894ede3fe8848a76b17e40eb53b38d1617ba9d8c7ff03aa09dc06653af8cb619b423b48418846137a3f6c425108112d642a87ec895f12bc25a53ad8d561e5a40cc7bb10320b120e9c19303a63eea9d4c8dd05a540661e28e8f906e1f3a5b6c63b0f2b01dc2b241d383a61e5415988dd0e2e46845b6859b16da164c5b7479583261e5446e93a88f2b1e5423e81d325220fe49d684dd01ee03ac80c84871d1d4eb63ca84bf2757064c7d5479583261e5421f84c511ba4ea47d593a71ebd4ea603a807b05a63d7a9d3c0f709bd311603885648f2b064c0e98c450f294aee23384dea48b03c426e4c459ebe03bc9228fab0b8a3ec446e82d300f601dc1098211188a1592922cdbf11ba03bc3a982cd05a64e84127807b0d6235269ca84de8f2b064c0e99291248a035c2658f5f1c7e3eac06c8e7f0f2a0b4c9d0807b00ee084c1028211235a125c2b28fbd1e963dbc7d08d491f6149160c981d3274a491471f8e7f257605fc0c28f1b1df6043c46e813d263f01dc98f52bb81024aea95ec133001a075295dc0c30fa61f1c052823524a323741665245832638fc074879505a60814105821303da0b3411a81931f7a3d0c7a592450f92029403f80cca48b1fe4401819d2751311638587428f2b) (ReplayFast.packedGroup 6 0x178ca4d8daea943176c2ee81d903aa17e413e8db11afe125c1fa549f8bc636baa4ecda50bb643c4a428619067e2b92a3ec819020a51f403d84230836527aa3ed4950d1e0dec40c90db020a1c7c3758c79293a36f439194a128fa14242c284dea8fb199c3478d0908c651f46d254a19b7a1c8c38f86eb293e34242c2850b268e3692a4fc71f0dd614242868767268e3872a4ed4951b69526e2318d08a93302d4a4bc02102555256347837b1032436c082871f0dd617642ed91f92426066403c807702aa18e470e94918ece142aa35c6df0dd6176c2ee85430a82124c1fa4819820a1c7c1bd85d90bb61a3c40c91f923f651a4909819900f201dc0aa863928e61d9c70ece251c3a1c8c6fa48199b7e51ac082837b0d1e1d9c40c50f18bb2176c66bcb490c2a2d0266ac6df0dda176c2ef81eb073a0cc263cc5d90bb618ca40cc71f0bb2176c6db8db30b8636e43199491291236c402390f11b661c7c33282351b7a52546d28c790402342428284771b06098c12e8033028e51e46d187a30d76038c40c878918d6318c1c48dac98f336cc6db86650bb2176c2388daf088a31e419f8cd50c2a335aa4ac6df0dda057c1a98565040e14b419b94938f121e8a63cc5d90bb631e430a8c76a92336cc6db871f0cca17642ef807900f6109420e8353039636f42388daf1b4a367c2f1844519aa0cfc63b546b9b7e1d9c6db946b1b69523e2ec85df041e072aa46c20f04dd522e2c584e30ae1436e034807301e203dc86d488d911a1eeaa44c5db0bba14a41fb49139226245403e548788be106c1eb4105820a520e3b39196a8e3042428751c58dbe1bb48e2546b8b8e36ca41bc03b28e10416347837b0dd6041441b91fb28d520de41b91578bb2176c499cb4316a2184c5a548378bb617643198dbc8b7f108462284dc820b1bac082803f0076143a082c68f020a0dec0d58db70d1e0dec3b5879922ae06ac1b186eb0bb2176ca4185bf291636cc41b850908365204a438dbd23ba24caa43cdb50b821b7c30887470672521a41bd48b1b66176c2ee873d0e7215842ad8da51b7a0fdc6d88047080a52246d182c1106d085e0ef8216906f0804a42833d291a098ca4080f11b3e36bc26f80350bc610fc02f88370795523611a8d6b21b644dc039843f09bd5226332825d29124e9c2828478a917176c2ee8235098a132c26485c71b6a1cf439c85610ab636946de83f704021aec6d88da3008e09746b59485067a44da2dfc1ab0bb617745a4948d1b5a522c25c85c30b8e36e46da87390ac2156c6de83f71b6217e46d0865d0cca16fc1cf8299096152361c68ad0a91706ac6d9915d11f223ec3d987b507560eb419c82ab291615242ad85cf0b1e165469f548b8dbe1bac284874729021844499548984ae51e4a4254878bb2176c34c9487071a2b3c3098acca90f47fc3bd54858bb2176c55c8ab70c262ad2a41c5d90bb62d3c55f8b4716aa1a5c37e86130ce61bac6de87391b6a14242e383c30d7a225c2f25481883603c423184dea2af2bb40d585d90bb62b945738ae30c2619cc6db869f1b7a1ce46da85c70b824f348c8478f8bb2176c03380650c6d04161bd878f020a2b820d5d1f90dbe51a40d549338cce09bc86d807300ee083c1dbc1991b790416a408363020906aea41819928de1d1a082c74b0ba617642ed8b3516662acc497893315962cdc382869f05b21bf41c68673226223dc47a88f311f6477c45488c521461ed42f285e70d7a1afc1db932106b20eac20381f70356038c0828227067a455aa40c5db28ea5202a41d469242551d659a8613166d47e6a3a815b23f152062ec8b32a57703c495d547f82be01f4a3ec211041a09baa3dc20d0395473e3b98d2f239d51e66d28d9f05da360aa3bc5d90bb618daa3ad469218d1e3e5658b3906f61b7c32e868f15662cf457087990f221e3c3b583870b1215e45929475264220c44428573085648ac57a547582ca297aa39c6eb0a1551c6084808d228151be2ec85db28db01e403b8636a8d751a4909819902aa142aa34c07301e603b486d5467910e23bc1ad546582de3672a31c42328c303dc26e545f8d321bfc89847bf8f7e154a43dc34510f61552945c40d0b8a11fc1f0928b09995176329865b0549516e886945528b31a2c2f65457820e04aa302c6010c0a1d02a2ac19f038d514e07790c8a8a30814109860ca6a3138c9a8544f839644341078608a89b17d410785ec9883131425f8c40a8971a4413953e78dea4f9aa24c0ef01ee11d2a23c0f3242551162718576a887156c3a054418a1a11ac285543d8e0e138ca1e543fa5021dd2a1dc4e3287550f62be9094a15f175c857543b8afa44663ac911923b14fce166819327e550e62da87a5245950de947913b280950d6381857d0a9a50ce3ac92590e4950c625f86750afa1d64475942f8f661732a16c8850cea49b2a15c5fb0e4a0f642a4853c9537184430e9235153550a67aa8f83074a3d92a13c3d9097212b2a12c6b12105508e42888e0a84323a445486bca83f064c7d3541d87e21c6429e51f78e0e47daa0dc4290911506630e8724a82f1a34a0ac5850ee1439e2ed90e6a827184ca08c6972809205610582ca858b07fc06f80a1102a0b12a07c0df0586028440ac7c710294f869f08724a81b16442e5540ba26219241ac5409913a22daa03c2bb048947c619f91f0a80b)))) (q (q (ReplayFast.packedGroup 6 0x2c52a9ac2e50231045e1f994ef07ed045608b8114aa671124a97c0812a5d54c631990a98d1242a2a90c27f2a4154be06c80a2aa5b094c337400f801e06c2a95c19d03a954a69ca80b4aa4f006c00a8159084201f2a92c41700f953a604494e8aa47118c05a54a781e2529aa90c5f903b5545639893c6a033020c07091d12a2909d622390192a2909ae135865b04e94d3e24b84dc896b008400d8015004e4d3a09bc137096a0f929e8c02703d60b949e8551fa9a60f22a8ec41907ed546e2128564aa33071ca2c81caaa2f11ac05a488b88c6135a2d9c0dd0906170c2b380c3111616caa8ac0e1088e028aa89c0830145544638a85b529a152960738196a70705049c194a4aa1f196425b47e3888e1f8aa86d3c702790cae192832b0de1542e20b83f2aa13022c07280b4863b0c7418986f0aa0f083c86f55058ace05fc52e496592ca258c03e5503842a0d4aa80c4210ac953fe00a801b00f953f6009801900f94e063e39380a7734ee409154fb8896028aa7cc07100ea4fa2a7bd3c729790eee1dd83d6a9eb011c1da9264a9e718d4114931ea9e30ee48ac83f329df1ab430454ed811e024433754eb8bd60f5aa2ac20328a953a624080c2a9cf01dc03d813d0aca1c449e354c38066530aa72cacd156a0db45a254e3876a17e41f140a58102111c05254e181ca4322a6fc4ed0a8d537601c80ed00f9536e248849d0cdd536621084dea9af0ffc1da83e129ab0f14a69c845109953463588796a99f0d941c488d4a99b1bcc3ad54cb871a087c3bb522d8b6a48b2254c37b272d128625084a90cdd532614382930cdd531e07f82ed02414e1620f9384a97b054c296813c8683067440388270ffa06bc0ea82ad068121d602284050bf21eec0ecc80703b1154e0a4811f10ea154aa59c537022604f2a58c4a707e552be0f7819d036551d610a820d0bdd5056276855b0a194e0e3f3811ea683025414380d0a17f03dc85f4df3806e10248c14d87811203026c2ca6b14a60e5c5274d1784da09cc07780b49a2b0d945614c6ba8ea2cca0d5c66718d5056e024806105520b4a082cd851b8e37cc1778d8680ff1a3c08294af0cce1bb403f81ab02b652c418541ab8cce52fc0d54c6b84e652e4138407f8d1e04143b694af0cce52fc3b886ed046a36a403f826d04e6367c0778c6b1b7a34546d785071b060c3c17794849a2b01fc6cf8235020a1a3c3b68667297e52bc136827301de31ac6de8d15069236a4a4282ef1b0650549264d159b7a367c2f18da90dda17646d2830905d22ad2635cd9f006a36a438f86ed0bb2176c2ef873b23ba1ce4a37821321be369418483fd084636d41698db105d207e46d9814b008e31ac1d08dad11960a3c6d08d7f26824cf2635c34718d631a441284cb230501fe0828da90d1e1db4a57871f0ee217642ed807f04b2368c68a8daf006e345c6de873b291e083c6d282e7298e18dc1d381fd068e0ff420c8423104a36c46d9804701c6460a68bc07f04b2368c0828da90d1e52bc3b886df0bb2177c30888191b4a1d1c1d38d17297a072c6c1807b05d64aec6358d1b8d7636ca68bc6ed296d345603f82590d1e0414a578771296620661a4947a80ff041434794af0cce09c4a5c834900fd145637583c30a1901fe3478667020a09c41558d6b0eda52bc3cc94bf0ee21b7c33286eb0dda17642ed82350616140c6da87470c2247743c78419083e108c1fe8db11b5e36cc23a83b5088e038428a88191b1e041c8a083c500fe211c9c14819825a14642a18d171a36345468c869710324642a63c6ed298e0c2c6d2814b0a0636d2a63c3050e7a360c0a48db4a98b0504a52c0fd026533e630c8cf89a4f184c69351e9a94a47a46e854c3a3061f7c08f54c181ca022c06654bd820a17642ef868f039601cc03b94bca97f00f401c8272a97b04aca0ac021282a02d2a5dc083014152e62ec85df26b152de281830aa96b16141eb54b38cce1bb42ec85df04e209b423585071a120c2c03d81caa96352ac0aa910b04e152be0c994ad8bb6176431990f09b1305540cc4d85a95a36241748d84a95b0bac1768dc8a957055486654a99b4a36a41758d82a94f119c05a54a583f607d46e151c1833a4702a51d4a30f714e063ed9380a9471f6c091415b82b6066407980ed04e15286a4092bb08421432a4ec0e9051e0b4aa4dc01900c202d2a48c30528f5377604580d09bab37546f681f11bb937560ff81f51ba9522620b9488a8d336d46dc85c51b65515e3f58134a5171944417835ea3f733c471251f980e601c41a9515780f201ec1a950f19b7a33c62ec85db19e135660a7818e9aab01a4a3445158a2a4a2a682c6131a0933c68ab90f11927186430e8b3e99230534a2b48198ce64f8a082c1051032064ca4d8dbc9033355440c810506f61bac3478611192236948fd94692426066470e8155292132462ec85db19261854648833f19dd324e649833f19e1355640c81050e3e0dec2ec85db0d1e47e4a4e8dbd1ab21a3c1bd91f9020a1c7ca4e8dbd10323552a4ec5d90bb6085431c807906a551ee2ec85df28f535562ec86150c3235526accd530c3a3562a4dc71f18f152563758508a8fb11c401080b49033041438f85d90bb618cc40c947d08425254082871f06f6199c34782351b7a52740af8353040e084410681ed1b42368c6cf826f033a528440087f70362) (ReplayFast.packedGroup 6 0x1e5ab1fc04d009e183ab1ec66d04dd58ee0ea8805900a1faab1cc2b3075957ae34b95eaac6f30741568c4cac6b10ac2285633833e0ccab18c19f03d558be34b86190e0217f2b16c6890bd958ae07f8120ac53186438087268be31a242f856278c32532a967c5d7259d569617195a4ac4b46ac9905623897a555ab10c5d70d421942b0fc6a1115547c601583cf2b7d207e10f8365048a207c8f855c3ab865012b0ec3872b5915d62ba864f06b9585634d9614ac370d948f85619874e3dea9f5c679035a18749f585e70da6227ab0bc6730c3a1af2b0ac4bd0d79584e9f38897912e1af29f2c36727ca55aa7fdc3891ff54b3e38488c48503204c45482810d7e0744967561184460acc9f28358ac1f1aac389860886c31d3c4408887118a23bc3268360ac1b059489055b5ab6a20bab05c4b32c1319643368272ac0f0aec1d65605807a00e41355603a75a18cab00c6b3073a420aaffc165165d57f622086c0abf70d9c54355f9886611da9b5d36b0f712d8e5c8836716c557de1c783acabeb3d6c784817b1dc957ce10882caabe306e41394bd797ae0acc5bb55ef9ed63b9c0c28e6eabdb3c2c7b5817b1dcd45ee34d917aabd7186435f55e986e20cfc7f74d658c3a3592236c45b08da19ba9f5c67327d5579ea7680b4abcb03bc05d55e38ca6198423855e18d3a1afaae7c70d0c114526012914880bf017c43684cc98b33164ae78c2a87df013c1f7802caa770dc4a9d55df840e07aaaeed0fb05420aa410595c0abb719cc3099413112e4c02428c8511165498633186670cda4982aecc21305a9316615d82ad18b1575e7b383a51ead575630c8d5e82db04540b655d384e2542497455d181ee0b52ae7c2b317d15736a26863b0bd9572eadf807b083e572a8a9d15303d5572e0e385eeab9319e412355c788e611dc01f914aab8b17bc84b85f4ab87502439255c181d20b52adfc5f5289a071aadec3930b521dea933d1f709c6168493388f2ab77023405c55b9a80a56de45588b2ab6b187433991df101e22a49f38247088e1b0aad9d1df1152179c11e86beab630b740dc95a4ab5f054409e55ad83d21c6c9cd832f0c220ce439355ab8c221afa9f1c2b327c556a6083813cab4f1874a6555a5845e07940d354cb8d3a532aad1c1e7034d56863488478ab3f19cc30e91df11524f9c22286bca5171d3c94553e38d3219cca2f861d27c556761b882ad043648728ccc6af273607a43089198ab1323843249588ab3716a40b2877b0ef2192432386d12241566620c83f2a3170acc8c555978d46184ca6553598d22512c9ac8270a8070abc10d9403048d55c6011822b1a2d4a069409130a5f74f6c8d192faaad70b641b58be290f7052c43d4d4981e23522996c5db26590d060fc8340a9eb0ffca7a487583ea21d20adc06502b54fde2c693f6a777051c9dd53718bb24dc2914c04f2451445e2159116a1271d3c8494e8f880e3a3aaaac4112ae1554606c956aaa4319d4aaa54cb8cea5542a1fc367299516ce0fa9520811302242d953d19c8e4f42a18c6ff287d44260839108a27b1a9489e47ed842a1fb25b6c42516d94d762cd94308c8b19149ae524b8b52492a2abc4110aad55be0a3956ea98f051ca6354e981ba53a2a71c40b29c553c620994f0814b0374052537581b24dd2acac155237d4ed60fa93b4a79307e49e451858afa461292ac70124a94b1e2cd92c6aaff03bcabf5593893648ba028c41900a117ae10785eaaa7f10dca9f44b5824e12d29c2c20f270953ae20f94eaa67b07bc99e4d558caa355286dc65521b54f9e33993e6835719540d5539d86924e72857c6a1215d4cbe38d932ea6d303649b4533b84164cea9a4c0dd26914d160719344984719d461148f18e0a23c2469c14111a5232e10288ca9137084444d54e1811653826eec0e51bb94eb638993aca4f3104c93c510f8826443a87dc03d21f5564631487a2ab1b0d94159958cab1f0dcc15991f3273d558e1709562a3e31bdc8f8558d87124f94a67558b91de23b43ae5589a1760d62ac3c37b0ed956162719120ab071c5c3c855818c7e190c9ad51b7842246da305c6af0c1555fe105825905a955f6109863ca76f03c405d43cb8816178c05a90c9087e08d41e593b710e555ee20a849307f13a3e070844707963a3c05444ff89fe1bc2abcc07b00ea0b4aabbc043028a1ef2abac5ed03914d0603d807505a921ce0fa85e3036306740d8413581d203449a08c2880a708c414d8c2880a318041fa400180020144029855510e604d2ab9c6b5096117ae2f581caaae30804423c14b0f79155e0a587230aad001601b88470f7a00141e2537d81de550a3e6d37d0f9955be1768122aadb03c42339378aad7112c9ba5569a4e618ca85fc6530cc609b204dc213217d026604d80990cdd559e07a84deaa4703c4a9155658ab618caab1c2df0059558624d80eb09ad557e340842b0afe1132aaec2df05c2457aaadd4c92ab303a461e555788521132aaac2bb251e554e89d86c0aaa30acc35f554f8dc21d12622c41507e90a9e03a8c44853f0a9c331829e85071a74141554d8c524e6aaa5c6870ee1552647d877aaa7b54f423855478e3a150aaa2c8af215a173aaa1c08d2191550633a93daa87f1bcca1f553f815e08b404e553d8d224324239553b835a3f029c1c0fd27054e360a0938caa734d9c42955378ace)) (q (ReplayFast.packedGroup 6 0x15c28d1c4e302ca15da463c36f118e1fce8d1903483170e540b2842d03161fcc8a690a30aee1b648da57759f0e5dce7db87891f65473638191cc8d471a8c2fd542b8e0250aabb8c66d08e15dbe80b85e31f995db6308976b87b259aabb4d39b159d4a061b4838d25015ab635396acaecf092406f8244aecb173407180e1048d4a1e8b89286aec70fac25657618d2211c299fc6ff23ee4cfca0c52f987224be297ec59d25f94cbe3838b1ea52b0fc4b669295265e04ec8af534b8ef61de4324934aaebf064c2c88f16aebb23dc97e4bd58c262f52badc37515d15d6634c877aa4db49b491b540f8c42503a90dc5a324355d5e30996fcaeab0acc1b4838922ca40d2849d1712176424ab0ed61d0ef158be20c820f0c7950ceb3194caa54f167495354238e0219d430c94328eb319d4b1794230eb15d4e35285a50ee95cfe216973ea6a71bfc9a991f69ac323a445494ca911b18643098d608c4f223431352a787264a9aba8c6b109595d3e256974d882e0fda85ac59b216945ee159917aae971c3c3a357498f6248e2b6ed6dd0b915d1e1e18508ae8b156c2dc51ff872647fc98e532381e60b52968d323271949b689d965c8f6f1edc8a192d10ef62214362863f24d95d0e1c985b122d15d0619f86f70e4d5cfe3529266ae7b0aec8bd573b8f3248aab9cc5952e6f1c1c457573586725cce3888746ae6312fc33a85c911c61d62b97c59f24615cb637f8774ae5715f494d5729a10e5a42b93cbdb0a024b52b92c363282d05c62768170ae4716ec25657218e161e5a95ec39315ad47060f791c08fd31fa440192bcae3f0204060537d84ba4df2b8ec0e905a55c6e20e803f009203a48db571981de0b523f7c205055105a601080710255004600887ef02d15a3e442968eae2f138c2cf91d8ae2b1024206955ea7ab42a41ea93d4ae2722a4417571186ce2a22b87c0fd29855c3689594550c11566e1cc959aacfb1d34b3e570b8ea24e2a1e3c40b078d47c634491f0abf70da4afd53e387224f8a044c17f011150f62c7943ca5cf1d4497355a385c6568a980c67f26014f0602293c0913f19fc98081ad113d5646ac89234ae13194c8aa566b8e2659aab83c4b908ed148602380430a415c16343965aae0719cca04c61d28325024b7f570191221722b7fc69b097e1af2b7ec6970d795bee1e1861124b94dbe07e936eadf3088c1ac517b8cee45eab0bc69b097e585ab7bc36916b55b3638c96cc8c03180425751d5a3aa1d62b7ac36515795bce1dc83d6ade31f749c656df8ad65b7ab77c6d524795bb625f86c0add7131433b86c0add31a6435e56e78b3242d2a0dc4bb28355b962be858118195b8e91a83d50c224a0c28456db8a12142c1e996daadc31d3c35382230ca155c60dc9570adbf1d3c10f86790ca15b762a48508a8331bd4a0c56cb913a1932686c4bf098a3432638c4c518e15b0e3a896c28db75b2c2d286daadb704a403e55d38452574ab6cc6f50cfa179ab6bd14d0ae5561e3479586adab15342e4559b90fe4294acd56d38a821c6488756d1a21e1432b67c58f2479426e2cc909aad9b0fc42a356cb8d4a16943be56c984520a8ab63c7190d5e182212dc24b04b619bab62d58125015b0e35a92e6ad830d648d18760ac271874b0945eb845617aa1f7c3ef0c1d5af632996bcad7f19d43ac56bd97b611e420d84dcad77084487e52c98baa4b2494d56b987d60f02993d32711cd4a1621486bd250a122226bc42309ad4f8630e93e127cd5ade30c85faa3ef1bfc45748c99192136e26d91f6ad6b1a648fb56b3a21a0cb2b58d0fb06655abe33982af26022036406921cad5b0e6c898535b872e1a9c111935aad570abc35f4899a1762262b54c7172d4f1e443c986b10b715a963318270ad470b64322540ba10e42eca05561f8bae587a414c36f043e1a0c4144bbd8b422ef26a9c61d1aa5562e1b6958aad4319cc3284c7f872a4bea63acc7f18e95a7e0d186f0a6db0b8c9b6569dacbe2a6264acc95159520ae1c6882aad3701fc9834c9586d22cea63fcc95097a31fab4cc7150de15a5ea1f880aad2b0bec3785693807a00ec18755a9829a56a2b48c3912d115a3e47592368d530ab4354568d8f461dba69ec5af1a7919163a58644ad1719e489756778e9e428cb3b56898d4e44c2b43c6990cea4a02b42cb3b25362ccab41d67b15955a0616b877106c60d6236dc4db23b11936416864c8c8b191436d88c511de193647a940a8c8b19343224d33ad025a0c2d885a91a655a0e6a585a71a7150c634c9430ab17562c46a5681979a2f0c2d28bb4acff150429f84f307e959f62eb842d2c3d59ee1b28ab2acf320b4a6756778dae230ab3ac38b06b159ce1c5835cace310cc23a4be185760acc5f0566f886630f425b566d813205b29f5c33f27d559ae3558606a5cf1a3c03f92e6abc30accaf05047a08e1d9c836566987120d9419f8989299d599e19f8c94accb22a444955c38d2e186438095c2acc70e2445f87b52c71598634385f4acbb0accb2e565f867e5632b2ec69d0d81596e01f803d0be94fae1b893eaacb31c5429e56578b125802b2ac85b0899594e38d832e8daf193436b8358aca31844b26564f82ca2cc282fc6bb20bd593638883490e8d592e3448474878f178c1e35649881e1ef2b23cc250c26309ab22c70d0c0d590e3718746989b580462656418d66) (q (ReplayFast.packedGroup 6 0x3214a378b55031a077c0cc8da283bf0aec5ff836517f1063602d8c5528de065c6d4412d8bb6176402d86330e723154a3791c50dd604b49b082091a2104b602d85db0bb218cc39c8c5528de4714375812d1a22016c64285db0bb218cc3d086550ee234e403f8be30d8622fc3da88b30fe21ce4a378b550dbe1bb4104832f070e314c0ef80bd18b22fa415d8c2516ca51a42c4818c98b30d8c03f96071841314e02d8c850f4201fc2ed85d90c662f8c36188bf0f6a19543b883630e7251bc62c8be9179a57dc6294d3998aa3386a37819898ab17642ed8c2780ea5f8a612cc8500b651bc36f86ed0bb2176c211863700e608240ef832f066602f40cb8387025a2d946db818d0b8236d25f4cde91bd6171c6d191bf1bcd1b0e2ed85d90c661ce430891c516aa1b7c37586ed184a19cc69c86c32bc2338401f841f0a1618dc1048333020e45045f48d5b18aa5bfc0ef80cb1a752fa661286732bc2199432a869728261af45f484b903be022c23b4c258bb2176c61294111abd1b0e33286550bb619cc69c8ce108e212e435e86c30d2e0aec6134d398ce634e46ad8c27098a0aec3614d398ce61a5ca0986bd1a5313146104ce19a52504c6094be380b617642ed86330e721bac2848b550bb2340433985db00b618cc3d08cf700fe30244e986550ee20d8c39c8c850c22471436f86eb0dda0f0c20f850b0c6e08241978333070e041c8a08ce1116e22d442590a30bca1b345f18cae99c3176c68386970bb2340433986bf2dfe0abc6708c3f0196077a688ccad0a1132162ed85d900b618cc36f821323ba01d421282d50e8a01fc3d0405b96aa1b7c02d8d66982b176c6b1405b80b61e8a1dbc5d90bb6591a0a6c5d90bb634043098d0680b71b7c3a385632baa37d402d94a51b79016e5aa805b029a363436f87470dda156c37285db0ac248a4aea8df5182a158c1db80f51b7930566c08e050cba199437686550bb612c470884811a76338469c8c15098a576c6888c850b0a0c342828470abab17645a34df596aa184c2ed8b4e9b1b1e8436f8d678bb61d0c7128d639ac618743098d669ac717642ed95d51ac5326e35d8df0829b1b7c03f814f00fe016c33386550f3a326c6c6814d1bea09bc8668dbe9beb016c03f879d193636340a6910b00fe1e746df4d8d8dbe199c37686550bb6177c1989361119609bca558dbe99371bb418685d90bb638946e98df51b1a0bb464d405b8bbe176402d81cd00fe072c03b80732fd61e7487857eb8dbe053e3d0874280b71bb42ec85df00b60c2c0a7820b039201fcbf582c91b125fbabf5c6df0dda176c2ef81eb073e0cba0a7c6ed00b60c2c33385d90caa5fac0aa814f21f6433413857eb8dda016c18597eb1b7d5fde6d48da5074e368abfac5d90bbe095cbf9c20b0391016e02d9196829f1b7c376832f0666053c32e8667073e529415150f1831e36fa02dc5d90bbe016c3ce807f039201dc039818f21e1016e18382e70dbe17642ef871f0e8e1e8403f81c921f6082c2ad805a9a3736f468d8da280b71b7c376807324260ccc19781ed00ee0e7c09e81df01f653846c18da51b4636846b5814700b6011406f94c2afe30ca415257ef8f4236fabf6c27103915fae36f86550f461d1c28187710f4138066e785e31c015fa620e850aafcf1d1421291dcafcb109431b57e380e618da0efc65d0cce077c15157e188421372b57c21b2d5d3286211979a9937328464d8615193d46e621091b89e873d0c71f823f1ebd5f7e34194cc986f30dc1578c00afbb40847ee823f1cbd1f9620587e4afb70ab415d8996ae535ca44675327a64e1d82becc55b0e1e13b40ab8151282a150ca5a83eb221d5f5e1b4875ea1674db4859550f9a62228c857529d89c64a72a11c6810de61864a109236a0cf194ca874e9b9d36121c833506b8de6508a74ed07720d6120474e57d58d6210cc25b57d38b1a12ecb80c57d2e025f468a687b1247a1b2cbd657cf90fa4902be6c42922795cb6352972caf971aac389963eaf93105c21084acaf8f3ee42fc8f9caf8b1abc0f4978f25cd541e01e9506af87012c0278546af830e0418557bf8e3a0b8c37857bd8ab61e92bddc5c51f055ee620a910309b212343375525809e5492bdbc7a30ed55ed623e85930976135483757b38976160483a57b186f60c2abd7d1f9218d480e47990a311ea207447b880f23be19fc10f82d906d655ac37e81ad26020914178976705ea0e342f4840b03fe480a811c1b920455eb62bf9236af573bdc3c48efaaf531bec91857a78d8a44c2bd2c41507ed5b0616c86fb2d811df638385af0ef95e8e382877caf43169c2b9579f907a58e2b50c5d52d4156e633c95b8af3b03c4420579b8bb6176431c56358d0215fcb1a5799a3be4c02bcbc6750eb55e56366835eaf27221447c888711de5e461c6934aaf1f183c30483bd2b315e362ec87170ea6196c114823105a24c1c37895bf07a24db2bc5c67525f55e2610781c8af0f53b40595785907a0eb2bc1c3d10a1d5e063d1922aa12b138c2d0870721295dfe0c98f7caefb023401656c58ee61e8aac4c6d90da21b2c1b4838d2b025b14ac4875aadef5bdc56b562f807a00ec1864d359a5e34d2811c1bd21f6183cb17860896bb0aec5ae4fff9ffe1d9c811577b87b24d42bbcc7a52521340e30e86151a051fd60ce87f526795dde0b292e50db2) (ReplayFast.packedGroup 6 0x124c6b58db926ea05fca3240c5817a36bc32e86650bb2176c1ec84cd0c2e03143e384b11c222c2c5848613161921b60c193828fa70504b8740c587b2107c06280d901b61f4c52194871add03162ec85dd083e0f5c21f83d9018a1f24a9787c70fa717642ee841f07ae02f432e8665096235d423591cf1246537410982091c36379c13e8dda818b0f6405e886d1b5a03140408e1b0f8f358c07a8e24818b02f41ec8dad10da17642ee841f07ae10fc02080c50fa61f1c0518e1b14861f742ec841f0bb618dc92b81ed041e35c46b680352ade211c6b485051aed386e2ec85dd083e0f5c32e86650cce12c46ba846b1246473c54994a529b936b620f948690db107c13b818d10da376c13e94871bcd211e201884690db03d467046178bb2176c2ee8db30836358c52183d71ad610fc018808101b2028c3e487c5238e031413b8617031a368413e91dd1b45185e3ee80411b7a10142d98db50a0a360c9c68d8f0c2e36940a382010f79185e18f8da104fe0c6c6d645b3880a200c02086eb0a9255542858da52922367c0fd95771b1e0c6c18f8dad0b663682266c3d9017a197433284b9096213340c98daf1b6e14041ec85d90bba2c2443686170c22107ca5a834b162121b66da83d90dbe1bac6c785430a322c0a30bc5db1616176458486df1b7a357c30a8b0f063e1d1a2e9c36f0ec113361ec84011b5e174c30b84cc90d31bac2ec85dd2fd20f5a30bc5790cca0f6432e80bd097212c46d785d90caa177430b847707ae2bbc20e84491aee171c58346179b5e15e4a4f44cd8cca197405e84b90962037402085d90bb63674266810f1b1e2c245858923106e381c6c180fb028221a420e8617298521a62bc9472899b15e406e84b90cca176432a85dd08ee35ac1eb80810892028c20e87cf1b6a21b42e384cc8ba719941ec865d017a12e425888690ba615f458245d38cca0f6432e80bd097212c458288690b8e15e43a6856b0af619941ec865d017a12e4258865515de11dc1e98b0d0bb22c24588807f14ee19fc04f86550ee20d8c2ed8b0b0cba199c2e986130d2e500c5498e1b0c6e4774a52c2090545386e70d93a31b7921a633283d90cba02f425c84b110d2112421f94a50bb217741eb807900ea2c4403f80bb031e35aaa52c57f160921a633283d90cba02f425c84b1080203742668869238e53a456281651609527e0768e25a39e063a3e8c0dd017a197433285db221e456423e84b3099a14ec4348d970fa1326e7128c9b1c29473e01f86eb0bb2177403c807700c601c40ae83d72db61bac1e9850b02aa53fc0954a438bb2177420d8a429a5b34b48e7434b8df219ec1a5410f8096043c70354878bb2176c8ee54698dd617642ee841f18b1504e3b38586a82301c426e5373a6e602829ddc41714693046025804f0a85303e60896e5181d4b6602492d8a4b70564a8052218e3e1e8a8f9c1072281461659c857d16ad2bfe8c28b3b0af62bfa8eac4712a1212c2889c2e7192143c6597858115e5436e03f85869b1b01246c64e478bb61774bd24e078bbe177401c977c9c0708146ffc28b1c8d37d646887249be30a3c92d4daf832636ba650c2150e7e32826f4c04503ea1ee26efc6ed2fea0c2ca5c411d81fa04726ebc25d0599373632e86672fe206326e5c6150c262d426e1c6df0bb2176cbf387429b2f363c0bb8d7e9b1b00ec2ef85dd012604240164d81ac9e29aa6bdcc552bb135e66c98d9b0bf2365a6b3c6f92e5d357e6af8db09ac717642ee94869abf36842fc8dbc9aaf355c7124d5b9bfe178c6e54d579bbe17e47034d3b84225742688ce251c06178c6e94d07917e36f2680d6f715d9226698088992ad5327e0778c99a9fa4322642c5d90bbe5fca637cda3047a36a2629c5d90bb608546294c59a8820f5a629c41f0c7130966b58da3047e367a610c27d1b413056980884b11ce429a604cd9f1b4a0ba46d44bff9bd6373c11f8d7897d307e40fe8dc497c710b4bd04b6584de0e02521c46307ad2906375850e946b176c2ee853107ed27566e185e31bad27468f9903491971b7c37685db0bbe0cc44659360917f527c6cf47f185da4eea361c42508f50ede3098b46869747542f242f1992215020a6c0e500f904b616c836d05e1016e02d8b550bb204b43d087a300fe0d2440c873b069634040a68c09117e31ba1a5c05b025a1e8c1a487a100fe2d542ec85db0696355c6ad8c992bb630821a5c34b00b604b43d1873b0e7a20643d0807f16aa064c6de8db51b3e0edc15d8da301de03dc6b58db30486171c6d487671b6d0d2e02d812d0f461cec1a6834b0f4201fc5aa82d50332368c15d83b71b7904b602d812d0fe21b0a45fc1ad1ba11fc602d8b551c4a30541a592210fe20edc15d8df105aa03cc6df47f196aa17643f88c15069228d451988bf0ac2483245fcd551b7d1fc660a88191ba60d2433285d90caa176c2ee86130bc6290c5208c9f1c0606b420e850107ae0edc90690db016211da361c05b16aa0534712812d98aa431c6df405b80b651bc62a812d21e1077e6e98df1047e35ea0c6c2091c8d04b609685db0bb2016c3198739190a1c7c3088b550dda177c3d0807f0ece5e24184818d1a02341c4ea89d1181231bc3398697035a4c046e38dc51b9a212c0a582bd03fa22dc889840d0d79063602d85d90bbe1e8403f97890dda04b43b3830918aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac6bf80a7083e02a4a438123020e358c3e8850a82471cec62941079b5e465c0628d7f01521764053841f0bb618dc6d28da31b66360c0a385dd0bb2107c1eb8049007e199432a85df0412083c6d08d9f28f2041c6da850108ee022c01680fb02420d043f04107808a368c0718d830066152420694690f8e4702054c5d90bba029c20f83d7009200fc33286550bbe14142838db5015236cc23b840d01ca022c0168107024a049c6c78cad291e05140f682090426367c6d08da3006a067407193c0815317742ec80a70a0a36d420f83d7087e176c52181d52196521c6b586371b6236946d187c703da011c201814b0aa9029e024813f083603ac05380a92d7614146da85db03aa029c7018d5f1b7a1b7c6d287470e462d2a054c123027e029c6de8d630dd61bb4285971b28f20c34a4240a7883603ac5218d630246367c3758c25014e02a428540a7948635ac6d180df0cce1954091826f184a36f42ed81d50bb2177420d83d7087e358c6db80eb1b3e07ec01f85051b1a029c6ce8da50106055c05190e30f9236846af8803033a075c60d82770ace564c6dc413f9b7a048c6cf81fb006a012401f8db3081e04fc2828db5029a368c68d892301c606bc3fc95771b1e041c8a0808b184a0c7c6d09113267906be071886b0a0e36dc2828db50b8e134421f84492a1235aa0a6c13f1b66012401f85df0bba05340708d6b011600b408388cb027e01242ee85df007e36cc0a680e11ad6022c01681071b1e14146da85071b6e171c70180e90dbe1bac2ed821121fa104c6d88d5f0a8614646a1414d8246367c7018da1033a03a409f85051b6a36f46d9840f03f600d4024803f0bbe17740a68d6b011600b40838d8f028a4f020a6cda1008a14146da8dbd1b66103c6cf81fb006a05348c18879035e369428385570b8e36da0d7cdbd1b3e368401a814d033a084487e841310ea36c20a6c5051b6a052c6d2821121fa104c6af83d30bb6141c6db844915f104fe6de8db3081e360c09f8d6b01c205340d7814702923694b8d8db4835f048c6cf8e031b4206740228dbd03f600d43dc87db035e4dec6ce41af9c06368407480932781053609f81230cce195468d8c2504de2a0a09fcd831b66012401f85d90bbe1774072808b005a03ec0a6813f028e05040a48da51b1e36d420e85012e361cf41eb8db71b46346c30d85c30aca14b46dc414d809217742ef803f011600b407d8d831b6636f40918d9f03f61bac0a680e31b46380c6d0819d298209dc1478627106e04843ec87df0ffe1fec9da81af1b6208d42098a3528824caa41bcd831b3e0bbca3c889b1b51189e70186df0dda0cda0a6cdbd0246367c0fd8db3081e053402485dd0bbe00fc045802d01f6530c6c1414d8dd617642ee8047008636c46c78413146a3162091cdbd009200fc33285d90caa176c2ef85dd024636cc207814d1b4a080442388771b06377c4348033028e368c68d847701c60394045802d01f6248c6da86270e3e530c51c8dcb1459189e20e8db31b46038c68d8dbd081e00fc2ed88370ab6158c8ac807d1b62080c0238d5f0c4d248e6d28dbd0dbe15243918747106d21de4238db7029a36946de81231b661b7c33285d90caa177c2828db50e8e1c8c41b933b1ad611dc2248afc908f36f40a68da502461b7c2808db50e8e1c8c41b85071bbd20de68d8b50829b36f40918db30bb2177c106947b2922072417383011b0605346da814928e620dc2359508906f00cc11a840f0cce19546b5827101c24e046f48dff1b410536024803f0cca176432a85dd083a14040af83d7029a11da091c049007e1bac2ec85dd0836358c07583d702460834a3d807d02be5b6a091c5db03aa36c42028a431ad600c42ec85df1b4a20dc11a8c85039a43ec6d182e71b42037c1208da9060e360c0a381230fb637a241bcda50402176c0ea8db1080a011c2ec85dd08360f5c21f8a431ad6029c2828d831bbe051c6d1855581be44da053c5d90bba106c1eb843f148635ac6b18db70dd636d4285841102961c8c6c68d9d0106029c3e488770aae15542e085131b72126c2dc40a98a0a360c2ec85dd07ae10fc6b5803f106e1f7c3e587fb0152029c06f80091b464f24b8d8da4906f360c02486670caa176c9c6956f1b1e369451a815328fe438c6af8a808fbb0c1ca4747d19486106ca4387c71ad6368c06f85d90bba0f5c21f85051942360c6d2814701521f243ee812305ce523ca3c47c78bb2177c11a97891849186e21f8db31b7a103c2ed80e309a221ac3ee811f271a04fc0a38d8f00fa369451a82071abe2d220eac497221d03d607a84dc818b36bc062819303a9185e33996128b6705049b744cd88fa166469941d58bb611f488786df0dd617642ee8db10902121c6d98db90836358c52183d71ad610fc01880d92a5e1f243ee8877099a14146da840303aa363c2a185192aee051458d81ed0aaa186c38f979b1b7907564018d6b01b200c402080bd0b6636f4a438dcd1b46368413e81f103aa211c0ce8da52922367a266c6eb1b06142c9c68d8f0a5a16e2062cdaf018a064c6d884cd0bb2177420983d7087e176c8ac910f009e02f432e86650dd636cc25994890a7636d46c7840d0c2e11aca208db7106e171c3e88d9c8c2f10fc33286551ad611dca9785070f925bc46c144cd8bb217746d8841307ae10fc2ed910f1486) (ReplayFast.packedGroup 6 0x131472f8fdd20c2384c35e8443047256da521c6ff007600fc37992c511ce238444e91710e4a47342a4850d09c213b4b6789fa948325fc4bd92c50d321314a104a3d944e24040ba89e114561a6433b84c50d7a22cc8438a0d0b1e47da513c03d007e18442f98a2f145618649cd8a2693eb1664b96490182ea1dcc520879f02ea290401e90a9148618445848901146218544f9d39b147924060ba8a43161200f485489011436187450f490182ea290c584803d2152306c480803d21522c2a480c1750c22240433d8615229e4e6c4fa490182ea27cc480914e98372c24308803d21522c2c2be929d1812280451593050c32289a604c6110c3a18545e9ca05260a2d22585ca130c3a2832584c611148200f48548b39145e292437c8b091b9628ec9828a07287a2852584ca41149200f48548a2f0cf62ce44fc914f1429290e01e806d00de42a431e806b00d206447de4a4180d600ec01f806f148128fe035803b007e01bc51f4a418b0a28fe28893e90a1d05d60ba894e947301a401c803f00de1614346847310f321e423c4a358baa4722516c5b92c0128a68b19240944b19c433d86752cb628aa480c675145505d6480817512391f8e2629700831f467c327977682eb01ac034818f0fc605d450cc7a511b927be0bf81771ded1fe673d817b1cd105d60ba880513de1d9c46e417593de1f8c00a8013073a23743d2876702ea28641c58f0f1ee205943fc4a1980da01ac1a989bd133e0cfc01d803d1d52285e79c82ef1ec127be4f7960093fb00ec01f962f13e31bbc28749ef807600fc28887e300d601bc28785250ac927561b496f492e700ec01f89658dc2143a3f1c917007e00eca0a8015002605d43f149639e1e256e3c48f168fc70e2c0358069032e005409e803b0072005c01f806f2c020e742dc8e331d5a3dfc7758959028203f4a58849b1f021f8c7c149599e1e4ca47754957a8ce15c2491c79911b922fe348826e90f310cc26e48778702201243ac9b92e0a26fa435c2dd2c5d21a633d868312f1214e3799434908f020406c93732e3d20de41b8a0b0b3227ba421d2590e5920de2c785a513e12036980836b10191fae941850c8fb71f6c03e85892c021fac50b89590b3a282a402c2dd2d251fe61b18367100625ca3f5c7db00fa1fac3fc480384521a3ca5f47f98b1258044b1859114451fae2d4858f12b91f6e2c496010fb628644b2859114491f6e027804b0b121f6c38e94de8fb71f6c2d785a913f91f6e4ab85a112b5003e2f1800f078d136607584d88fb3104cb7947d1882a4d3a3e3c28b05a5136620a849709b1189e9e49377298d186e0398077292e43222abc555187e0e2c61a455587320e4c61744d189f61bc21e9c24f252d07662da941c81670bb476c400d801a02cc6c780d719c10036059800d01ae029c2ec85df1b3607646cc80dd01c635f46ca808b1c064cec6c983cb1b2107660598d8f001a076423390db266107660598d8f01ae484c2fc41338aaa029a059c1330166035c05383c30dd6484c286413389a202ce00680d70dbe1bb40ec800d02660f4c6ce85570dd61bb408c87550166368c06d8d7f03ae0084a538db70c36126c9b2461b9b621b7c3758db90a8e146ca9b40b38042029c1e185d90bbe4cec0ea80b31a0e36a409394e48aaf003409b8d7f01b6368c2ef85d92676029c1e181d51a0e367409b8d9714c10f4e00680a7078617642ed85df07a636cc2ab8e07026e01340278d7f01b6368c99d81d51a0e357c5144557814e00341e98db32ada04242aac3c314810f4e06b85548267035c09983d31b66155606e80e31afe368c6f8862687a7003406b81332a8601fc05383c30dd655b4a3885db1c0e04dc033804d009e28fc6bf8d5f01b6521c6d14133801a015402b80d7014e0f0c2ec85df1b3a04041e98555026e35fc6cb80db1b464cec0ea8d9f1a0e155c03f82cd05aa09dc1028da102662014a9545579b3a365c2ec8bd28aab1bac00683d300421bb408c94a701ae432403f801b014e0f0c36f85d90a12049ca9385570aaa52448eb455581ae003405a843f2192016402b80a70786367c2aa825d1b46036c6bf81d71b620ed41e288431a0e08246d0819d2761155e2ec8b448aab108406b80390cce42c40ea91b71b7a3024a4243d3801a035c36f86ed03b336cc06e80e31afe368c70183d2826f00e42ef85dd25b100362aa861b001a037c6d180d71b121452006c8cb0aaa036406b800d1c06431c6bf400d91961f1c0ea861b0aae391c02a805900ae035c05387d1218e36d46d08d5f1b620ed428c83e5026e214c00681d88fa3232c06b90c71b1d155e36f86eb0aae150a3e3c55501be038406b8db31bce431c465461b8aaa186c0708db301be511c6f3461b81ae484c210855501be036406b8d7f1b4604fc0eb81d51c06357c6de8db10092363c21080d7014e0f0c36f86eb0bb2176c6dc85470a36351c50188bf236e082c6ef8159237117e605383c32929155e20a946a8a2b14540534555832635aa268c15501ae06621e9c33701160a3c0664341aa3e0f820ebc49703ad081e05383c31ab617e44ea41d78bb6177462241d58846521a0d7d63b026505368c187eb298904fe24d84dc824b03fca6141238cba199c2ed85df040e07ac871831901ee49ea083c04b23e5031602380451bb102a63b387a4814f064c8cb80c51b5e)) (q (ReplayFast.packedGroup 6 0x505450249e5a5f626ea414c829002e01a403689e512f60b4c01e90a914561be45128017132e00e41358363232a26ea414c017007a265c4f290a914561be441489ba93e71bcc37d89b093db16543ba49bf915e44a4b5f49a794561fac4f24971a176421c2ce83992695240647b88a92dd122fe4bf970512f11fae01e803f0d1217d23edc6990d7d0ade2c797932d9d05d634c9404805f00f401f92aa802f00bc0ba803b007e1faca0a801714121c1c4b888f711520adc3ed8a21120225fc1148a450d3219cc45f86110c2627ca45fc039007a1af435f84c5055622fc4f44901805e47bc11a83848fb7005c0ba803f005e00eca0a8a090e0e25c447b88a9007a28c452285f30bea1a6430886710d161afc4bf82bb139d0ade00b8175007e00bc01d941514121c1c4b888f321460adc8f789b300da01ac034806f0fb626fc16c890112fe087c1ac839912c125c6036806b00d201bc3ed81750eea1a64522490182ea00fc017803b282a28243838039007a08a4a259605297e29144f482ab0ce21a643ba88f711521b042628a20856f00bc8f789b3137e0d944e74017802e00fc017803b282a24044f6867512e247bc15b836317d608a4a5f868b18c2271a15bc75b0ebe1bec4d4857d134d005e480802f007e00eca0a91ef00da01ac034806f0fb6005433d8971253640d42bc85110a1e1bbc4d6801700de0fdc1b185e102ea1dcc0348039007a00fc0368beb0452512cb0494bf0c6e1e8426f86532e4616dc15b49ad8e224e6c0ca81e90e7e4efc199497180da01ac034806f0fb605d447488e11152421c8c889ad14261a64b9b975912e20e1c1149198942701b4035806900de1f6c0ba8a050e0e1de44e5838d137526b64d68174920300bc01f803b282a01b4035806900de1f6c0ba8a13120246444d6ca032e6e28da480c03f005e00eca0a8a1323de05d401e88f711e622a43d890a7135a1a7c48089ab0be618444d7940513412406341802f23de1be44804a138d0600bc8f7806d00d601a403787db02ea55349cd8611142623dc47987b1214e26bc4d586990df256cc81a4a13941e30544d797371349283e515973714011fae50785d5005e47bc0ba803b007e505451c87eb13be275c4d189db0dfa284cb9c89e49427138c0ba8707005e47bc4d1874b11ea231416c89b68fd700bc01f803b282a249449881750e0e19f4036806b00d201bc3ed8a27147a1dd447b88a91426131435e86110c261faa51ec1750d32284a513c1750e0e175401791ef00da01ac034806f0fb61d2c271842b0af648f493388850d3226bc37e88c105b226ea507d705005e05d40358069007600fc036806f282a28e45008a0f13c210ac50d857b24ce1a6451549ed807a00fc51585f50d1625ea4f1c0430fa5257637c92388b5f16bc4ff858f13f516be2ca85ae9203429c3ad836f133d20de1c6956a8c2b26ac30e89ae898710ac2bf9266856f3f7c83f402f80da01bc01785e10c7a240426189df005e0adc37a81750dfe01ac034803b007e01b403787db2736278c30a919111ea227439291cd0a9248544eb47eba736284231cc043248d130e31c84c302ea0adc017806b00d201b403787db144e284a31cca0b098700bc15b8175098618e42a487eb106e4cfc50f47eb80d601bc01782b7098618e42b285490dea05d437f87eb0e4a233c843895d22d628724aec175232216a44ae47eb8c2218549828a1c8c731bd40ba803b007e14442bc842b0dfe143427086ef09da27fc2d09267250e15bc34f88cf110a287447c961c89870adc0ba858f0af6130c31c85490a9a1facb96880391f21eccb7347eb807600fc90a89ec8c73130c0ba802f056e163c513857b13ee426c856972c898718e41c384c28c7315ec01782b70dea05d437f85e1007600fc036806f0fd6184431c88030e4a152428681750dfe1bbcad6480382ea163c15b86ff00d600ec01f806f119e4a1c270850d22d615923f5c4c302ea163c3f596cf110a23e48c8939b10051fae0ba82b70dfe00bc270939b147a1fac8c888028fd723d444e87ea9007200c0ba4a3d856e00bc0ba861510072b3c1c689c88987130c0ba802f056e163c37f877911ea23cc44e914d21465b3c27086d90fd6184430a939b10051fae37a803b007e1faa401cacf1392087c1b38358898705d401782b70b1e289c261880312f5289e33e86990c3a13149e691f6900708a415b806b00d200e401e8a4510061a3c51f837b04de06643b389cb231226bc47ec33f1edd130e0ba858f005e0adc37a86ff0bc201b40379151246244d484f919113ee18f45e942bda2d62b3a15bc90113ce05d459c8a3f142a15e42c7842b16a21a642629267140e13b48f18891111e453484396cf04731b44457402f944e24040ba87730e9601a401c803d007e01bc0178b39145e279cb8285f50f3619c43458b5109be08e44be402f944e24040ba877300d200e4017803d007e01bc37f8a3d11fa286c4ef97050bea1e6c5108a3f0d16287c26f86f30af225dc34c935725ae0aac15b82bd11ce2384bee889d210e130c392872723ee052c3df85af8b5e257251ec1750dfe289c480877300d200e401e803f00de28f4b8285f50f3628fc338868b09be15e452089e912de279437992d70d324d5c47388e10556227484397dd0e4a17148fb4a418e9600e401e803f1482290c52282398d32) (q (ReplayFast.packedGroup 6 0x1a401c803d00da01bc3cc88050c7a0b4c1a9826b0fa618544be88bf12ce25a44bd833f056618747fb4615ae0a1ddc3cc8015100a00e401e801700d201b4169826b0fa65f6c30a8a2f2a7626c230ac01500da1ddc3cc806f2e0a18f400b806905a6201401c803d04d61f4cbed882900d60d4caf48614905300e401e8fcb1c9e090c80247d380da01bc31e80171306271c4d0896d139a272c30e87d2802b1ddc48b80150f3220a2489c0171251005600a801302e6244a494d7db0566259a489c06900d606644898f1b02ca24a249bd1a92c1e0c6443549258ed62476347837c9227005c034806d05a601ac0cb895512a6257c1598f5e921f01b4035806900de244a43ac6fd25c51fae00b8223043e259a059c0b320660bbc76947d3802e01a401e806d046a0abc0d682cf1f951dde13c894e8e4f0c8c3074441ae0a01a401c803d007e01bc1578a1b135206b47208fc32456137c4ef84471f8909e613c891c872313147e24279802e01a403682d30be21a9c1c887d3056609e411184412c0a0d8c22144418be209e411187d305660e4439386a723de11044b4836508874d8c1d644418be209e411187d30566110cb8286a70cf20d9ca1f93fb101622cc21395c92cba110425c87eb0eee27823f5c039007e1a3423a42798e4e47bc2f887d305660e44393801700d201b416984430d4e09e401c803d121e1a3cb02826f06c621d410c86630fd619cc567871105025e12487c96b00d201b4035806f121e0dc4489490f84f2267c43a87d30be20acc1c8959d101e5e123e9c9bb0e4e17c401d803f0fa626bc1b2890f0e0e28223e9d1ef0e4f24fc39389370be209e49f188750e4e17c449b93e307221bfc4b788fb0f6a110cb82965f13561f4c402892512f11c9e49b86ff12de23dc454801700d201b416984432e0a17c435389cb138e19cc30e86bf055e25b43e9960513421c9c1b1890e92df17c4b4896ad12a924de036806f08865c1431e85f1139a2d4451783910fd628ec49b96912eb21c1c503930513f2169450a4937937a2d442f889cd088623ec3da88f321460e44a6789b10fa620144be892586c6581a3f5c67307221a9c8c5913922b9110e221801700d200f403687eb05a624947e647eb84f229143f585f0888709e452285f108861fae15989ce8887249413c8a450be2005c034803b007a00fc036896f139e0b4c1c88ecf23de26cc22182ef05da25fc1d4802f107a28c445486732ede1f6a221c92504f229142f886a70e96005c0348039007e01b411a821b0cf206b41678a31202e39446f789370fd622d44f48443115925be13c8a49139e1bfc13c8a450be21a9c9f19691146223dc4a1c8a9126f00f401f965b0be619c4ad5493188924042492c7730f41243e16c935a8eef17c410d86a7134626dc90e83970eee202a414c767147d1c9e2f88279137a26d443a899f0dfe1bd419f97290e4d1f4e00b806900da0dec16996048be3005c48740b385d202ca2d7c03d007e17c213cc93104f2238484388292e7200ec01f8925125250542c791f7128509e613c87d30af220a433a8699007a5afc94d86fb0b5e23dc454896f215224da4b7c017007a00fc4c289e1134617cc95686112d5625ba2d7c03f007609e441487d30af24a6cb5f86f312e6505436285af115d25ce01e89e7215228ba13cc7d30af220a433a87550ee601a401c803d007e01bc21f84df12e613144c7879b1fba397c13c88e9258a48e44ae875f13e628bc12192ad12f909e6034806f105210fc26f803912e613143aa8773131e1e6c72f803f20c2110c01e8fdd1c261a643e9857913ae19d43a580171152194435e86c10c22178c2f98a2f132609e4a2f498f92e620a434c87d30af2275cb9c84c50cea005c01d803f282a263c8f789a50df649b44e149d7898a19d400b803d007e23dc47988a90f621af4360895d0ebe184415583630be658144c982af12f125ce4148699007600fc4b98b39282a27fc2618a0a92e7005c4c887d30af220a437f86f32d7e2384843969113891f4e3e98a3e8fc7160426290748fa71f4c01d803f0a22152441494150b5e25ccb9b89ff0fc627ea4b9c8f9226a1ecc9eb8a0a8fa720a433a803b007e1f4c4ef8a3f282a143c4eb86ef2e72276c479943d0afa1ec437d875f13460d8cb4947d3807600fc3e985af282a28fa3e9c03f007211cc25c803d215220a433a803b147e50544b996e90c221f4a4b9c829116a22cc3d890872e6e283c4ff972b13f51f4e01f803b147e50540348829002e01b401c806f08e6137421984790d220b3c329803d215225cc035801513da27dc37c861f0c261884500860721c2125c7228fc91d863a0406f80410fa604f477e49f780d2005c03682cf007a286c506899312f215f41578fc693db01a4414801700da0b3c01c89ed13ee286c506899312f215f41578e4c93ef20a40348039007e1be430985e31402396c870860693db20a43aa877300d227b437c86130bc6280430390e113ed280650e8a03287a28424fbc03f0f4241924f6c8290d32286c5008a0d12f21c1c12190ce905327dc4d786fb002e265c3538829143e48e447090871426281438389ec9427005c4cb803b007e50545a88a1312bd27de8f78b510de61bfc00b89970d4e20a401e803f143e48e452188e10c22421c2f9877513ea28ac2ca8c0913ed284e37f96ac9413) (ReplayFast.packedGroup 6 0x50ea4b4c68312d1003e0fd800e93631c6cbe249a186da5b024cec6f913411dde335899c8aab12f43bb42f58af60bd21cdc39b0aa926be21194768ba71a0c2e944cd8ee613324d5c6612f1d26a62ef97be8feb07bc3fa47598de61d62002c1410009032e21d80ca934f0dd4bef49a583de54aa279c4f32d7125ce276897293470e54b1c49a18e924b224cfc6612d79267632d926093371bd49f049998df6562a28dc6f727d5056e33c9406824300dca7a40fd809a056a00bc6772c45001607e81208007111c00287c90146000c0058016818706140a080fd0a36030ca2b4995932a2d8c5d24995932a0da41ba8b5e932f3e347dd81891cfd26565c2836f16c1264e3d890a305b24f6c321835893230e7435992e882270cdc19781132b5d263e34690e6930b1e847dd4983a20a13424c0c16525fe467a4bfc7192c7d25f68fb920527cd25ee276855b0a1525e60c18ef092ef38e47d284471f2525ce027804b0ab61c3c2a1496fa4c61ce492e496d80c601840cb496b8b8e3e9a4b4c21f06de5e543ad4967864a1bc24b0c25104ca257a313c19d0c4d257e25584a30cdd25565c68b870b022e424a9c15129664dfa4a7d18d095655624a4d1a71179250e009911122f124fe23c8477083603ac26e43e185ba0f8236dc6a50b32138c21686db0a3a171c244484f88fa1334699858d17911f5e2b3844915e50f8638e911e81871f5c42780c300160f821e4c3b507fe0f2249bc15724d124a601880d90f59245eb5485ba92274edc05a826129d9243e3b487631ef92426276870f23c122fe38e85bd0a79228e03a80730c75227e381869b07be18642fdc5fb1146122244cc32d25e60cc243bc0130c6a026a435c59d266a5d62434c421274d201601980311c511fce33987030a9a50223e9cb9717261f4c5d08b930cee12f434d8ba7227e23dc45486bd0c2210a489e8b9f27361fca3e9cba1172e20143e98b9a901b1c0c2a69418900b2e5c4418b9b24822e623e9c5930cee1f4a3f9cb6b170a088c3a78ba1172619dc25e84290d3611f45d3839f227e0e5c47b865109aa37ea3e9c8650fa634c45cf47eb8d3622a443284bd25091f4e262886511525bfcbb6877788521a6c244476196b6160459e467f8e1e510a17ac4c52482162c8b8888f2da904b61b5821f05b206b437e867f11d2239c47091df101e207485d909d048a5d9c09682f506be102c092c1fd028e049230ac6fd06d6087c406889f074a22622f8c21f06ce59d22d7c3672ad60cfc4c444419f1a0e947b7439181d64e3a17bc4090789032e11880cb013909e626284bd197501be320875e80db1a3c13582710342072a01fd1712176430a01ec01301ee026c8db8742802f00dc223840724c90056329866304e5004e009886b04f200544e98753072227340098805007a178403782f7007e1b4c3808703002e27244e183870bb649cc3558535210500fe009880506c6110401e86f90cf600fc3b088e7113a0e44009880505ee0ce400a89cd04f2274c220803d0df2271492a87291392153486984ed138500fe1c88614802f004c4028363002a26d400b89830446110401e87f306b100f600a89b5002a004c01f803d255a271a01ec01512da21a400991ef08820dbc2f880150882271c4e686f313961d6c34e82af128623a200ac441002e21dc4c0836900260b74b17833923de266401e8993206a239c44e9255132a1ddc00a806d00de18f43d28936807b110445f801710ee26041b48013007a00fc2fa92ad0ce216bc3f587d3299922fe00b887713020e2c4a94869888200f401f86710bea21a243bc93f117e004c402836323de11045128877007e25ac4dd89bd255a53344dc88e91152569a45fc2b3071211041b48223002628943e9875f0eb615e436696f9217620e41d4833913f921de11a8013002a21da3e9c01311c223b485d87b506b20ea416b83392c5d18562bc8a3e8b5f005cbed891312f5110600a8948872347bc009406b9ac24e7a034c6530f2100e63368474805f1becb5f4013802609e44e98a47002a292c00b899d121e4e7c47488a9299619d4b2e8a230c2209e4523801513a6005c4ce82b300d201b4169803d007e13143d089eb2ede16bc5194013802e01ac00a802f1306004c1558039007a244c1bf826a80d7004c01782b3121e005403589ce807719d463f402f802e265c0178615139500be00a8a45002e265c009890f13965f6c4bd802f145619ec4f240138076004c1c8406b92aa19d40354391921e005c512898312aa01ae63f89b48077004c00a89ce80270e4400a8017133625841c7801300d2033403682d3121e01ac01d803d032e3a9c7a88e6d21ae3cdc0c282ed1dca0c6c7a64391921e0e449cf88ed0f6a0dcc00b806900da0b4c035803b007a065c7538f3705da0ec21c8c90f06e61bec00b8997143e11041c88615871e257a220c01700d201b4169890f00d600ec01e81971d4e0bb479b43918752274441d9749134d00561c8801510090e461c887d313410e46173844100d201bc00a86150eda1a3426f801700da1a3c16787d32e0a00f44c189c7139625b44e081ad055e0e42220c069002a005c03686150eda1a3c1678991143e11044bb47d3802e01a403682d3002e1f4cbed8615002a00e401e8829a00e39441218fcc8fa7005401c803d04d6242230ac0150eee5c143aa801700d6)))) (q (q (ReplayFast.packedGroup 6 0x27a2740cebb13c63be2738c57d166127864e789e09cbb064c72e8dc0906b20d43e447e78aca144c46987e72719398620b853102a6159272ec7510ea61e82073c0e71ab1396e6d28d83061636a41758aa9154e37fc03f89d49caf101c80c4e4d876a09d2725c6550cca11d2724c2fd09a139167228e4903fe07c47f34e499c8a3f840fa8ff69c8b07cc10081fd1fc5390e7f481f11ff13906144931e9c73054c4fc4835840259223f0c46514910de6b1583570fc220d41bc4d0f96a2131425f8d0e9c4b1c642a148438de60dcc19f88432999386e215960c9c0f29447388f0d02ee3ba26ffcbfb154e29bc1b38aa89bf725640be81791cd1001e13e800692cf149c4b34df1958229540b28ade9bdf0a5c94c49ef94be29940e98a548ff337bc4f787f89bdf39ac77181851e2d37a696880a08187121c06144479bd2111c73084451cb9111e223844920c537a68308e5f089641d26f3c3c113d9376e1e089e8890702744f6447f9d3a120c23f8e9898af01cc44c49c7880e000a414c82918ae271a6ecc67704461a741598d469b9b1ac42da976290fb16342a6887d2e2d208e2bd88229b972744b614daf8e9e088c34e95b72cb936b656c857b15bd366e1e6802c9b3344a496b4d95897e1a6c216857d0912464cb5f4d938c66106488795cc9b232b9c5748ae115ba2b7c17a8ad89b1b106c26f46318dc61d0c317863100f93626271924f2e2d35f607795f29aef05948b890bb2572422a6b8c6192855200e40189f4930316442bd842b130135a633b88a910b61134b7d86bc9ac7176c38d938a9ac3138c2d185709ab708a46a5c5d90d1619ba57bc57f15ed351e3a684c508561b0445a914d2dde22b24fec04913f9030e06c80c29a8b58043d14d438416095c16a4d418342071a69ec14902963aa24dbc65f0cd212c2445c6650cba12c23e7c9b72b51120620d888a814b0ffc1da8481014a0f8c42a87ce89af03dc26b4135851604d269ac38b233e0594b12453d87120d9429e4d2f8dfe4a82696d13d0d7627fa28fc51f075534a635a972299c33e442258e36996f19543b54cb18b6e30c48294cad81d201f25e6ca5f177b2b2c0b28b2497772eec5de8bcd1a8a168c6a547358ac61cd409e4ca1809601341964c7f809a082403e4c518a064ffa5e1c8f72eb12f060d181cc939327245e04bbd977a34f45e14bbd8b522ef2623cc51097a311a630c4c509762c3262ccb3715ea12f458342438486314e2f18a7e988b12fc55641718e1e05c261fc279196e332a13cc279196a12fc6584bc19fa608fc72a4a058d3228125ddcbbb0b3a165c2c88d4097772eec5e4858b17812eee2ca858f1775255e2718956986b10acac24c319a5e30c2266c4cd1767163c2ce8bb2986753f4a7f8172986334b469a8d4a985f15bc2158ac298570a5c87a866e8eaf190436587570add306e2ce97588f6f0e642ce81650f6d305616f81c898130584b6b4bd383263c3a4c4c98926412efe1a48742974f5c2c1be4b9f85b20d941ac4109821222c25cdc6f10a120f0c053484b8dea212c92f4b8d9dae0bb47ea4b63967a2d542628b00961730ac6948c1296131a6410f82bb071a0d9ca1f8a2326be22ccafe4a4b91c25f5a524c0792565291e10782150619291637c9230948719dc26296fc8d0b1a148974a418d024fd49204a3f8f421d0251ec2d9146928ee24985b694730e3489890a5264128de18081c694670c0c64847f181fe1fc2518c0f104a653b4a944a278dfe163c3ba499386da264a3f4c79924591f5634d84bf141d06be566836f1689030608d850a80130b74184400783e21fa43ea80c1000e00240d746db944a21c48d383df0db528962c788f90ef2163c47c877b0e0e163c47c9759144a2d243528a27161a45ac58e4a278b1e23e4512975916921a9435386490e0e1b4c4188b732102289a515c58f144a5d645a491690ef21dec38386470d4e289c2c78981145528be36c835a94572dcc5df916b176d289e6198cbd22d6330a512c69f2f45288e10f869905765a5cae44a2189da04ea50fc22306d21a741598675050220bc47496f9143b1b34bcb4a1b871215f41b48a0c942b080cb184a1385ba5ec2508c5871c1d02dea7680b693e740a43b390048a7b0eb48f288d482774c148ad820903ce0fc438d86ad2c7e27cc29e96cd0276054c4e889fd096d283e2e496650d79283633a82b322ca1d7a505c12b004e071a504c2d10781281e320856e940b10ac9334a038e161d12500c3892c21113e0188037085219dc25e844e93ff42bc8a2913e8bd303bc1674035806a00dc37e85e890c74b148c992c682471c241ef86a10b3e10b427188630911004e0098122820f004c08349fd802646e24fdc0132f1927e6009952493ef004c85949f380264a521f7c01307dd27b6009936c93d7004caae49e98026558a4f3c013236d026e009809a93cb004c61849e180264f4a4efc013265913d600984f493b7004c91349d7802648924e9c01324192746009915e939f004c8a542d180260b424e6c0132281272e00990de805b004c016407d802601f2498c9cb1262407422390129263112c49849cb9c9a392c2228e489393090411e8e42938f395c11f8fd8938b1be48e949c38ea65a624e0c2a729b126f635986ab03d526ee0098421234926e673f81831df526de2769108936b10fcbda49b38b16) (q (ReplayFast.packedGroup 6 0x3cf6ae681bb0a1e5f2c1684f03aa324e247f341c78786029c3a98d4304ae082c0749455038e0b3493e822f0d664e443c182a8827f035c09f8fc69ddb14a415390e09d4f27042da84d48fe33acc7b28f3d1e2207f43f84e9f9dda3a7c0a18ea89c6f3c0c7c78f9b1f223e9471b8f651de20ed422581fd028649925d5cfc9175521b67a88ee51cda21b47534f03808e010c7814d0592b22f3a638cc75097e31c267ec4250c7a55a403b902899f3341467c8cfc9edb46bcae84e8d8c6a3a32621c62321d6310c7454e2987ee5d4241ac8351c513d060058f9e9e73176c3198d1a8f9b0a3c46595588c473f3407180df1c6d0cd65ec90ff1d161f3435d8e371eca3bc406f83350c46278a770ce291d653636210850f29f221e23e6cf411eda3d7475d82ed0f99000e8758d8d1c5e1aec7c88e371de2037c00144cb8c6643fc5ec87bd01be132c71b44c189822f62746c2a723361592727d0151d1a393a766cb6b055e2d82717d0ff1f9a3b847a64dc582f63bc26c6d0eb1eba3e5c71e8ef91e72000a6b7c42110f1334625784171da530966838c2514fd2f96053826b1ade378c6f682431b89130687f87bd098236325eecf8b0d763e0a5ecd0ff1d163d547668e2e97ab2f845ef82b305762f645ee82f517c92f4625f84c519a1060e73e81831df12f3e5ea8bd10c322f3a814c4172445060e0c18f8a97ab18745ea4081884203c404084dca04715ec2c08bc6a033196cbb849558e2e22621abcfa51e223dcc7c1835712a938c608c89cc86f33bc47b281431eca3c447b98eb31f0638c41bc4d058c3a3412809d601298140464e8866ea00f3b9435d8ef89ed33d6435d8fb49e8f5154a2c910c97af3da47454b759e8e3d9478886271e79210e5eb8b6710862dd2802c6bb2c321fea5aec2b316b93e4e7848e6d1eb202247ad4f69a1d643fc621cc431d953d4e31d8633041e598277ecf551eca0e9c7b94ed38d6212cc257843907ed37ee08b84af087925664ac8dfb1cd6060c77144cb81c6132a745ced31d653a0603289ec9cf353241664e6f83ea02860508e8a83eb1ef40fa49298786029c131826904aa17bc1dd866e8f7b1ef47cd8ef11d663bf47d447bd8d763a02050c0e31f250206a888564801707fc0fb81fd1f963f42001d0ff13c6000c0a18ea90ff63d9428194d909aa3da4075847d1cde5544af781830f123d8a001c9e30086000c00580a129b21354075847d0102398c2818e7881433acc2818fa4801700dc3de87c9089653ec00592648103020401887bd12521f2415780a09d1b55447464ee19c5e3d4c77290eb1dc23d527cfcfcb03f1363606b80df1b1a38da740ce8108023e7a766c4b901c23b327f4cbc1039a3f9e2ef86f09f9707b4a2d8e4483f307e41008fca9fbb08f453f4ed39d4e1aec75d4c4389723a0435d8ecc8ff73d3435d8f6c866b3d5487f8ef11d663ea479e82ed2ade310c3ef82c105761fec7698334877b0ef41f94f81873a0cb2494c929238e4da2765d0eb1f013ade3a9866f050a0cb2758d4b904165a7ca8c4e69809a081403e440f897243ac207840129e23e7a50bca171c630bac1768f3a9c5338c475b88051cc63a7c7148ea91d963aea718c0dd1cc520d625c8e27106a4e343ef87cb1cd23f747b48e312a6639ba734cfb51cfa54cc71e48358972389c41a8e68937326e47c64eaf9fce3abc1da8eb09e8b00cca5141f59d4e3d147ae81f51d99132e2658d531eb930de61b8d539aa62ce27f3ceb31c523abc731808104eb101c13a4eed828e05047734ee18286000a6f4ce7f1c7e02046f44e759dda38d47708e74800b3acc71b80051dc23bc2656c04919593f8e06b8e27009201f27f0c6b32cd93f7e39c87a49fbb103c10089e29fb31cf41f085649fab30e47674d0b8416084418844c18996131c2608d0a9f9b38bc0708f549f8f39b406c8e2e9c4f389c7e34fc9898a12fc5d44e2781c203747134fc79c6e036473b4fc59e3639fc0bb8efa977f1c445df4ecd9eaa3d74772840f13c520d602080331c5a3be477a8ee72a66051c41a497992f23e0a765d533081e010c0a1820123a13b26a6c89f92faa1372002c0331cde39dc7348e7d028e010c0028201081e4aba751c30d0de20b440cf81a1054539967518ecb1d9239940448ecc9dff1d4c09e8f7f0e2e4442745d349268a3a2a6a9c6191aa530de687861d1a192e56105821106191f4e3e98b9497472e8c30e8b9c97bf30dc15d82b317bd37a671f8ebd1bd23bea748c41f07721f6431483f490f321e426f4ddb8cae19a423b4cdd89be124c24780611bb5311e9c2830d188e18cc66e9096988f1abc6234e539da2394c7488ee11dfd3f0e37097cb20460b4266ec06507a227a2623c6e3083e58fc4f483b907a249c43074c43828e4ee41a34c29846230a41514817897a3372161c817058531066208c4718853e4e06d8e769f03278c7784f7f8ea604f43c193c69e73038c7d44c53847e314a3e6ce3d01be1f3279bd4810a213c1e06d80df1c4d30e639e87a497c32f8461c47cd9e823be471e81f7047e1f344f141a7834e0b4277ec40513c50efe93c83f3077e143a770c0811bd105260a481411de53b6677087e71e0d1ffe3ff93429873300c1578c389daf13e4b4a4ed38c3e06d2767c1330f4a1e8438587470ac625ec3a9950c9d87545409e4ead81e2137a74cc50f0772) (ReplayFast.packedGroup 6 0x37d4138847903424e441e681cb05c227920dbc0810e721cf40528561077e158c09989bd1efe359c26087870e621d4c71e81b706160c444f8825308d906de0588691015e4d943c381330ea639bc129801d0cde11b403e84350a1e06dc278802c9cdf1a440998753273211c49c883231c8a39ba71ec0810e721cf40528561077e158c09989bd1efe359c26093650ee638f428783d71d4b45247c94e3d8ee622847c944c19bea188c3968c931d1643fc2608eca9acf064c0408133137a1e1c39c85610f321cf43a98d6704c6180c8174d67937a1e1c09980a501021e642b187310ac21d4c6b3825104ca19bc1bf9695037e06e427784f109f23aec26e84d500c2273a4dec081137a4c3c0409721014a26f485f85630e7a4434b59873d1c7926f66b380812e421e641bf81bf037226f49ce4d67810247b4040879906fd02962dc80a488b74c1c92441a7826603bc127826129da39a407e866f1a2e116c4f881a70a1d0296a2380810ac61cc439e85610e7208d48258d670a0a3a94ad494610ea6082c7e7957f195a33542ee83f301493a96a3087310e7a420c077907f0dda199418494971d4941fe398907ea10741fc840c6550cce09ca83fc75320c74bb49244d6781021cf42b1813320c63dfc3c3856120961e6439887390ea6359c077824f04c253b4734866f016a116c4f883329acf15841df966b28c215246b3820b261e4e248eb4d67ac120c443968c9305de321c5558ab515622ab46b38aaea0c70204b9087390ac20efcb35904b0ac61cf48318e5501de4196734832c9cab1acc72a50638266158c3a98ec2a0c3082c9c4910d26a9412e04085630e621cf43a9904b2b52232c724ce492491412e04082570f32410e8f6837ea0670eec817c9f1202b0c341bf4ffb9d9e3fd6883837e810302047f9d3970f493f9e6b28565083a51627ebc5d90a0a3f3c2fa4d37849e09843374d1f9a1a34dc68684bd1a3d3e4e3fc80890fa63bf435d8f929fa7195433382709f9f0564086938709a13f3688290d29f831dcc7164fa9a82e1e927cfc753027a1c5c9e34f9b94c618645334ea5aa7a02d271ec77f0f0e3a9409e47d79e323ee471e8fa90fae3ed2770d30723f1394e7a786bb1ee537d632c92c2980f194cb52483585a2301a002cee1106a3dcc72982eb0009230e37b88c31be9348630e86191a413e5e03f87a49f2312a43d24f8f867e394a040c5b901013cbe3a9966c9927316463084bf15dd24ce64989329e3f1a2c78ec5f504de4e441e88eff845a27b276ac41707f13b1e12892b09c6f188c71b8f549cfb4e4423940818ea61e9403f84a901020ef60ac812b0e2e0432040c3bd04c609543d282a70d1e01fc3a980810f0e53b43379365016a116c854850f1142357473e9275077e49ca73ec2a72fc2484c3b98b6d1c5b1fe45e780889abb054c7bf4081854e5f849098773275a05bc0408b6d22564d9468280899e323ea47da8e7d01123ee21dec7a5095201fc3a98eff0f060ef44d5c15924910ef6b0087a500fe1a3c153921302de3bfc2548d5d1daa5f8431187830f0e08d43a980d31e3a09443378ec724ea0ef44d581e7289e0efc9c285e10ff238b2763c2a700fe484c2548ed501a65f843a98b6d07f63b1c92e923509f20c742604f1d80fe1a3c2548ed50f061e1c3a9826f045a08ac78092752f960efc168860f06461bc2780c2a701a6484c5b6912b1d8d357677f87830f0e05bc3d282a724261a3c254807f0ea6095c1268d5d1da219bc144828f058e26acae28b6d1d8f1fe45e78ec69dff1e949d68b6d02de0a9c90984a900fe3b54b0080d312b2299c763861914c53b560a9856522ae3bfa768d31f2af215926aec15323123bfa4b2c68f00fe1d4c3c387832cd9020615381530aca020420e89650f2e1984a3e813c9a9b1cb48a483d695ef357c6838db71aba2bdc6a64ec79f6a39f47dc95051e3102960538d5f1afe36cc6d880a51ad5180e12a846d12510ef63a9960f2cd60ef43014ec189f24c1a396c69108ed1cae39586c50e593aee239843d012e03e4a7e41839df2060c9c18eba9d5f4c1c1bf494385c6250a5fbc21f2515085e1969455042d2fce2ed80730412033c06986af18512fc65f98bf717ea048c5f84ea9853e0a94026866d045e08c450442179942085c03e4e9399fa580a603d78300590dae19889ed079a27c213ccc7104f20dac059c0b31d110dae5f5836506d6301a744cfc11fde0bb47634e878d6212c425987d90f1227c41984e6584ce54b272ac955065a0814101826a99071964b1e44059cca3a1c2028beb05d6320c25f8c96880b40048018f1f01123a22061ced520864134780904b1d26395420280c299ff19d43398cfe81671aec0594e979e5e414c0bf8e969a1f343c59c4e879fea3c7474380891fe514f6159853c941328240164ea582220cba747c2b306ca3fea727d6650d81359639c951a993b1ce47c749f39f523d947c18f55074a33e213dce4f13e508de11b827b108d285e50b8ea51d520ba475542ef993a0bbc76a82ed1fa5336e0a394c2993b0bbc17582e91d8102ce0598fd6911b22346b28d5c991b336c2628cf496eb2dd47594c87990632746468123190d3a0e37d979685df3f3c76882ef205d39d6023804500823a0a716ceaf270639d47168e8f1de13e3e21291809c5749742128f52806700cc01b80311c55))) (q (ReplayFast.packedGroup 6 0x1d4c39c87310f32029421986910e5a134c9e1923508f219bc27c83cd272208b475789bd1d020b4a4dec4330ea61ac4348866f045608b423c93c30e5a09ac4de804f22b227a4a2749bd89a61ac43a98c3d2fa9099675593831dd102962b187310e7a158439c8133000a02043588753014a09944de8869148a1f644f8830b245253bc102910d195a582a522d751095e58241058cac937b1d4c1358df512521f644f8830b24524434a7749298d6226f2132c6b12e42158c39885610e721d4ca2c93b303820f449c8826510d2096c656843b064637ea132c7310ea61ce4a2c939107a21ac4b9085611bea0c8c08b89bc814b020409980050d625c843cc85610e721d4c052826510d2095c12f824d23b619bc2578ed308760eec02788b18a1e568c16842658ac21ce43cc8081014a1cc439e87531162013c3ec89f10a1e48a427894ef202a0994128819f13bd22c6002856102661ce43cc80810d625c842b18f7f0e7a064c4588929190626f69e59750925304cc05286b10ea609941288ec729b60eec00148b18e7259ac04080050e7a158c09986b12e423dfc3cc87310ac212bc25b90d529b2320c03080a5077627c4287963305a122865348a5514c62944530861300d50296969837e800b02043588005014a228432a8665014e522409983c324b64752450c2a70d621d4c44cc7a50d1e1dc4a76825521ca02d20e3c4c1038d029600280810f021e243a987a500fe12a434794f706ae26ac05284330e5a4f0c23c84211dda0f542b295692cd601dc44c435782be455c2b240a5800a02043d287530f0201fca7b816f0d1e1dc43c48193014a1094a8d8e9300c6099c1ab824d12be222e4ac8a6714ae297452f83cb85ea296a1abc07f1e3d099e347877100fe1ac43a993851d8e10ec79e40a5800a270404087a50ea61e0403f94f702de1a3c3b884a90f12064c11a80a5049a257c713895914ce364452884c11f1d029600289c101021e943a9878100fe53dc34784a9054e1e2405296b3190609bcb61822d04561ddc0d3c04f0fb20b4428740a581021d4c3c0807f0d1e1dc400287890d623f9c2f7806303763b1c88889d0800b02043c0878903261ac43a987390ac21cf42b18799014a00140d380af08661a4405882670a0a56a40db8ff506ae55fc1278e691a92029c6de8d9f079636821abc35704da199c83143579f9e1bb4198426782663b3c9e193c502de39520d3c005014a1e642b1873d0ac21ce404087810f1216240c986b10ea63ab4a4d9509034e56a40fa924909a204344f588b112b2099c69b84c12851099e5ce8b93172e2e645228ba483eb522444541a78f121ac43a981f504ce55fc0d342678ea61ac43c481f51d9e54247568267273212c43ec850f11422564260835684cf54243c486b125d21d4c76781331d5a1e041338d6729da127c05a966b18ad07d64948263205d001604080050a0a07d44a7c4332b4107d64a78081000a07d42b185610f021d4c43489bd2102418a4decfcf04165224656888a929f0014ad487990f123fd2260ca57098a297a002c1f5014a1e6439e873901021e043c481930d621d4c0998ecf000a1a449e1894f1cdd001604081930ea61ac43c485610e7a1e6405281f509821ce47678563046a21a400280e920c91306099825704be09343378433206507d605287990e7a1ce404087810f1216240c986b10ea607d44de8fd31d9e130424d92e91c7a1a44737cf2f1cab25645278a6914aa2984baa8a529c7b12e42a481c702de2562260cdf50e5a38f426094289c7b2b8c56f8add15d6291456c4d678f023a1a0fac7990ac61e043a981f51c9219543338d6706fd07d63cc873d0e721e247fd41c794ba297c52b970114d102962b1873d0ac21ce404087810f12064c35887530bb21a2c91a94590bde3b0c7eb84f903760704052826304b228c4a4d93712ba601f44e8849f01ae4f4472281f4814b1ce434585ef03821e042ec875328b23f5c2b180811d864b4c91a87990e7a15843c48193046a02940e38cad10d200167138004814b1a2c2f781c125a6176435887530a9202944fe848f25d2352c1288f2f12b2293c52a8a511d1e294a052c5891fea0294a148c8d95be2b84575970115b1029605284c1a00a2f62052cc8d15be2b7455497a915b102060c984c101021ce4052945909f24b4c39c923509aa1e6439e85491c7a324c77e89e49c7b176407644c181021ce4052923509aa516496993b30f321cf42a49447038e324c4f284c10f1235567b28f8307423dca260c0810e72029491a92d328b21414a2393b32afe071c26a81c10ac2158c7f18cad0bb21cf411a84c11efe00124f2cae115ba2b6c5758aa915b216042c986fb2e6113060408739014a51649d9957f25a6071c2b192792cd6176439e87532e423b0c72a41b7815e02c4a9e40ed8f323aba052c5b9014a02042b187310ac21d4c0db850513ca130490980ed137a392432a86671aaa359e183826e93cb13549228691137a11e43328e488983029404087391a3602043988753014a06dc26089bd26ca158cad485050e7a158439c924909a204347e782df27325d843b9949b13ca3a941f949e58ee628240468f92937b09ac7e98fce898302042b181b7014a1cc439c87531a3639220dbc0a501021cc42b087530266359c2608193036d13068d784dd09aa4914030869104d6) (q (ReplayFast.packedGroup 6 0x1d4c28087390f325164076814d0b0e02c4909845d0e7a140c0d587871aba4ef44c682530622404c5b341ab8ea6001427b87310de200542808799029a161c058921308ba02bc2b193ad29a23b549b283c11d86256448289ec829b05bc076873d000a140c00a82e10162484c0a681a58dda396a0a6c005002a0b84058921308ba03b43c487850e7214042b1873d0a0613dca5082350ea64ef44c68253049e53042dc8ec3096227e40f689591d7e3a2c875837901420532076c0050a06005439e879904aa098c3a9888d01da1e1c0d593bc81db001400a84f70a061cf43cc81a52e42197407641a584c609543a98785034a06ae3769014834b4ef4a094015800a1d4c00a85db0e261aac0d281ab0f4a1d8cb3641ab800a06945bc81aa84cb293c5298a51133229a20d5c1ab000a140c00a9275034a262c19493ad0aca054c0af82a709ee434c4e087a50ec63644445931f051e0b743fc826514a60d94528488b8d56176c3a98df51dfa4b9c6498c3d09650ca60028015034a1aac38985db0652250c4f581a5000a0054194888b12871e2493a856502be13dc86986ab0bb614043a986911286096c23a92ab1dda49ca4a1c6910d565f2c38985db0ea619b44a1488b8f120ca4002801524ea06942b2815313161aac3898587263e4b9c876860f0516222a5bcc5850f4927ae2c387631e5d0ca63c481ab000a005493a81a50aca054c0af898b054e1aac38985db1bea1e943b1858525ce3cbc4e0875303733644a148c3d12b213020d5c0050152069600284f7002a1c4c93a85010a061d4c39c85632c1e06ac0d28e69261e3ac4b04888d0d2251220d2c1ab000a13dc00a90d30e72583c0d2850128b21aac389875304d6358ca2741ab800a00542ed84f701d9005600284f7002a1e9403f9307002a00143d283290f2a06e4280824b28b201b4b008ed0802b00141948503261e27aca2387990e621cf40dc80050a02092ca2c83290a0613dc3a981ab1d620054b0497211aba0b84348898d2892512cb36822d019a2d9e50b87f916f62dfc5bc8b672eaa2e0a4f5c7990e6206e400285010496516419484f70a061d4c7e98df504d6301cb908d5d05c21a444c6827108ea08b4625966d261e1d4c7818073019a1fe41fbc8a1149d0b864468004837306e4125c73916d906e61fb87850f021e2419480050a0213dc281875313d6161461c8c5706220c2c6ef825b049606e417080fd139d315e348875303563ac43789609289611d44c69449045a55ec16983c11d0127ae00283f70f020ca427b875313d622343d2807f271527ae00287850f02140427b87531d62582444687a525ce3b42446c7990b0d0de66aa837887ef1e0419480050a0213dc3a98fd304d61bc464e945907ee1e5416e8f028f2b01ec3ca43f7800a13dc1948fd3260e1e643a9800509ee1e041948fd30de209ac2808c9d28b2068c6fa801d07ee1a4423a93592af6210e1168de687ef161c0024329800a140c3b3832904ae410c3d2432998ae00143b3850109ee140c3a988430d2227ac3d28fdf1872158439885631ace5c8498385dd0dda19941fb830d08ea06fc62589fd1d92018406b816f0dda275c4ed80fb0652375473a88b08ba322346a986750ba21d7a6c1d72129a246bc96a4d678ca6198c32e969504dd053674f90070086053262bc0050ece315c2b087a498af16e400287670b0e10cc27b85010d2211d426987810f12140c4f587a51872158c98386ed061a06fc8e5807c93d700144b2c76706fd22c68778da519b6360a44cc9e906fd210ea0980048c0727ac4d540898112134220bc5dd0cca38a21dec68b2b9906de3a985db0e26434c044c2fd135502061098cac80130acc421400581021ac40028009011206dc0ac925b0aca105cbe484af086654220dbc0890ea6020435882a7001204cc44c40a58622285c3fc8a508113002400280810ea615843988563011214140528433036e0ef472390132fa90ef62b1819f9c9249247e792ec814b1ac43a98ead2a12069c2598e491f9e1964336843b1a2d022600280810d62158c2b080090ea604cc04480af08661a44058866f0456029427c82d1036e01940248ec8814b143c2319013241d022600280810d625c840998d5d0f321cc42b087390012064c3a987731d5a526ca8484b31da61964336843b29de02d407780a51a2e067c16889d10de2045417080890ff2394c133ca5313aa2952052c0090102158475686b1000a5424259843b0e723b4c336949b02661d4c13186031161002604086b1000a02940ac80090aca5f2433287531f220ef2004c081014a14144a780050ac21cc439e81590ea6069c7e789ab1c9200220d3c5dd0bb619941fb8928814b001404086b10ea604cc05282a7034e10cc34893c32f9211e4337856509f20f541e6822d045601dc031863d005a4f44b0791592cdd069e0528ff30e2e02947c889c1026600140408193046a1d4ca6887a506ae25946ae81a7084a546c03b80630c7a099c62b8ed11c820a3c5ba87f90981315e099868f1e392916559969d1595069e002808129a202943d289650d1e3e444e08193148a069c7688289051e53bc66841a78d62315c641826f2f9224a4116822b034d315e88694ef0faf24cc3eb4a45810204cc05287a50d621d4c7f394592256018c1e893911d8e26f621d89ec814b04cc00280810d62) (ReplayFast.packedGroup 6 0xdac4e888351d0d0cc69e2808fa8a6023c64f42178f321ce439e80a51d9e04cc3a980050f021e241c087bd0ac615847c081e919424c3c0f283312222085c4e889f101924564ab947bd8ea61e043c4873d0f321ce41c087bd0a02161c4a194f71c9653040fa4943859a064c24182cd03262564a6089428f7b0b343a987890e7a1e6439c838103263b3c2418133059a064c4ac84a7278a188c87f87bd17b123965f08be70afa2f7a3fdd4e10d6212cc907843b01711f5e3098a808eff0e046ff8f768b7f10cc3468476877f143c7e185f48073196c01c4233a3da0b74b5841a1846606848f641b785c21aec20287fb07423d4208ec623100a0472061c4370139029606181b7021206dc0ac84fb1f9a06dc2dc95a9000a030ca7080a52746140c2df8773077e09e491a8e2c877f001406180a5054e02ea14cc88b13050a264728a5484f33274a9841b78b72030c05285bf000a0a9c05d90c9004a542c7d48005054e02ec86484372a86538405482a724261e548bb93032cd61e549818133021e3f02061c0a50b7e1dfc5b381b713e6030a125cc7f053203e20dbc24b018613ec3bf81b7060e56a428180a516fe1e92125c0c309f606dc05289c1032600143a9878104963a3413c40c385121f5c93a80a51382064c00285651d1a057c06142898fae1aac3899275014a0a242dc80a9275a0efc18c860e85131f5c355871324ea029400285b9275a02a41df8b790c1e0a241664b798fae1c4c93a877f077e02940c989c10bb6043c3d2970b09f200cc6498e368faf02943bf80050f2a2de43eb84f717061e94715871713d52e0e3eb80a501512dfeb00816f1e011f5e5bc85b9049602944e081930f4a38ac0b787d696f31dfc27c841d1a124c1a5b3cb6708e6392c3904b678efe0f0c0538ec095ff32147e745f38a0a17647e785f293e702943bf850309f61e943b88655260d27aeb8582dd0bbe072418749e5826627cc4e4ce2b1dae44aa4cfccd526c126669cd89328eff1dfc002899906fa505a4ccc0a50f491dfe052835713321dfc05289c1000a3a340614999814a31223bfc00506f9067e5348a5f14b2299c52b86f3243d030e6498efd1b2102963a985610e62158c06180a50a0a140c3bf9245033e222e32a866508e11dfe05285030a0a030c2b187310ea606940cf445d874a3d3a0d2c6550cca11e2059c77f061502960b7888b261e02949d1888b0b721ce406187990ac61cf42b08753016611742378999034a3b0a4ccc005274653849228999193e0b3410286b3034a3ada4ccc7f909072654202ce531ef502ce00285b9127e16e400280a529c24e8c2028561248a222c05944058f321ce47ea40b38f321cf43b987f914aa3bf44728404814b222c98780050e721cf439880c30b72222c24192350ac61d4c05984f70a023fa40c98dff1316357449f80a493170414a428df8814b3fa44a191af13fa02924a1c62317ad02ce00287390e7a1cc406185b91116120c2b185610ea604cc1df8d5d2cd6064c059893fac020b32059cdff246a152405984b9235e27f444681cf1c0e1fe474488e585762932059d2350a9211cc0598efd1119120eb9093ad1daa197433086630ac61d4c47284f70a021bc46c183c125aa5f844fe80610905239632e86610cc6194c4cf8479127e01841e68483272122365728adf15b6048c56e47ef939e366c50447d395c212fc56d40b389f202ca177cd5505de2aa2047c08f0fdd02ce7f48dff01663114559477f982a0c4213ccd1b0111030e00280c301720084af2933129c256ec26a87990ac61cf4ba2813d0ff2097c3e983811df9030e0b780c309f609e4ad484d50f321cc439e80050a9222344458c930efe064c77e82cd051e1fe452b8a5f14b629a452e899520462902446c7532e4219744464279800a1e640618503070209e2446d307135509e63c484d50f321cf42a48c930efe09e4197caff21e22c9213cd05120920e8481e40c382de1e642c3827911160cbc26a87990e7a158439c80050a9204cc1df8d5d0326324c3bf8efd059a0a3c06187f913291dfe5708c8d15ba162c56f440f85660abc5394279911613543cc873d0a921dfc002832f2e421acc166888b0cba194c9d687990e621cf439c87530a92484c039930f081e073c13c488b8f3200141c0432f8f32161c197477f9926355497b89e4865f001439e87990f120e042c484d50a920cbca238c931aaa3232197c0050e7a1e641c0858909aa152419780732426324c77e8c8c865f001439c873d0e621e643c48381261e0e042b083bf2cd6152413c945524fa0cba13cc4d504f20bbc5f88c87139223947fe440f8bda17bc93e939086f31bb43758e3086533be47dc817b1e310b86a1490051eb9097e7e48bab097a2ed208ec40f1d16401c021811c8357011c0218eee829b33fc5c28b6b16f64bec5d240ed9ade11ca048c25f23f9002e7a0800b1f7e07ec7fb40159ed23e92002c00501da2de40768f97002a001407682a7016a0244116814d0f2a140427b87530b0e1d8c337877f0d661aac768824b1c5609b4b4d8f02829b001407680a8821f054c7cf40ed800a140c27b80152942158439e87310ac60534076808d05c210fc0589213035617742ed80a7082e043c1f98c331d3e00340f681211b6106ae3a9816c81db03b400287990e7a140c00a85870162484c0d28005002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x162408781c724c61c2c0d3837d04670d24119427b9de239dc0bb8f1084cb274c4f6874318fe0cca0d3c1a7021e01fc2c38132834f16e438580030ea6099403f868f0ed613dc28086f1034e012425184a71086257a0d3c75300061c2c2b081a70f1a16e4132807f0d1e1dac27b8501052a1bc413d807f0de20c74191874303260a6476392ab1f56137c249860f184d0a662478faa852b093412b866f255610e421d849f0de20c7419189ed0e86019423d427b832608d4a9a82e304f64d146f4427b8d1e01fca4d8255202109962dc85890ea615242c38133038e258482141c78b0e064c0e381eb865e48220d3c70b00065a9a09ed0dd1ebd029605284f70a02392c37840a5826639f2002c005149a1a0c534408f85f649f2002ca6714be297452d885314d1000e0b78753011e000c92d873102b210840528503032613ec28295a90d62001409e81a709a606dc0f5846929c24a5c86490e721a907ae28184fb0a0a069498341b78256492401090c90349069e3a981a708b504f63cc873d0e6210840ac86b10a9216243c4849b12b2071c26990650ea625644ca8381084204f494b8d49054a5fdc7668de2827b1d4c27d85030a0a05640d2845a80071d4c05280030d62023c0ac813d0aca5f243328659054e1e544fc84af2c0230f209ec08f014a000c0ac84fb0e621584882813c8007023c0ac8d650a06064cad480050ea61e243c080030f4a1e5474681eb0ee2195426889ab05f2505c6c881b71aa907ae3a98089268e267a064c1f50962180c26840038ea6023c0ac87810a06141414c80050f321d4c04787890f021cf42b081591aca17cc052850303261414ad4869303d6128c253966b0192000c57f8e6915ee39e2001c0050ea6029404781930f0205646b281eb29c21cf428295a90005032603980c912a907ae0ac81f51305023e0b7808e827b1d4c37890d3082d023e05286b1000a1d4c09e8799054e023c4e08433282e1a342c281330cde4a5c23c84f903cb4c1c1be408f800a04f43cc8795054e023c05281eb0f0609ec132842516da546cbcd863d02be1a1c14a84f70a02079214ac6870ff61ac43a9954b06fa0a540658c47077d0a5661e82dd0c020cca13dc6b1021e398433284ac84cb07ac3c18005014a023c3fd813d0f323a343ca81930ea6099427b85010ece49744f583571fd20cd2132c005014a023c3fd813d0b7e04cc0f58783000a029404787fb027a1e647468795054e064c3a982652cd6583c4fc815f1b2258041918bd5272238ba132c133014a023c09e8799054e5804358875319a230f40668659004a5f24ba68928827b023c002893f027907ae052808f284904f604780a50f4a158c13d858703d6134c132813d021e00847239601019a5f52132c193000a09ec3d281eb014a023c27b858709a611947ef92350af21ac4b90873118721d4cb008381070e4c3c6ff82651fd2262c61e87f883d700147ef87a5032607aa13dc08f0f4a064c002960107024c3c6ff877f11ca3d3a0f5c381261e37fc20241b98afa2902047c16f011d060e2be8a5c8223044408ecf831de205e47884111a00e044435d8bdd02f23c62088cf5102f23c22047c0a5000a023c25c84930936047408887a50b0a3a9a088c5010af2064c3c087890b121d4c2a487390e7a1e641c0966b0b0e58b40c18959297a53dc0888e5a830729a452f8a6314c219d434b8613141d04760478421014a126c249848f03261e2435880050ea604cc08e87a5054e3a9c2b2868d02a619bc94b8d8d03060f5467e4183acd648d46828182823b04cc0478421014a126c24981930f021e242c486b1000a1d4c2a487390ac61cf43cc8ec3070259ac4ac811d274e574491a8d0b14c229545288a4d2bb6298a08ec19312b20474152829f046201341b581c6823b071c5279235261e2282047c005011e1e943ca811d09ee140405487630b0a36440dc8cfd16da07962fa90d305ba49f20dcc0051d1a064c3ca87a50f021e2492e89eb06ae073c0db82ee823b029404787a50f2a001474682a70f021e2435887530266043c08e835702be3f6416e970b1aca40a40339275083a0cdc278925d21f60c3c1b1876503720794754805305a106e63d2925d03261e24358847d0ea630f40f5895909623414011843321920b8413d411d814a023c3d28133021e001474682a70f021e243588753023a33f45b68687042e06e419884a712be0a5430741b9832606e2170cbd51d99085e2199176823b029404787a50266043c0028e8d054e064c3c087890d621d4c10b8331094e59ac08e94172a96364449982e0823b538474f81331d1a1e943b2895f06fa0a5417389e51c8a0472198c133054a0a7ca2e866d046208bc026877106fa55cc1688e991d45085e3d281930f121ac43a98217094e530461e966b0d0e132a10bc19312b2293c52a82b310d9023e05287810f1200143a987390ac2158c39e879907021ef410b857909ee14042c392350662023ca708cad0516392ca73832c811f064c358875303ea023c08786f10072256416b95dd132a298452a8a4d14d2240c52983111c0e4a6c0968614866302940c9800506620124a7080c91c9601f408781ed18850cc605281930f1200140fa810f12b2120a10bc753000a1e043c4873d0f321ce405287bd0ac6158435881331d9e085c19880cb1f0232840f291110516) (ReplayFast.packedGroup 6 0x7ac00180092522069c0879235252202520c2cefb1f76061473f4449932e2f3a0d3c44903d6069a224c1eb1382000c0049291083a07ac5b6813c883b07ac62443c1948a2ce21bcc92506fd0dae33a95532f2d0d5e7838fc683d705bc0048003032646b42a4929103d6074c5e68f1a8667523403e42df865e064c7db42a78892111471a42899a8219ba132c9e9061d094e2129568801305bc00441c79f7a30dc7d5414d865e1b1a08cc1051551001e7af8e7f1df6001c7a54117979e3ef2087c4250c76083ca9840c984ba0e0204ed5fb14e20dd456a405d8d2209543374033886655ca010c0331fc9002602e85b90d621d4c236878b00420dac004815924b6141428190290192222c9e28472801300841b582a700ba16e421986b10ea600242108eed0aca054c04e8467290211a409989f104ca13c408c409d80420024210856502a601742dc849b06d611b43c587530076043c04e4005a7ba001204ec009084216e424d80211892045c2b2815300063d7c04e8fc5051102762b281531892000c11a8de880771bb437589da801300843ca846d00ba16e40018753007605340fa8009021e00842dc800308da1e540a681f50e420084624805d0b72000c04e414d8ea64f14a60828f038d00260108795054e01742dc84330d6212c471c81f50076312423680030ea60024087ced127863a32004d22b1f5607d41c384330d6216243a985491f8a435c35c86bb013a4ef494b8253131a42a4004814c813b085c1ab403b804231243ca82a700ba16e4219800307ee0b5409e8cfd07aa592a010c46d0f1601742dc84330d62000c3a9803b0a0a13ec04e84930936565426983c1021e11a401081271b7e3f5c28285630ac21074132874300ca013436142659a9253b494b822b14110086ad485630ac2000c095801b004209920c8cd971b3904fe6108d7e821f140c28285630ac203b40d2865b0d12492420e810d09a2030c3a182df141231fc03286c2813b13ec28185050ac61d4c445845a8077158c2b0846d0f1601742dc8003013a124c24d84d30076064426984330d621d4c087846708d204cca76866f269a4c3a087c4d308661ac43a982dd0ac61584087813e8323012c03e8bbf041e47b209fc0c3032204fc3a1834f00fa0a567e28904827f31fc523813f0c1e43cc337403b80ba16e404e849b08da1e2c01d413f8f1e0de208bcf07027d00ee269800311ba1584915811713a6246c4828915122200ec4a64117800648ac1bf88dd0ac606443a987430c220a547e28735064a396a087c65b0cce4e4437884f701d90276199930f021e064c2b0846d0f1601742dc84330d62000c915875311ba53040fa84b1013a120c39f831d063213bc08b44838e86184414aca5114aa29a40358a4e821f0ccc987805d0b7210cc1fb875308da1e2c05286ed021e064c2b1856100062374166829487ef1a44396850108e90a563c583130e860c8c17182e511ba10cc358922b0b120fdc02484a70fde031c03e820f05290fde25880f91f8a013c03e86310c5a0fda199c46d0f1601742dc86b1000648ac3a98483014a0dfc1a483330701120e37686ef1d5d11b600196a88667098c12a830d0dda4ef423689f083d71f4c44641e5902e334a04ec00303ea043c7e2409592663ef202ec05d013a31244e080950006161c860930919fa3a3409e40b3851e463204ec003012a1dbc02e8c4901030cbc7db405d812a000c2b0856303ca1cfc02e80810426370c08783330a0613dc0c9870b0ea6161c860876d0d1e02cc7f48dff1db6381a02ec1e50ac20ccc28184f70a02064c39f870b012a000c3a985b92d4e161c860876d0d1e195432c865b021e01740f58ead2ac2027466e8dff1ef907ae35881930e1616240f58fc5094e1c9c31b8c27041e082405d829483d7064c2608efd14a90796001870b0e8602543a981e509ee161c3b696a70caa0c720f2c1e500061c2c3a180952d4e0c6c0f5441da4920be426841eb8ac6442c3b785610e86084465693a703d629a452b87e314bd0796001870b0e8615843a983330a0613dc20e956109aa5a9c0f2831c883b000c20b433380061c2c04a85890ede064c19996a6882f064c09e43bf9e363bec0bc8f8c86633e2c77c81791e35025604a8331034f1e5415381a686d7019c031856486630cc404a85010ea6000c3ca89c1038e0dac3b485b90d620efc27b813d19fa2db42fa87132f96434cb4a8335087226f2202ca610982299c30e9078877f0254624436b8b0e0cc604a8795054e069c1988003012a312493189c106af33f409e433794be29742bd8a5686630254198809518921624199c32f2ee50cc615394d9000646a45b6832f0665025604a850306610cd6763927c8663025438580030ea60cc2199d07520561aec83e433182b2392432a82ef8ed60b861978e2085330974af2429796ba3b32141c6b325cd08ce1598282838f176c2ec97e51935069e00193a8806701140198e51202e3fe479181f31cad0686107927c82ef3c2473681771dc9025600181931b7e16e40e3870b00065a9c0d387530466161c3b4895f052e02540d0837c8467043c0018232852b3dbc78d8f431e9643643138ebc84671c2c1c0837d24c608ca0e3c75300061c2c2b085b92d4e071c0f2c6ed0dd607d426f8ead18aa01843a1831b13b5071e0d381c709ee07920e3c5490006)) (q (ReplayFast.packedGroup 6 0x1414044876b0a5614bc38c86530cb212b47a981c68053001c0618193002a141423984710dba14ac29793c500121fec0848fc514b1001e0038029032600540404029800e030c0c9855b002a498c2ac84ed0ed6143c32983d7004a00a4015813d260618cc10483ee800f13b49e7855b002a064c0618007027a03b6981843d0c65001e27693cf0ab6030c0b78015032648ac09e93032726082474f83810c6e4d947e280a1000d030e0c9855b002a0644040816f06ae156c21081590a0a00540c9854709a603b423485670bda030a2b3c1eb18fe456a076d22d0a0a152407686570d120224295846d0aae1e2a2a3c3570842141400a8193248a195c04487150a5623921abc55b09da00540c9819101024f3c1ab84a18c664c0c8d7843d8412456a1abc19309da4f3c2108357018649121abc19309da4f3c7af8fbd12664c1444b8fb706ae1f8a1fac19312510f063b580eb20cd06469318421032648ac26a94d900e618f4061d305012900560c980150dbe19742ad87a30f4a01fc06187970a5a05bc09980a70786176c2ec863306fa049c18383c112b204dc61240c3802a04cc2ac855b0f4a01fc3d181930bb21e240b783c101863ce4083c6df0dd61e24be181330ab20df409389cd020e536475680c713ad041e05383c3034a04dc0c893bb2fa9030e36f86eb0bb6176433385dd07ea151c0838f39112e491406184d48783176c2ec863303832f3c6de41118e2a1d4c4b3401591421c543a981930382156c276808902220054a888e9313824f3c0b7850f192653ac7aa87a50f1a50a43f84015822222843a98715011213b400a81930ab61e243c3886d2f861e944b3876529be0f04b66863311461fe425089db18790f0628783b91b261fe46f78bf30cde1f4c04b93cf08790ca62b38b070b4e2c92088c8a10382064c00a83292a2213b42ad89c302de044429682dd2c021c842b383c115c10ca638a87530f1221b44b395f506521ae439086bb1b89159e2c8859b160909e61288b3d0b522c92128c5910b3a2cc200ac55d09da228438a8753002a10940c981c10ab6022428783c304a22964a8885b512ce5b3413c848d866e130448a425194aa1e9452f8a5d14ce1a6c25f858d0c2e29843c693cf28520cdc3c49072802b228438a875309da064c0e0855b138602240b789f1078629741288a590b6a4c147cd8f191f72159c00a425194aa297c52e8a670f4a1a6c25f858d0c2e29843c6923528520cdc3c48910838307042ad848d09da1e8c3a98715011209442da813a891b1084451827909bd09468d784d5279e1f4a0e0c4ed109e064c2ad87a30f4a1d4c38a8089138605bc3b2850f13d654442da86b112ce4c14a6f8329091a24cc337912b13920704128927c93d752043d187150ea613b4bf0889709aa01841e689e512b214b43cb89f70cc6030a4f2c7150ea61e244b387f8909f156c4f284ed03261e8c3a98715138602244f883c314ce213c9828f9b1f69213e25c84d514b248d434d861714c113364278d33099a2ee24f2c4ed09721e8c3a98715138602244f883c314ce0cdc91a8a610c2e1a5c34e8a632736293a435c39310d5271e07089c682271bbc08949db845e27ea4e9c205228d1ede2be87b6926f19dc584410b821624da446c6752dfd062e2d3818a83eb07d444649c189de5e0a0fcc1fd03f107be21c8dcc836307bc0d849bd841a28da279c43909e50a0634e8280807b108401e499f80f25f622fdc6a10bf5063e2c8818e932b1bec993498b8d2e508a1f7c71907dd25de8078f23030240b22abca5d14d6163c52f43958aae0e6c1ca838f195d0176a76805c92c30e2c95e495f9f42535c7cc49558ea232dc04446578cae19a423c4943a4c61dac28783bb0ca61f64256493f92663b62494cf5f112e210c7db87e306ae14b47dd49159dbe1f9c78241c1838227241be4911a0e6409c35d907a8b673b7c2d98f0491cb210c7dd48a18ab61e8a44bc0eb2fc12236332865d0965002e7e5800a90db156c3d187a50ea61c543c387652cd9210e699884317662c4a421c58d0b322cc241acaed15b61664570481783ca0acc62041ab9ebe39fc06d8006824b06ac7d08ebd1ede3eac78d840102491fee21995e309591f8e5708adf0afa2baa1abc357057637a23ebc3070112195c3358b6480bb017486445e7912e179a3e9c73926051ef67d3920b18e1182e93f860b21f64fba3c7cf6b074e3de23c6c5d90ea2057caa5868728ea0d4c16e83010bea4e4438d95c48f1729ac533933f14c11076690841c8c4f3c5c7b58eb91e7e189c7a4477fa6ca5304a8494e108665b0a39ad13322721f6a396c5dd0bb6199432e974e8e4f414c82f900a854f0a9c4bb47219f723d6c35d8fa6854f0a9c67046c7a60618ec2fa86571ac51b0e4f696528d733c2478c86bb1e211a4e7ad80e31f4d18de3488473275e4e141374631949e185630a8a5486672bb456f85a115b90b2607c8332858f0b24163807c8c2b299c528965f14a5180e5348a6b14ce19d4a1844719116022432b866908e107965e881e48c032a449f88a98838307049d945f3998a15fc66644fba54a1b02265c6730cf229fa247cad9098a2b82241c7d714fd11fe78a8ef502f63eca236cf1b1df605ec7dd445b97d631b220ecd271a4507ae21295cd0c65069e21291b2821f119c26a400988fe3a6c74e4003883a) (q (ReplayFast.packedGroup 6 0x1e94092804901f212ac25181170161049600a803901f214a44db83e106fd03e600a855b0f4a48b40039447019302047dd40b1859a37040484015800e15642ae80f902de02c42968589000e511c2ad87a50a923f140cf855b0f4a02c42968007288e14ac01c8513087e16f43a980c901120052058c55d0ab2001c05880f980920492058c007288e156c3d280b10126265c0a040b1800e511c2ad87a5029a001ca23855b0f4a15742ac8039027a03bc12e97191bae39a4109923f2d8e03e4058413dae4e455409e83e71a663eea09ec55d0ab6156428180f9030a151a092d18d022f0b1c1c040b3816605bc4f241158d66375c5ed40f98a6616f44b38191027900567e28e270029024e38a87928073001c2109461274e10cc01c868d01265444061c8a12455024e3a88093011b0a14148866e807300e4003842128c20d8c04695110f42312c0618589005226e42ad86028187312c003842128c20234a8887a1274e03dc07c8049092e045408b80c281f3312c21094612a221e849d3843301f2156c0d3923508923ef208bc70f0abe00f208ac71922b651443e340f987e21ab425b408d800e10849d39461086603e43d0808d070103e662580070842518407b89d322b64e9c2ad80c3834e48d404a40b1a46a061408b4039800e10849d39461086603dc02585330a5a054c29889e7137639a410580b10ea21a3401c95111896030c11a808902de020431340c3859a39e485e40b1800e054c02589bb041614cc2989451013610849d39461016254443d08c4b0ab642a404a40b18a6214b40038421274e518421980398072024e166839f011b1d4c9168787012100e614790bc804305fc7394007800e00842ad80a88043008401c8c9b189636fa01cc0070042140432a85db0ab607aa010c193000e156c05480210ab6030c00380390a02024c046871906ad0236010808d0071024e9bc95bb00e609a413185f5260502360468dc102d900e600380c30ab6140401c8425024900e600380c30ab615742768021084a1c6401c85870ea21da408a966d02e6198c3568019012613541648ba68073001c28085030b0a00e41bf8381255a1282052c1e3065900861f78021014a54240d580070186156c01080a50a0213b421292bb016203e43a887691ea617d438c84710de103e62c38006816303b421e40a5800e14042ae80c3084a008495d855b0a0616142378357014a0e0413180b1015e42a42b380cf0c7a4e4c7e280f8835706447e2413d899a388a07cce9f041206aa052c52d1cc24b749b2819100122962010c55b0186109400384ed0aba140410a80070186156c12985030a0215740528021014a001c061855b04a6109428180390aba13b409e80ed22b61ab4b66862b18fe03e425182fa827b1c642ae8425087a3eac2368f5f1f8a0794294881708820a74125860e814b001c061855b04a6109428180390a02398405281259ea618cc1de8380814b14b4276813b0a6604f4296843d1b82259c4bb8195102e0e5482a40398a021574212858500724b541ab897f0e320e041fb8691059219a404b843511320292010ce9f0c4610944518c7f1f56008419a846d0a5204921abc6330d1207aa129c55b0186094c1ab42fb8b0e14043a8876922020bec2fa4357800e15742818357066b10942a342538ab6030c2768007084a14b412984df09aa04ec45142538a6604f425085010aba1a2423283f509a6094a17dc2fb0669151e75e87e71df5085610a950306021b1a232c50109421194a2689fc890f0ed41ff83e488e3083c131808e887b097c7d543f58a5a0fd220bc433231d005675e8e3f1e36005477d43f5832205062668fba827b14b420b40c387ea312c00383ef0ab60fd406194d909aa03ac982813d022e05bc0c88356827b140492e8586818705bc003855b07ea0fbc28080c30a2605042968e610279105e0888792832314b42998dc1032104f621f813c82830fd421080070af2156c25c92bb0a060fbc91a85850a02030c21e83630a92144c0a087f90a5216f49398416887b0d8c2a49305082f17447de40c3887e144c44b8497018505060a08efa87eb001c2ad80a9082d0fbe2ad80a9000d04f67dd8fa11cfe121c4af40c3827a030c44b43c183f60804722910d1f7d050640280431c7e3af47de8f5f1f32050446981ff01be1f921abc46d00523f1200ac8d32386544a003c015000e176c2ec83572aca326a1abc007014e0f0c00a84211b7e4e8c0d2956685bf029c1e19245034a1352129c4250aba159a0e3cc931f55020613c85568057181c49940298936225a003c193038e00ac2ad8015000e03b49318080800f001c0e3802b0ab600a400a82df0a4e14b40c985591cc214cc3a8926312aa18f4319939304a6083c6b188430f79071e0148015082d00ae2ad80070a5a00a4293801500564e8c0e38357042e03b21abd3a326ca0d5c9f686331b82358a1abce61001232449e78b0714b2094c1288fba838f005409e402b9bb60f841bc40298ab6001c730852d005600540148c4b010106464b38996805710fc2ad8015000e39842108c4b0a2600aca409245018711f44af402b802a001c296855b1cc200a4299852701864f3c250802a81871f5c648402b98963ef4499930525220fd2014d22b09aa0f04a6c4007802a064c01480810052001c06181930ab600543a892630ab2) (ReplayFast.packedGroup 6 0x3d521fac6750cf22a1a1cdc5c71ead0e5639786f0867b2404bac40879f0a3e1c2e38f82810b021c0428650850b3e142e08f8682e70e6c6c2403582e600d4aa58771282e4e5c338828506790d4634c84db0aed0cf66718ce5195233dc6778c0319a633cc21585d5043e424219ac2bb12610a165658b3d166e2bd449b8a7c84a708fc19a41ad85b20d94b3b403582e60a14a0b9397006a2b5c0d68ac30af610ac568869924ce2b1a0d6ccc7197e32cc5fe86992e72131489c8684806b05cc3b8876f0f4619c49cb9417050a552c01a8253067a06b41ca857b18320d447bb4253ae22094c2c48b3116022d545448b630af60aec6ec821f2092351c8008aa51476292434b809b1a76182c5a74395806a0cf40d6857b072a0d9c7bb4395867a06b49209171111e22042bd84e30b162fe453f8b0b06ca0e9c2e4904904a6145c51d9044835b34946098d2b035a31f219ecc1f1aa2353c64781ad86ce0aec0d68394806b0e3401a833d0b1e2894442885d07ea302c68c83f786ce087c34c82bb08850fd62bd842b247a138428483c3089a131458e433d9a7e344c49b8c16806b0e3438f87070b2a1de447b88f31152453401a833d24822bec53a965102e90cf65798b2b126e29ea01ac38d0e0e16543bc88fb0f6a23cc851914d11ea00d42719241067a0e9c5f78c7b07df0d9cb0343a78e9e28f219ec3ef18ed00d61c687070b2a1de447990a3074e0fd401a8c8b126e2fd201ac5d5071a1c1c2ca877911e6428c47a881d11ee22a48ef874f05b20d9441b86fd006a23141ac8c1d12ea138427284e70c920894113929f0a165bac3d3861f0c42046c16087ad067a0bca1facc8907df20dc53f43a793ba27646398c0d24063472142c285194e3294657941719460e9c655428595da4e5ca0b954b05090ef634c88c8850b2b6456e8285180230141d3c57b14090a1610f8adf15c62b9c215828484a7094c7bb42b789c60ada1d1d2ff10450e866138840872b3cec8f38f4e86af1c44b85435186e20d9c62e42a7854e3eda134c2691f6d03b61a880ec869f02745608a7306de2baa19acfad1f6617147d2427b8f1e3d6a11fc23f04f5094e1298f78866308ac01642fba6fe5cca164c2c907460e847a642c99ec60e9c7a842a79f62171c7d54299abae3e1213dc96b1f5d09a613d8fba847f17042e18fa2834f16ec7dd417384d208fc0b981a6852322142bb42538b823dd20b9c17304a5092e37e96a282e71e8411f824b02e62bac97889d4850b1754339909082e705cc590427b8b823ec20b9c79f02e615347d8424b847e092c134c7a11f6d092e2be8ac904960da4129c7a11ef9092e2be8ade847f1e847be8c9515c108561b48aca83df07bcb418ca906da31a20f7cccd192e0d9467a41eb9dba40dc1768fda838f02bc3f741c1955615ec55841ab95fa15ec59641a795aa15f4564419f98c22bea0c8ce6704fa3b120c2c6892b7d05ce8c28b2c82db029c22584451ae905361c585ae82831bfc1c682d92d96423209ec5f3196904b60af9188824b029c20583ff1c09045e19f93e52ad608fc416881d2c350456477954882230e4c7c4406f8afa01ba083c39d220d03f63af87570eb901beac4838d0b1e28acbc988f30ade1ec403740f987125be2076c34f00f9030e843908481672b440b28b2a811f0e3441b90a5145500e65d784bb176d0056474812d2f31001e00380150bb6176405383c30072511c2ad81a7011e0254059876711160a646de82a7083902ce03f9250812b1e946df408f8f4636fa01cc015014e0f0c2ec86550bb6001c21080f703aa51846258039245a5444047807f0fd21d9c43c937d020e0702047c0070842518401c97bd245900e60038421274e00540618c4b2fdd00560038039002a1d4405985590ab61574a23808f012a498c3b580f901da194c32c868f0a5a14ac294930509620b34044816f126624fc1478330812b02cc0478007288e00542ae84ed0ab615643a880390eca1e8c38a81ef0d6254444e180892f0e21b44f895f907ae1e3408887cd13ca1232047c0b3000e00543a885590ab613b43b48501011e4c1492e8767288e025207cd22b09da15643b589430ca619644aa852f095902562ad8094816700543a88039000e02cc292852d0a56045c07c85590ab61574044850f220205bca2380fd192604543b28785024a09ec074918f2ab5049619b8914822b324c931957d07ae1014012917d04f503f63a883cd0d1a48ac08a87892f0e4ebc23b80fd086e27a48be837d12b20b1c31840b3816604f40038125053200543a881170e2a022407c84ed138627c4a23855d0ab6156401c823506f6095c8c493b30fb20eec6a694df064e324c5ba40b3822e1c5400382cd0166590209ec01509da045c4e180070ab6069c9d680f9042604f43e9878d0ea21c5404489f1270a0494a23803910da324c059823506462dd2059c125000e03e400a8751022e1c540449447027a324c01c851306fa0b9c08880b3066e16ca09ed7090ed5049600a8751022e1c5404480f909da270c4f897c3000e00e41e6868d022a5e1c23b843713d9045e0039447002a156c01c87a32456071a07cc0150a02001c3a885590ab613b43b4808f24ba16143b3944700723eac6878d1f0c3a3ef2047c213034e55f438c85f50de2095c04740b1a31e532200ac007002a511c2ac855b0aba)))) (q (q (ReplayFast.packedGroup 6 0x2cfa03bc0a7078617646888b32809b00dc39f873d014e0f0c2ec8c9b1a0e2d0201bc6e50606128401b8515021201dc4d7804d09cd01de37680770a71013628a80370606128408489010099042637284e7060612840a281d50a2a199c36f874511fa19543ee826f04bd013605383c30cca19540848820806f1b94273851503ae00dc18186ed094226bc1078309041232449b040378606128401b9487083206346b580a7009a36cc6ce8db1010639320c6c303006e075c28a86ed0bb2177c99d83091922232a01bc1d71b520c0c37684a10bb2177c01b9789061237fa01bc30303ae5fdc25086670caa09b4a4782e7006e36940fe8da2806f08d4469804d06060c7c250871f014e00dc6d28da3068e0b0c4128277230606340228da083af145418184a10dbe1d1418f80a70cce176432a85db0fba1d9c0a289af03aa23f403281ed074224fc137843f070a049c09089d703ae36c20a2c6df06061d143b38515094219940a28d7b099a1f9a0a2c3030a2a12843ee831f014e101c0a28d6b138e36ca0a2c6df06061d1428a8767028a0e1417384a10fba101c469804d063e1c7c053803729c225520a2c515060612843ee840711a6013418f871f014e00dc333865504de05141738127026e25566bf8041230620944aa4145809a234c28a830309421f74203871f0bb617746488db51b1e010c0a285130a3254746d84955868636924a7cd9f1a0e31bc53f4243a102029c2ec824286071b9427385152922029c1e185d91b7e1cec68383031b522b34571836906ce2d1403f8a7e8603029c1e186df0dd61b942ec820d06023c0a4a1c0a70bb235cc6e48c531bf124fe6d180df1ad5239605383c30caa177c106957491a736cc0718da2880f234c5f481f71b8d0c7e4728db4809b029c20384091c1500ee36f86e5009a380c18f803a908b09bc61247b98f7221141e44931865e36da494cc311b710b863b5888b05c1245639c8dbe9223083cbf242439b3e36a46b582431b7914e6107853892031bb42ec85df00fe5e24a378539861214e20a2c0a7006e051498c48fd88ce5e72181c30312c923960a58da491a72fa46f0400f8fee21140074145828a363a464c2631379205612c881483bf34440ef8a7e904311d42c341439b4a050c6c7425f8ece0e0201cc03904bd1e3e379878e8fff1ffc41047e78b0e1a443f345338a66390a0bccee702f23c2a462c4ed1385097e12f8bca918701cc03b94989143001c0014899884655a2436c2d110b917ae13585eb04e1073e6a0912d039d0fc61f88e2490bb0f542864639828618e209fc13f1b451ade24a86b6825b1cf409643d38ea201fc07783d28fe313b43f8484f8a861f6428443d387a6579a287c4ed0a1d21061da83ff29aa0f92416cc9102e1133612e889b099a5c623e8c0eb0fa1205e7ab87231eb9051e69e8f67028e3ad22f6c6290bd9068e3ec8542830b2f040d1818489eb08ac27a48058b1a36523fdc4ed2da259623f8cc910a5f140c2a041e58a5e079467947bf881a1efa3f5c7eb18e9105620a84dc8fd731c496f47e78a0e11d21e9c0ef07a64ef23f2c8fd16a10a26a00820f0d120a2211fc7e7047e1f923f3c4b904a61d9c7bc85c51ee91f967d287671ee5159e37f833f05b20e342b3435380ca018c1a98ca08fc7162c2628a288f7b0aec33c87bc8faf13143de40c3897e1734448888f229a030a3e9c5790b4d1f3626291608f7b393c2e647ada08e41c23c9c21f0e9e587a3c7c6192d7e44ec446478d897e21f208ac397022a5be2312c5e30c491e2e30c8a428eb71bfc37989be8eaf2f7c67545e787aa42a4131894e86a319cc2f3416989c60d4205cc0b902d202ea39bc4f127a11cce01185fa8e5f1abcb2247218cf20aec0ba95eb0c225da238cd3fb0d82027c21397068dbb5c4cb2e46c784460e5c9af46bba63e026a0f0c1e10c5a573a35cc4fd061d19c637987248cd31844b9a4657a1d20fe231ec2d9118518de0f4939c8c630e2450f462b94161442313c8512bd5188e2c284a88aeb28bc2ba45fb8d1217ea060c4e101820bca30fc6911cca11d2305c3891419181e44288eb2629180e27792b48bf70f54adf45f58c3a4c022f9c70d0d5e174633b87ea8b7f0f7c2fd45b3835242a22d7d2ad0a0e4b822d3c3790edd159ea05898689cf1b7c273455fa06a1d6c3418a7e8aaf1c349664443897216142df43c1971a40c20fcc1f907823f440fb8ff6830f110c7c4417b82f63c3c0c38ee2874b3b9c77283a51dd5151e7ac85c11eb514ce0f981fd1fc914c60fe80db19b514be0f28cdf097633621e0c1ff078114ae05383c31c95145e67c8cfb1a062d42273c6ed0dd62e6a272c0792821136eae88d3b099b084c3a344b7974a2e5c5cc8b932f522dea01ccfc9007112b67898f8502f23bca237c46f1f6112ae3a88df5180e01fc9738c3c89431b7c3a344978e224e2a13ed0031d2a09f47f5448d808a0104742447781ee2102238c7370de111be7dd85c51f5505ee0bd81811dd5117678d8e7f02fa3e32164c2c91ee211747b041518e660544a86446581de34dc05b402d85a24ad4016444b8c525932222c0f1088a4eda224ca850a9a29e2019c213139600cc1674445a52e4e52221cf1702f23bda21ec6e10a1110761cb91b4880b2b445a9836f1505067e649819e805718440154285850a3e221cdcf590736) (ReplayFast.packedGroup 6 0x1c57d403b815201dc6258013001a029c1e1888b065d003603b80130076387c04a80a9288e016c05485d90bbe01fc95f93a303920032054c00b2959003600980a70786380400640958026388203bc0130bf100de6a282cc802700dc00980f31ab246f4465403d94fa2b841b38aca8027004c01d803700ee00f2026c0f7009901de03f8c85048601fca0b95e4809b10844f34037832600dc03b803b012a002c2ec85db009a5244bfb85171b790256005876723f501de02d8037007a565404a8037007a140c0058c9b16a23874a4894ab00ed025669c803c809b199c32a826d014e0f0c2ec894e806f0254054807f001617642ed8633006e0132054d483012b004c28a803d02ba002c2ec85db0c66013401b90cd1fa500de37685d90bbe00dc0e6405b80161e92026c00b0cce1bb432a830f04da33c46f68df91ba24ce411e8a6e807b002c04a40138076004c00580a88077002c63c403791ca0c2a00eca6914a60da452a4013a3f6002e0c9800a801b199c2ec865504de2ffc53f400b801600ec3768013001a0c242ec85df2676195401b8771014e0f0c332865508f224c2006c00d1922007201bc0370a06003200ec00b0076232a006c0a70786002c01d8ddf00260414376830d006e003439c85d91a0e2ad2006c00b0076370a005c013006e029c1e1865d0cce1bb42ed85dd007a007444581a5084203c401d800b06160c240ac800d0ab6049cba68137238a01f410182a3027e357c54e400dafee029c1e1888b034a03c4210820f123e01f2005c03b014e0f0c01e843f006e176c2ee805b0e72002c0268c910ab600340a181212e9a36c202dc01300765fdc01e80a70786007444581a501e200dc32a86df0cce1b943a1948f04da04640ac81b6809b0074099403b806e1cf46df401d802600dc376803b296e00f400e84670026199c32a8271006e013439c85df0bb20734121404d802600ec3338655007a00742338271006e1b7c2ec85df0e865e2428186ed06121954bfb866704e204144148bec8077004c3338655007a00742338271006e1cf439f803a803b00f40098037014e0f0c37685d90bb6177c2ee88d30a56140ca0a974d009a0c2c05587390016016c08281cd003a3d1c0e380c501f622c2055c0130dda00dc281804d06165fdc0558118809b00dc39e873f1936206402640ab8dbe17642ed89110e85016ea428dbc809b029c1e185d91a222d0201ec013006e1bb46df873d007a013402d8308809b013409980130bb2177c05c8037009a004c6df87390156004c32a8771065d02ae333865504da029c1e185d91bee37ac70f8dcf1c023f7201ec0371b7e1ce42b18561009a04cc009873d014e0f0c37686550bbe00f41848127015655d403980bb1b6e05b468d8afa81573f4c0df949b00fa02ac4e6403d809a04cc00985d90bbe00f405cc1cd0396230c7e9403d806e36fc39c80130caa01343b886670bb209b46db80b917ca05b44a1803d181d02e605c813280b7108433385d90caa177ca6c8ead00e65fb2026c0371b7e140c39e80130dda0c2c02684210bb2177c02d81cd25763f4a02dc0371b7e1cf400986ed0a060c2cbfb8118809b00dc28180371b7e1ce4009873d0dda0c2ca548aab15722acca4284c51c2100f611e82411ad900ee4728076802700dc05383c30ab6004c01d804d02b200f444581a50842097464f82112b52232a01ec5db0bba00dc2ad974d007619940a28869024a01fc3cc82cd1a52042201dc04d014e0f0c009815f007600dc21082df09a610fc23e855b02b236fc39c803d0972176c2ee974d0a921b7c37285d91b7a31ac0c6807f0f3206dc02d8bbb060e36c468394d7168207563839544831b1e840018b530afa2caa0afc037007610846df8739014e0f0c2ec86550bbe53647568073024a01fcaba8c24828b004c32a876b024b0cbc01ec0131b6d00ee01d8013014e0f0c44580370ab617642ef803d1b6e0134092816d028a01fc6128307039905163d0800315f5049601b803d002636dc05383c31116156ca84832f03ea1e64084c5b7125101360098132807b195400980a707860b8201dc013014e0f0c44580370caa1ce41774013806e140c6df8767006e004c2ad84b90af20d8c01d803d00062cdc58e858b165500f61b185790972156c3b38bbb007715242ec803b00b6000c59b8b4116a6172447190348077176401d85db23222cfc59a8b1b169a172438386f9251100ee47988f90f621ecc2e49684802700ec01b86df00261d0c2ad87670af20d8c2a485d9007a000c59b8b4116a62c7433d86f9206a23ac3d9804d0e5a2cac4d98b0c809b16242e5403d8dbe004c01d90a10e8500ee48a8036802700dc36f85d90bb6177439e815f0e7e0c0401d804d0842004c2ad91e92e9a049401e956d0e7e0c0439e80778cce195413780a7078617640ef404d807600dc39f83010e7a029c1e186650bb219542ed85df0bba156c03b974d009a2cfc5a08d571936577c701937d2ae611d46868e14809b029c8f58dd2807700dc39f85db0bba00ec2ad974d024a1084180815f002647a439e86df0bb2013401ec03d009624ec49c800d1af2081c4f18d8a809b00dc39f803b009a0c0405383c30cce176432a884480ef1cfc180873d00ed013637594a08077176c2ee80370ab65d3439f873d0602029c1e185d9009a226c01d8d571a22)) (q (ReplayFast.packedGroup 6 0x2bd434687708fc7297c38f87e315c20cfcaf647e38ea20e8459c8ae125ee2acc19f96831ec11f765e68ae114be1f7478b87e1964a0ca42d19511162d1f7652f8b3d0726020479847cf8f324b6a0bfc7f9074205fa3e1d291245a1fea18bc313062e050a3dfcf2d0f123c9a3c9c55b00051d661c683ee8c6f0e7431b4757884601c462d84e50fc212640ef420da49a083401395188e872bcc561816514ad1cb6a84820929c104e609c871d0aba150206cc0d91cf51bc610d82af05011bbe567816514c5116e22d837117d62af2375c6eb13aa2baa376c0ef10291bae1b4836d15511b961c796388dc3156cba546df8d661e4236dcd8119911b3e348820304e51b1e0868c508d87484425046a186d25e5c47687b513450dde1bb887481271bbc3a987990126090c90b465589162194bae45258a4a000a326c0bd1321191685d8165071628bc6bb45a5a176421c1b485a52f2115a635085d7085a1d3c341821f17ee1e4c3e188e10ad2174a060c5c911262244454914d140e5972055c0ab0a920b641b2864d103a1bdc19f80c10c8918062bc83bc8bb31bcc37f9686831f15f40c7453b98364224b03452b8f463eea07cd0a30f62287407c44438f32561a06ad2990a5603521f9c70f0479070e012809907e6008429d895882b31c040ac41ad951e01be54b86011526199c5528a99151a163c1c68a9f2eb223cc851806f15161764990406f835a2a543338aa515322a340378625154506b63338aa51532163c546838d2eb223dc45488f30d322894442806f1546070c2718707248206b45488a8b0b0a12a45368679057602a4360809f088518063338aa515322a340378aa30c021a34a0b858506c6195235cc4ed0e1e156c4bd81d70a860bf46484655951a199c552838d1532195454a84ed00de2a8c2c7916911f61ed447990a30ea20eac19c86b915421c3c2ad81d7153e5d2cb4084bf0c22190c19e46b98cce2a94546811306562a2a300c667154a2a64546838d144a1ecc54886012dcd1a8e1ec8549117d19565468667154a0e3454c8a25110a163c8b488f308fa01bc55181c30a26138c38397170b6e06b432a8a8a8cf715f41b492330add199e32b86670f122a5c5468a4f02de1764547866f87162f4a333ca9715322a34527816f0bb25d7a32bca9f152e2a6454681c30cae48b45498a4f02de176425f935d154648ac26a8f328caf2a5c54c8a8d152a000c3338aa125e22a3c54582d90cae2a8c9158a910c0210ac69a8a4e8caf19d432b466795320bd4548922b154619d454d88528ccb55e49d342f189da1c54a0b858506f62284178850a8cbb37f43c48e188caf2a341b481c30bb249dc5274655951e15e454684a914da2a7c16682bb0bb205bc790463d8e161e64b5346278cea26ca312c7510655187e3d195868c170b7435c45f98dde13f418545df967a15ec59845dd96562d54532959b15a1176e1ba928f057645922ecc165149d0cc6116833082ff3ae4731817f1d411186230845503bd16866c08ad68b3f1c44250910680270f7c0094567872e5b8436791328a7304643a245358eae2f7cb1b452b812e077a28bc4ed2cb11456917829d853a0e9227fc42910b64fe2005c00b1189073e00581ce8513002c14444e78016260a268c00b0c3d1196005846482a3002c0a844978016125a1cac00b07290d5e0058356899b002c69b444580161112263c00b27150236005808c80bb002c02e44a18016543223ac00b2bcd0246005809088e3002c7704467801639e222ec00b2cd902260058088880f002c79743fb801626aa1f2c00b1fc10f860058c28874b002c6154135801604d21d0c00b0f9d0d1e0058a30816f002c05b432b80160f8218fc00b1225096e005825a863b002c9bf430f8016270a184c00b09a10c0e00597868603002cbdc42fb801627da04cc00b01310bbe005955885c3002c9e140538016014a16fc00b09fd0b0e00594ec8547002ca6d426f80165322136c00b2491097e00594f68487002c18e423d8016447a107c00b27890826005898c840f002c983420380164e520fdc00b18790436005810c83eb002c88841f1801614d20f0c00b2201077e005866e83af002c37841cb8cea5ba20e3c3b507c900fe1b4803e837f10a400b84bd10ae217c24541b78eea46443838b1a834b298c2d48b28831b1b14b5f4189a75a54443fd4187972a57020b6c3df1651011637996bf11ce227447488a90cea41ac3ac898b2bd658a402281f1098e05b20c0c7010c32189c351417d8e02057201fc03f149505ee37187f1242905b60a587be82d350b45f141578016055c935847082bf4634058c00b01d202c20aec6972d6d05662eb86190c79051600582fa828705ec0c341418dfe4cba010c021028206040c48e6a8283008478b817d1cf500867c480211e1d04fe09b896107322b0209bca55071a294a099c00b0655049613095e48233002c4a94115870e1172089c3650acd04462bd87e2821316840b4410583f6189207dc6a70d8d03ce3538114818b0fec32b40bb8b3a044205cc369105501be1b4806e81570d940a040a986ce288a053c6e10225025635781e080ff15fc89a88af0d8a10ac368968f0add01debd583a480b70da4305403b99421b0a009c59f1b11003638486da801701dc00680a90026002c05383c30cca195401d87712746312c624847902da) (q (ReplayFast.packedGroup 6 0x3c9201cc4d5032600e45298a5114aa0d947b94025800200b43b1819309da1d4438783f30ab625cc3cc85bd004a02cc3a385ef06720464a3a927d0a8601a425384a5093e25646ad81ad14ca294c528958d14a902ce0168799000216142c486110166297c5328a6b14ae131433b80d2816700b439d80250f3216f43a883f312e600043b187670b12064c2c28579007a035403480b315da2b7c6f88ac107462b62059c9611e1e02cc2d040698ea20e7c35a92e7087201a2059c743019e02ca06acdff034259842838f0d142e1684558959b154d032e5768adf2b362b02012c02d0f3216f42ad875107e600043b18767032616142c484ed019604641d081450266505430893fd083e0094193915b23ba309ca8b85eb1bfe177426582c915da123c069c13f0679032e2ad875107e61c3c2c284ed0a860fc43ec941504da267ca369642805b0004052802d261237fc3b68193121d0296276875104c900b6000837d0b0a13b43a886e3005a156c4b992170cfe1b1c28681190a860ee474887d9094a127c77f8d4a805b0df41b181930ea20294189811923f20d4c01685b511ba195c0698959010500b60c985890b7a0efc01640a5800200f4371837d06c6064c2c285790b1213b40658007182202942da802d00a23c6c2d08743019f1314435402d85ae13b43a8802d13520b946e540a5832613540528f1a81972b9c3f28ab8814b1d0c6308faa81071854532407794ce0cfc5284069873e00a44f6405195da2b7c560898115b100b65358a5301e606b2014c2c301950006276875100a249bc95b80010d1a1a1c014400180a24adc01680010b7a1d443b587a30e1e0fcc08682fd12e60df435c84a507d6127c19881de80a300042ad97b7005a1d440f082dd123900b6016855b00025a32016d54b282e13b43a8926f256e00a63ec83a12a8d00063a887150002505caa58029256e0e8416f40298002552c3b787990a521564ab485b5282e13543b88653272e1c543a8832b005200ac6498dff209900a69cb8b5115ce2ae45328a83029a2b42000c00b00021e2416e892480030d8c00585b50e2a162427685130ea201a43b287990f0a0cac4d482e506a600a4450926f256e064c085802d01060c9c2a191b1221e104c02889ed2736029416180d5019e135422a84dd28c20f54a9f81cf01ae07e414b800116d62dec5b08b9d17465aba000c2991e9a01dc7848f5d102e000408084110c71033e93784ed0a86443c0c995c705be00e4b8685ef04ae50a452a4083a56e1d441d0832c805b1d4438a85b5001601a43cc87850052228495b810b03260cac1a98765074213b42a1832d12b246c406a805313d900a638a80690f321d44195800b05ca13b44d487850eca16d4016852d0a5205e40968a6503260cb45a8835312b24d9401480d5026a014cae3811d04ee065406787eb03ca30fc451833f1c663c2c81c8ff1022e020c162412d8ea247e4bd7812d062a070c4ac8a6482f300b4296875106561c5403487850f321d9400585b502f247e4bd7812d062a070c14f89590315070e06a83e1019d05e60c9802d0a5a1c54034879916a21d441958ae714ca05e41c5833f18c500b638a80690f321d44195835300160b9427689a90f0a1d942da926f256e064c085802d074249bc2768543065a46c4887841303d227b406a81c303172e845b98389171d00b65a88f63061a021c26a802d08c208c41b08cdf19d62e84655818b18750d8619f8c8b18c632045c0818b18590c36b338cf280d301a43b542df89da213a01ec03d15960c3455982d915c259ec16f8a5f07162c5c0d18379164a2f342bc85a312ad00f60d1930900790c360d19587007b2b2c53e821f007a2b8416f8a5f07162c5c0d1922b164a2f3457a85a318690bce16693a485bf0b7c5928a5f03460bcc1b1930900790bce1de8b3c85bf068c916922b0346316426a816f179a3cca13cc3392b19099638e81d683471d4452f8b2504f22cdc13287671142068c2c487e10b461e0c58b84ed256e0e842a041a383462ce413c8ae114be2cdc13287670eca0b7c559833f0dee22841b18b25061a0b5c8ba811b05e6206c3228aca861b068c13c8a5f166e09943b3876505be2c945e6800b162e2cdc59c84e30e062acc37b8ae115960df41c582d92cbe0d8454c94450d66109c97342df86c62b84592875114be0dec53e8bcd1596087c15d838b2ce620bc85d8717098e0cac16e880f1072138458b95c902b60ea42d1809f03520ce48908e1b061a109c57a82df08f1099613c8b3714be068c59c816f164a1d445e682650b12168c58b800b0656064c59c8a5f15660c5c3f14265a82e2bd433b842b15c224d43a88acb071615dc2bc85731106221c8ef885b115223bc99092a9156629f43058b330b5e071496992ad05ae18441e1850707a246d4b0a845304ca2a64583809f0195182e30e96d903521c5c30584c68aef2b2c570954b272e2ccc53e803d2552087c15d95b484f3297c0d18b39164a1d4459e82790aee505c57a842b179a2b2c97f8399288a15cc98e8b170af223cc195939721462accab58a7c8aef15dc59e41a3964a297c3cc8b37167a068c2bbc363077b566c56541a3a82e297c13c8b3d164a2f3452f8ae107262bd4215975911e645343a883bd0aee15cc58b84e10af21c3c4bd855b0a12552c1d081a2877b04241de842b0af2) (ReplayFast.packedGroup 6 0x1c5c1038a5100ee0df4041881f0a364f9403781a914c20e1c359912b2b4a598434384072b96075c18981e9032a0ee4184802904620f8405882a8862746cc9298fee85af081c52842c994aa0b5c1648a4c85af08bcac388dd010606b2117ca550f32074c11785251246553c0d6833905664e94166844314a65634528422f8f321c2c52a875303ae0b5c11786530d661db40d6836311420cb419c8a0114a508be385875303ae1e6419e83130f21062e0c586b3045d062e533818b14ba29540d682b309da296c001854d05ea162c52b90250b0a0b3425480828317297452a81ad05661a743a9852509de13b42788a5b0b72153417a86b114ae1a3491594172582077c1b1833114a62934166838903163ffa117ca670ea62974b0084ed14b60bd452b868d2582077c117823100f90b2615d92512749006600c82c885230064148433180320cc2026c01900990ef600c886c8747006435d40ed803203b201ac01900690b1e00c82c686f30064504436180321fba19ac01913c10c2e00c887685f7006417d4309803227b216ac01913d10b4600c94dc8137006404d42cb8032277a156c01913a105de00c89ce80fb0064168406b803201f201dc2e70a261d5425b86fb24622ebc37d857d06e61d7447090bb11ce22748478bb122e25c5c5d488bb0c9e0ab4323864111d222a417384e30e921d540bb806b0f122e1c16c92cf175a06548cc939b03d20fb4118873b00750ab63589721070e2e7c5c342958a9a4f620ccd48b0ae610ac578406b835a297c52885b504ce15f401788e1217601aca678a5480d7000c2be802f11da1ed45c282b300d645cc308973282ef297c38b86b1245a46b446e8791000616241c392f104ce05dc528819916ee2da45b58b6f0cea15f437d84e31342193c33d419983322e145c8958f06721d120ccc8d511de23b4741853d174905de5e38b8b16e25e2c5be417588661ac43a992352152179c9ea828882d7153c2e540678d2e18640ae94270d79019633c86f080c74afc8b7863a80c30c24185404f8d3213ea025c6732ead012601285ba803f42e43ba401ba87e22cc0ba401980c601840cc804906f20a544a6801b0032007c4a8839d06c224140b5930902ed007e024801f0af2250448f893500962484067890480970a544a68585003f0a544a68941123e018400c801f00ca019c3b8954b272e1a3448690c905aa24841eb84df0669012600d801902d6241414a894d0092012c1d18945077a246c482836306f2013c4a8839f032a24ec382869f249624b20bbc90d123e0184024804b00ca06b416582ad02ed0ef63cc8fc48747012c48280490ff20de41d189510f123f121d1c9051236012c02487f90b120d8c1bc8387263a23cc851887f12590de64828049009625b49038958852b247c4a08379052a254448283932eb223cc3d890a312364c344964379920a0a544a885a912590a56031806103320a54030806303320d8600d80190092012c0b5890512b21e243fc429580360064024804b02d60a521aec88d129215521a9c69b2dd90d0e2c691d8867b1e4c196c70b0f321d12193c70b0f321d020fcc0bf03f10c961568a82862f103c0d6430da03a0c3480f43158a8e3d5a186c5c120350bae56c8ae915ba0bd456f429788660a5a16fcb9f06850b264f481d6858b1a4411581de853f13142158dae852f1a440ef42918d22077c11684f484cb1c2c98280030e8d095e1408ace847b0b7411e42398d1257320fec6dd299d07e68bd894903e71a6c21484bd091507ae2d886a5017e19520f2c5912125078625f869b0f79065e33b81968387486c2bf8606832f1a7415987d683170aec33c821f032e1b0445a90a30dae062a0cbc679043e170c2e3865d2c0e20ec0c5c74d214622b42b5835c82f31a5c25f967d0a89053641788f7269505162c7888311ee08e42b740a98d3219e415d821f287e0d9c05488b30e3104e61b481650c8a0e2c47090992f2e20c43658290825b14fc27696d324dd044e85d8755003a1dcc52a8a5d026e1694bc8915d14b22eec080d16b0349024e073802509da144c3a8871f07e6156c0b8890917320f640a2861106560c741938325194e024c6338ced19ca0e64675859d119a306c82b8fed206e33a447b81f30aae477c43d8ce7081219cc37e85e481cf009408081710ea20fcc19280e703261f72073c10109da1d440128171063a0fcc0498325064e04e419589090ab6051420c861107b225cc38f85130226039c5c58b7d071a23345e28557283a18b49c48843220a07aa073c0bb0b3a0e4c95f80e729ba065c8df90571fda40dc2468e5901ae3a5c0a581f30062103498c411382021d44012817107e6024c1928cc917921b6c3374101804a04043a8832b025a2cb43a8832b156204046a88113198d04b65a88cc7191659a4626411787420fec2a04101804a040408b800b0e2a064c276875114ba0ca4a68832b165a29745588317067e04ccaf64117810204063a8832b165a0094080811716fa2e2cb2f960116e1047618b8f6a822f2cb401281010016064c18b8f6b067e2ac2080c025032614aa06ac1fd04021afa069c71d18220bea059d0a30be101a637b8371254500963a8832b004900b67c187891f55009600081930b0a1d440168767004a1e8ca4985b5007a135401c819f023a04641d08d551d6637c45548f2905d6))))) (q (q (q (ReplayFast.packedGroup 6 0x15b452e401d807629a401c88e12176421c0088a6b14a6295400e97908077014c0d6803b14a20044535808314a62954051c2d906ca03ca029c011010229540298a4d14a600ec528801114d60e3441b88ef11f65d6453240538106014c532408380220202029c0a7015215e40418a53002229ac09b803b14a2295434c877b11e6428c5cf864311ea0d940a688a9114a477c05192e704521a3c3a887110156466415282a114c61dfc02987050206320a055c7110af21a3c3b88a53002229ac09b803b14a229548518b9f0c86028c97387510156320c0d480b107c2040c362870514c655349cd92f514c1040e051803b14a2294c16c87510206075c17282e302b20cda081c01114d61d2c270807d146a06ec53040b18e2200ec3a8801114d60744886832303d20c640eb8a6311e21844a2c84f92e6502ae051868f0ea21dfc13182c32d925694191807d03ad020e0418a668153297c0088a6b0d321d4409b80a914b20b84260933681531a6425f9336814f297c0088a6b0d32294c01d8a510ea20aac52a813706ca05343bd88a911e65bac8518a57173e0b84321835314b1028e051868f0af21dc40088a6b14be29943578a630e0a1a5435a8a590b321dd447990a311ee22a443284bf0076294452982d904ee23fc481836314aa04dc51c8b9f2b02193c113822506a6219c24482c114ba361c1ee81670f51028e0088a6b14be29943578a630e0a1a5435a8a590b321dd447c87b3097e1732041c01114d61bfc01d8a5114aa294c09b80aa80ef4c3c1d091068077004401d8a4d2b0e1e8c037c37b09520d5c1a485f88077297c11a8751002229ac52a803b14ae299434c82bb2dd622cc84397390656296a01dca4d0d1a29542c28a65002229ac52980a9126e295a01cca550072295c3408a532fae15fc52e403994be29540c188b92536293453090ab0eaa294413392ca8023001403b801c800b295453280830e2e00143c4838714be00e4526807714d2064c3d2803b0f26004201dc717073a0012008c2bb035a0b3418a857922cd001603b8a69007229343418a5f002229742be875f11d2203ca68858911d61ecc2da8a5b11c245c445d864f2eca10c432381b914ae23fc481803b14c601bc0028a6114ca295415d816b2a4250dcae484c90c424daa002d293000901be37c86f314c24a4c533403b802253442da8a5b14be297403b8a690afa00e452686830ebe23848b888bb0c8e23a445481b914ae138c384803b133a298491a861114ca501452a403b802253442da8a5b0e1201dc5348039149a1a0c52f8a5d0afa1d7c474880f0b1223ac3d988e122e222ec3279765086210bc32384e30ae222940dc88ff1206040c52982d905b629443d787ab040e1ff43e480a70146074412382490bfa07dc0d9861314c9004652f807714d200e452686830e9223fc4818a590076298c037858914ba15f49fb842d0ebe1b2c36886d909d213ac47488e10ad258848b88221043a00442b9406f8076298c52c8a5f00ee29a401c8a4d0d061e5c3598a65035a086c157817914b900ee9d6803b0ea60cac2dc403b94b2297c03b8a6900722934341874914a2429c4708a5d27ee10b436a8a53043e22ac34d8a648073295403b8a69016201bc38b818914a21bec532979711c245c452f837f0d661d4cb00803b0b6a297401c8a590afa0d0c10484e1086e10d417d403bac02162403b8a6914be1d4c52d8a2d05c200ec52e41898312295c3a986b3041210dc16e81d72b6201f20c4c75305ba075c2708a5d00ee29a42bf931511c245c4b2b920082b305dc1044157887e131422685872e8d02c65298a5d14be01dc0ac8a68810701dc53487530106297c52e8a550162055c1708a53035a056650d8a6482af01dc00e80fd83260e047be40b193de020c52f807714d216d452d8a5d14ae00740dc408381060564058861100ee29a43a984ed0e2a297c52e857d01fa485c2ad8157282a21741e1818881fb297c03b8a6914ba15f4058861114b21d4c53380fd14aa0cac52882672e824c9436888e122e20d0a07ec07714d2299c37989ef14be29742be81590b1223448a687b101fa5cac96b8a61149a42ac133415994b201dc534815914ad06261a58a60816301dc53480b114ae29640acca5f0b0e1354bd940b194b201dc534923514c202c452d867f14be2974533972b11d222a4b0b8a648163144c041c5b913dd01de532875314be08bc16480b114ce1a3c03b854d14b61c54041878508ba0092041ca5f045e299c03b854d14b61c542a4818b0ea615041d08133031101de52f82c900ee1c4c3c0815914c501de52f822f03161d4c0eb808302b2298c9d6820700ee1844191960e80ef020c0ac8a63275a0e1c52f822f14ce295452880770e56235c46888a9214608c42608a570cee1af43248b9f14a508c652f822f03161d4c0ac8a63275a090c52a807701620bc452d800314ba162c81f415994be08bc533818b0162295430c87010462235c4548a4314ae0bc42c28a5b095229742718a5314a21d340ac4231a11a0b5a041ca5f045e299c2c480830982295c154823114c622a43c5408394be0b243c2822f016229542c284a902de020c012806f25824b9a154ca5f05921e142c4822f14ce130452b82310ba229642da83cb14b908c652f8893066e1722058c22f0316299c52a8753149a19e415d8a5306ce) (ReplayFast.packedGroup 6 0x193212acb2104e623ac3d98af104aa016c33396010b1245b458b425595e2095459041c58cea23849cf97d7206a2abc58c8267038a29e2133c8e1206a2c6433a97d710160aec10f82450352099a139c675273e5f5c81a8aaf163207160e28267a152099a138cb2116462b1c138871f14322c8a138c2710f6222d433a81ad0712589c0c08b1a84e319d4a668369158d099e57882558b022c5a032c25500c906063558713035a0accb2f82230c622abc1408b21107a12a41bd8207075e0ce42fc40658e2e06b411183890e9e08d41b382cd27e606041338b1b00ca5e7a133c3670cf20accb3195ea830319e4159869d0d621aac3c3878516062c6c6f2900b0c32060424295b884ab0e7458a801d02de2b1c0dbc1650cdd00160558004834f2c5c0cac773034e095447b88a904ce2bc433b84c515ba59740d68195036d099e0d3825511f61ed43b98add158e1d6401d8a7884bf16ec7ad41a7803a16743b987a10326069a0dbcb230d3200742ce81b711f61ed447c87b311e6428c3a88add04be29e434782670af21dc41b18ac710fe2c52133c59d019e173457884bf05c22c0a12fc0ab158d065659186af04aa23dc45487510d324e6c0ca861108324a7c57890f9041229e4a028adc84ab00742ce975907320e4c56042478b021f32118cb1d097e00742cd941e825b04b464892b6845f20e4055422d885e10c43d3422b8b46468a112ca6f067e2a1210ec0f30289070e3d190c082d3163c2d48a5e819b1d4c066413dac0205a42c481c3027a16d410e8cbd171e331c214857b216a00946048890827b237409e81c3044a16240b48cc3198e15342bd923a844b2d443cc8cce8387070c09e8ad511ba1e64569421d827a2b520fdcaa7047a2b1a0e1c71f11ba1e940e180d3158d070e0b482f5159105a646e813d0346333209ed60103f6070c6608a5f0eaa1d4c21f85890b6a32ec662813d043a2ce41f98ccb02d21bec16e8c5e82d32f340b4421d9952330434086f3246e446447386d1113a0874846832b18bd0876379923711d2216c340911909d61b646608ca90eaa5c542a9832b18be07bc19f899483f72b04b2b843f044a30fc26a941f087e089461f821d197a07ec5c7421d91ba1e242c0822b03f6173410e8cb884571acc5c48b8b0d365f4443088b524325bacb4580bd05564ba45af42258b02070cb0085b5198632fc26282218b9a0876be888908387070c56881111591070e5608a5f042a070c66241fb8b0242d444897d1159107d625d8d31112a1722091c6f30a9a048a0e8d08d11b2173a0ddc4d50f4a41da091c593243d04263ca8207223503a62da8a2081a705bc01240cdaa2216d4063c4ed026605c2062c255275d02be12a820280e72ac419f8b2c807710fc039806d015e00f40c9813f007502be21f806d00e600f41c386230d321d44421975911ee23cc47c88fb10ca428c3d987b5282e16141b181d1035a00740c9816f0b7a032c78b83ad07563ecc16082bf015e21fc0b1856b12322b1425f85cf0912122c20180bd19b605fa057c16f160a2ac456480e7173e26c458a864f1a5a2ca201dc84302de16f401d8f31017637c2051cacf071a2b92039c06d2f021a3c3a894170b0a0dec03983f30ab625ec35c926f05ca0b8c301924d221e0cc40bb86e10bfe077a039d41715ae0dec55f922b0b0a2c4cbc0803d097e2bb43478b230b2601cc4d89293154a2d1c15994cf0ce65c4c1a9407396462c4c5a780c507be1c2459885b7085a048c03985bf0a9219a2039d03b0e7648d41db906880db028c036875105c229ac576839f02de2b5c2d0866e80db028c219875105c21a3cbc0871103260e7c0b981bb035a00f401d92fd0b3a07441b193970eda01b40b7834d0e761cf4057810901a6033407484d3180e1c9c2dd8119094e0a442a1406d8e221d44170839f03ea06ec0c984330d1e4e5c0b780af01a6031c331833103f6117c1e783b90eee12c403982ef00d907eeb3884f3007216ec01040c788661d44170868f131e031a069c20f08d62564010825f0b7614dc27980d2818f09cc138820b142a4184169935528920f3c18440af8ea20b8434780af2a7e08b406382730956082cb8e41bb869206ea0fbcabb15d2533c56941d191e623ec85187b52c722b0446a8aa88147028c0e8958706921e8a0e8cb0115b22aac5618d1515e6566c52b410992b20084a59831c8147028c0dd8aaa81472b64580803d02122a4456180a30b1e2bca084c1d116021c443a896c308721a3c35a81b30612075c579842709da2bc43a1810883a31e8cac381d1160107a65dd8fba83a32bf437f869915862b645558743147106ee3a8958709520dec97b87a309fa125a0dcc22b2be106ce116843b03bd062e15696c2831313142c885cd216e208a0c1d42f117905e634c858f098a4cda0b5c8a910b619dc22886c1013e0aac97541599ece3d942e28f6a826f211c90c41138f324c22081c38f050102ce1c580ab0bb620ec36680b281f31e649d5401b8d32006a079c57b085613146b440eb8f321dba06fc36907120acc8fa80b186d203e2055c38b07dd02a629a82f2814f1844041d39b0359014e7ad80df1c7500e6331865b01d607ea00ec01d035a294c01d8a69007223848438011022629aa00eca53003a00ec534803911c242ec84388e9002229ac1cb8a650cea159cb4486d3083a)) (q (ReplayFast.packedGroup 6 0x4c8c186410b8eaa028cb9e88b5057608d445084290d3619dc2c4819307360b340f08755014615ec08580d31629042e2a68e0d1c1222b410f813c81d7042c3d1876b24c61a3c5a38a890c2e0aec1e180ea82171dcc00d80610f4623dc83a959f0215062607d8755014610fc061818108522b4c0c4821f044506263aa80a3087e135406181810852029c0c48223950a12a455d81ab165a065669a801c83131d3c214869b0cee10fcb9e88b5115a06ac707416ba7362ada085c76b24c61a3c53f40fb81861d54053843f01f6042c26a823b0145042e21f875501460bac0b7800081f7060456f858d15c1030e3aa80a7087e030c07d876b0f3213540518843021636b42de90728217060407d80c30ee21dac3cc87550146210c34d80a70216018447b88f310ca22a48a6941b22f64a7c1ec81ad0c2205ac0ca92412f9a1cbc594416b8ea21ae2085c193021504de214869b0cee216c43288a90ca2114490c823706a5042e06180fb0ed61e6421f84d5014e177c7d240fb887e062426a80fb0af2030c3aa818108521a6c05380a30216152409b82230b9206b4449888f1152421c3428061151205ac0c987671f5504de0c488428217062442187550146062407d8579030210a434d80a70cee088c085801b00c2033c47b885b10ca04dc228410b8eaa028c2bc810b10b64c6a085c1ad0eaa028c2bc87510cee555c1e18227168e2cc40c186110c262d3c38686af0e8e174444192411646485408583f2830719dc0c196fe844f15e4214875501461a6c6b4931a844703ec2bc8755032e028a07dcae10af2030c0c084290d36029c21f84d501f62b8c1118aed1ad20952111c79903261db4450832708de18443148ae52a1e034c56e40fb887e135406180fb0f32064c3b688a108de04fe06985b881f715e40c084290d36029c5768835158204fc10f8223044e03ec1338355178504fe3a585792d42095207dcaed085219dc56080fb043e089c133813f0299099e214867710b622a4228929f281e0d4a12ac14515bd03e688e81ac8187030c07c8835087e029c26a85bd15c241dc3b1823b9b5a41ca07cc7990d1e03e44918317274903e63cc92508187029c21f80c309aa03e2061c0c30ed21d8c343868f0ca61d540c084290d36029c33b843f09aa028c70b8e13209e095415d973d274a22d4af288ad0476397a12aca890b32091634d8a8900c223dc43288a909125ba41ec86112c8a120a075c43f088e579481040c38d1e1d5421f84d5014603ac0c08843034a15ec06181e11511069653d801b166103ae3cc819301d62284153418983261e64053843f09aa3eaa0c0cac5160e2c140c4801c829f22a404e410183263e92059c7530f260fcc484926f12f604b474882f92e95029e21f8c92813b1af4b2e80a681071dcc09f40618d3200741c997432b7a1df458a8b050d3200741c9877b0b12457451081a48037006c00e405b8d6a077a00dc393003620e412a90871836028a00dc01b07260aec1ba83ac8037006c3ac8ad48037018400d861100b649741c982bb2c0e0ebc1b183392a96141c97b40618eaa0e4c15d86990146306cb0388f706c60dc445496eb282e2aaa02dc05b048a00f202dc05b0ea20e4c00d861105760d8c1b8808305ba0ebc19c964d0e220182041c01b0c222ad43098ab70e1a020c1c98699005a2abc3be88f70cf20aec10d80b302061ab4556405b80b60272016c05b003a0e4c016915d11f61ed43ac8ad30576006c308801d072600b48ae88fb0f6a1c3c1d783390ab61d1a016c01d005a006c308814f260a06040808375048a2cd212ac699107620e43d890872f4e4a3a122c3930a75060600d8611029e4c1400e839305761a6401e8c1b11ee23ec45487b52dd6581cb928af8829f053c0168ac4829f00741c983f682032c449828b4c81675d0c88a86a8805b0074059801b0c2219e415d877307265d0c47b88fb11521ed41a9803d005a08d419c834908b60ea2059c01d00b65d0c47d87b5013b1d64569402d8e1e053a00dc67905761f6c459908700365d0c00e401b805a027433c82bb0fb622cc843801b0e6a5d648ae8707034e040456240a3807a2cea04ec67905761f6c4599087035a4be43b9808080b7016c38f82350c2202740518363016643044cc93f281471c7c11a877301461e8c9f940a38c221c7c4cc809d0c32184437f867905761a6489581a9014644c447b880f1152091410f872081671c7cb62409d846a1dcc38f879d27e61864308809d014617649cd8b4c81474e6c051405b8dfe19e415d8735005b0e4c00e40118b2e0e2c0c98f711ef21e247be4005963a00b40e28ac716422c8c56e800514f202cc0084005962e2c8456e836904aa00142be8b14805b0714591802d163e1e6458b8b1d11ba2b740d682b300b60bca016c1c5164600b4563406584da1442016cb1715ba2c7438f806514f20604141960104ce2c0c25f80110716064c96084d50059099e3a982e1003a2bc458a81898af606220e2cb17032a2c7202dcadd04ee0604221805b155d06060d68773163e09c40e28aaf06f60604a0b8af0830306b456383890cee060458d85d7053e2c520e2d65f158d016e001832d04f22b1a002cb210cea0da40e297d700b6217c47488ed0cce22a43da8b1704ce001453c4267ac021624359875305c2082458184270d3612fc1a9848b0556) (q (ReplayFast.packedGroup 6 0x2e401e87150ea608f4059403d817e00f41c08b3715c20d8c05c800301662b2c05180c32c9a184406794330359033e3a9839d020e18dc2cf95a9262251b2061cb37007a2b8452f80b91596028c59c87a50de6237435081ac817f297c05c8acb01462f340b780bf15c208541c587be817f297c58b8b250b4605bc5e680a31e56085457040b9979a2cf456580a3010202e457040b3807a07bc5598acb166e028c52f8e8311c242ec570838b177a4c82053d4170b0a22849ea409d862e2b9a039c71b05ca075a027d1530e6e0b2a017d22b0b0a0f544b787a2802f19dc05381810d3601cc0228017005e013c5ac8b3115da1bcc2bf97ad131623a40a78b4e809f1a6c33b9151165a2b7c37986ff25022b22017c69b0cee2d6c5ab8b2f0dfe5d4c47b88a90d7a18645a6809d15d5007e0d28ade802f0114039818108521a6c05380bf005e15242ad8017003e2c5c52f85ab227e5f340f588f7166a17cc0d6401f8b32160400f86c5243d005e3a484290d3619dc59e87611646164c0fa8017243e17243ea8b4f07b21b2444986110e1a49fc3288865115203e2017c0bf008a01cc0c080a7009e2cf405985890b26397459183f302e20b7401740b38ec22cf42148677002e030c59180b311d234043af40b389da19dc42d8156805f1d8433b843f157e324401780b309fe23a200bc4290d3619dc244835d10c2217c30888590f6222cc00b845112ba1d7c36083c3168e0904a2c8a8881871d8459e83df169e030c474895d005e2d1c2258abe81871c3434d867711521af43088a3e809f02fc0c084290d36029c06185ab227e5f3447b8865115212240e583d90c22013c52f8b3503d61c3493f81ac809f19dc2d58707009e44fc47b88a9039607fc214869b10ca122c06d848907b6011c42d844f11e61ec42c0801f12ba005c2a787b88187069c05f84ed030201cc0229151085219dc21f8843065e2c940ab824710b6421c474818d115d02fe0398045087e13540c080a7017e030c3d09074818701cc21f832e817f2d6c3d0857901461d2c70980cf15d502ce2c38510808b01cc0c080a7017e011421f84d50b0e0cbc83983290186297a022c045017e10fc03985870165030e2c98230817f0114053818100e610fc26a85b90b121e4c3a9869b087e13b400e8587065e142c284907507420f0c3c481bf032625e2022c0bf00e601140538b570b1210fc59c832f04422cb205fc43f09aa01140398181014e02fc33380c30cee10fc0798b4d0c32585445480eb014503ce35985890e261744051843f01d7224c2c4832f0b99030e2c4818108521a6c05386770de6030c0918581258a487c3c788e90aa2216c43288a92aae1224b0b81c729a60f22061c6b30de616240398181014e10fc19785b913165afc38a8b350ba223a205fc04500e6060405380c301d61bcc2c48181003a02fc0f988610f625eb459240eb8e92162421f8581258a218c4748a11026d030e00e80450b1201cc0c081f915d50116039977901d601cc0c080a7008a2ce43d281d315d10116289843f0186028c4978b35065e0112061c4ed0cee030c2a480f30c321c04b0a88b7113a19c439286f7061e0b7455e40f3969a5f4c59440c388521a6c28b83d901862d3496288e910ca12242c68b2881871c0406140eb887e135403981810852029c00180eb2ef203cc1188b1681e703cc2c985ad14bd03ce44f906f0a9a2cd2075c43f00e606040538b1f1672164c0dd40c38cee18640ae88512c2901ce08581810eaa029c06180eb01f6028c21f84d501e61fcc30e81010af201cc1188589030501ce3aa80a301e6187434d86f506a206a4b0b88b7113a22f43d98617078601cc00580d305ba05ea039c5790a92140c39585c906721634188807315bd04060858181014e03ac07d843f09aa03cc34d861707861d44080871524de143c2ae84e6820303ac053810b0eaa0604051843f09aa03cc3f985b9046103ce3aa80a302020bd43aa80a30b1a03cc58c80d3283d03ce3aa80a30d3603cc4498755014616342bd85cc82031d5405184290d360404593410b81f6030c0758755030210a434d80a70146042c5a18101aa9615e46b4810082172ba434d86770bc2042c45486bd2cba1844499939b0ccd042e3aa80a3087e06ac080c893216a007207dc0eb018603ec5748b5900361e8c9848a8481f703ac06181c30302030c07580fb0eaa028c080884303021d5405187f32c2e22cc84389f5164613b433b8429014e217c34d861d0faa1a8c244410190062d1a07dc5792d1903ae07d80eb0ece15e406187550302029c21f84d501460404574813f03a504065ac874b1c26033c57440fb81d61d9c0c080a7087e040426a80fb087e13540538835021503ee3aa80a30ece15e41b188a10f5a153456f858d01f641da080c0eb0ece029c21f84d50202210c085c5bd20ed033e0308599019e04dc47b41018eaa028c3b3857906c622840e987ad0a9a03ee069800481d7030c3aa818108521a6c053843f01f61354051818901d62284085810d0d1e12a43b58101025a00142a68593113e26d43c087850b2615ec21f81c11652423c2e888d6825b034c0964101887e13540538100821b03ac450875501461d440f0906d08921c5495b800b021a0bf49268225207907863aa80a30af629ea085c69b01d622843aa80a3046a0aec0858253257e) (ReplayFast.packedGroup 6 0x1400e8753069e0e0456089c5262623a447081ad101e45c41ce88bb15a201dc32782bb243a01b206fc5790b0a00f401980c90df20dbc2e988e122e242ec0c7801c81932b340d7821f003a16440b290c52ce62b8a039c0731592037c3b985850f42032206fc03d0b1e045c06f80730af229c4341914f158a00cc56686f925364254470800522e2421c8b5914323221bba08bc0df00e600f42bc8a71024606b45648ad30d06453c94e81170d3e2b1415e8004824700f40968b2d0de6048a096c6a70b1e045c09186c52eb643da091d2d711c2421c97e801c822f1bcc6cc8a2681bf16145a98585150e006c5754073807a16140398b2f0b1e2a1c10f894712961dcc2bc843f01be045c5158a25029a23cc44287b3101e428c2ba83592ad6059c36c82db00da15bc11686410f8a5d94a89824903520e04bbf92ed0f3d045e2c28073071a2baa06fc585069d01ce2bc80df00e5040e38384e3250e23843af863f0c82499a039c03d14f60dbc99988e112e20072036c03d00da2ab45588073157e2ae40818abd0cea453a081cab900da005c555941700e600ec1be40fba29e00f2036c06d154d00ce949803280db2ae40398abf156200f407d8abd1552006c1c68a6f005601cc03640fb80e62afc55880df807a1edc00e408d80c244a4beb4073956201cc0278abb15721e6455e8675007a2aa42be808d0039013e55c803d009e1c7c557854d009e000c5548aa7007a01cc0278aaf003a064c2cb838b1f0a524c7d74073803a064c55388111561013e01e804f1572005c5558ab1155a1c543a98073157a13b42c29417000e05bc95b8001022d01ce00e842d0b1a2aa409c8aa6809f2aa4027801d156201cc5558abd0afe2ae433b808d807e2a9a027cab900e62aac33b8ab1085648b42da847d0e2a144c3b9879903462aec027857b098a13b409d8ab70d2e290c45b88b5224e227442c817d1ae211341ff83b50dea0d02039cab9156248b4a888753086601cc0d1868d1552037c537808d057600740c9859121ad037e0398ab90b6a0bc2039cab9156254441c385b50ea62af400e8a21154e059403982e1035a037c554407394de231c0198ab4804710cc91a90a90bce0a243568022809f2aec3088619009e05ac0d6404f8c222afc55d8619156e1c4c35586090c3a2ad43a9827701f61a2c0f181e7246a51641e88aab002e013c0d9833100fa01ca07dcabb0c322adc3088abf0e261aac554861d156a0acc537970d01f6086c33c8abd299a23a4081801c822b0dcc1b2877115a904362dd81428217183cacc8608811b02341664107804e169a082c6990e0e492a05cc8dd019100ae2bd8178804f02e42548027005602261ce80c8804f0b74254876f24c61d443888bbf25e2022452397e523da072401389ad01930b3404e93a480571dac3b780c90172064c16e865306c6498c3a8839f0b7617742de871d03e245ac01586331f7903260c980c8817305bc05c409d835a0c5c192809c82032bec2bd8b2a81731dac329958309521d4416e80b9032600741df8f8d0742061c08a40b9820a4e940c992430ea2007405c83bf020209a415384c7149252ca082d3a503261d4400e80b9077e054c08084c70a4e1282080c3bf24860c84220805081df0c1410640998d1e0f4a035c0ef00d500a604c802881f708d422d40f98816041201cc66b007103ce3a8898e81e308fc2374041808214c202ec05d08e903b61a3844481cb12741d28039054502b610287c681430a8c6ee40798ece4ada035c445063e093c101406387460c2c23b82e128c500ce91a806307aa00cc373850d084a1ba432f80c30b0a1a24a2684330c761fb4a0a856301f201acb3880e509625474be091f08067018c06185850d120f54a269235006601e403880230c7603b42b1885d00eb0e042fc4023806601c403c80630186161434483d5289a48d485484331a8217eca2a80f1039e008c35a863b21920b3ca0a96710eae0a8c5dd81ad070a37fc13e403380c61a241ea944d246a42a407c967129c200cc8f885fb01e2008c86488a3282a54742dd84ae80670f543449235289a03e4b3894e100c6030c2c290a908660b9c0de80f3119202b403a83fd084a10643179297006612bcab984b1009e1ac473a879b22de4e940508f7d035a10140c882b1023205247a240ad87aa1a2491a944d01f259c4031806b015a0ef439f823881f3108c269806a81e71a241ea944d2ce203cc8b782d081e70f54344967129c242a40de82e700c6030c2c2944d246a10cc079807507fa109420c862f252e00cc0a395730962013c05086b11cea1e6c0d693a50a663d140c840f387aa1a24b3890a9037a513403580ad00fa125c11c40638186161434483d5289a48d4031842309a618ec035812902aa03cc1c18dff1b5503ce854923508461a241ea944d09a601ac09480f1034235040aa84fd07e60e543ab81e881e310cc3a986b10511018e061850309fa161434483d5289a48d4854967101d6282c183830505fe018c45180f10ea60e5450140f187aa030c28190a90d125134b3880eb141648d42c2830700c64f7c4514063a9c210cc64c95070c5e12c4358879b00c60d3c7be40eb80e204a439990c881871a241ea944d246a10cc23c918701e243242118c99004618ec2b195bf0252144205fc1931b4d02ce3b38538814713b41d0852e807b)))) (q (q (ReplayFast.packedGroup 6 0x674bf98f3e816b38ec06c80e11f4e1f447ce80732f8e014c7dc805728c211f4a9c94e280e701cc05a8f5b00a6036ca708e7a816b01cc185810480e704140398e7b01b63d6c6dd806281370a3403540738136014ca60809b00a6022c06b8dbb00e60b8405a4073820a026c03980528217080c05a409b820a36ec085869101360a8ca31409b820a53cc04d410b9b76041404d94f309ae124424e84d90426108c6a5847b05160e8a082cdbb1f4e038471d810502161a4c06e8293099a09741308259050e022c06b84171a2d042e06e8fa701c2538471d41059f4e038471d86930426448a06ecfa701ba39ea07ec57b08561a6410e40fb833e00f2075caf3002e2caa01fd0c52ce6190c01f40e3802a161a06fc1270a0a0de2061d77b2cd5028e215857b098a59540a240719266335c5a8405f9f0e3e242e18f8280b73e14bdd8f888043008400e40079506001c544801f00b600f402f8a770d3612fc0388a7f01460f0c30b8a8501865cec54340c394fe15f437c834b100a1844bb58482814729dc01e801f002a028c543857d0df25cc4313854924de29e2051c03d000e2a2400a922b282e1e644508a8524de1fcc53c407180be29dc01e805b000e2a2400f801507aa48d48548611014610dc06f9417018601c427290d108e5037e54383f50afa22343ea88b50a924534937971714f1030e1ea8689289a42a4a0b80a7114218aa051d23507aa1a248bb847900e7108c922405f800e2a243a9801508661ac402f868907aa028c10b405f800e2a2400e803d0ea6007c00a8a7f00e62a1c2be972b00be238430884830c3a45c4b35960f260a2a141f483ed000629e41328605291605440b08193241252c423f4073800e2a2400e805b003e48ac539819314e205bc0b2895b0cdd017e53f8a89003a00f42be972b0696239c47083c3113a45c402f879324de29e4a45816514e1017e01e875515122a14406943914f1016e00f803d0b222932003c01f02d22a0c00f8015000e2a1c1fa805b00be2a1401980fb14ed017e91a861121520f5434c86ff23ee1bcc47b88f51152227435e87252dc612e42a484f122ee11cc288817701d606f4095405b94fe00f40038a870df22a0c1fa8773003e50f42be914f2e5629e44df8a7711c21c148438a8100ea5d62003ca830d321dcc3a8868d282e0d8c0398a7f000e1b1436686f50eea2a1447b88f31152428c5388a73007a0e349ad8359035a0864327805f14ee10cc02d405f89965bfc25f84830d5e0912003c015003e2a0ca0b8073000e132c53f87550d32241c485843f01862a148fb897d0c3a4cfc9a988f70786052c20488a924de1af435f80d514f211240718df300be22242c1973e81872a0ca0b83630ea2007c00a837d00d2030a003c363000e030e53c8a7100f3041400e4073a82e1dcc00a807315024a4c54280790dee01b401793d480f32a0c0398a8125262a148fb88f5113a1bfc91a8611282e00549a987250a924f541128a7280e748d430890a907aa48ac00a85f70186327453b926f13fe29e2034c3f305fa25ea00fc01514f62cac00f8b2d019a2cc43a98069165e1a3491581a300e62c54381854d00f2029c59387f313362c14055c3c308661ac48c380a3888a11e203cc069165e48ac0668b310346007c596801514f62cac0398b150a9a505c450860315be01b437b851b2b862c9c59490a902ea1c4c3559455021501cea0b88a115be48ac005807924de0bf41ea806d0a362c9a034c0cd16621d4c00f8b2d165629ec0348b1509da1c5403988e923be08f403685f501462c9a039d0a7047a01b2034cb2b003e2cb43798a7b007a01a446887b1134e2b7a00fc01f245629ec56f807301f9007e53d8b2b002a02ac582801f0d361e4c3cc8adf007a2cbc03982bb097e0dac37d86f900da2c9c1ea90a9037a144425a8129066902ae53d8b2b00662c9c0668b310f32007456f8b2f00e61be42af88ed0f6a02ac56440cd965629ec00d8ade80eb45ac0b9407386c60dd4a0b8b2e80d347344068611246a2c9a00ac0690b0a005403980cd166100560348a7b00e62cc42c28b2f125615e456f88b906ea23a4407807500da2b2410f801516562c9c2d9815a80eb1d4c2c28497069201d2066c7a50171028e1ea90a9030a0c3a034c03d014600142c2806915aa2a1c2bc801d02ca522c44387b516a602ac57540a38b0a01a456a807316b600f40518b110b6a00740b781930b224492051c4ed0b0a01a40398b5b019a1614034807316b6028c01e40cd840e37fa051c42d15aa2a1c10f87530af20cac03682d9003a467c8d592e480d3037c0518073007a15e45388ad7158a01a456980cd000a5c5c44288eb11722b02066c70b0ea6144c0fd86fb003a03269ae8ad080d300f42c687530d0615e4379911913664b5c27086d9000a239c4758715103a1ecc0fd801d1582503419f80690a920ddc08d885d1599028e2c285790192033406f8ad30de64b5c475834f007a00742c88ad30af2028c14a8004814701cc56b87170ea6161428985b52a2213b419589a9014607ec12183830bf607341e040df8af21614066803d01be007208bc32b00d9037e10f836f0b220594862818f06be221436688eb0ba50336538801d02de05941a7838103263c32064c5790066308c0648a71003a00fc53940c9806601cc01e85850af2032406f8ad7019a) (q (ReplayFast.packedGroup 6 0x16f40634025803a015c312806d00022584040816f032600947c440d982de064c0b2866f1e2e035c2de40578326189401e80550ab6034c02b405582de01b4000800b003a00f40c98b2d15a616440b2866f1e2e16d43c48055161d035e1cf96c305c60b941564057864e1fa43cc87150ea21f3c948846f00ae108cb3f40d1871a00ec56840b5800231a2035c06b16a102be5898b4f07be2c8a056c00b0002028e1c58ad28137054c04d40a1963a2c8c0508adc807f05942c8803e812315f40b2859103ca2384b5f86cb0d9a4bbc2b8405b959a00741b1959b164d01363cc8106809746749d2400180162ba40008ae700961614048404b800201345768adf15ce0b9c2bc8699007a161456c848f01fa10ac33b80a315c6051493383c311522b74a0a804b0ab613b464883f115c900060b7804d00b600042dd405b803a00f4026805b016a36b202dc16f007a01345768adf0b1e37c479a404d95be01343cc81070af200746f8805b106222146b08be315ba1fa456d405b809a05bc6f8805b070e2b0416c956b06b629cc1b1811280b718f401287ce809b002c5744011878609d4b6e400b807a0044057800a80230044005833f003a16440c980b6809302747ad401181a60042005c011003a002c069819315be164405b400b8022007402480d3001601342c8816f01cd01360c9816f0239004600e805b015a0134002908f11b61ed41738049000615342cb870303a2131425f80d701a229c41be8dff0021035e3a881931f5e3ec43c48f8507160e3c5618ac505c206b2068c37105760ec2026c0ad003a1bdc56e854d0e061ca44678adf15821d3402640ad803a0cfc56e87030a9a1c7c02d86f705d62b7c3a680ad119e2b04026c2d9009902b6a0c872527ba2b8a02dc01d15ce2b4419f805b1655014607b875100c6552c6a1912a8093012456b804900a20d945764051803a0124576833f00a21b6c02dc36502ca01461c589888093012419f8050809300742ce8051072602b469788f90f6623d444e908f0dfe1bdc394854906c61d445fd868f022a064c0e2857909da17340b784b900920564121805a816f05bc6f88f1680a3007402880b5ae4a032a057c33f15bd02b600e859d23fd028600d8a7881371c442504097819a2cc2049cb2b003629ea048c01715b1022e1c68833264101ce5808ad9003629d2035c01715f901660c9816f0f323c5c5dd85910125015e388831b0d86237c099405595760e2c0b29321106222143e98be280a704f40d6404da2e2138c115864b0f8100e63fc801c801f00e400780dd1b76083a007c055009a3d2401c80d71b76003c3298663014239ec06d8f5b040a0b4a007c05500a608d40268f49007201cc7dc805900ae035c6dd806b1eb6036c73d808b2a120e440689523087e11a422c82c5015e3e7423e8f9501da3de41da8f3f078e003c2f18849109a1ff41f181b50bee0ba4aef8f6a80ab014c0268f49007236ec11480551cf6036c04d8f5a80ab0a6c101950880a701347a480391b76014c73d80db1eb6081404d85e880a7538401c404d80a639ec06d8f5b009a0b340298e7b01b63d6c01c804d00aa09fc7c48dd71ef236ec03986ed1e7e035c0488f6b05d208d4130824f0fea17dcbe383011f76080c3c386b6812308441694055809a014c73d80db1eb600e406b8815009a014c73d80db1eb600e40398fb901ae3cfc4d288010fee01547ca85e310e652bc11a82e7059e35f430d920a80ab3cfc4d2880910aa20043fb80531cf6036c7ad803908c6049406b8039090211f420d84631e7e014c73d80db1eb601cc02c8dbb00aa440c7ce97c707c60ecc2f783d680ab02dc2328235077617840d8404d809a3dac048827700a639ec06d8f5b0072015c06b80550d6a12047ca81db1012229c04b97e11f5d025e01c80731f721c8c07c957f1e7d01360298e7b01b63d6c01c8dbb00d6014c73d80db1eb608440488277007201cc7dc80d70ca61ad4359889b012e3e7408784811f2a01349da819b033a3cfc12c9574809b202442a84870a26013401a40978d6a035c20a409180e6035cbe38055092a105202ac0531cf6036c7ad80391b7601aa029c05300e61f44be340538072530402980390116035c6dd810b00a600e46dd866d0e59014e01c80731f72015402b80d71b76194c331849d014209dc14986b30d5e3d6ca408b4909aa225c20a810f1f2a0b0421f8faf1f3a014c4208f6b0a26146401a8ef714661442029c7230ffe0d1201cc0390a5600e40398e3b01b203847d38097015a014c6dd960f020a1c5c2488dbb093a096c7dc91a10f4a44ac03840399c7603640708fa7012e1f440298dbb016a1c2c0828491093a534412d8091051e00e436795792795041626a869102bd02d60398e3b01b203847d380970fa202b405a8f492f8e014c6dd8b49130a1a3c082877102361244b61957900764e9a08dc4d52742115c13741058d1e36ec12682a30076135205ac70d0c1902b671d80d900a6035c05640979c76036405a809701ae03847d3849101a209dc6dd865900a6198409a8f4900e6016402b87d109aa3e74be3843f08aa3e541da83c526ce212205ac053059a38ec0708fa701b2014c6dd827705160a4c143826f1e92467471d80d901c23e9c3e88f9d00a601cc7dc8dbb087e11843448f95076a02d42108faf05ee212440393b50336) (ReplayFast.packedGroup 6 0xf42898023002a00945768003009a029c5748ae30e0615349a8899b0c3a5c0c1ec83c320b22b6c44c9186804b01e4573400f807a00943b98039144a2214920800f15b2505c1b180cb0039011e0038a748087008c483801b127900d602380430a45003e0128707007a16543bc88fb0f6a00e45128885248221c43d987730a26003c2a4854b006a01063b98023002a00ee0398afa806b064c2dd8fbb003a00f43a88253006a0d8c3b2816f075a0eac78b8163007639ec020817e8077039428a400f8ee600f42ca87070326144c2dd8fbb2442003c00e84e322fe14742908faf0b9e04bc098840100761cf439c8f6b1f72080466d81211d7214147ca403b832605bc05a4039804a008c0664025804a2cc401d839d007a064c00e859700723eea01dc025166200ec011839d059900ee3c48adf004629ec9d282bb165500de0c9825e804b00942d0803d0b1601243c4879900460e7401b81930075012601180888073008c3c482cd0091009601280388077027486b403980722b5c01e857b1602505c1b1802315122bb495490bb1072581c5aa403989c600f42c580230ae2221c477802515da2a249548ad6804b00f42c5819302de3c5c3c4930a804705bc0c9804f004a16ec0118025009e07a2011c025000a00e41c38023007a013c0328bbb000200ec11a800f1e2e3ebc75c80ff0a9e152c08f87df0f9652ec71d80591072421c02d931715ad016e01e804f004a2eec00083651ef203c43b38f3680b3003c02c83651ef20eac13182ed1e7d016648c8ad129860afc19d83ae8073013c012806517760004040801d12c23e22018c9610039008e03282e71922016c347802300d61db43b8806505ce324401e804f004a2eec000803b046a020401c94170a0e542400e8059001e3ebc77b8e3b1f2a52ec01884090f9255dc0f6833b293a57b4135873b01dd01ae02780250b7601941738c9100720d8c01e803b009e1a3c3a8805b01e20a741cf406580da01bc011405b809e0094086801c8077008c032873d007601b42548503142500ee012804f177600f42a4800100e20d8c002803b00b613140ea8025009e2eec01e8b310bbe5f3a02dc025000a00f40278098807701c41b1802300ca1ce401d8afb246a026a01dc025000a013c02d84e300762bca02dc02500e200140568001004601943988739009e2eec2a4806b00b648d45808ac30d321d0c045406b804a00140568001009e2eec01e875100d6027c1d39679035901ae0358ac2815b013c383803b1601016e027805b168d027e16c874f0baa1bf451a88c111ea21c4b9c851d16020f64170927f015d026e01280050002013c5aa8b2b15f62b445a0870701a2138c125409996aa2cac15b8ad080e3008c03287310ea20b9c1fd80010ac2158c39c873d004a013c5dd803d0d1e1dc4a0b84f70a02075ca2c8071010209ec33280991f4e0f0468a8365098a2b4204cc20b2711020602780250b7501c6000804f004a0b1c2dd827a80d7013c01d4065804600940278751003a16ec04d846c809f008c3cc922b0046110c0368001007a1e642d38579009e2cac57d80c115a1013e01184430f32169c0368001007a15e408981930e160094347875100060cf40e983390b12013c0d6828307ca007405985b909463f12027d58d032e2b0a011c193009e008c0358b2c8047013c0388065013e00f401180250af6187c036800b016e0012038c02300d62bf2027c065013e00f401180250d1e1d4403884a906f6561cab88579000a02b405b854d009e2bec57980030f1a162c57786b1058611d404c807d08e20a64a49827a809f01c40328023009e03ac3588080809f00f40128071000a008c032809f095215e405b82f515a2013c0b2801c816f2cb457e8b510b16138c33b84c5222d01c603680c5000101960b78064809f002c0278023095215e41bd8703007a009416e8b2b15f616bc2c581991682220433e884b10de18440618070815b00f40118025016d01ae005861f00d9019601280650b7600f40118025016e009403280050b12008c3478751018a12a41bd9587037215e43c08785018e06b403581b3015901ae035803c818f561c3c0868f06f606e4012875105ba075c278818b0b71031601e802300da002c59681ab15fa2b4c060c42b032901ae03580fb01d6153443e84e301822c32032c03d0046009403280b785d62b9a032c01d007a00940028597016a002c03684a90af21c0c2a68065254e3c5c7d785a10a0613dc08492f6816b0074596912515a5019600e803d00460dec036806500162cb40d58afd15a610ac69a40ad80fa131a040c0230d1e0decab88751058601f41034065832600940008c67016a31942c580b680af1ac414b40238046002c311806c8047188c0368023015a0072011c02300ae2d642c2802516a2000c9158ad3010206b41418065007a064c052c0872926094a032c5850ea21154272843d00c90206036853d15d1008e02b8b5915d21d4435882e1052e2b4c0d6862300da1614a0b8023018a2d0c5a884b90ce607f202bc025163e00f4596858b15d21d4402b8b0f05c206b497c88f32146188c0fb4057804a050401e8773165a2c7c2718ae92e7e44fc2bc88f5095248ac0368ad3074e0e345a1800d2b222d2a012c057010218940368001001600740528025165a0364569402580ae02943a8802501ae))) (q (ReplayFast.packedGroup 6 0x176c78b84b9098a29c43a184b305c20a5c05e81ad043208ca008cac9007200642be96bf11d61ecc470917111d222a442d8037005a2b5c00e85910cea1ac43a9874900662b0c0058c2f098a014caaf963509c21b54274869d010a0042019c433215248d41ea9293006613443088acf09725bf201cc037005a2b5c3a980190de61bec37c8ad300da2b3438581fb15a22b240888ac3215600ca01bc02d15ae0064562803b00721b2c37d86f900da2b345688ac9008a2b0c01b93f68077006433a8ad080732b1400e801901922b2201bd0ab001100b600c8ad10cea00dc569802d158a453c564403780321bcc01c402d803200dc5678705159200b484f8ac2806f00ec566869900324a4c3148ac3260a00dc002403b80762b22016c019159215f42c78ad10eb62b4c01d8acd0d120f542f68033159e4ab4382806d0df600b201dc0190afa163c3b986f92e5626fca1e88e10e0a00148438acf00ea28aa01cc6ff159200b401e403789862b2201ac02511b900c62be803e803f007c014402f8c26290c89d895c805b163c2be89be803f00f42be801e80030004071402b80021baa014c001065d009e00095fe804b00043d2402380021e82010c0010701006e0008b2e8033000456a401780022baa00ac00116a5004e000837e801b00f412880570651002e0008586801300041a740078afa165c379854d23765afa000c0070002008c54140078002008c009800b150a001c004800d0002008c3f4801714e9001e0008023000d004e0118001002a29ba004c0010012008c53c400d807a008c0008a7b001a29cc00e8393008e00ac541400d8002008c544400180120054000800501a601542ad8799105a1f0a000c013166200f4000800d0039005600486250009004e0098001800200243a8811715b9004e00d802306fa505c010806d007a00643b9801302020052010c7730012008c050401b8ee6002401186250141006600d80010ee600240118751022e028200ac02d011e2b42006cad7001a2d52009c023012d00361b385910c8a08ba004c00d00120064009800900022aa401e851300461d443cc8ae715d20bac381854d0d1a00540538ae32e06266c0558ada8027002456f8001155200341c3803d0a26009c2bc802123522b94384802515d215340098adb0d62560a012c00115522b9c00192f080430024006801981062bb2004c021001a144c00483870326245c7dd4009801200840068387007a144c0118019032616ec00e803701762a2415d8b548033008400c800d0f32028c00e4021807a165c00e4019a44200f42a68009001a144c00c83870ea2064c00e816f2bae3ebc08c84ac8033000c568800f87160072004c00900620032004c7170a26008c00486350f3200642b2910b001a0e1c01e85130ea200740b7838b15a612842a684ac801300341c380092b06144c5dd85bb001d00660119340801f008c31a910b1f750026011863522160b340068387007a144c35986af0d6a4d0414985b71eda0fe4004802107ce2c145898b0d02c21802006c023001a2b7c00780931661003e0068adf004629ec007803d0a262cac00182bb00321e64596854d0076402200cc513001a2cac001803d001e008c054905b0dbe15343858b2c801b003c2898025007200343cc802f006a0064568801d02de06da00cc799007a008c00180410892005415d801903263d4200cc603282e1a340118751059a18d4359910b010e0a14ae88f6d09361e040ee802900fa00641be4041804600ec80482bb008d00ee011863522163e1201ac025007200343cc802f001e00f4289802314ea2bec57e82bb000615348048635233a442c0528ac30ece0d9c820402f807a162c920857b22e2223c017928d16a100be088803c801b00f4006802f24822214512811116a900be011803a801b009401e858b005e1c1c3bc88fb0f6a505c1b183ad004600bc01e800d282e0d8c2718a25087e009438380390b161de40208043000e006c2a5854f11f61ed447990a310e200d40078513013a0ae415a87bb104e1a343d1871f007a1d441d580490b6e41747c485c722de03d4658404988661ad40ef8ad104320b7a006c02f0e0e00e401e858b0ef223ec3da84e3144a21c401a87b3087e1e8c012800f0a26008c28e83d9000e006ca0b804306c6147c024809d05720ad42e78401099e11f400685b71692415c39c872e809320fc3bc402f8072009401e858b001e144c0118b5515120aec0248b550d1a1e8c0118751002a505c025900b201216dc3988739005e40345a38613169e1ab4b2280f306fa124c1f693af203213e416180188097505c01180150d1a00f43a882cd0c6a442c025805f0b6e1ad418195f88097008c1669417002a2d5434687512ba23db4028806301ee01ec04a84330d6a2d1c02e8879169e119c014837d079a456430981dd05aa2e5406f90588093008c544802516aa0aec34680390f4600f42c5800f0a261d442a48015282e00dc166863522160a1404385b70932126c24984db2ba200a462781dd06fa049c1b04039a45600e4011803b004a00e4007803d004649044428a2516aa2a2426282bb0096415201cc023017100960078039007a144c573802515b20bac9208885144a18f45764039804629cc10f8ac0804b0094418941706c62b04845801c804b5c9456088710d1a2b9c0008aa9001e) (q (ReplayFast.packedGroup 4 0x2e0008007003a009c9854001807a007c33a8001000e0da40058013001a0da42be8e71071a018400888f28027002c003867506d200a4006c08d166200c400e400b8ea619d4000800706d2002c00e838b00620064493892b035a08a4359820905c200342138b050d3612fc008883b10c2224445a83ab075a12242e7888d01aa0b041ec84030e46052c3089319165a59140b640118f62264c81a806d21562c9a005c00706d2002c0148753000e00740c9801107163edcbba8013004a165c0348004803f0074003836900622caa00cc369016220ec37240018042001c1b48001003e00460c98f76800f00f45688ac9002200bc5698037005a2b5c00e80190cea00e42be96bf11d200cc0038004806722a445286b10b6a03a4567870100cd00be5698037005a2b5c00c843315922b0c01482f5098a00144c580e9159d004601b802d15ae007400c8011159a2b242be85912e5623848b88033084e10cc45d856f15860014270802f0f260764567403395822b2400c857d00222b34b9588e122e200dc0168ad711d2204c47587b3006616d400288bb0c9e00742c884e3185e1c2c3588753032600ec0d68209000200240108f76807722a433a82b3071e565c12b4033806e00b456b801d1592164400c857d02de00e435887532e420e1c56081930b9a) (ReplayFast.packedGroup 3 0x1cba000c1958001007a002c0368007003a00341b6800e800300540008ae680070014005800315da005c289800715be0ccc57396b500fe23cc56c87b12a8201b400490ab15c65cac01e40098006002c56f8aed15ce5ad447987b1214623dc34c85130666005c0038009004229cc08180bf2dbe25a2001c00b15ce00f40058017003a001c001806d0056003eaa088e122e242ec0c78ade80070044007851300061d4c1ce964d00ee033c0104011806a003e00e800b002e001c0d6809115bd003600b800b8016008c000801b007a00742c88007001e000400d800b003a064c0b2816f12c5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37398 : (runProg 6 (evenMask 217) (s37398,get4 s37398 0) p37398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h79 h91 h93 h96 h106 h109 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37398 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7648,(R u1 Z5 1)⟩,⟨(R u4 Z990 4),Z4598,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R (R Z5119 u96 96) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6614,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z176 1),Z3737,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z4763 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1984,(R Z5369 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2761 53),Z6956,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3974 u14 14) u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R (R Z4848 u14 14) u78 78),Z1325,Z1325⟩,⟨(R u106 Z2173 106),(R Z5642 u96 96),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3001 57),Z7251,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z721,(R Z4198 u93 93),Z721,Z721⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R Z4948 u79 79) u120 120),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨Z2362,Z6094,Z2362,Z2362⟩,⟨Z3243,(R Z7454 u16 16),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,(R Z7677 u64 64),(R u65 Z28 65)⟩,⟨(R u53 Z1033 53),(R Z4666 u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1862 68),(R Z5177 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2679,(R Z6698 u64 64),Z2679,Z2679⟩⟩,⟨⟨(R Z249 u14 14),Z3784,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1177,(R (R Z4781 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2016,Z5416,Z2016,Z2016⟩,⟨(R u53 Z2818 53),(R Z7053 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4004 u14 14) u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1377 91),(R (R Z4874 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2213,Z5693,Z2213,Z2213⟩,⟨Z3066,Z7340,Z3066,Z3066⟩⟩,⟨⟨(R u65 Z843 65),(R Z4262 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1607,(R (R (R Z4987 u79 79) u96 96) u120 120),Z1607,Z1607⟩,⟨Z2413,(R Z6298 u16 16),Z2413,Z2413⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7473 u16 16) u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3620,Z7736,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,Z4706,Z1090,Z1090⟩,⟨Z1928,Z5247,Z1928,Z1928⟩,⟨(R u53 Z2724 53),Z6794,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z302,Z3833,Z302,Z302⟩,⟨Z1202,(R (R (R (R Z4813 u14 14) u78 78) u93 93) u96 96),Z1202,Z1202⟩,⟨Z2040,(R (R Z5552 u93 93) u112 112),Z2040,Z2040⟩,⟨(R Z2883 u64 64),Z7089,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4036 u14 14) u78 78) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1415 u27 27),(R (R (R Z4890 u14 14) u78 78) u120 120),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2238,(R Z5795 u109 109),Z2238,Z2238⟩,⟨(R Z3099 u122 122),(R Z7409 u16 16),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z903,(R Z4422 u96 96),Z903,Z903⟩,⟨Z1706,(R Z5028 u79 79),Z1706,Z1706⟩,⟨Z2455,(R (R Z6348 u16 16) u64 64),Z2455,Z2455⟩,⟨Z3357,Z7502,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R Z7807 u64 64),(R u68 Z160 68)⟩,⟨Z1118,(R (R (R Z4745 u14 14) u78 78) u79 79),Z1118,Z1118⟩,⟨Z1962,(R Z5334 u93 93),Z1962,Z1962⟩,⟨(R u117 Z2744 117),(R Z6880 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3873,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R (R (R (R Z4831 u14 14) u78 78) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R Z5607 u96 96),Z2083,Z2083⟩,⟨(R u121 Z2937 121),(R Z7172 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4114 u79 79),Z599,Z599⟩,⟨Z1473,(R (R Z4908 u79 79) u96 96),Z1473,Z1473⟩,⟨(R u106 Z2282 106),Z5860,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3183,(R Z7434 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z950,Z4490,Z950,Z950⟩,⟨Z1787,(R Z5066 u112 112),Z1787,Z1787⟩,⟨Z2560,Z6450,Z2560,Z2560⟩,⟨Z3418,Z7567,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,Z7655,(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),Z4614,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R Z5126 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2661,Z6653,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z186 1),Z3746,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R (R Z4767 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1998,(R Z5391 u109 109),Z1998,Z1998⟩,⟨(R u117 Z2785 117),Z6972,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3978 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u122 122),(R (R Z4853 u14 14) u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z5648 u96 96) u120 120),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z3013 57),(R Z7295 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z725,Z4210,Z725,Z725⟩,⟨Z1555,(R (R Z4968 u79 79) u93 93),Z1555,Z1555⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3247,(R Z7458 u16 16),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7683,(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),Z4676,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),(R Z5188 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,(R Z6733 u16 16),Z2694,Z2694⟩⟩,⟨⟨(R Z254 u14 14),Z3800,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1181,(R (R (R Z4786 u14 14) u78 78) u96 96),Z1181,Z1181⟩,⟨Z2022,(R (R (R Z5514 u93 93) u96 96) u112 112),Z2022,Z2022⟩,⟨(R u53 Z2822 53),(R Z7071 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z482 106),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1384 91),(R (R (R Z4878 u14 14) u78 78) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2220,Z5701,Z2220,Z2220⟩,⟨(R Z3075 u64 64),Z7356,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R Z4286 u112 112),Z864,Z864⟩,⟨(R Z1628 u64 64),(R Z4991 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2417,(R Z6310 u16 16),Z2417,Z2417⟩,⟨Z3319,(R Z7477 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3639,Z7755,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,Z4722,Z1101,Z1101⟩,⟨Z1939,Z5265,Z1939,Z1939⟩,⟨(R u53 Z2729 53),Z6821,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z317,Z3840,Z317,Z317⟩,⟨Z1211,(R (R (R (R Z4818 u14 14) u78 78) u93 93) u109 109),Z1211,Z1211⟩,⟨Z2047,(R (R Z5565 u93 93) u109 109),Z2047,Z2047⟩,⟨(R u57 Z2916 57),Z7112,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4042 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1424 91),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2242,Z5808,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7420 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z913,(R Z4450 u96 96),Z913,Z913⟩,⟨(R Z1736 u42 42),(R (R Z5035 u79 79) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2475 u64 64),Z6362,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3375,Z7509,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3689,Z7830,(R u68 Z164 68)⟩,⟨Z1122,(R (R (R Z4749 u14 14) u78 78) u79 79),Z1122,Z1122⟩,⟨Z1966,(R (R Z5345 u96 96) u112 112),Z1966,Z1966⟩,⟨(R u117 Z2749 117),(R Z6902 u16 16),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1299,(R (R (R Z4835 u14 14) u78 78) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2100 57),(R (R Z5627 u96 96) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),(R Z7192 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4126,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1504,(R (R Z4923 u79 79) u93 93),Z1504,Z1504⟩,⟨Z2302,Z5958,Z2302,Z2302⟩,⟨Z3204,(R Z7440 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u91 Z961 91),Z4506,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1797,Z5072,Z1797,Z1797⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3425,(R Z7587 u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,Z7661,(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z4630 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z5136,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z6666,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3759,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R (R Z4772 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2007,(R Z5397 u112 112),Z2007,Z2007⟩,⟨(R u117 Z2789 117),Z6986,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3984 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u122 122),(R (R Z4857 u14 14) u78 78),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5662,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7301 u16 16),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4226 u112 112),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1562,(R (R Z4977 u79 79) u93 93),Z1562,Z1562⟩,⟨Z2405,Z6178,Z2405,Z2405⟩,⟨Z3259,(R Z7462 u16 16),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,Z7694,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4686,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1891 53),(R Z5229 u93 93),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2707,(R Z6782 u16 16),Z2707,Z2707⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1189,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1189,Z1189⟩,⟨Z2026,(R Z5521 u93 93),Z2026,Z2026⟩,⟨(R u117 Z2846 117),(R Z7075 u16 16),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z506,(R (R (R Z4022 u14 14) u78 78) u112 112),Z506,Z506⟩,⟨(R u91 Z1390 91),(R (R (R Z4882 u14 14) u78 78) u109 109),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2224,Z5724,Z2224,Z2224⟩,⟨Z3084,Z7367,Z3084,Z3084⟩⟩,⟨⟨Z887,Z4302,Z887,Z887⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z4999 u79 79),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2421,(R Z6322 u16 16),Z2421,Z2421⟩,⟨Z3331,(R (R Z7482 u16 16) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3647,Z7783,(R u4 Z149 4)⟩,⟨Z1107,(R (R (R Z4735 u14 14) u78 78) u79 79),Z1107,Z1107⟩,⟨Z1948,(R (R Z5294 u112 112) u120 120),Z1948,Z1948⟩,⟨(R u53 Z2736 53),(R Z6828 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R (R Z4822 u14 14) u78 78) u93 93) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2056,(R Z5587 u96 96),Z2056,Z2056⟩,⟨(R u57 Z2921 57),Z7122,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4048 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1436,(R (R (R Z4898 u14 14) u78 78) u120 120),Z1436,Z1436⟩,⟨Z2259,(R (R Z5834 u109 109) u120 120),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7425 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z917,(R Z4465 u96 96),Z917,Z917⟩,⟨(R u106 Z1746 106),(R Z5044 u79 79),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6394,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3382,Z7520,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3722,(R Z7836 u64 64),(R u68 Z168 68)⟩,⟨Z1126,(R (R (R Z4754 u14 14) u78 78) u93 93),Z1126,Z1126⟩,⟨Z1971,Z5352,Z1971,Z1971⟩,⟨Z2753,(R Z6936 u16 16),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3881,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R (R Z4840 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5633 u96 96) u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7196 u16 16),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),Z4154,(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1511,(R (R Z4929 u79 79) u109 109),Z1511,Z1511⟩,⟨Z2318,Z5986,Z2318,Z2318⟩,⟨(R Z3209 u122 122),(R Z7444 u16 16),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4526 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5077,Z1808,Z1808⟩,⟨Z2609,(R Z6490 u64 64),Z2609,Z2609⟩,⟨Z3460,Z7634,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨Z1023,(R Z4648 u109 109),Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5164,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2671,Z6677,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z218 65),Z3775,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,(R (R (R Z4777 u14 14) u78 78) u112 112),Z1172,Z1172⟩,⟨Z2011,(R Z5402 u112 112),Z2011,Z2011⟩,⟨(R u53 Z2808 53),(R Z7021 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z436,(R (R (R Z3995 u14 14) u78 78) u93 93),Z436,Z436⟩,⟨(R u91 Z1372 91),(R (R Z4870 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2198,(R Z5676 u120 120),Z2198,Z2198⟩,⟨(R u121 Z3039 121),(R Z7305 u16 16),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4242,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1569,(R (R (R Z4983 u79 79) u96 96) u109 109),Z1569,Z1569⟩,⟨Z2409,Z6210,Z2409,Z2409⟩,⟨Z3291,(R (R Z7467 u16 16) u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3614,Z7703,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,(R Z4695 u120 120),Z1082,Z1082⟩,⟨(R u117 Z1909 117),(R (R Z5240 u96 96) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,(R Z6789 u16 16),Z2716,Z2716⟩⟩,⟨⟨(R Z279 u78 78),Z3829,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1196,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1196,Z1196⟩,⟨Z2030,(R (R Z5534 u93 93) u109 109),Z2030,Z2030⟩,⟨Z2875,(R Z7079 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4028 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,(R (R (R Z4886 u14 14) u78 78) u112 112),Z1394,Z1394⟩,⟨Z2232,(R Z5737 u112 112),Z2232,Z2232⟩,⟨Z3095,(R Z7400 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z895,(R Z4398 u93 93),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5011 u79 79),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6338 u16 16),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3351,(R Z7486 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3672,Z7789,(R u4 Z154 4)⟩,⟨Z1114,(R (R (R Z4740 u14 14) u78 78) u79 79),Z1114,Z1114⟩,⟨Z1954,(R Z5309 u120 120),Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6853,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3863,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z4826 u14 14) u78 78) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),(R (R Z5594 u96 96) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2928 57),Z7135,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4090 u79 79) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R (R Z4902 u14 14) u78 78),Z1469,Z1469⟩,⟨(R u106 Z2270 106),(R (R Z5843 u112 112) u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3179 u64 64),(R Z7430 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4481 u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,Z5061,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3412,(R Z7530 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3729,(R Z7842 u64 64),(R u68 Z172 68)⟩,⟨Z1131,(R (R Z4759 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1975,Z5358,Z1975,Z1975⟩,⟨(R u53 Z2757 53),(R Z6942 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3885,Z384,Z384⟩,⟨Z1317,(R (R Z4844 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u106 Z2164 106),(R Z5638 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2951 57),(R Z7200 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z717,Z4166,Z717,Z717⟩,⟨(R Z1521 u14 14),(R (R Z4938 u79 79) u93 93),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2348,Z6014,Z2348,Z2348⟩,⟨(R Z3234 u64 64),(R Z7450 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),Z4542,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z5087,Z1816,Z1816⟩,⟨Z2623,Z6562,Z2623,Z2623⟩,⟨Z3491,(R Z7642 u64 64),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7649,(R u1 Z8 1)⟩,⟨(R u68 Z999 68),Z4602,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R (R Z5120 u96 96) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2658,(R Z6626 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z180 1),Z3738,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1153,Z1153⟩,⟨Z1986,Z5371,Z1986,Z1986⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z3975 u14 14) u78 78) u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1326,(R (R Z4850 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u106 Z2175 106),(R (R Z5643 u96 96) u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3002 57),Z7272,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z722,(R Z4202 u96 96),Z722,Z722⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z4950 u79 79),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z6110 u16 16),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3244,(R Z7455 u16 16),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3583,Z7678,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R Z4670 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R Z5179 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R Z6708 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R Z250 u14 14),Z3787,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1178,(R (R Z4782 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2018,(R (R Z5509 u93 93) u96 96),Z2018,Z2018⟩,⟨(R u53 Z2819 53),Z7056,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4008 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1378 91),(R (R Z4875 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2215,Z5695,Z2215,Z2215⟩,⟨Z3072,(R Z7342 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z845 65),Z4266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1608,(R (R Z4988 u79 79) u96 96),Z1608,Z1608⟩,⟨Z2414,(R Z6302 u16 16),Z2414,Z2414⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7474 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,Z7748,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨Z1931,(R Z5251 u112 112),Z1931,Z1931⟩,⟨(R u53 Z2725 53),Z6800,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z303,Z3835,Z303,Z303⟩,⟨Z1203,(R (R (R Z4814 u14 14) u78 78) u93 93),Z1203,Z1203⟩,⟨Z2042,(R (R Z5555 u93 93) u120 120),Z2042,Z2042⟩,⟨(R Z2885 u64 64),Z7092,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4038 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1418 u27 27),(R (R Z4891 u14 14) u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2239,(R Z5797 u112 112),Z2239,Z2239⟩,⟨(R Z3100 u122 122),(R (R Z7410 u16 16) u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z905,(R Z4434 u96 96),Z905,Z905⟩,⟨Z1712,(R (R (R Z5029 u79 79) u109 109) u112 112),Z1712,Z1712⟩,⟨Z2456,Z6350,Z2456,Z2456⟩,⟨Z3359,Z7504,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R Z7814 u64 64),(R u68 Z161 68)⟩,⟨Z1119,(R (R (R Z4746 u14 14) u78 78) u79 79),Z1119,Z1119⟩,⟨Z1963,(R (R Z5336 u93 93) u120 120),Z1963,Z1963⟩,⟨(R u117 Z2745 117),(R Z6886 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4832 u14 14) u78 78) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2095 57),(R (R Z5618 u96 96) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z7173 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z612,(R Z4118 u79 79),Z612,Z612⟩,⟨Z1500,(R Z4919 u79 79),Z1500,Z1500⟩,⟨(R u106 Z2284 106),Z5861,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3198,(R Z7435 u16 16),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z952 91),Z4494,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,Z5067,Z1788,Z1788⟩,⟨Z2576,Z6454,Z2576,Z2576⟩,⟨Z3420,Z7576,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3527,Z7657,(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R Z4622 u109 109) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z5129,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2662,Z6654,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z202 65),Z3754,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z4768 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2001,(R (R Z5393 u109 109) u120 120),Z2001,Z2001⟩,⟨(R u117 Z2786 117),Z6976,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3979 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u122 122),(R (R Z4854 u14 14) u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5656 u112 112),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u121 Z3026 121),(R Z7296 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z729 u16 16),Z4211,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1556,(R (R (R Z4971 u79 79) u93 93) u109 109),Z1556,Z1556⟩,⟨Z2402,Z6162,Z2402,Z2402⟩,⟨Z3256,(R Z7459 u16 16),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,(R Z7684 u64 64),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R Z4678 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R Z5189 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2696,Z6740,Z2696,Z2696⟩⟩,⟨⟨Z257,Z3801,Z257,Z257⟩,⟨Z1182,(R (R Z4787 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2023,(R (R (R Z5517 u93 93) u96 96) u120 120),Z2023,Z2023⟩,⟨(R u117 Z2843 117),(R Z7072 u16 16),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4019 u14 14) u78 78) u109 109),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1386 91),(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2221,(R Z5704 u120 120),Z2221,Z2221⟩,⟨(R Z3077 u64 64),Z7359,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z873,Z4290,Z873,Z873⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4995 u79 79) u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2418,(R Z6312 u16 16),Z2418,Z2418⟩,⟨Z3321,(R (R Z7478 u16 16) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3641,Z7756,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,Z4730,Z1103,Z1103⟩,⟨Z1942,(R Z5277 u109 109),Z1942,Z1942⟩,⟨(R u53 Z2731 53),Z6823,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z323,Z3841,Z323,Z323⟩,⟨(R Z1229 u96 96),(R (R (R (R Z4819 u14 14) u78 78) u93 93) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2050,(R (R (R Z5568 u93 93) u112 112) u120 120),Z2050,Z2050⟩,⟨(R u57 Z2917 57),Z7114,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4043 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1429 91),(R (R Z4895 u14 14) u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2247,(R (R Z5822 u109 109) u112 112),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7422 u16 16) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z914,(R (R Z4454 u96 96) u120 120),Z914,Z914⟩,⟨(R Z1738 u42 42),(R (R (R Z5038 u79 79) u112 112) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6374,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3376,Z7510,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R Z7831 u64 64),(R u68 Z165 68)⟩,⟨Z1123,(R (R (R Z4750 u14 14) u78 78) u79 79),Z1123,Z1123⟩,⟨Z1968,(R (R Z5348 u96 96) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2750 117),(R Z6917 u16 16),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1300,(R (R (R Z4836 u14 14) u78 78) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2102 57),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2942 121),(R Z7193 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4134 u93 93),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1505,(R (R Z4924 u79 79) u96 96),Z1505,Z1505⟩,⟨Z2304,(R Z5970 u16 16),Z2304,Z2304⟩,⟨(R Z3205 u122 122),(R Z7441 u16 16),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z966,Z4510,Z966,Z966⟩,⟨Z1802,(R Z5074 u93 93),Z1802,Z1802⟩,⟨Z2602,Z6478,Z2602,Z2602⟩,⟨Z3427,Z7594,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7663,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R (R Z4634 u109 109) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5137,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2667,(R Z6669 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3761,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1165,(R (R Z4773 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2008,(R Z5398 u112 112),Z2008,Z2008⟩,⟨(R Z2805 u120 120),Z6995,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3986 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1368 91),(R (R Z4858 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,(R Z5672 u109 109),Z2189,Z2189⟩,⟨(R u121 Z3036 121),(R Z7302 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4230,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1563,(R (R Z4979 u79 79) u96 96),Z1563,Z1563⟩,⟨Z2406,Z6182,Z2406,Z2406⟩,⟨Z3260,(R Z7464 u16 16),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,Z7695,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u93 93),Z4690,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u117 Z1900 117),(R (R Z5231 u93 93) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2713 u120 120),(R Z6784 u16 16),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3826,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1191,(R (R (R Z4792 u14 14) u78 78) u112 112),Z1191,Z1191⟩,⟨Z2027,(R (R Z5524 u93 93) u109 109),Z2027,Z2027⟩,⟨(R u117 Z2847 117),(R Z7076 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4023 u14 14) u78 78) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1391 91),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2225,(R (R Z5725 u109 109) u112 112),Z2225,Z2225⟩,⟨Z3085,(R Z7387 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z888,Z4306,Z888,Z888⟩,⟨Z1659,(R (R Z5004 u79 79) u109 109),Z1659,Z1659⟩,⟨Z2425,(R Z6326 u16 16),Z2425,Z2425⟩,⟨Z3337,(R Z7483 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3649,Z7784,(R u4 Z151 4)⟩,⟨Z1108,(R (R (R (R Z4737 u14 14) u78 78) u79 79) u93 93),Z1108,Z1108⟩,⟨Z1949,(R Z5297 u112 112),Z1949,Z1949⟩,⟨(R u117 Z2737 117),Z6833,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3860,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R (R Z4823 u14 14) u78 78) u93 93),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2060,(R (R Z5591 u96 96) u112 112),Z2060,Z2060⟩,⟨(R u57 Z2922 57),Z7126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4054 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),(R (R (R Z4899 u14 14) u78 78) u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2264 u42 42),(R Z5838 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7426 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z924,(R Z4466 u96 96),Z924,Z924⟩,⟨(R u106 Z1749 106),(R Z5045 u79 79),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2507,(R Z6398 u64 64),Z2507,Z2507⟩,⟨Z3384,Z7525,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3725,Z7837,(R u68 Z169 68)⟩,⟨Z1127,(R (R (R Z4755 u14 14) u78 78) u96 96),Z1127,Z1127⟩,⟨Z1972,(R Z5355 u109 109),Z1972,Z1972⟩,⟨(R u53 Z2754 53),(R Z6937 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R (R Z4841 u14 14) u78 78) u109 109),Z1311,Z1311⟩,⟨(R u121 Z2123 121),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),(R Z7197 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4158 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z1513,(R (R Z4933 u79 79) u120 120),Z1513,Z1513⟩,⟨Z2319,Z5990,Z2319,Z2319⟩,⟨Z3211,(R Z7447 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z978 4),Z4530,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z5079,Z1813,Z1813⟩,⟨(R Z2610 u122 122),Z6494,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3462,Z7639,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,Z7673,(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z4650 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1857 68),(R Z5167 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2675,Z6682,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z3776,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1174,(R (R Z4778 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2012,Z5407,Z2012,Z2012⟩,⟨(R u53 Z2809 53),(R Z7026 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z440,(R (R (R Z3996 u14 14) u78 78) u93 93),Z440,Z440⟩,⟨(R u91 Z1373 91),(R (R Z4871 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2207,Z5679,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7306 u16 16) u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z811,Z4246,Z811,Z811⟩,⟨Z1573,(R (R (R Z4984 u79 79) u96 96) u112 112),Z1573,Z1573⟩,⟨Z2410,Z6226,Z2410,Z2410⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7468 u16 16),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3615,Z7715,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1084,Z4698,Z1084,Z1084⟩,⟨(R u117 Z1913 117),(R (R Z5243 u96 96) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2717 u120 120),(R Z6790 u16 16),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3830,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1197,(R (R Z4796 u14 14) u78 78),Z1197,Z1197⟩,⟨Z2032,(R (R Z5535 u93 93) u112 112),Z2032,Z2032⟩,⟨Z2878,(R Z7080 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4032 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1405,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1405,Z1405⟩,⟨Z2233,Z5746,Z2233,Z2233⟩,⟨Z3096,(R Z7401 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z897,(R (R Z4406 u93 93) u120 120),Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R Z5021 u79 79) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z6340 u16 16),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3352,(R (R Z7487 u16 16) u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,(R Z7790 u64 64),(R u4 Z156 4)⟩,⟨Z1115,(R (R (R Z4742 u14 14) u78 78) u79 79),Z1115,Z1115⟩,⟨Z1957,(R (R Z5327 u93 93) u96 96),Z1957,Z1957⟩,⟨(R u117 Z2741 117),Z6860,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3864,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z4827 u14 14) u78 78) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5596 u96 96),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 Z2929 57),(R Z7136 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4092 u79 79) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R (R Z4903 u14 14) u78 78),Z1470,Z1470⟩,⟨(R u106 Z2271 106),(R Z5846 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3180 u64 64),(R Z7431 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4482 u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1770,Z5062,Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6426,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3413,Z7536,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3730,Z7849,(R u68 Z173 68)⟩,⟨Z1132,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1132,Z1132⟩,⟨Z1976,(R Z5359 u120 120),Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R Z6943 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨Z1319,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1319,Z1319⟩,⟨(R u106 Z2166 106),(R (R Z5639 u96 96) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2953 57),(R (R Z7201 u16 16) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,(R Z4174 u120 120),Z718,Z718⟩,⟨Z1544,(R (R Z4939 u79 79) u96 96),Z1544,Z1544⟩,⟨Z2350,(R Z6026 u64 64),Z2350,Z2350⟩,⟨(R Z3235 u64 64),(R Z7451 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4590 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R (R Z5102 u93 93) u96 96),Z1817,Z1817⟩,⟨Z2634,Z6577,Z2634,Z2634⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,Z7650,(R u1 Z11 1)⟩,⟨(R u68 Z1002 68),(R Z4606 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R (R Z5123 u96 96) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2659,Z6646,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z181 1),Z3739,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1157,(R (R Z4765 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1988,Z5372,Z1988,Z1988⟩,⟨(R u53 Z2763 53),Z6968,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1328,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2177 106),(R Z5644 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3010 57),Z7279,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z723,Z4206,Z723,Z723⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z4966 u79 79) u93 93) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6114,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3245,(R Z7456 u16 16),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7679,(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R Z4672 u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1864 68),Z5182,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2690,(R Z6710 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z251,Z3789,Z251,Z251⟩,⟨Z1179,(R (R Z4783 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2020,(R (R Z5512 u93 93) u96 96),Z2020,Z2020⟩,⟨(R u53 Z2820 53),(R Z7068 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z4014 u14 14) u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2216,Z5697,Z2216,Z2216⟩,⟨(R Z3073 u64 64),Z7347,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4278,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1611,(R (R Z4989 u79 79) u96 96),Z1611,Z1611⟩,⟨Z2415,(R Z6306 u16 16),Z2415,Z2415⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7475 u16 16),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,Z7750,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R Z4714 u120 120),Z1098,Z1098⟩,⟨Z1935,Z5259,Z1935,Z1935⟩,⟨(R u53 Z2726 53),Z6803,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z304,Z3837,Z304,Z304⟩,⟨Z1205,(R (R (R Z4815 u14 14) u78 78) u93 93),Z1205,Z1205⟩,⟨Z2044,(R (R (R Z5559 u93 93) u109 109) u112 112),Z2044,Z2044⟩,⟨(R u57 Z2914 57),(R Z7106 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4040 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1419 u27 27),(R (R Z4892 u14 14) u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2240,(R Z5801 u112 112),Z2240,Z2240⟩,⟨(R Z3101 u122 122),(R Z7411 u16 16),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z908,(R (R Z4442 u96 96) u112 112),Z908,Z908⟩,⟨(R Z1734 u42 42),(R (R Z5031 u79 79) u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2459,Z6354,Z2459,Z2459⟩,⟨Z3372,Z7506,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R Z7816 u64 64),(R u68 Z162 68)⟩,⟨Z1120,(R (R (R (R Z4747 u14 14) u78 78) u79 79) u120 120),Z1120,Z1120⟩,⟨Z1964,(R Z5343 u96 96),Z1964,Z1964⟩,⟨(R u117 Z2747 117),Z6889,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z4833 u14 14) u78 78) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2097 57),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2939 121),(R Z7190 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z615,(R Z4120 u79 79),Z615,Z615⟩,⟨Z1501,(R Z4920 u79 79),Z1501,Z1501⟩,⟨(R Z2293 u112 112),Z5866,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3199,(R Z7438 u16 16),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z954 91),(R Z4498 u120 120),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5070,Z1789,Z1789⟩,⟨Z2581,Z6457,Z2581,Z2581⟩,⟨Z3422,(R Z7577 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,Z7658,(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R Z4626 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z5130 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2663,Z6655,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z3756,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1162,(R (R (R Z4770 u14 14) u78 78) u93 93),Z1162,Z1162⟩,⟨Z2004,(R Z5395 u109 109),Z2004,Z2004⟩,⟨(R u117 Z2787 117),Z6980,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3980 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1338 u122 122),(R (R (R Z4855 u14 14) u78 78) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5657,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z3027 121),(R Z7297 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z730 u16 16),Z4212,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1557,(R (R (R Z4972 u79 79) u93 93) u112 112),Z1557,Z1557⟩,⟨Z2403,(R Z6166 u64 64),Z2403,Z2403⟩,⟨Z3257,(R (R Z7460 u16 16) u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7686 u64 64),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R Z4679 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),(R Z5204 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2701,(R Z6749 u16 16),Z2701,Z2701⟩⟩,⟨⟨Z258,Z3803,Z258,Z258⟩,⟨Z1184,(R (R Z4788 u14 14) u78 78),Z1184,Z1184⟩,⟨Z2024,(R (R Z5519 u93 93) u96 96),Z2024,Z2024⟩,⟨(R u117 Z2844 117),(R Z7073 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z493,(R (R (R Z4020 u14 14) u78 78) u109 109),Z493,Z493⟩,⟨(R u91 Z1388 91),(R (R (R Z4880 u14 14) u78 78) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,(R Z5717 u109 109),Z2222,Z2222⟩,⟨(R Z3078 u64 64),(R Z7361 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z882,Z4294,Z882,Z882⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z4997 u79 79),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2419,(R Z6314 u16 16),Z2419,Z2419⟩,⟨Z3323,(R Z7479 u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,Z7757,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R (R (R Z4733 u14 14) u78 78) u79 79),Z1104,Z1104⟩,⟨Z1945,(R (R Z5288 u109 109) u120 120),Z1945,Z1945⟩,⟨(R u53 Z2732 53),Z6825,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3854,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4820 u14 14) u78 78) u93 93),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2052,(R (R Z5570 u93 93) u112 112),Z2052,Z2052⟩,⟨(R u57 Z2918 57),Z7115,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4044 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1430 91),(R (R Z4896 u14 14) u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2248,(R Z5823 u109 109),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7423 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z915,(R Z4458 u96 96),Z915,Z915⟩,⟨(R u106 Z1743 106),(R (R Z5041 u79 79) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6382,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3378,(R Z7511 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,Z7833,(R u68 Z166 68)⟩,⟨Z1124,(R (R Z4751 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1969,(R Z5350 u96 96),Z1969,Z1969⟩,⟨(R u117 Z2751 117),(R Z6934 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1302,(R (R (R Z4837 u14 14) u78 78) u96 96),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5631 u96 96) u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2943 121),(R Z7194 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4138 u96 96),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R Z4926 u79 79),Z1507,Z1507⟩,⟨Z2310,Z5974,Z2310,Z2310⟩,⟨(R Z3206 u122 122),(R Z7442 u16 16),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨Z970,Z4518,Z970,Z970⟩,⟨Z1803,(R Z5075 u96 96),Z1803,Z1803⟩,⟨(R Z2607 u122 122),Z6486,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3430,Z7602,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7665,(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R Z4638 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z5147,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2668,(R Z6670 u64 64),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3762,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,(R (R Z4775 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2009,(R (R Z5399 u112 112) u120 120),Z2009,Z2009⟩,⟨Z2806,Z6998,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3988 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2194,Z5674,Z2194,Z2194⟩,⟨(R u121 Z3037 121),(R Z7303 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4234,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1567,(R (R Z4980 u79 79) u96 96),Z1567,Z1567⟩,⟨Z2407,Z6186,Z2407,Z2407⟩,⟨Z3261,(R Z7465 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3603,(R Z7696 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5234 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u120 120),(R Z6785 u16 16),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R Z276 u78 78),Z3827,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1193,(R (R Z4793 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2028,(R (R Z5525 u93 93) u112 112),Z2028,Z2028⟩,⟨(R u117 Z2848 117),(R Z7077 u16 16),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z515,(R (R (R Z4024 u14 14) u78 78) u112 112),Z515,Z515⟩,⟨(R u91 Z1392 91),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2226,(R Z5731 u109 109),Z2226,Z2226⟩,⟨Z3086,Z7392,Z3086,Z3086⟩⟩,⟨⟨Z890,(R (R Z4370 u93 93) u96 96),Z890,Z890⟩,⟨(R u1 Z1663 1),(R (R Z5005 u79 79) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,(R Z6330 u16 16),Z2444,Z2444⟩,⟨Z3339,(R Z7484 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R Z7786 u64 64),(R u4 Z152 4)⟩,⟨Z1110,(R (R (R (R Z4738 u14 14) u78 78) u79 79) u96 96),Z1110,Z1110⟩,⟨Z1951,Z5306,Z1951,Z1951⟩,⟨(R u117 Z2738 117),Z6842,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3861,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z4824 u14 14) u78 78) u93 93),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5592 u96 96),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 Z2926 57),Z7131,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4070 u79 79) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1449,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1449,Z1449⟩,⟨(R Z2266 u42 42),(R (R Z5839 u112 112) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3158,(R Z7428 u16 16),Z3158,Z3158⟩⟩,⟨⟨(R Z938 u27 27),(R Z4467 u96 96),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1755 106),(R Z5048 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3385,Z7528,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3726,(R Z7839 u64 64),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z4756 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1973,(R Z5356 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2755 53),(R Z6938 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3883,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,(R (R (R Z4842 u14 14) u78 78) u112 112),Z1313,Z1313⟩,⟨(R u121 Z2125 121),(R (R Z5636 u96 96) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),(R Z7198 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4159 u109 109),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1515,(R Z4934 u79 79),Z1515,Z1515⟩,⟨Z2320,Z6006,Z2320,Z2320⟩,⟨(R Z3232 u64 64),(R Z7448 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z980 4),Z4534,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5080 u109 109),Z1814,Z1814⟩,⟨(R Z2611 u122 122),(R Z6530 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3488,Z7640,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z7674,(R u65 Z26 65)⟩,⟨(R u53 Z1030 53),(R Z4654 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1859 68),(R (R Z5168 u109 109) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2677,(R Z6686 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z225,Z3778,Z225,Z225⟩,⟨Z1175,(R (R Z4779 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2013,Z5410,Z2013,Z2013⟩,⟨(R u53 Z2810 53),(R Z7035 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z3998 u14 14) u78 78) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1374 91),(R (R (R Z4872 u14 14) u78 78) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2210,(R Z5681 u109 109),Z2210,Z2210⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7332,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4250,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1597 91),(R (R Z4985 u79 79) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2411,(R Z6234 u16 16),Z2411,Z2411⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7471 u16 16),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3617,Z7719,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1087,Z4702,Z1087,Z1087⟩,⟨(R Z1919 u109 109),(R Z5245 u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2718 u120 120),(R Z6791 u16 16),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z281,Z3831,Z281,Z281⟩,⟨Z1198,(R (R Z4797 u14 14) u78 78),Z1198,Z1198⟩,⟨Z2033,(R (R Z5538 u93 93) u120 120),Z2033,Z2033⟩,⟨(R Z2880 u64 64),(R (R Z7081 u16 16) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4033 u14 14) u78 78) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1406,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1406,Z1406⟩,⟨Z2236,(R (R Z5789 u109 109) u112 112),Z2236,Z2236⟩,⟨Z3097,(R Z7405 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z899,(R Z4410 u93 93),Z899,Z899⟩,⟨(R u65 Z1698 65),(R (R Z5022 u79 79) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z6342 u16 16),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3353,(R (R Z7488 u16 16) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,Z7791,(R u4 Z157 4)⟩,⟨Z1116,(R (R (R (R Z4743 u14 14) u78 78) u79 79) u109 109),Z1116,Z1116⟩,⟨Z1959,(R Z5331 u93 93),Z1959,Z1959⟩,⟨(R u117 Z2742 117),(R Z6862 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3866,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z4829 u14 14) u78 78) u96 96),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5601 u96 96) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z2935 121),Z7142,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4094 u79 79) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,(R Z4904 u79 79),Z1471,Z1471⟩,⟨(R u106 Z2272 106),Z5855,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3181 u64 64),(R Z7432 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z944,(R Z4483 u109 109),Z944,Z944⟩,⟨Z1777,Z5064,Z1777,Z1777⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3415,(R Z7556 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3733,(R Z7851 u64 64),(R u68 Z174 68)⟩,⟨Z1135,(R (R (R Z4761 u14 14) u78 78) u112 112),Z1135,Z1135⟩,⟨Z1977,Z5362,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R Z6944 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3947 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,(R (R Z4846 u14 14) u78 78),Z1320,Z1320⟩,⟨(R u106 Z2169 106),(R Z5640 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2955 57),Z7212,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z719,Z4178,Z719,Z719⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R Z4944 u79 79) u109 109),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨Z2351,Z6034,Z2351,Z2351⟩,⟨Z3237,(R (R Z7452 u16 16) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z987 4),(R Z4592 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,(R (R Z5107 u93 93) u109 109),Z1818,Z1818⟩,⟨Z2635,Z6581,Z2635,Z2635⟩,⟨Z3495,Z7646,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R Z7651 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),Z4610,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5125 u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2660,(R Z6650 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z182 1),Z3741,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,(R (R Z4766 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1995,Z5388,Z1995,Z1995⟩,⟨(R u117 Z2784 117),Z6971,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3977 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1331,Z1331⟩,⟨(R u106 Z2180 106),(R Z5646 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3011 57),(R Z7292 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z724,Z4209,Z724,Z724⟩,⟨Z1553,(R (R Z4967 u79 79) u93 93),Z1553,Z1553⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6126,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3246,(R Z7457 u16 16),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,Z7682,(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),Z4674,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨Z2691,(R Z6716 u16 16),Z2691,Z2691⟩⟩,⟨⟨(R Z253 u14 14),Z3799,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1180,(R (R (R Z4785 u14 14) u78 78) u93 93),Z1180,Z1180⟩,⟨Z2021,(R (R (R Z5513 u93 93) u96 96) u109 109),Z2021,Z2021⟩,⟨(R u53 Z2821 53),(R Z7070 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1381 91),(R (R (R Z4877 u14 14) u78 78) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2219,Z5699,Z2219,Z2219⟩,⟨(R Z3074 u64 64),Z7353,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z859,(R Z4282 u109 109),Z859,Z859⟩,⟨Z1617,(R (R Z4990 u79 79) u96 96),Z1617,Z1617⟩,⟨Z2416,(R Z6309 u16 16),Z2416,Z2416⟩,⟨Z3317,(R Z7476 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,Z7754,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z4718 u120 120),Z1100,Z1100⟩,⟨Z1937,(R Z5261 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2728 53),(R Z6805 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z311,Z3839,Z311,Z311⟩,⟨Z1209,(R (R (R Z4817 u14 14) u78 78) u93 93),Z1209,Z1209⟩,⟨Z2046,(R (R (R Z5562 u93 93) u109 109) u120 120),Z2046,Z2046⟩,⟨(R u57 Z2915 57),Z7108,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4041 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1420,(R (R Z4893 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2241,Z5802,Z2241,Z2241⟩,⟨(R Z3102 u122 122),(R Z7417 u16 16),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z911,(R Z4446 u96 96),Z911,Z911⟩,⟨Z1735,(R (R Z5034 u79 79) u109 109),Z1735,Z1735⟩,⟨Z2465,Z6358,Z2465,Z2465⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R Z7822 u64 64),(R u68 Z163 68)⟩,⟨Z1121,(R (R (R Z4748 u14 14) u78 78) u79 79),Z1121,Z1121⟩,⟨Z1965,(R (R Z5344 u96 96) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2748 117),(R Z6900 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2099 57),(R (R Z5626 u96 96) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R Z7191 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,⟨Z1502,(R Z4921 u79 79),Z1502,Z1502⟩,⟨Z2299,Z5867,Z2299,Z2299⟩,⟨Z3200,(R Z7439 u16 16),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z958 91),Z4502,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1790,Z5071,Z1790,Z1790⟩,⟨Z2582,Z6470,Z2582,Z2582⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,(R Z7659 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),(R Z4628 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R Z5131 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2665,Z6657,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3758,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R (R Z4771 u14 14) u78 78) u96 96),Z1163,Z1163⟩,⟨Z2005,(R Z5396 u109 109),Z2005,Z2005⟩,⟨(R u117 Z2788 117),(R Z6981 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3982 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u122 122),(R (R Z4856 u14 14) u78 78),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5660,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u121 Z3028 121),(R Z7298 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4218,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1561,(R (R (R Z4975 u79 79) u93 93) u120 120),Z1561,Z1561⟩,⟨Z2404,(R Z6174 u16 16),Z2404,Z2404⟩,⟨Z3258,(R Z7461 u16 16),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3594,Z7691,Z35⟩,⟨(R u117 Z1062 117),Z4682,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1888 53),(R (R Z5222 u93 93) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,(R Z6781 u16 16),Z2706,Z2706⟩⟩,⟨⟨Z264,Z3806,Z264,Z264⟩,⟨Z1186,(R (R Z4790 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2025,(R (R Z5520 u93 93) u96 96),Z2025,Z2025⟩,⟨(R u117 Z2845 117),(R Z7074 u16 16),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z500,(R (R (R Z4021 u14 14) u78 78) u112 112),Z500,Z500⟩,⟨(R u91 Z1389 91),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2223,(R Z5718 u112 112),Z2223,Z2223⟩,⟨Z3083,Z7364,Z3083,Z3083⟩⟩,⟨⟨Z885,(R Z4298 u120 120),Z885,Z885⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z4998 u79 79) u120 120),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2420,(R Z6318 u16 16),Z2420,Z2420⟩,⟨Z3325,(R Z7480 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,(R Z7758 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R (R Z4734 u14 14) u78 78) u79 79),Z1105,Z1105⟩,⟨Z1947,(R Z5289 u109 109),Z1947,Z1947⟩,⟨(R u53 Z2735 53),Z6827,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3858,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1231 u120 120),(R (R (R Z4821 u14 14) u78 78) u93 93),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2053,(R (R Z5582 u93 93) u120 120),Z2053,Z2053⟩,⟨(R u57 Z2920 57),(R Z7117 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4046 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1435,(R (R Z4897 u14 14) u78 78),Z1435,Z1435⟩,⟨Z2249,(R Z5827 u109 109),Z2249,Z2249⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7424 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z916,(R Z4462 u96 96),Z916,Z916⟩,⟨Z1744,(R Z5042 u79 79),Z1744,Z1744⟩,⟨(R (R Z2479 u16 16) u64 64),Z6386,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3380,Z7516,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,Z7834,(R u68 Z167 68)⟩,⟨Z1125,(R (R Z4752 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1970,(R Z5351 u96 96),Z1970,Z1970⟩,⟨(R u117 Z2752 117),(R Z6935 u16 16),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1305,(R (R Z4838 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z5632 u96 96) u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2944 121),(R Z7195 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),Z4142,(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z1509,(R Z4928 u79 79),Z1509,Z1509⟩,⟨Z2316,Z5982,Z2316,Z2316⟩,⟨(R Z3207 u122 122),(R (R Z7443 u16 16) u64 64),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u4 Z973 4),(R Z4522 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,Z5076,Z1805,Z1805⟩,⟨(R Z2608 u122 122),(R Z6489 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3446,Z7633,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7666 u64 64),(R u65 Z23 65)⟩,⟨Z1018,(R Z4646 u109 109),Z1018,Z1018⟩,⟨(R u68 Z1853 68),(R Z5157 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2670,(R Z6671 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z214 65),Z3763,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1169,Z1169⟩,⟨Z2010,(R Z5401 u112 112),Z2010,Z2010⟩,⟨(R u53 Z2807 53),Z7003,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z3994 u14 14) u78 78) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1370 91),(R (R (R Z4869 u14 14) u78 78) u112 112),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2197,Z5675,Z2197,Z2197⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7304 u16 16),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4238 u120 120),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1568,(R (R Z4982 u79 79) u96 96),Z1568,Z1568⟩,⟨Z2408,Z6206,Z2408,Z2408⟩,⟨Z3263,(R Z7466 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3613,Z7702,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1079,(R Z4694 u120 120),Z1079,Z1079⟩,⟨(R u117 Z1907 117),(R (R Z5239 u96 96) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2715 u120 120),(R Z6787 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z277,Z3828,Z277,Z277⟩,⟨Z1195,(R (R Z4794 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2029,(R (R Z5528 u93 93) u120 120),Z2029,Z2029⟩,⟨(R Z2857 u120 120),(R Z7078 u16 16),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4026 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1393 91),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2228,(R Z5732 u112 112),Z2228,Z2228⟩,⟨Z3087,(R Z7399 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z891,(R Z4374 u93 93),Z891,Z891⟩,⟨(R u1 Z1668 1),(R (R Z5008 u79 79) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6334 u16 16),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3341,(R (R Z7485 u16 16) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,Z7788,(R u4 Z153 4)⟩,⟨Z1113,(R (R (R Z4739 u14 14) u78 78) u79 79),Z1113,Z1113⟩,⟨Z1952,(R Z5308 u120 120),Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R Z6847 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1235,(R (R (R Z4825 u14 14) u78 78) u93 93),Z1235,Z1235⟩,⟨(R Z2078 u112 112),(R Z5593 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2927 57),Z7134,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4088 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1450,(R (R Z4901 u14 14) u78 78),Z1450,Z1450⟩,⟨(R Z2268 u42 42),(R Z5842 u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3175,(R Z7429 u16 16),Z3175,Z3175⟩⟩,⟨⟨Z940,Z4478,Z940,Z940⟩,⟨Z1761,(R (R Z5052 u79 79) u120 120),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3386,Z7529,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R Z7841 u64 64),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z4757 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1974,Z5357,Z1974,Z1974⟩,⟨(R u53 Z2756 53),(R Z6940 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3884,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1315,(R (R Z4843 u14 14) u78 78),Z1315,Z1315⟩,⟨(R u106 Z2163 106),(R (R Z5637 u96 96) u112 112),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2950 57),(R Z7199 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z716,(R Z4162 u112 112),Z716,Z716⟩,⟨Z1518,(R Z4935 u79 79),Z1518,Z1518⟩,⟨Z2321,Z6010,Z2321,Z2321⟩,⟨(R Z3233 u64 64),(R Z7449 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4538 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z5083,Z1815,Z1815⟩,⟨Z2613,Z6554,Z2613,Z2613⟩,⟨Z3489,Z7641,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,Z7675,(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z4658 u112 112) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),(R Z5171 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2678,Z6694,Z2678,Z2678⟩⟩,⟨⟨Z228,Z3780,Z228,Z228⟩,⟨Z1176,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1176,Z1176⟩,⟨Z2014,Z5411,Z2014,Z2014⟩,⟨(R u53 Z2817 53),(R Z7038 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4000 u14 14) u78 78) u96 96),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1375 91),(R (R Z4873 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2212,(R Z5687 u112 112),Z2212,Z2212⟩,⟨Z3052,Z7333,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z840 65),(R Z4258 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R Z4986 u79 79) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96),(R (R (R Z1603 u79 79) u93 93) u96 96)⟩,⟨Z2412,(R Z6294 u16 16),Z2412,Z2412⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7472 u16 16),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3619,Z7724,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1924,(R Z5246 u96 96),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z301,Z3832,Z301,Z301⟩,⟨Z1200,(R (R Z4798 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2038,(R (R Z5551 u93 93) u109 109),Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z7087,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4034 u14 14) u78 78) u120 120),Z546,Z546⟩,⟨Z1407,(R (R Z4889 u14 14) u78 78),Z1407,Z1407⟩,⟨Z2237,(R (R Z5792 u109 109) u120 120),Z2237,Z2237⟩,⟨Z3098,(R Z7408 u16 16),Z3098,Z3098⟩⟩,⟨⟨Z901,(R Z4414 u93 93),Z901,Z901⟩,⟨(R u65 Z1700 65),(R (R Z5025 u79 79) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2452 u79 79) u112 112),(R (R Z6346 u16 16) u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3680,Z7794,(R u4 Z158 4)⟩,⟨Z1117,(R (R (R (R Z4744 u14 14) u78 78) u79 79) u112 112),Z1117,Z1117⟩,⟨Z1961,(R (R Z5333 u93 93) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2743 117),(R Z6873 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3868,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5604 u96 96) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2936 121),Z7159,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4106 u79 79) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R (R Z4907 u79 79) u93 93),Z1472,Z1472⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨(R Z3182 u64 64),(R (R Z7433 u16 16) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4486 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,(R Z5065 u109 109),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3417,(R Z7565 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3735,(R Z7852 u64 64),Z175⟩,⟨Z1146,(R (R Z4762 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1982,(R Z5366 u112 112),Z1982,Z1982⟩,⟨(R u53 Z2760 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z3973 u14 14) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R (R Z4847 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u106 Z2171 106),(R Z5641 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3000 57),Z7242,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z720,Z4182,Z720,Z720⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z4946 u79 79),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨Z2356,(R Z6042 u16 16),Z2356,Z2356⟩,⟨Z3242,(R Z7453 u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u4 Z989 4),(R Z4594 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z5114 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,Z6602,Z2645,Z2645⟩,⟨Z3498,Z7647,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37398 ok37398)
