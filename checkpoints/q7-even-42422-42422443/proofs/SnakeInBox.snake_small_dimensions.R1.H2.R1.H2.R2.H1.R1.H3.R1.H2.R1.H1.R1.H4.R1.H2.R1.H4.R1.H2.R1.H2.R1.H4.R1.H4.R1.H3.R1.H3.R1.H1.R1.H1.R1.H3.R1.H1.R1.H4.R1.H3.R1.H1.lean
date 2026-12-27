import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s30083 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539303) (lf 140752253747248) (lf 90117)) (node (lf 1351717) (lf 1035926877187244060) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 112156226453558) (lf 125907840311491) (lf 125907840311491)) (node (lf 909355) (lf 6493893502061884063756) (lf 909355) (lf 909355))) (node (node (lf 9597722763) (lf 138547525812252) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 1144040757645852700) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386380) (lf 9298194943326812946490) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023651) (lf 5682263785514463297550) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 954865384510095418) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 7822203208151649861676) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1022407284762116108) (lf 1744981) (lf 1744981)) (node (lf 1139548161054703836) (lf 990896381558767636) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 50029859659795) (lf 1135033558995271782) (lf 50029859659795) (lf 50029859659795)) (node (lf 8389091357) (lf 8486340039101441851438) (lf 8389091357) (lf 8389091357)) (node (lf 17248788689) (lf 1022421579755667488) (lf 17248788689) (lf 17248788689)) (node (lf 3457327) (lf 7674638256163890004000) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3424633) (lf 14765457464) (lf 1204363)) (node (lf 8412526040113556504708) (lf 927843783054671900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497987) (lf 8053801014) (lf 118210990497987) (lf 118210990497987)) (node (lf 7315693645) (lf 1153003977374351372) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136398098436) (lf 927836090164428844) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1062946280693907596) (lf 7822230222052832739358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 1135019264605880396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566549) (lf 6789122473134578204686) (lf 8389566549) (lf 8389566549))) (node (node (lf 83418980840616371656237060) (lf 927853678659469319) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 1144008871808253996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 1022408384407977998) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3195139) (lf 1153006177068728342) (lf 3195139) (lf 3195139))) (node (node (lf 1946378261) (lf 810734797835190300) (lf 1946378261) (lf 1946378261)) (node (lf 4228309023) (lf 9372080992216517935150) (lf 4228309023) (lf 4228309023)) (node (lf 1892579) (lf 140752723410980) (lf 1892579) (lf 1892579)) (node (lf 3260741) (lf 7674728328156437577760) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3441023) (lf 114362363281476) (lf 188423)) (node (lf 1035923583015338118) (lf 1135019264605519900) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028807) (lf 918836586618650682) (lf 7047028807) (lf 7047028807)) (node (lf 7449927759) (lf 6493992581253686394892) (lf 7449927759) (lf 7449927759))) (node (node (lf 113810124955787) (lf 1035923580733145134) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155307) (lf 837756398149779486) (lf 105015240155307) (lf 105015240155307)) (node (lf 114363102478478) (lf 1135023662652145748) (lf 114363102478478) (lf 114363102478478)) (node (lf 8523800679) (lf 1153025967741452302) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 1144027563976278094) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8120639543) (lf 927836089292013612) (lf 8120639543) (lf 8120639543)) (node (lf 972895731106496662) (lf 1022425976996937748) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3326221) (lf 14765178902) (lf 3326221) (lf 3326221))) (node (node (lf 34636696838159) (lf 837764092583575580) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551768223) (lf 7896125296833490157620) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273252903) (lf 12348842040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 1153022670682914852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1646727) (lf 112159246352412) (lf 140752254009424) (lf 1646727)) (node (lf 12416524453) (lf 1144030862041055260) (lf 12416524453) (lf 12416524453)) (node (lf 15638143177) (lf 9371900854828492554298) (lf 15638143177) (lf 15638143177)) (node (lf 140753327751344) (lf 7969849200743446724620) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5436088337) (lf 102263507337270) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 954849988461625374) (lf 11879702701) (lf 11879702701)) (node (lf 14027432137) (lf 9298194958719975735382) (lf 14027432137) (lf 14027432137)) (node (lf 13872496542763149099064) (lf 990876590349172756) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10268893333) (lf 1135024762163740679) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276715) (lf 810743596478529582) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 140752723296278) (lf 14564368585) (lf 14564368585)) (node (lf 3408159) (lf 1153025968546758682) (lf 3408159) (lf 3408159))) (node (node (lf 855771900802154638) (lf 954858784151683100) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1441185969377509408) (lf 1135006070466101300) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 66527500738601) (lf 1022435876628267088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391835) (lf 140752253665318) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286731) (lf 3441003) (lf 990896383974686776) (lf 286731)) (node (lf 88255274378863047984037892) (lf 102258474139676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 963883575726948406) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 5903624713299868942348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 139647037456412) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 9372080998813587701818) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056403) (lf 5903633721598635327502) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 102263641817146) (lf 14161191059) (lf 14161191059)) (node (lf 3825639445) (lf 7527082324569524437036) (lf 3825639445) (lf 3825639445)) (node (lf 12544308436063486623764) (lf 1022418279878557708) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1720444884832141374) (lf 108861583835156) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 102815008776339) (lf 1144040758250029158) (lf 102815008776339) (lf 102815008776339)) (node (lf 368669) (lf 9298077843139431333934) (lf 368669) (lf 368669)) (node (lf 14564335777) (lf 1022435873407041568) (lf 14564335777) (lf 14564335777)) (node (lf 3195187) (lf 7010591498306157215776) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3539321) (lf 108864402407486) (lf 1597587)) (node (lf 56628540203047) (lf 1026922976333217820) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 1144039658134208566) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315497005) (lf 7969687071156861091852) (lf 7315497005) (lf 7315497005))) (node (node (lf 918813498284261508) (lf 1026915281966759980) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349415) (lf 837756396002263070) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 8486466157483194499150) (lf 1695823) (lf 1695823)) (node (lf 7852433461) (lf 990879888481452046) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 1026932874152804428) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930791) (lf 8486340038001930223660) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834291348) (lf 1022435872199081998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 2214830093) (lf 927828389891653660) (lf 2214830093) (lf 2214830093)) (node (lf 8523341855) (lf 98962086740020) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 1022425978204897318) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 7969930276531855818784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 86870344319004) (lf 140752253911108) (lf 1237127)) (node (lf 3825541159) (lf 113255738097692) (lf 3825541159) (lf 3825541159)) (node (lf 5973352521) (lf 7896134307331279798330) (lf 5973352521) (lf 5973352521)) (node (lf 7449731119) (lf 6789149493632830849036) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015240155279) (lf 9297996769550045495326) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 9371972926716181774420) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798647) (lf 118756785979406) (lf 7986798647) (lf 7986798647))) (node (node (lf 963857191810515078) (lf 116556286296069) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94300641405253634983526424) (lf 954857687056285740) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108003719927611542) (lf 1044959918052671508) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326223) (lf 7010483408616565243930) (lf 3326223) (lf 3326223))) (node (node (lf 88521357615247) (lf 963864884028997660) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196232862) (lf 9371864822732938641460) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 138003474792510) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473749) (lf 8560081975002093977638) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1646725) (lf 117656670355484) (lf 2097372) (lf 1646725)) (node (lf 15637881001) (lf 1144031961552699420) (lf 15637881001) (lf 15637881001)) (node (lf 6107537483) (lf 963872582892437562) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 7969876222341210996748) (lf 974947) (lf 974947))) (node (node (lf 11879456911) (lf 125353251864630) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 8486466131094915432478) (lf 11879686289) (lf 11879686289)) (node (lf 1712273) (lf 1135033558256894042) (lf 1712273) (lf 1712273)) (node (lf 1007675) (lf 7969714097152671875092) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 138547525812314) (lf 10805780629) (lf 10805780629)) (node (lf 1126004372998078618) (lf 927837185984872494) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558312547387064394) (lf 1022431474957811738) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3277089) (lf 1153040262198132762) (lf 3277089) (lf 3277089))) (node (node (lf 10625473221738958618640) (lf 1035923578652311580) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 1135006070466347060) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 140752723771472) (lf 15638257865) (lf 15638257865)) (node (lf 3539291) (lf 7969822198936891752496) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 990899682509619256) (lf 1138821)) (node (lf 125905692565667) (lf 117653515976732) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172895966150788) (lf 1144027563506122806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859787) (lf 990873291277369356) (lf 1859787) (lf 1859787))) (node (node (lf 13624369291) (lf 86870345056286) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 774706003366477854) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 9371900864724097204300) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 990874390923231246) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 102263507845178) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 810742496966901804) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 138003474382860) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754603163894) (lf 140752253517844) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 102265185853586) (lf 138547525812344) (lf 102265185853586) (lf 102265185853586)) (node (lf 8389042221) (lf 9371900848231422787630) (lf 8389042221) (lf 8389042221)) (node (lf 120960776274080) (lf 16845635616) (lf 120960776274080) (lf 120960776274080)) (node (lf 3473719) (lf 990893083829141536) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3391869) (lf 118760007204926) (lf 172037)) (node (lf 96218610196643) (lf 1144016568389681180) (lf 96218610196643) (lf 96218610196643)) (node (lf 7896134315035445444742) (lf 138546787582006) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941677) (lf 6493974566855176880140) (lf 1941677) (lf 1941677))) (node (node (lf 1171471) (lf 1135001673158066220) (lf 1171471) (lf 1171471)) (node (lf 34637904994319) (lf 1026907583170396190) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 1144027563506221134) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16443547861) (lf 91268994875406) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 1135019265209892940) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 7600977387255553949740) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 140747018625038) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3227913) (lf 96767089967126) (lf 3227913) (lf 3227913))) (node (node (lf 18144022454287) (lf 1026907583170199580) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 7527109350565335220276) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644005) (lf 1022418282294476848) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457357) (lf 14765260832) (lf 3457357) (lf 3457357)))) (node (node (node (lf 204817) (lf 95666571690012) (lf 118760544075846) (lf 204817)) (node (lf 3825606697) (lf 1135020364117164060) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 927843785873408058) (lf 14027399367) (lf 14027399367)) (node (lf 15906513073) (lf 7010555458514021908492) (lf 15906513073) (lf 15906513073))) (node (node (lf 1140973581) (lf 918833288956182580) (lf 1140973581) (lf 1140973581)) (node (lf 792729753094504590) (lf 7896125284738862252062) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027448525) (lf 1144030862041350228) (lf 14027448525) (lf 14027448525)) (node (lf 16577781975) (lf 1153049057485979662) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1026938371710943318) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 9298122878036193493036) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526426865737) (lf 1022408384944848918) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277077) (lf 87971265249306) (lf 3277077) (lf 3277077))) (node (node (lf 105014166282383) (lf 94566053412892) (lf 105014166282383) (lf 105014166282383)) (node (lf 516129) (lf 954862083089530932) (lf 516129) (lf 516129)) (node (lf 1108013067185963206) (lf 1044959921273897028) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3424599) (lf 8560118003799113007142) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384601) (lf 125353386082332) (lf 1384601) (lf 1384601)) (node (lf 11745468587) (lf 138546787336220) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1035930175722438714) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 990906276626694156) (lf 679987) (lf 679987))) (node (node (lf 14026940557) (lf 138546787041285) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1134993975838195742) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1135032458745413732) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 7010555462912068419604) (lf 2072701) (lf 2072701))) (node (node (lf 14563942553) (lf 1135032459349426276) (lf 14563942553) (lf 14563942553)) (node (lf 483381) (lf 95665565122606) (lf 483381) (lf 483381)) (node (lf 14832804045) (lf 15234973722) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 6493992592248802672672) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 98959670804508) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 954865381221548086) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1049465172316979368) (lf 140751984681048) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391845) (lf 7969849220534656024624) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 114361557975096) (lf 1138823)) (node (lf 125906229502117) (lf 8053506076) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1144030862041055286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1663147) (lf 6789077436038792790028) (lf 1663147) (lf 1663147))) (node (node (lf 42334217805837) (lf 810742499852582956) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 810734797969588254) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1135019264605634636) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121131109) (lf 7231817309306648477710) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 1144016568860000314) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 9371756731943835041836) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 1022398488803180558) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249067261) (lf 7231817313704694988822) (lf 17249067261) (lf 17249067261))) (node (node (lf 18143888236565) (lf 1144052852273938439) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341807) (lf 9298185929530488422446) (lf 4228341807) (lf 4228341807)) (node (lf 1153042465383121056) (lf 1022418281489170468) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3522875) (lf 7969849211738563002400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3506557) (lf 17181425726) (lf 1220741)) (node (lf 783718705347707014) (lf 112156226453532) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486466157489704943750) (lf 7822338323837052616762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 7969714092754625363980) (lf 16980484301) (lf 16980484301))) (node (node (lf 81605370651179753903570950) (lf 918829990421299246) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169870) (lf 7527109338470707314718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 1144027563506466894) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 101164599672846) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517546404981246148614) (lf 963883578881130574) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9371864818334892130348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1022405086275698708) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178765) (lf 990896381692985366) (lf 3178765) (lf 3178765))) (node (node (lf 34636831121423) (lf 1144001175226662940) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 837768494790950964) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 124809335144496) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457359) (lf 6789149506826970382372) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869320014184452) (lf 9060139036) (lf 118761215164496) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 1026937269984591900) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 954865381624414266) (lf 14564270277) (lf 14564270277)) (node (lf 17248690353) (lf 7674674273965792755724) (lf 17248690353) (lf 17248690353))) (node (node (lf 2214731789) (lf 98964972961844) (lf 2214731789) (lf 2214731789)) (node (lf 3288719405) (lf 7896134291938117009438) (lf 3288719405) (lf 3288719405)) (node (lf 14027448521) (lf 1144031961552732246) (lf 14027448521) (lf 14027448521)) (node (lf 13872496543863466164312) (lf 5903651739295679725588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893717) (lf 117656670634070) (lf 5972893717) (lf 5972893717)) (node (lf 4228341787) (lf 9298185928430976794668) (lf 4228341787) (lf 4228341787)) (node (lf 14564384981) (lf 1022435872735952918) (lf 14564384981) (lf 14564384981)) (node (lf 3227927) (lf 96767358402586) (lf 3227927) (lf 3227927))) (node (node (lf 105014031999119) (lf 95661135872028) (lf 105014031999119) (lf 105014031999119)) (node (lf 466993) (lf 9371900851529957670964) (lf 466993) (lf 466993)) (node (lf 1908841) (lf 1022435875957178438) (lf 1908841) (lf 1908841)) (node (lf 3227993) (lf 107763280150566) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1138699) (lf 9060679708) (lf 1138699) (lf 1138699)) (node (lf 11745452195) (lf 1135032458745249820) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 8486529196882861523002) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1044956069225103372) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 139646903238710) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9371981904228622581790) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 1144052852273938552) (lf 14295916739) (lf 14295916739)) (node (lf 9445872513900345131228) (lf 7969822183543728963604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 32437673631771) (lf 126452763656294) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959857197) (lf 7600896323561772761134) (lf 3959857197) (lf 3959857197)) (node (lf 138553297895628) (lf 1022408385615937568) (lf 138553297895628) (lf 138553297895628)) (node (lf 3309863) (lf 7010510433512864399392) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 954862082686615580) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 102262634922038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 892971) (lf 15571116136) (lf 892971) (lf 892971)) (node (lf 3408231) (lf 990899681972748336) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 17181311024) (lf 155653)) (node (lf 55528357437477) (lf 98964099989532) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377182403) (lf 112158239719478) (lf 125908377182403) (lf 125908377182403)) (node (lf 811083) (lf 7674485122781442850828) (lf 811083) (lf 811083))) (node (node (lf 10403029131) (lf 139646432673797) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 138546787581980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 9371981919621785370682) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023635) (lf 5903624714399380570126) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9297942734051098345516) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1022408384273760268) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 104463537258516) (lf 2089087) (lf 2089087))) (node (node (lf 50029859659787) (lf 1144040757645852677) (lf 50029859659787) (lf 50029859659787)) (node (lf 434221) (lf 837765196256067630) (lf 434221) (lf 434221)) (node (lf 14832771233) (lf 1022424878290599968) (lf 14832771233) (lf 14832771233)) (node (lf 3522863) (lf 7969786161343779700768) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1335435) (lf 3449251) (lf 140752253812792) (lf 1335435)) (node (lf 8412526040113757855876) (lf 954865381221548060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118211393167559) (lf 138546787336246) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693613) (lf 5903651734897633214476) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835723) (lf 954857687928700972) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 810734800385507358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 9372081008709192351820) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566517) (lf 7010483402019495477262) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 954875280114745420) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 7600896322462261133356) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 1022413881966198798) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326211) (lf 7010483406417541988374) (lf 3326211) (lf 3326211))) (node (node (lf 1946378253) (lf 86865042718748) (lf 1946378253) (lf 1946378253)) (node (lf 8523341879) (lf 837768490630168628) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 1022413883576811558) (lf 1859779) (lf 1859779)) (node (lf 3293509) (lf 7969876233336327274528) (lf 3293509) (lf 3293509)))) (node (node (node (lf 319495) (lf 3473791) (lf 8560226106682844512324) (lf 319495)) (node (lf 1384489) (lf 1144026463994478620) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9298077849736501100602) (lf 5436416069) (lf 5436416069)) (node (lf 7449927727) (lf 6789140486433576091660) (lf 7449927727) (lf 7449927727))) (node (node (lf 113811198828687) (lf 95666438078510) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 8412553054010376405022) (lf 97318524510351) (lf 97318524510351)) (node (lf 114363102445710) (lf 1144030862041104468) (lf 114363102445710) (lf 114363102445710)) (node (lf 8523800663) (lf 107761669537806) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 963886877416013908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524279136281) (lf 9298086849239174463532) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108004270019068054) (lf 1022431474555158548) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162383) (lf 140752253534230) (lf 3162383) (lf 3162383))) (node (node (lf 10551816850933027127318) (lf 918828887084204060) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015844126878) (lf 918833286070501428) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214782563847118798918) (lf 15235219512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342673) (lf 990910676283883556) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 113258757996572) (lf 17181573200) (lf 1187973)) (node (lf 15637749925) (lf 117653784674332) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 963872580879171642) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140753059315888) (lf 990896381021896716) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 5436219409) (lf 112159112134710) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 954849990474891294) (lf 11879702697) (lf 11879702697)) (node (lf 1712333) (lf 1135024762164019286) (lf 1712333) (lf 1712333)) (node (lf 1024123) (lf 1153006176934510612) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 8053800965) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276699) (lf 9297969756748374245422) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564368537) (lf 1022405086678351898) (lf 14564368537) (lf 14564368537)) (node (lf 3522847) (lf 990899680496353306) (lf 3522847) (lf 3522847))) (node (node (lf 855771350710796430) (lf 963865983540641820) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4765294659) (lf 1144013269855060020) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757367775272) (lf 124809335406672) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440987) (lf 17181229094) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548875) (lf 3457387) (lf 104465953177656) (lf 548875)) (node (lf 99517145063587) (lf 112155286749212) (lf 99517145063587) (lf 99517145063587)) (node (lf 7822338331541218279556) (lf 113255738097718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941731) (lf 6789068428839538032652) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 837756401035460638) (lf 11476787339) (lf 11476787339)) (node (lf 3288702989) (lf 6862963501421172195358) (lf 3288702989) (lf 3288702989)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 6124994650483552600078) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 1026922978548154426) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 7600869300864496861228) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 1022431474018287628) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884832075838) (lf 114359142055956) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 102815008776331) (lf 138546787581957) (lf 102815008776331) (lf 102815008776331)) (node (lf 1024045) (lf 927837188803641390) (lf 1024045) (lf 1024045)) (node (lf 17248755873) (lf 124809335013408) (lf 17248755873) (lf 17248755873)) (node (lf 3359031) (lf 7231952427191074488352) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3187075) (lf 990906279982137406) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 1035930175722176540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 126451891093558) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941733) (lf 990876589812301836) (lf 1941733) (lf 1941733))) (node (node (lf 7527046280383705464964) (lf 1035922481221517356) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 954849988058726430) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 9298122896727891165262) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 87970459942926) (lf 16980549861) (lf 16980549861))) (node (node (lf 954846693886673028) (lf 1035940073407561804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930775) (lf 837764096744439852) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 124809334865934) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 1946329101) (lf 954849988058529820) (lf 1946329101) (lf 1946329101)) (node (lf 34638576148527) (lf 98964100005940) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 1022431475763118118) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342663) (lf 114359947362336) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1368199) (lf 86870478536732) (lf 17181474884) (lf 1368199)) (node (lf 7046766631) (lf 1026933971449659420) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 927843783860142138) (lf 7047094345) (lf 7047094345)) (node (lf 15906709713) (lf 7969741114352389636108) (lf 15906709713) (lf 15906709713))) (node (node (lf 7600842271574581174406) (lf 1144009971924451374) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 9371783745845017919518) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 9298194957620464107604) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 14765113358) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 116557159006292) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 9371900847131911159852) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777753) (lf 140752723279892) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 7231844337501482516506) (lf 3178773) (lf 3178773))) (node (node (lf 105014166282395) (lf 94564040146972) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650795946142) (lf 927840487338524724) (lf 139650795946142) (lf 139650795946142)) (node (lf 135805324288199) (lf 16845881406) (lf 135805324288199) (lf 135805324288199)) (node (lf 3490133) (lf 1153018272770555942) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1253521) (lf 117656804573212) (lf 17181769832) (lf 1253521)) (node (lf 1400875) (lf 125351037190172) (lf 1400875) (lf 1400875)) (node (lf 6107553867) (lf 9298122885732774887482) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 8560172032700990390284) (lf 974931) (lf 974931))) (node (node (lf 14026940559) (lf 8053506053) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 963857189729648670) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 1144040757645852762) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 990879888884105236) (lf 2072827) (lf 2072827))) (node (node (lf 12416393365) (lf 139646903238746) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998013082) (lf 954858784151748654) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558312547387064346) (lf 1022435873004388378) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3178789) (lf 14765211674) (lf 3178789) (lf 3178789))) (node (node (lf 10805829785) (lf 95665565057052) (lf 10805829785) (lf 10805829785)) (node (lf 13624729795) (lf 1144013269855305780) (lf 13624729795) (lf 13624729795)) (node (lf 15638257833) (lf 124809335472216) (lf 15638257833) (lf 15638257833)) (node (lf 3318163) (lf 990893084902883376) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1153029269094957112) (lf 1204357)) (node (lf 99517413531813) (lf 6040240156) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167501956) (lf 116554273030198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859755) (lf 81373255860236) (lf 1859755) (lf 1859755))) (node (node (lf 7453250302387237781643) (lf 1134993975837704197) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 9297933719155262193694) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 8486466156383682871372) (lf 121510062301325) (lf 121510062301325)) (node (lf 9224480056518695862450) (lf 82472901722126) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 102263642062906) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8412526040109193527340) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 15234859020) (lf 121510599237829) (lf 121510599237829)) (node (lf 1153061709118619838) (lf 17181081620) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 102265185853578) (lf 139646903238776) (lf 102265185853578) (lf 102265185853578)) (node (lf 8388976669) (lf 9298122879135705120814) (lf 8388976669) (lf 8388976669)) (node (lf 140752254075040) (lf 1044959918857977888) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522871) (lf 101165807632416) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3416479) (lf 1153040264614051902) (lf 303109)) (node (lf 127004935774371) (lf 927853678659469340) (lf 127004935774371) (lf 127004935774371)) (node (lf 8486430125394151096454) (lf 139646433427510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484325) (lf 6789122472035066576908) (lf 16980484325) (lf 16980484325))) (node (node (lf 43433863553039) (lf 1144008872278605868) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 86869472100382) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 9298185947122674466894) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16443547829) (lf 1153012773601722382) (lf 16443547829) (lf 16443547829))) (node (node (lf 47832447049751) (lf 1144026464464650316) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7822338316140471222316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104419007622332438) (lf 140752723230734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 990893083158052886) (lf 3260681) (lf 3260681))) (node (node (lf 34636831121435) (lf 1035914782559158300) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 7600896326860307644468) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108474179749) (lf 1022421580829409328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490125) (lf 1044956070567280672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 335889) (lf 98964972404764) (lf 8560262136579375169606) (lf 335889)) (node (lf 7046832169) (lf 1144027563506122780) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 9298086856935755857978) (lf 14564270279) (lf 14564270279)) (node (lf 17248886993) (lf 990888684440387596) (lf 17248886993) (lf 17248886993))) (node (node (lf 2214731791) (lf 954862085975212084) (lf 2214731791) (lf 2214731791)) (node (lf 855780697969082510) (lf 918821193455861790) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 139654554501334) (lf 5682272796012252938260) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5972893719) (lf 1026938371845161046) (lf 5972893719) (lf 5972893719)) (node (lf 12416516248) (lf 94566053789740) (lf 12416516248) (lf 12416516248)) (node (lf 66526426865689) (lf 1022421579084578838) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293461) (lf 1153009475872096282) (lf 3293461) (lf 3293461))) (node (node (lf 87421577519247) (lf 1135001672419213340) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 8412670159695316156468) (lf 4228325425) (lf 4228325425)) (node (lf 1108013067185963174) (lf 140752723673156) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3473751) (lf 1153022670817132582) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 11611234467) (lf 139646433181724) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 102262635184186) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 990910674673270796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879587985) (lf 138547391594550) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1144001175227154462) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 9372081021903331885156) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 96766955749396) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14564139161) (lf 1135032459483644004) (lf 14564139161) (lf 14564139161)) (node (lf 483373) (lf 1135002771930923054) (lf 483373) (lf 483373)) (node (lf 16980353237) (lf 16845586458) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 6789140497428692369440) (lf 3211559) (lf 3211559))) (node (node (lf 2617548835) (lf 837768490630152220) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 963872580610506806) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 140752723837016) (lf 909421) (lf 909421)) (node (lf 3424613) (lf 990896383437815856) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 990910677626060856) (lf 1204359)) (node (lf 6641602578041397330052) (lf 138546787041308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1035945568885194806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126029664382959786) (lf 7969669056758351577100) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 80999653353768227677749252) (lf 94566925910060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 6862999530218191224862) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629901) (lf 1144026463994593356) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121131093) (lf 990876589946519566) (lf 8121131093) (lf 8121131093))) (node (node (lf 83417800140907063963435012) (lf 1144016568994218042) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 954857684640120876) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510330671253) (lf 1022399588314824718) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249067261) (lf 7969687076654419230742) (lf 17249067261) (lf 17249067261))) (node (node (lf 18143888236557) (lf 1144052852877934716) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341791) (lf 9298194936729743179822) (lf 4228341791) (lf 4228341791)) (node (lf 827491) (lf 1022431475628900388) (lf 827491) (lf 827491)) (node (lf 3350935) (lf 990896382364074016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3359103) (lf 1153049060707205182) (lf 1351813)) (node (lf 8486285992611741450374) (lf 1026932871938015260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 7896125300132025040954) (lf 1646665) (lf 1646665)) (node (lf 16980484269) (lf 990879888347234316) (lf 16980484269) (lf 16980484269))) (node (node (lf 81605370723237347941498886) (lf 954858787440328750) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943850287122137102) (lf 7600896314765679738910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 9372081009808703979598) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 1153022669206519822) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 963883579015348302) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 7822347323339725979692) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1022407285298987028) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 104463671476246) (lf 3195149) (lf 3195149))) (node (node (lf 17044242358287) (lf 783720896249823260) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911243935) (lf 9297996781644673400884) (lf 105015911243935) (lf 105015911243935)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490127) (lf 990888686051000356) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1187975) (lf 102263507337244) (lf 8560262142076933308496) (lf 1187975)) (node (lf 12416524455) (lf 1035944469373550620) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 8486457139288823463994) (lf 15638012101) (lf 15638012101)) (node (lf 140753327947984) (lf 7969822179145682452492) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 3288473613) (lf 1135006071070359604) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 927828392710619166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712335) (lf 8486529212276024311894) (lf 1712335) (lf 1712335)) (node (lf 13872496543863466164280) (lf 6789095454835348815892) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825475609) (lf 117656804851798) (lf 3825475609) (lf 3825475609)) (node (lf 3959840795) (lf 9298194935630231552044) (lf 3959840795) (lf 3959840795)) (node (lf 119311441764553) (lf 124809334931478) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277079) (lf 990893083426488346) (lf 3277079) (lf 3277079))) (node (node (lf 720663361889681550) (lf 837765192095219740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 466977) (lf 963869282344288308) (lf 466977) (lf 466977)) (node (lf 66527500755045) (lf 15235334214) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277145) (lf 108862791794726) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 138546786828293) (lf 1006739467) (lf 1006739467)) (node (lf 12550791339) (lf 1144039658134208540) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921869) (lf 9298185936127558189114) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 140752253452300) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 139647037456438) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1134993975838441502) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 1022398488668962828) (lf 14295916691) (lf 14295916691)) (node (lf 1153060609606975724) (lf 990893083023835156) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 50029859676187) (lf 1135033558256893957) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959857181) (lf 7822257252446690033710) (lf 3959857181) (lf 3959857181)) (node (lf 14832836817) (lf 1022413883174158368) (lf 14832836817) (lf 14832836817)) (node (lf 3359023) (lf 8560036935707285307424) (lf 3359023) (lf 3359023))) (node (node (lf 11476983971) (lf 963869282075574300) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 1135009369000722486) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909411) (lf 2097379) (lf 909411) (lf 909411)) (node (lf 3424615) (lf 990906279042613296) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90119) (lf 3359083) (lf 7305766438277950718008) (lf 90119)) (node (lf 55528894341157) (lf 1135006070465789980) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 1135019264605519926) (lf 117111747322053) (lf 117111747322053)) (node (lf 811051) (lf 990869992742436876) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 139646903238684) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 139646433427484) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1135009369001230394) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 81373390077966) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 963872583764852794) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 810742494550982700) (lf 3557187605) (lf 3557187605)) (node (lf 48933972254741) (lf 1022413881831981068) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884832141422) (lf 1153025968144105492) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738740763) (lf 1144040758115811430) (lf 50031738740763) (lf 50031738740763)) (node (lf 434205) (lf 9297996778346138517550) (lf 434205) (lf 434205)) (node (lf 17248788641) (lf 1022425977802244128) (lf 17248788641) (lf 17248788641)) (node (lf 3211569) (lf 990888685782564896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3473785) (lf 17181376568) (lf 1597579)) (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 139646433181750) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389501005) (lf 6789095450437302304780) (lf 8389501005) (lf 8389501005))) (node (node (lf 112711552868493) (lf 963864887183458348) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 810734802398773278) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 9298113889528636407886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564565) (lf 7231844330904412749838) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136283283) (lf 963882479369502796) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296204436) (lf 7896044227642150830124) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9002984002601856041108) (lf 1022421578547707918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3416479) (lf 7231844335302459260950) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 837756396002066460) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228243487) (lf 927840484519755828) (lf 4228243487) (lf 4228243487)) (node (lf 1859747) (lf 1022418281623388198) (lf 1859747) (lf 1859747)) (node (lf 3342661) (lf 107762877497376) (lf 3342661) (lf 3342661)))) (node (node (node (lf 581639) (lf 3506559) (lf 8560262135479863541828) (lf 581639)) (node (lf 2751782949) (lf 954876376337989660) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 9371864826031473524794) (lf 5973286981) (lf 5973286981)) (node (lf 8523735119) (lf 7010501415318493364236) (lf 8523735119) (lf 8523735119))) (node (node (lf 6420178585566483398790) (lf 1135002772535476270) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 8486340030305348829214) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813011087502) (lf 1026937271326900308) (lf 113813011087502) (lf 113813011087502)) (node (lf 8523800631) (lf 108861181181966) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 116557158760532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639541) (lf 7896161321232462676012) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 1022435872601735188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 17181098006) (lf 3211535) (lf 3211535))) (node (node (lf 10551816850933027127310) (lf 927836086473162780) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139650796044462) (lf 918833288083767348) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798886) (lf 1044959920468590648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 6789194543922755797030) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253509) (lf 116557158711324) (lf 14765719640) (lf 1253509)) (node (lf 12416589993) (lf 117655797940252) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 8412679170193105797178) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 104463000387596) (lf 974965) (lf 974965))) (node (node (lf 9731956877) (lf 116557158711350) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 9298113863140357341214) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9372081014206750490710) (lf 14027432081) (lf 14027432081)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 8926462042) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 837765192095285294) (lf 105015911211163) (lf 105015911211163)) (node (lf 977398781112287384) (lf 1022408385213284378) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211553) (lf 1153030366593335322) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 95663551791132) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1026919679140855860) (lf 13356277955) (lf 13356277955)) (node (lf 15638257893) (lf 15235416144) (lf 15638257893) (lf 15638257893)) (node (lf 3473755) (lf 7010591507102250238000) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 1153025970560024632) (lf 286739)) (node (lf 125905424130211) (lf 113254932594716) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412634141899923931268) (lf 113257751363638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941707) (lf 7010429357724455305228) (lf 1941707) (lf 1941707))) (node (node (lf 13624270987) (lf 837756401169678366) (lf 13624270987) (lf 13624270987)) (node (lf 3020201997) (lf 7822194193255813709854) (lf 3020201997) (lf 3020201997)) (node (lf 121509793849485) (lf 954875277229064268) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 7010438366023221690382) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 1035930177802911802) (lf 12013723795) (lf 12013723795)) (node (lf 3557072917) (lf 7822230229749414133804) (lf 3557072917) (lf 3557072917)) (node (lf 121510330785989) (lf 1022435872064864268) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902529086) (lf 1153040261795479572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 837756402512576650) (lf 138547391594616) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1024029) (lf 9298086850338686091310) (lf 1024029) (lf 1024029)) (node (lf 17248690337) (lf 138003474546720) (lf 17248690337) (lf 17248690337)) (node (lf 3408183) (lf 7674674284960909033504) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 114361960628286) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 102262634922012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044291) (lf 1135033558256894006) (lf 127008023044291) (lf 127008023044291)) (node (lf 2072813) (lf 84671790792716) (lf 2072813) (lf 2072813))) (node (node (lf 918828891447050372) (lf 94566926450732) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189316623) (lf 963857187447685150) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 9371909873022863589454) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980549845) (lf 7305658328797149446158) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087049461892) (lf 112158239719429) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 9297996777246626889772) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 15234875406) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 990883187553255446) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 963857187447488540) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 1135006070465806388) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280612) (lf 1044959919260631078) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375437) (lf 118757993938976) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1630343) (lf 94567060045852) (lf 7969930297422576746566) (lf 1630343)) (node (lf 3825541157) (lf 1035941170838618140) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 8412643141396086767674) (lf 7047159881) (lf 7047159881)) (node (lf 17248919761) (lf 990883186882166796) (lf 17248919761) (lf 17248919761))) (node (node (lf 7600842271574514024582) (lf 98964972421172) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 7600977379558972555294) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513254010252492816) (lf 9371981933915436531796) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114783975) (lf 140752253468686) (lf 17114783975) (lf 17114783975))) (node (node (lf 1677910037) (lf 1135023663256404052) (lf 1677910037) (lf 1677910037)) (node (lf 12416614568) (lf 963864884297777196) (lf 12416614568) (lf 12416614568)) (node (lf 66526426882133) (lf 1022401787874983958) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157))) (node (node (lf 88521357582479) (lf 1026915279751708700) (lf 88521357582479) (lf 88521357582479)) (node (lf 516153) (lf 9298086853637220974644) (lf 516153) (lf 516153)) (node (lf 135805324288167) (lf 1044959920871243838) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359063) (lf 7231952430489609371686) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1384593) (lf 9060433948) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 126450683035676) (lf 3154485291) (lf 3154485291)) (node (lf 13893214411) (lf 9371909862027747311674) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 1153029266142167052) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 8926462006) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 9298122870339612098590) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 138546787582042) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 87970862596116) (lf 2089211) (lf 2089211))) (node (node (lf 14563877013) (lf 125352379449349) (lf 14563877013) (lf 14563877013)) (node (lf 1126002723126591642) (lf 95663551856686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558312547386998810) (lf 124809334964250) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3195173) (lf 140752253567002) (lf 3195173) (lf 3195173))) (node (node (lf 10805829777) (lf 1135002771930857500) (lf 10805829777) (lf 10805829777)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 15638241481) (lf 15235481688) (lf 15638241481) (lf 15638241481)) (node (lf 3514795) (lf 101166881374256) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 108863999754296) (lf 1335429)) (node (lf 125905692598437) (lf 125351036895260) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 116556286296118) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 1153002877862707212) (lf 2056395) (lf 2056395))) (node (node (lf 1155085) (lf 1134993975837704199) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9297942726354516951070) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9298122895628379537484) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 5903651735997144842254) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 1135009369605242938) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 810742498980167724) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 1044959917515800588) (lf 121510599237781) (lf 121510599237781)) (node (lf 140754603163838) (lf 5903651740395191353366) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 102264984453258) (lf 1144052852273938437) (lf 102264984453258) (lf 102264984453258)) (node (lf 1564735) (lf 1026916379263713326) (lf 1564735) (lf 1564735)) (node (lf 140752254009504) (lf 140752723378208) (lf 140752254009504) (lf 140752254009504)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881)))) (node (node (node (lf 565253) (lf 3441021) (lf 14765506622) (lf 565253)) (node (lf 127005338443943) (lf 954875276826345500) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 1144052852273938486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 7010483400919983849484) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 810743599364210734) (lf 43433863667727) (lf 43433863667727)) (node (lf 91276186993368266130636814) (lf 1134993975837900830) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300615) (lf 9298194954321929224270) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443416757) (lf 990888684574605326) (lf 16443416757) (lf 16443416757))) (node (node (lf 84022336846697872777953286) (lf 954876376337989637) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855638) (lf 7896125292435443646508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 140747018821646) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 101165136543766) (lf 3293449) (lf 3293449))) (node (node (lf 18144022421519) (lf 86869471903772) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 7896044232040197341236) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041039229124) (lf 1022425978875985968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359055) (lf 140752253616160) (lf 3359055) (lf 3359055)))) (node (node (node (lf 598033) (lf 98965106622492) (lf 14765572166) (lf 598033)) (node (lf 7046897705) (lf 963886874261880860) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9371873833230728282170) (lf 15638012103) (lf 15638012103)) (node (lf 17248886961) (lf 7010591487311040937996) (lf 17248886961) (lf 17248886961))) (node (node (lf 3288473615) (lf 963869285229969460) (lf 3288473615) (lf 3288473615)) (node (lf 855780147877691534) (lf 9298077834343338311710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858316945) (lf 117655797973078) (lf 114912858316945) (lf 114912858316945)) (node (lf 66528440295513) (lf 5903633724897170210836) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214797333) (lf 1035945570965700694) (lf 2214797333) (lf 2214797333)) (node (lf 101716906541208) (lf 1135001672419590188) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691760790363645214744) (lf 1022425977131155478) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326229) (lf 990883187821690906) (lf 3326229) (lf 3326229))) (node (node (lf 105014032031895) (lf 1144008871808172060) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 954862085102796852) (lf 4228325409) (lf 4228325409)) (node (lf 1044962122311188646) (lf 140750642700356) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490135) (lf 990896382766727206) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646761) (lf 8053293061) (lf 1646761) (lf 1646761)) (node (lf 12550774955) (lf 1035953265466703900) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 1135009369000984634) (lf 13893197963) (lf 13893197963)) (node (lf 2023669) (lf 1153040261258608652) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 138546787041287) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 9298185920734395400222) (lf 3691405331) (lf 3691405331)) (node (lf 6107586579) (lf 1144040757646000230) (lf 6107586579) (lf 6107586579)) (node (lf 141304224719069) (lf 7231952420594004721684) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7969822190145161576596) (lf 1144039658604183652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 483357) (lf 1144009971319881774) (lf 483357) (lf 483357)) (node (lf 16980353229) (lf 1044959918455324698) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 7010501426313609642016) (lf 3227943) (lf 3227943))) (node (node (lf 3422855203) (lf 918833285130780700) (lf 3422855203) (lf 3422855203)) (node (lf 55531042086981) (lf 102260621656118) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 1859804) (lf 893027) (lf 893027)) (node (lf 3457381) (lf 104465416306736) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 118759604551736) (lf 1335431)) (node (lf 8412490009117514285188) (lf 139646432886812) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 117655797940278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 990874390789013516) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 837764097616855084) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 7527082316872943042590) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 9298194953222417596492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121131061) (lf 84671925010446) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980732527781374738436) (lf 927853678659469317) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 94564040228908) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 134704470204565) (lf 1022401787338113038) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105599) (lf 990876590483390486) (lf 2105599) (lf 2105599))) (node (node (lf 2214830107) (lf 774706000279355420) (lf 2214830107) (lf 2214830107)) (node (lf 8523341883) (lf 1135002771931463726) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 15235055652) (lf 843875) (lf 843875)) (node (lf 3522881) (lf 104464342564896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3383707) (lf 108864805060676) (lf 1613957)) (node (lf 1035920284480454790) (lf 1035940071326973980) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436416071) (lf 918836584605384762) (lf 5436416071) (lf 5436416071)) (node (lf 15906480301) (lf 87970325725196) (lf 15906480301) (lf 15906480301))) (node (node (lf 113810124972175) (lf 963865986695086126) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 7822257243650597011486) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114363102478534) (lf 9298122900026426048596) (lf 114363102478534) (lf 114363102478534)) (node (lf 8121147479) (lf 990896381156114446) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 113258624122958) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 7896134299634698403884) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 1022408384810631188) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 1153025968278323222) (lf 3244301) (lf 3244301))) (node (node (lf 34636696870935) (lf 810742494416699420) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866543) (lf 9371783757939645825076) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003074083391570215076) (lf 1022421581366280248) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 8560081973902582349860) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1253511) (lf 102263641554972) (lf 14765654096) (lf 1253511)) (node (lf 15637749927) (lf 116556286296092) (lf 15637749927) (lf 15637749927)) (node (lf 14564335817) (lf 954865383637680186) (lf 14564335817) (lf 14564335817)) (node (lf 140753327947952) (lf 990893082486964236) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 5435957261) (lf 1135006071204577332) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 9298086841542593069086) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448465) (lf 9298185951520720978006) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543863466033208) (lf 7010456383720266088468) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972959257) (lf 1135024762163740677) (lf 5972959257) (lf 5972959257)) (node (lf 3959775259) (lf 1135001672419835948) (lf 3959775259) (lf 3959775259)) (node (lf 14564384969) (lf 15234940950) (lf 14564384969) (lf 14564384969)) (node (lf 3293463) (lf 990896381961420826) (lf 3293463) (lf 3293463))) (node (node (lf 855771900802187414) (lf 918829986595848220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 401441) (lf 9298122882434240004148) (lf 401441) (lf 401441)) (node (lf 66527500755017) (lf 1044959921408114758) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342681) (lf 114360350015526) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1812045835) (lf 138547391594524) (lf 1812045835) (lf 1812045835)) (node (lf 11745452171) (lf 126451891093532) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 9371972912422530613306) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 17181016076) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 918836587625283642) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1144001175227400222) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1022401787203895308) (lf 14430134467) (lf 14430134467)) (node (lf 1153060609606975708) (lf 101165002326036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50029725442067) (lf 1135033558861054054) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959791645) (lf 7896044228741662457902) (lf 3959791645) (lf 3959791645)) (node (lf 17248788697) (lf 828750299010629664) (lf 17248788697) (lf 17248788697)) (node (lf 3408175) (lf 6789194540624220913696) (lf 3408175) (lf 3408175))) (node (node (lf 12013854883) (lf 98962086723612) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342723) (lf 1144016568389681206) (lf 112713432342723) (lf 112713432342723)) (node (lf 1007727) (lf 140753059471464) (lf 1007727) (lf 1007727)) (node (lf 3457383) (lf 14765391920) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155659) (lf 3391851) (lf 7969849224932702535736) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1144013269854748700) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 1144026463994478646) (lf 125908377215173) (lf 125908377215173)) (node (lf 614443) (lf 5682263784414951669772) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 139646432673799) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 1144052852273938460) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1144016568390189114) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 5682272792713718054926) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 963872583899070522) (lf 12013707411) (lf 12013707411)) (node (lf 3825639461) (lf 6862999537914772619308) (lf 3825639461) (lf 3825639461)) (node (lf 12544308436063486623812) (lf 828739303894351884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 14093884496544902529086) (lf 107762072190996) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 1144040757645852679) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1024053) (lf 9371783754641110941742) (lf 1024053) (lf 1024053)) (node (lf 17248755921) (lf 1022431475360464928) (lf 17248755921) (lf 17248755921)) (node (lf 3309873) (lf 96767761055776) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3506553) (lf 107764890763326) (lf 1335443)) (node (lf 30239724216359) (lf 102260621656092) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 1135032458745249846) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 7010456379322219577356) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 94566926204972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 9371900865823608832078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852564533) (lf 7674566188674247294990) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136316053) (lf 112159112249420) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 837764094731173932) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 1022431474152505358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 990879889018322966) (lf 3514795) (lf 3514795))) (node (node (lf 2214830101) (lf 918821190502694940) (lf 2214830101) (lf 2214830101)) (node (lf 8523341871) (lf 954862082686631988) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 1022421580158320678) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 1153030366995988512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1171591) (lf 3539327) (lf 14765555780) (lf 1171591)) (node (lf 3288670247) (lf 963883575726948380) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 7822347331036307374138) (lf 7047028805) (lf 7047028805)) (node (lf 8523735087) (lf 7231862344203410636812) (lf 8523735087) (lf 8523735087))) (node (node (lf 7600770206283894702214) (lf 1135002772669693998) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318524477583) (lf 837756400163045406) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 9298185950421209350228) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 1153030365788028942) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 1026937272199315540) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8120639513) (lf 954857685043019820) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270018969750) (lf 15234924564) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3244303) (lf 6789122479731647971354) (lf 3244303) (lf 3244303))) (node (node (lf 88521357615255) (lf 954857684640038940) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796044446) (lf 9298077846437966217268) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214755541699262988326) (lf 140749837197368) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424597) (lf 990888686185218086) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1384581) (lf 116557292929052) (lf 17181638744) (lf 1384581)) (node (lf 15637815465) (lf 1135024762163740700) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 8486466146488078221370) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 1153025967607234572) (lf 958547) (lf 958547))) (node (node (lf 10805715087) (lf 117656670355510) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 9371900839435329765406) (lf 11879686313) (lf 11879686313)) (node (lf 1712329) (lf 1135032458745249882) (lf 1712329) (lf 1712329)) (node (lf 1007707) (lf 7010483405318030360596) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 138547391594586) (lf 14563877015) (lf 14563877015)) (node (lf 1126004372998078634) (lf 918829986595913774) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 50033349713947) (lf 1022425977399590938) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 990906277566218266) (lf 3244321) (lf 3244321))) (node (node (lf 2214846493) (lf 1026916379263352860) (lf 2214846493) (lf 2214846493)) (node (lf 13624713411) (lf 9371972909123995729972) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659625) (lf 1044959922079203408) (lf 128108608659625) (lf 128108608659625)) (node (lf 3490139) (lf 7674674293757002055728) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7969876246530466807864) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 116553870131228) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670170696942895236) (lf 1135020364117164086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941675) (lf 7969660049559096819724) (lf 1941675) (lf 1941675))) (node (node (lf 11476885643) (lf 954849991347306526) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 7895981169550786134046) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 9298113888429124780108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859763) (lf 7231799294908138962958) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 1035930177937129530) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 7896017206044386557996) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330785941) (lf 124809334849548) (lf 121510330785941) (lf 121510330785941)) (node (lf 141304358953151) (lf 14765162516) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 86871821664394) (lf 138546787581959) (lf 86871821664394) (lf 86871821664394)) (node (lf 3557138461) (lf 9371873826633658515502) (lf 3557138461) (lf 3557138461)) (node (lf 140752254075088) (lf 15235022880) (lf 140752254075088) (lf 140752254075088)) (node (lf 3424567) (lf 7969822190140798730272) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3375485) (lf 1153035866567475262) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1135009369000722460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023109831) (lf 1144040757645852726) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941709) (lf 1153006176397639692) (lf 1941709) (lf 1941709))) (node (node (lf 918828891648401540) (lf 1135001673023848492) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 61026184060967) (lf 86867458834462) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364581849158054887438) (lf 1135020364117262414) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16980549813) (lf 990883187016384526) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087250813060) (lf 112159112495180) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680279) (lf 9371783753541599313964) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419557713788998) (lf 1044959917650018318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211529) (lf 1153012774138593302) (lf 3211529) (lf 3211529))) (node (node (lf 18144022454295) (lf 86867458637852) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705591) (lf 1144013269854765108) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 140752723427366) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440973) (lf 1153040262600785952) (lf 3440973) (lf 3440973)))) (node (node (node (lf 139271) (lf 95666437472284) (lf 8560226107782356140102) (lf 139271)) (node (lf 7046766629) (lf 113257751363612) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 8486430117691059191866) (lf 13490512069) (lf 13490512069)) (node (lf 17248919729) (lf 6789194529629104635916) (lf 17248919729) (lf 17248919729))) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 855780697969082534) (lf 7822338308443889827870) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1513254010118275088) (lf 1135023662652391508) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 17114783959) (lf 17181032462) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797335) (lf 1144030862511161428) (lf 2214797335) (lf 2214797335)) (node (lf 12416614552) (lf 963864886311043116) (lf 12416614552) (lf 12416614552)) (node (lf 66526426882121) (lf 1022405086409916438) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227925) (lf 990879889286758426) (lf 3227925) (lf 3227925))) (node (node (lf 105014166282391) (lf 1035922479140667420) (lf 105014166282391) (lf 105014166282391)) (node (lf 516145) (lf 7896161325630509187124) (lf 516145) (lf 516145)) (node (lf 128108608413863) (lf 15235317828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408215) (lf 990893084231794726) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1646737) (lf 125353251864604) (lf 1646737) (lf 1646737)) (node (lf 3959808043) (lf 8053800988) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 1026922976333479994) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 1153030365653811212) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 8053506055) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 86869472395294) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1144052852273938522) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 1153009475469443092) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 125353252028516) (lf 12416458905) (lf 12416458905)) (node (lf 9224227823600260169882) (lf 1026916379263418414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 138003474497562) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3309861) (lf 17181130778) (lf 3309861) (lf 3309861))) (node (node (lf 88521290481808) (lf 1144009971319816220) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161633475) (lf 927843783054671926) (lf 14161633475) (lf 14161633475)) (node (lf 15638241449) (lf 1044959922616074328) (lf 15638241449) (lf 15638241449)) (node (lf 3375461) (lf 8560118009296671146032) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 990906279579484216) (lf 1597573)) (node (lf 125906229469349) (lf 126450682740764) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1135023662652096566) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056363) (lf 5903633720499123699724) (lf 2056363) (lf 2056363))) (node (node (lf 42334217707533) (lf 783720902088310828) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 9371729702649489375262) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 9371909871923351961676) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389599349) (lf 7010456380421731205134) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1135009369739460666) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 140752723214348) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204511772862) (lf 7010456384819777716246) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 837756402512576650) (lf 1144052852743716988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341815) (lf 1135002771931217966) (lf 4228341815) (lf 4228341815)) (node (lf 140751985574048) (lf 1022408385884373028) (lf 140751985574048) (lf 140751985574048)) (node (lf 3440955) (lf 1153022670414479392) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3473789) (lf 140752253861950) (lf 1155205)) (node (lf 127005338427555) (lf 963882476215304220) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489772093574) (lf 7600977394952135344186) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906676909) (lf 7674566187574735667212) (lf 15906676909) (lf 15906676909))) (node (node (lf 81604190059559036492267526) (lf 837765197128482862) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 1144001175226859550) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 1135020364117508174) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 954876376337989639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 9298077842039919706156) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 1022401787740766228) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 1153022669743390742) (lf 3326217) (lf 3326217))) (node (node (lf 34636831121431) (lf 1134993975837704220) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672799) (lf 837768492777685044) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041039229092) (lf 1022431476434206768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440975) (lf 17181179936) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335897) (lf 8925921308) (lf 17181491270) (lf 335897)) (node (lf 11342766245) (lf 116554273030172) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 7896161328929044070458) (lf 14027399365) (lf 14027399365)) (node (lf 15638077617) (lf 7231952416195958210572) (lf 15638077617) (lf 15638077617))) (node (node (lf 5435957263) (lf 1026919680013271092) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 9371864810638310735902) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1135024762163773526) (lf 14027448521) (lf 14027448521)) (node (lf 66527500640313) (lf 7969669061156398088212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1144008871808548908) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495359512) (lf 1022431474689376278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162391) (lf 990888685379911706) (lf 3162391) (lf 3162391))) (node (node (lf 105014032031887) (lf 810743593928343580) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228259873) (lf 9298113875234985246772) (lf 4228259873) (lf 4228259873)) (node (lf 1108012517094375590) (lf 1022431477910601798) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178841) (lf 1153025969352065062) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7379454317793767374980) (lf 8926461980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 125352379449372) (lf 11611234443) (lf 11611234443)) (node (lf 927853687049044106) (lf 1144016568389943354) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 14765096972) (lf 2056437) (lf 2056437))) (node (node (lf 14027202705) (lf 138547525812278) (lf 14027202705) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 9298194927933650157598) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430150867) (lf 9372081023002843512934) (lf 14430150867) (lf 14430150867)) (node (lf 139104664527069) (lf 7674674278363839266836) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269787) (lf 1144039658738401380) (lf 1269787) (lf 1269787)) (node (lf 1024059) (lf 7527109347266800336942) (lf 1024059) (lf 1024059)) (node (lf 139103053717709) (lf 1022407286104293408) (lf 139103053717709) (lf 139103053717709)) (node (lf 3260711) (lf 6789149504627947126816) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 927840484519739420) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 1035930175722176566) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 17181728988) (lf 893003) (lf 893003)) (node (lf 3506533) (lf 1153025970023153712) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1153040264211398712) (lf 1597575)) (node (lf 8412526037914533249156) (lf 918836583665713180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 1135024762163740726) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501029) (lf 82472767504396) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017446539126980612) (lf 918828890909671468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 7600869293167915466782) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9371981929517390020684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840614172431630340) (lf 927853682350473292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098979476296319124) (lf 1135001672419295276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 1022405085873045518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105597) (lf 84672461881366) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 783713199668314140) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 1144009971320422446) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 1044959919126413348) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 1153025968949411872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 122887) (lf 3408255) (lf 7969930296323065118788) (lf 122887)) (node (lf 1035923583082487942) (lf 112158239719452) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5973286983) (lf 8486421110491804434490) (lf 5973286983) (lf 5973286983)) (node (lf 8523735143) (lf 1153009474932572172) (lf 8523735143) (lf 8523735143))) (node (node (lf 113811198713999) (lf 95666437832750) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 7896044219945569435678) (lf 97318524510375) (lf 97318524510375)) (node (lf 936862535504150670) (lf 9371909876321398472788) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 104463134605326) (lf 8121147447) (lf 8121147447))) (node (node (lf 118208171532435) (lf 1135020364855738446) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136309) (lf 927836087278747692) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270019068102) (lf 1022418280415428628) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260685) (lf 1153030366324899862) (lf 3260685) (lf 3260685))) (node (node (lf 34636696870927) (lf 94561624227868) (lf 34636696870927) (lf 34636696870927)) (node (lf 140200551866527) (lf 7822338320538517733428) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892455) (lf 1022435875017654328) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7231952429390097743908) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 112159112134684) (lf 1044956073788506192) (lf 1384583)) (node (lf 11879653541) (lf 1135023662652096540) (lf 11879653541) (lf 11879653541)) (node (lf 15638077641) (lf 9298113878533520130106) (lf 15638077641) (lf 15638077641)) (node (lf 129757943038128) (lf 8560117989505461846028) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3288604689) (lf 1144013270325116980) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526737) (lf 9371873817837565493278) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448465) (lf 1035945570093285462) (lf 14027448465) (lf 14027448465)) (node (lf 13872496543862660726840) (lf 7969687075554907602964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5973155865) (lf 1135024762768031830) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 9372080991117006307372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 1044959918186889238) (lf 14564384921) (lf 14564384921)) (node (lf 3162395) (lf 104463939911706) (lf 3162395) (lf 3162395))) (node (node (lf 855771900802187406) (lf 927837185984806940) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 3825606689) (lf 98964100300852) (lf 3825606689) (lf 3825606689)) (node (lf 66527500738633) (lf 140752723689542) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 14765309990) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1812062219) (lf 138546786828295) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 1135033558256893980) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 1035930176930496570) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056439) (lf 5534689832924518449166) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 927843786880041018) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 9372080983420424912926) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1022405085738827788) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609606910172) (lf 1153022669609173012) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738724379) (lf 1135033558256893959) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389091373) (lf 837765194242801710) (lf 8389091373) (lf 8389091373)) (node (lf 14832836769) (lf 1022418281220735008) (lf 14832836769) (lf 14832836769)) (node (lf 3440943) (lf 7010555469509138186272) (lf 3440943) (lf 3440943))) (node (node (lf 8338730055520019054755) (lf 1026919677798285340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289283) (lf 954875276826345526) (lf 117111747289283) (lf 117111747289283)) (node (lf 909387) (lf 5903597691702104670220) (lf 909387) (lf 909387)) (node (lf 3506535) (lf 1044956071641022512) (lf 3506535) (lf 3506535)))))))
set_option maxRecDepth 524288 in
private def p30083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11641f84f4b833206947154f0b88da1302784cf0b1d0a12ac7844f259d7e40b425590289d4b3a9479281bb1e9546767a78f2703763aa28cdc0190036063a8ccc4d30cc1465e83887eea32b167432186c9045217128c9c037007a138c253519188d641d28c7c19f1ac53ee61cf82ef067a166c32186c904523ee419985d90f2617143cf8800a31b3bbc71f819f1ea5462e26d8660a31313c42b547b9901e1ee28c3d1492305461601b803b05c209c414f518385de0cf419947978f2e19ca3bdc83d0ef545ae1228dac814301648b580a0a303136c32d4fcd823221f27dcc03b007a3ee47e885a91f991fd640787f4a2ff1bb437782c9079145f631f85c2a2f71bb437782c907891cc640d873100b145e62669155a2aa01623b6c0590eda081a8bbc7f3104620d28bac16500ed45ce162823aa2e314dc0f0516f8fae1d5e4158756a2db1ff43f248139066204c339474d905a1d328b5d15d0e5d45a607d8136a13b1bb484e50bd82ce050239dd0bd0e75459e2748076a2cb0cd4420878f90461e3a8b1c38507122c5a8b0c6a7102b208c40a86728e8720ac3a147d98fb2206c3b3515f873a0e8c5fd47bf8f7e4576416873aa2b708a45fd515982e203cc03b476d8eda1cba399c0590e661f6a8abc059099e4556398881b0f81454e02382d492ef25d44bb8076832705cc03b4191832600840c8515185c20b4a294d0750d4217dc37945218a4219ec294514f87da0f9428f51038dda440a8a6c6ed0d9a1c4a8a5c6e9075e446a865c6eb21950dfe1bf872b17711f4641187d08f771fb43dd47998f3e1e628a4c7910ffb203c3fe514785b20ae21bfc6310c5a2c541bf8be8a28b1bbc37d867d06cd1ed641e87b4a187167486151438d8218fc3825141882e170a873c83b21cd44fe33e82ff0a3e0ffc016513d84ca0d5289dc09907ea120a89cc4d3097d44de236849ca26b116c03b475f90561d7a899c73300b11e563f58794a24f13c429850898ab2449a839c6ef077a1c522e7c5cf0be11f7e317865a8e57280c395838d17d11cae5ef911f226615d42b9907314062f145ea87df08d21cac3d687ef212e2f9431083f50906026458a82750c764222405c80b0c1144ce88f9068a2631b3c388512f882e415a418c6e30d861c22392c725106141ce37385750ae62f145ea846920e5436e37384690c4a436a896c27b0c3544ae06184c0a253102424e512789ee150a892c67d0d22148a891c6ef04f60ef41b386850e2d448641e87dea23f1c7c87a8be8a1cf1b9c2b6856b0bfe439a385c6e50e154476322870aa2371b14384483b8dc620ec41f872b0e4a20bc3f0856d0ad617dc33386f2a233042c0a4511789f213ec0165115817a0baa889c26705d5444637783bf0e2d151e26d84c28a83151c34185408e0f191c37286c5076a1c1a887c47508e600b2886c6e50de61e0c885c6e50d8218fc38345c98b3a17221b6c6ef06d944262d0842f0da2175a883c46d21b9441638c8712a2070ef438951018b42169411d50ff869e1c12402c72b100a1822403c609056e201c419877c8fcf18c4859829d05c208ea393c7270fcd43f631290fb8dca43e4379882f0e561f7c41d9084a1f311ac32286e50cca199c38290910ad143de41987e0a1eb0e3450150f388e211bc01650f18e0a424684887e0a1df00a40c750ed8d2643ae04883ef022600b2874c7fb1081439e3358704a1cb168c2d2802ca1c71b0c38247b1901e1ec2870c5750c721bfa86fc189031600b286ec63d2159436e41f87250fc220ec395882f0de6199c2b450d98dca1c1a86bcf9f1e0a069473350d5818609ec1dd82d2a1a709ec16950c78b3e18dc8564783a18e20ea394c7290f051c36372826d0e1943461ec83328eff1dfc3fdc8230ff5433e13782b6a187105c2e447d38ffa203c3e9470d874e0b6438690c3056d433630487e5101e202a382c6e50e09432e2b986ad0df143263ef90c7907a20ba862c6e50e1a430c15d4781901e1e02861c781101e210a860c037021204a2399c80d0e6542fe1f28432864b00ec12b81f7043d0c6e18d867d064942f64168764821304240838692a1770be41b350b98d0a1a4429f50b7807205ac03b50a38b9e115485150b583ee0872859c25904ae0a72858cd85087a361a857c44f08a21272856c6ef04ea186a855c46d0c3542a613882d0a147012c85150a78096096c03b50a5820a04a2851c23d005610d2850c16f03dd427e026845500ed427637783c6a137029c054863d0539029e01b80a68edb20b43b6400b8096002a20cc257009607dc11e400b847a005403b40058096096411f400180160014000805908321cb43d3c82b0f4d426613a82a3053a0db404180ef0151425e37586330d561bea84ac6e50d8a0edc386509388be01da3cbc81510461e5a848c725107d12062338480a11f10a4016507d8b361a9c311907ca11b0be4191508b83ba0b240ed50898b360fd435284830b5e025410082a28b6b167c2da50878eb2206c3a350858dca191423587050cd615a23cec7290f39420e0c2835e838704cc0e15081843241fe2cf84090b7941f610285aea0f71b943ef87e10e561c94417883f0de617cc38247bd8e8620ac3de434f8c1220fc4198806869b0d3c038834ca0f30bfc11e50778d3a0d1436e50758dce41ce2778568a0e320f441d506f8d5a1c02836c3eb0871) (ReplayFast.packedGroup 6 0x18dc2de52678bee1bca932c4ed0a0d498e13a8366a4c30be4349525f84f60f2a92ec44b04aa45568aa84caa47f48fc404525b8e4e211438452438d72490a92cc83f0e4a1bca92bc61f0d3e1bca92ac08b0199494e13a90baa4a309fc1409116a49f0214053524d8d7248f2925c20f053948e62779238a49310bc25e524787524472922c6cd0e21490e34b9241a0f615a42fb85ff0de61e0c382523f8e4e211491e52398d4214a483d8569107e48e291ec3a90e1148ee8388569247317fc38252378bb210542e852358bb248ce2a586d8a4631f2c41c522f87ca10c2916c69909e215348be51dd8aea4772915c6cd08a611842e85229902a1f8c2b4522789ee147a912c25d0471488e1888128a4431414789521fa1ee15a290ec83f243743dc8c852198a9a14ba90bc6330d561be290ac6990b55484e2b8849ca423204c41f520f84f60b52906c33b0639478631991e0a2fb0fd48be520b81120312904c26106a5481e085920582ca0502901c4dd0b2d480601484328fff1a642ed86da8fab09d41b647bb88d613c43fc87ff21ee1eec3ea856f096606ec29951ff8ae6148a8fec52f23f71f443f151f984f60d9a8d1d1a3200547de2ed91f58c4245028bed17d210547ce26885750b2947c610c831ca3df20fc8f6d0f721054306860906aa3d715c42cc51e987ea41228f3c4090a3d14a687b87250a5147963ab8722a3c71ac42da51e18d5616d28efc571081213dc2ac86b10a3d44a6268846d0c6a15c489451dd8c721be28edc089018d4766268846d0979475e2d585070f961fda8eac6250de5474e31a86b1081216d28e8c6332195473e34b91cd8c4a47148e5d0c90de5472607580caa38f18e42bb86f8a38b13c48dec4690ad146b62bb840ea31311ac2b4517d8a0e45ce3e387e2a2d3042c0a0514187ea16aa89fc7b722371f44297510581d2032a862c26d0fe5430681286d720cd426e1f28434a133153436c508388d241d241ec301227d028601780a0906709841a8482d8dde4262415c047237914a637185288fcf012c3f3482382d24302410c6472189206e01b909a90331b1c8a0470d8c8e1c3240bc6e9210520462ce91ac901f01048b4480d8b3a45f2405c04b22e520263729188900705941a547f18dda44123f6c6e52235171e2ce85c68b57166c2d5411b8062046a2e1c59d0b8508260198208840f00cc10343f7806a0fda1fcc03507f1027e017809e813700bc04d409d805e027209cc041027104de0208136826b010409a411f8062047a05bc03f016d02ee01f80ba817300fc05c422d808608b2117c043045d08ae021822a824300c409043fb806a0fea08ec0310239106e022841a883b011420e441f808a107a384c6e50e1117162ce85c48f9b20cc3f84735907a1cd23d4c83d0f991e2e41e878a8f4320343d04777901a1dda39fc80d0e7d1dd640d87748eb3206c3ac474f90361d3a3cfc81b0f511e4e3cf87928ec71e7c3b147d58fda1f523e5c7ed0f951ece3f687b28fe7203c40547eb904620823e3c8230f8d1e9641187f28f371e6c3d247dd8f361f723e1c79b0f851eae3cd87aa8f131fac40147878fd61e1a3bcc7eb0ef11dbe3f5876e85ef20b417b4721905a1c823b8c82b0ee119ce40c86728e6f205c3394735902219ca304c8090c110bde3c482f680b31cdc02c472f8e6a0162396c72f00b11c8e3968058801f1c8c00747218e42003a8e1c2010b5d1f8641f88330fc215ba88ec6e522390d7e374835e8de71b8c379456d8dce15b22b4c6e70ad115ae373856a8adf1b9c2b745ad8b3616b22d7c59b0b5d46ae02691aa896b013425a51a9808e46a2814c5a3205142f602490bca383134c78551998c5e46628c9c62f232545461389150a2631bb4898506f8dd641ba85fc04d217d44660249118a1c31bac87051bf8c8a438a85dc6ef217542d612b90b4a147097485150a58072429211cc04b047108ee025823a847b012c11e42418096090221ac04d086910e60268438886701342194431809a10c221bc04d086d41b6026906c8e271bb438947158dda1c52388c6ed0e211c5e3768716847f012c11f421d8076087283cc04b20f10dbe377836e8dfb1bac37e40ad806e02b2054c037015107fe2d281fe87e3168c1f8412d807204b2095c039025504a601c81288193011c06440cd808e03322ebc5a10bad050e0248142828b01240a24149809205220a3c049028d032e02380ca818b011c06240c7808e031a055c037015502be01b80ae828301240a0412f807204ba2dbc59f0b6d16ee2cf85ba8bab16842ea45d38b42174a2e8c5a10ba1086e01d821a844700ec111421f8076087a110c03b0441103601e840c881700f42054411807a1042207c03d081d104e01e841286cf1bbc1b343698dde0da21b5c6ef06d516e62cf85b88b7b167c2de47018dd61c0237fc6eb0dfd1bee37586fa8df31bac37c44b7808e12da8d3c6e3234d46163189184a203012c88051bd818a022c8ddc08d0c3546e602c811b0e9a1cba1f6c4350b460fb434951b79c2e3b540cf8f14a36b184c140827f0d2646ce27e84ff005946c63098611012643928d7c029004211da8d6c63f0b8912de07584b7235112d625a91ab87d610ca8d4c08d018d469e37386e519dd46960268540a34740941ef8fb69d833b041568fd6a343191c31f8b9aa33f13dc292502988a6)) (q (ReplayFast.packedGroup 6 0x40842ac859123a64204134816f06a9275e9eb89ef05e227b44eb84eb13ca490c4f549d78da2168417889ed0dde275c9e4869293af0bc44f689d727ae27bc17889ed0d66279c30f93b2a7b34e4496493b713d617642a586b90db14df69be881ca7af1c7489853d58b421b4496753d38a4a125c29153d18c5a4b02967c4f7259d4f3e40e86dca79b13c492053cb8ade1c9c42291bea7930be44eb53c787524aa29e2c6c324814f0e31784e30cb520662ce8818a78343242b753bf8de643248c453bd9e8a40949ddc165028d4ee61c589baa76f10bc368853ea76b4e3c88549d7870e275a9d9d0fb13c915de2bb906ea15716848555221a09648848334f21830a3c829d8c3f30b5541fe358907ea71b4e344f553ad8e321bea9d2c3a321b14e5e12f82ea8f0b0bc44f642db84a6036c04d82db22ba1e12178c71f275e0bc44ed93ab0d56279c35689e121c227741fa862113d64e942cd86af13ae19f49c886f713ca1b9c27793ad0b5e1fbc9cb8734a75b213c1008205105a26ea178d3af27561abc4eb82f10dd21aac4f386ad13c243844ee83f50c4227ac9d2859b27221bdc4f284ef08d21cd43f793ad0b554ebe31686fea7571c7c9d553ad8bb24e442cd862107ea1cdc3d8847f098e196a9d5c62d0df54ea62f2865aa74f07ac2af8596a74b1aec4f486b9248a27ba9d1d30f21b1480e0f69202a7431fd43f2539f89061ece3d987f6a73b116c209539b85de1cd29cbc2ef13b14e469c89396a733116c20653938e3e47729c8d39113da18cc38f90cb272627829cbc9e70d3227aa9cac7190df14e4e34d89eaa7231a5c4f5538f874627629c6c34113b14e2e0b2938984d20d4a89bc4d1226d420631e9080a41b210c42087f50fd616b436d820124194e1e342831ca70b0be4846831d02d604aa9c1c68506d94e0610c863705391f363e6881ea6ff41c486c537da0e21c125b3cb77075e2d9a949c637252504ee013802102764c6a9bdc10926dd043e087810d0d254de604080e5014e02a499f80c508da4d7a9bbc279046e0b3a9bac027039a49aa9b9c0e7039207ba253c7710e45127e253860d093d126e24d848d0c354dc617f827f06d94dbe0b4812a8f471dbc3d1536d8b8208b29b5c6370b6d4da60b2825b06a11dc63ab8771026a08ac0d682a7018903ee06c802f008203ec396874d26c94d9e01380230329192e325861aa6cb069408e4bfd8c5617c23cdc57d0af619823c3c6b30b791d06397878705b50e661d38399073e2ff21fbc3f70f361d02006c135001a08aa9b1c455086d4d861e08714a6bf18f495c535d82e60d4a9adc4410e614d6630686190539125631d86af0e01121e24384950c3504e60ac80fb0a5a04e29abc1110d254d5607d811ca6a716c410f535184ae08e29a7c11b000e026a9a6c10502554d2e07e819f02394d2604180a8a68f138c2065345811e063a117c32d03e608ba9a1c07b017202748ae8744a6831454095533f81020394063533d810a03c4054508fa3664c6c29f813f211d4cee12f821ea673098410e5135807a44d299bc44901c245e299ac3c501860f1a999c6a50d4e1a645ea533189e213b4660532f8d6a445c29245f38be64362996c73510394cae8bb85aaa65301fc05c53278892379a992c16b06454c8e07482c922fe20aa990c07300ea0d4a98ac06d26294c7e036806b06a94c760b28352a63746cc2a153198d82442c874880ca62f1a143488542a62b01ac1a9531380e60d4a84dc44f21354c46360910b0ffe4c3e3f58840a61b07cc103530b852a0872984cd49061a367a983c37107060e144e05305859203a4175530385f24c061b6925f06d14bfe13a92f925a54bf60b6812ea5f709d41b552f98cfa0db297bc30106d94bd607680aea5e7058c0a352f18106063a977c089031d4bb60dd8ea2a5d71abc17c86fb0c1e0db296fc3a125bd4ba61b78301029114c62768530a5671884959473f8e7e1d42973c1e7078e3d22972c46909054b8e08c850aa5c31ae438452df82661b2c96d47bf87b60cd204fc7bf013d14a629492d5107e1c9c38585ff20e94b760858142a5b70cf496cc2ef06694b5e1d2826d25054b5642288390e161c242f986650de54b4e31d86faa5a31ae495452cf8d6a1a4a336c7e90e4e1e64422866ca59b01ac09552cb8132120a964c6d1085e1742963c2050d4e16b2962c3b70fd94b0e17788148cdb0ecc38587090c0219b41af52c18d5e1bea95fc6bb10294af613882a0a57709c416952b984e2186a95bc4ef0ad54ad61de8716a5670fd42d752b184320c8a957c6bf0d2e4ab61a086dca557443c30d51f18d6647c2954c6f30f061c22953d1b506d94a962d086d10d254a8e268924988da4922950c6b30b694a7e3018568a53b0204016453182661534298529b8a9a141a299c133082e14ca94cd07b21cd4a5e0b08140a52b0be41b65293843216da948c229056d425636287e30e4e205442285fb21294a3e8749194a51b1b442e95149a2920cca945c2f906d14a2641d8708a18b1924862528785020daa840c6b121014a163f586dca50702d432482b8a5030f94292527f8d2e475293ec133224d059e0b38146a4f7096c11f527980de1032876c70f21da42b293bc55909ee148a93ad0c90ad949ce0b78352a4e314b482a526f87fe147a936c2f9063d49ae0b18140a43313b490c52698432) (ReplayFast.packedGroup 6 0x116ca4b45118a22147434954e38082054c39852a184364a8410e4209849616a40f98208a37703a406494492375538632f94df8c1a1302a6ec25502be1cc2a6dc6310cbd536607794ac8f7b1ef426454d781e2124c9a454d581d60322849c2672125534e048808f0c355346358875ca99f024423b542181e25082a66c2fb0059532e015821ca6a307dc9a854c988da18bc30d54c78c4a11a423f52618dde4982a62c62f08da4704161c2c3298703a441554c188ce11faa5fc451086552f637687110d02186aa5dc16903dd4f6631993d8a973183c3805355a6aa1272a5bc21103fd52d641b87f50b5d52ce2d1859f081d52c607391daa95f03b4a56c083014d52ae31782670cae44d424e54a9814609dc04950519d9241642559050a6ab18f4053849e8fb705349aa4557a2661f6c2ab54a7881652041f384bc8ebb18ac2db434986921d7409a53578ba610d2089c11326ad529603d94a4a0ff18d483f54a581a20272a51c6350b6d5286149861aa93f01c403681eea93b121c054542d806a110c899475f80fe517a0c3c19b00fa00bc070814f035e0104391872d0ebe45740c383732859526e22884b90861508624880a88ed344cc3b481e8a65f03c4a1047a18b9610ca152c52b27f10a6e14d860f05490fe6010801b0026009c99741398a0a0f8c09c87a107f152660b884caa92f16cc2f8549583924de2a49c62b0b69524601080a6a91f067ca3e548d88b6103aa45c4550869522624b80a8a90f05cca42c4610ac9520e07680a8a9030f94227840aa8ff037423e809ca8fb01f404e547b8d9e1c5a3cac26900ed1d763ca875ca5bb071c96e40b980f6034405c547982160512a3bc08101ca02a2a3ac10303b2050aa39d33f07765022a38c263213d51be041881aa8db04149a0535b808a4d6aa35c013003601daa34c011003201da18bc10902550c3e18b830f0d254d3e8ae934ea8cf09a42f85465810a021c30d54638b661032a30c0e101ae3a829dcc2572771517e25580b8a86f00c4a1b545d80620564224943688370f8c2e0841aa8b7075c90553f58c624fd2a2cc57328af1ab437e545581ca029a265c03701da01da04fc44301ae11f403d809f09950fa61f48410a8a718ac8c044bb8976186a161c2c30c351f660f487d90aa951460f987790ede081c16c822a8eab00ac10f411d8eaa0472a27c02501914d060b69340a89b09a413085b6a89701ac0378564a893022c16180c8a88f0c641aa509381ee424a703c1a7033a381a4cfc9b9134a0ec44cf54458d5e1aac10f5443853a0a8c07780a890070994401544187b60f446de543f8112439269dcd3b1b320c3469f543d81a6349aa1dc515284d45ae69c81591b11367e18481570235365e6cb916b1b3d4c36186930ca87305740aa8d44a86f44cc3a8811ca86b039404080c4a867097c32f543183523422a17c03b006e0a8aa14c6130d1e167c2d2867905420a749ef9428a85b036403e809a9b630f6c1ee8db0a677167c2d2933aa857038c06a8d26a35b46b42065429863e087aa13c161020604aa69dc309060e34eaa12cd7f07b235eaa11c5a10b3e09a498985f0a843124c0545325869a4c941a94d97849e092c6cb476d83e61db2a0fc1a7033a34daa0ed30f2215506e31d86790e3e1beaa0cc0d901c2342a9a7c74d269d505e0b58352a82b146c24b8410a80f069ca0354138032016c0545411862a4f9aa07c16b281b09941a9540b808600fc690540981020322859d0b30479501e0d48cfaa80b50146dd82471b595016129824b1b45500e039807506a950060b181cf03dd4ffe0b4812ea2df04dc8b78554a7fb0414096473b83361cea3eec1610fb91cee06c807d035e026c39d81e8a7cf167c2d293e6a7f700840544d838b52360a9fcc14f026d1e863d0875a9aab01140208d54a7ef1a043468542a3af02f42604df38c420fd48eb4dd39ba614146f953f585d219829f9c59f0b46144c20747898f121cba3a0c2ad0e81461e364839f232a08a48c353f190a6215403b448f891e4fbe22b840ca7db0b9c134865ca7d70cb46a74c2197be0cf461053df80724f7a9f4c16b025d4f9e130821e861735fc6bb830b1a714f9617083c4a7c7376c6f6852d1ab94f86170865ca7bf041404190e4a7bb145497e53db8e321c429ecc6ab0e014a4e35992928b9f11542e747338e6615529e6c6370b691f7608181288eab1d543ee85548b9f09742e7453d87ca103a29dc53b0a7a1a4a9e4c25b04794ef6081816102894ee60fb821aa38f1ab48e353b581de029a9d9c2ff04fe0d9a9c8c16902514e362eb92250ba14a162de82630b69450631e82a293d705b485249e981de03dc25049e581ce482a4f1c6510c35275e024804703c526ee3c289d713de26ec4f186c327224f344f249e782ee2786278856e93bb0e8c3f6834113b34a1442049d79376278c38e871513b20efc4f58341133e04cc9de49bb9376275c4ee49bb9376277c95189e927ae27bc4f087fb10824ed24f0c9bb13be136c23684bd082a4f5c4f792a313d227ac35c82f113da20342ed89e7218e4ee24ebd3d713de26ec4ef82f113da4e4431286f3106e20d43fa87eb13c2275c4f449e1a7224b249ec85d90bca13dc4f3914113c1275e9c7910c93774f5c4f789d713d21b0417889ed13ca43f487d923913ba187c313938d13c2138c2b889e71376))) (q (q (ReplayFast.packedGroup 6 0xadc3bf85c4ab171e94304550f8b3a1aeca99479985f6543a302c54d0a110d7e37487e30fd220543cc860506bd1eee20b87bb103156161ba8a70a19b11a4866550f84e6543aaa5c60d0c320a8aa75c2712a9618f4138859f0c720864a75554b8b3e18dc31c954b2b09562601d80370535561e1ba837313a5561631c929308b6102aabfc4d108da128a958c6b325614e061ee83cf1f35071638f871d2b064e04aa081c4aaf308dc9465467a9da30d29c0c71f0e3a07149c082e12afd4e0638e871f150e4e04a14c38517d94e0638e871f19de1c7438f8aff150e079c67c817b28ce4e0461a83411eb616147a35381a8ce1c7438f8a8715fe079c0e2827b19f2266c377838916be30d4318950b27020d0415082132af2020ca14849b031e53fc7c881050916162c77d54678e3a1c7c17c81c504f60db4543827b0dde0e245af93150c62542c9c090a10542084c9a4835309c601cc0b994db28ce168424d8590a5871afc96141c58e3a1c7c0e2958397da556e1c28a86838b071438e871f150e55acabb41c58e3a1c7c54381c52aed3bc6038806b05d5071638e871f17423bc40e286590c9e0be44cd89970dde140413a925323e233ccaad95830396062c0c490e5215a43cc107831b05464d3424d816d0b21560e38e83caaab709d40bb8ca32ab655420e2c71d0e3e2a1c0e2957787122d7a0e2c2f913361bbc13a863123e2542c1508213285255e4a6480a5197633bc929839502ee2a1c277846b0ade1fa43b181c515fe0624abb41c583ce02d40e2557999e605dc651955b8c42556c67750cda19a5562778c2f92af20da438f871d2af2494c5d08ef12b03099498a82ea9de3494c778553d8ffe33ca778c5012ae21c7438f8a8716be0b6461a9315073e52b4a9e8ef1034a3942abcc71f0e3a55e4abfcb5f07122a1aabec6290fe555ee13282eaaaf31c7438f956b0c6209d44cd89970dde14041e593150312072c0c590e52aee1964a0690ad02e616442bc90f30936083c1515577aad618c413a899b132e542c150820f269243cc856557587ce11daab9cf9329df53bc79a557182d64d32ab7c385154d55b60d08f46aad709d494a556989de11ac2b75531aa622fa419e8c30aa630d04a985567a14201b4939556587122a4aab1c27b06d555861c48b548933122c24c861aaabf0fac856555d81061282aadc201043233ccaa7c6a507ea553caacc4ef2aa9555e7ad8f9103363972aaac4690add554ea3280a89fcb069c0d48e0a9f133f941ee8f888f171e2c40e5551a886020c151554fa74216baaa6c46d2255552e1f3861aaa9303bc057554787ce1042a5cd4b906d954fea9f954587120e1458c50ef804a43baaa1c3e7081555061dd951caa7f281c1c189d4aa7b3dfc2c28ff28b7716dc2dd844f07ca18d4205501b80de404603981ee9fd31af42a686dc97d754f45f5833d186510b6026842d00593e3e07981ee9f073e3c1e983d51f053bee80d8efb0a0a40427c7cfe907ae3e3aa9ec34506822ebaa9dc4ef0add54e6024804703c154de2f3825f0b6d54d624f84a3007a43caa72c02929c954ce37384ef102554c61a28bacaa5f0d4c19052858186077a10dc5bd250a086a418c3a9106154b6317846d238212f4a2a853d094154ae13d83bb06dd54a6236862f23825154251552787521c2aa92d0e309e2487e90f883eaa47020c056533985f2548c082908d26720c7aa91c2f9270a0874038826102560c7aa90c6310cc11e463c08790a70f19d49c3524b84e6492aa8fd51f073a0e5c60c551f98c20e8c5f8551d84f642eaa8dc0bd098554660818142aa2f1ae43628c14aa2b187c34f85aca9db1afca7655138076019c01c806506a60c6a93ac46924ea495aa88d3250639543e10781feaa1b13a49a450e782f6439aa85c6312a1309d414e5507a9f24dc2a82c3850706271aa81c229229254062ed9194a9ff09c4a7ec6310c3553ee22a8430a9f3008c013818ea9ef18ec13a9144a2cf139c8b354dd867e1afc36d52a78dde4a9a41ec691107951461269450869305441a454298c1650a24eec6b913b94cde0ae9336a12b1b9484a51b58dde46d21f6c04d07d9517e22694dca4cb1a849324139887e04e20c3c0ff030d04ee032813a81f7053c07d529782064a5a298c6cb0a6145f6352917c8ebf035c3af544781ae517a20dc44708354c36122930ca7db05aca23473b829e1cea9b2c63127d905560aa9364a68703449a1536d84964db2a54c46117f91ffe35d87fe8a3b098c28e535384c64d4aa3ac47129510fe609283f8a8e70394a39546382c251d29d4c45b28c520663208818a61718ac9d4481184be4c2a407c6c1102105360a6880e901b1b04406480b84b2202a4edc9bb13b553d638f9458a8ab0204a2a54f382d24d32a24c0e9289114f6227853ca8130394a0453f388b24fca934c6cd0e2d18e635992688aef18e42bb522f889e48ba25ac451096942fe22790bea16b00ec85a54f181860b52a77c1b51d71533617e94cca9db0d0436d54eba6be122c14f411d82b2047295ec2e1257912ce84890d8857b02d432483b921b2210c3c087b9057a181c259419384ca064aa74d37106da09ec11c54e790261e34199431982d604bc18c8316a9cb102ca51840ea92f112407187228f4703c405743fb8d6216ea104c4470b5202a40538479050a0fec3d182088a3b) (ReplayFast.packedGroup 6 0x15cc837558586e227f2374c3772b0e21043f5878f075e0bcc35f834106660894374958506ea0d0453c8a5f0d321ffc7f494ed14fe299c2ec928cab0b1ba4b3488410fd64a4c2ec837529da1a6c52f46e9ab0e21043c783af05e61afc1a08333044a5614b35837514f21a643f594ed0bb20d0435f82f30dd229e42cd87ff102a59842788a66acd70bcc35f83af10821e3c1a08335026259a43f592930bb20dd436f854b2cd6299c29693190bca29fab35c63704321ad427b966b270e150ab35c4f7289a4c943428542acd30dd41b88a04accf0f9420653cd8d624f32b32ccbd02662b929f0c63127c1598e1a69024acc34a3453f47978c8a1e5ab2fc6250c3e28ea9d8c65f093a17649d845f3903e207439290710be548ce35891d308121764919851ea2df054c8b756578d6a147c29184052cad1bf635786fca9bb1a74a6e565d9f3606a473152b98dd64ae2b2dc4db0b2959661e281dea3df47bc86c55e5abca58e2a54c2692951595e0938076acab1764b29c6990c4216b2b28c63b2581593e1a08334ac9b09c417082ce890302643148480ac97150cb24c6d1217d591e27b85590a82150c33a86d12c8b42fc292563b89ee58eab21c0c305a15906170963f8c5a1c7c8c5563d8e3e1972b1dc559276d4b2e2348629259557be4fb95ef13f958e632290d8ac63191cb184eef9dde06740d48ee326923852b1bc60d0cb958d6a3b82d0ac67068c71f56318c8a2e32b17c5e90da2109c2e8463589c61652200c63521e61004016562d8636509c2a1440188021272ac8c69b2b210d6e1ad9266a5b30cfc96c47cfa4fa47b43e7562b84ea0baa807c54d201d58a627785f48f071e0c92b56218dde0db434794c8a4fb1afc2a6927ca6ff18c432e45f5ac4217d42fd937f0de5589e21685d6abc305ecaf087048bef1a6c2fb562584ca42dab11c2f9064604149c2561988520fc2af7c3af2bdd55f6a3b829ea79f4e6c9e751fb82ca05128fbc62b2c31205e099817b224e47ec2b5479788ce55f2301c69b23ed0eb612e823e86bf0eb417986e909de06141af856f0c0e180c3cb8816ac431b8c4098815107e20d42f9435f875a0bcc0c2835eac3f202484890e2ac3b534c0ca55ed8dce1c1442095ed107d54b6269952cab2313b4ac8561b8106520a8b9d4d30319142628491730ad1136626c8076ac33179432e56178c92119c40255ab88d656aa88dd11b1081585626384b08be717cc3795613a812077ab08c6450e09583e2ed880ea46b4b2491a93b6ac1b18c4150560b8c7e1722933d0f70e4a499ca9d51cba396464291bc6bd0a9a13b43e887eb0a5e48dc84c56098cf2167c85a831cac0f52042a056058f46552433053958c5a4e52803cf83200d4a4613682d9252154660b09518ac0710bcb00c6d1271957fe1d395e6abfb47bc38455fba3de48f296bc2d925ad57e639291d4abef1b4495348078b3a190c1148806abeb18b438050f1a1e2420a3c3c6370f0d57ce2f292c88cdb0614336856aa73b4e7420984570cb51dfe1fa877eabe3099493955efa43a1c22af6c815253f43dc94f55eb89a6197aae9c4ef06821ae4372869b2a66539c40f82252ba653b2af4d25b1011579e32390d8a157134c855957ea6ff4dfc41755e5a1224622af1d23d02f6578684892b6abbf07840ee80890191577612c82eaa98b53148cc42798a861504344868d09fe13f40268278abb7153477c55d98a0a404aaebc1e702f63d4aaeacfb51e22069473d55d38bb2174aae8c1e702f23d4aa94c4d32a51573e2f2865e84f309e430d557f8c5e55faae6cebd1e7206d47cd55cb89a611b425055c9830a5562ac7d4d32b1d388e0d58e22ab8f45f49cd881cab870ef48fc539b8d7e4e6a996c6e905e61afc996917ca57318eca0d92b8ab83116420955b78d9e4ab2adac03d007616f2956c3c10e2d45f635f92ac8c0b13bc8be45f789da18120e2c1c506ee17da95fc59d257d56462a690992b6e141a3c3c2190f0e564495846d58f8e1a84371859b23ea0fd440a86d50a0d17de38e81c50bee0e3453945f78e3a07142fb838d146117de2fb81c50e3a56be1c3838d140d42aea2a84be8bef071438e95c3071a56bcada8a8502ee287413a86ef09de18bc35083412b8215bcab485f708ca294c37990ab106a431c54087eb0ffe29eaae0c7e30e4e1fac41c94ed24ae1764ae055c5a8ca02b23bfc82f2242556427788350f8e20dc3d8877f25c9570e0e2871d0d420e34ad78a73148605dc31291cb2ab1155e2268556ab834a4c53d55bf830a05e45394feb87aa3faaadec1e7038556ee0cf8e3aab730fd4a6055b78bb20fcc2da554d89a25532adac38b071a2752ad9c2f92a5556c60bb9568a50b0eec94255af870e0e2c1c68a0713aa55ac51855ad83763b2aad5c6490fe556a6025804d0bad569e30c829e8eef08ac3bb875aab4b0d047f455a38d664982941c3a525050f561ea8ff2ab4305dcab5559f8a8608940988338ab3b0f4c1ef8f9aab3703f408d559980d64fea13ec109025909e613e82790059071638f81c487ab0f547c241c58e3a0714acc8375150d1ece3d992e4ab331c7c64450998d3642627f4c69b1fd14a6e276929aaa1f1a6ca87559781060652acac0210255564e0e581eeab230fcc08b850aa1331af484c558f82260652579c17f15e556369fe942703b91dfe0cf850a8b8b)) (q (ReplayFast.packedGroup 6 0xe2c420883f139a1fac39294ed2cee176451d82e10e6d331e5ca86b30cfa331c67891f918dd33c661f86b3198e0e045354cc78d7248e461f4b95987e1acc35c92391729320e1c68a7a99031acc61f83770cfa570c1c68a28987f1acc3578cf10d6a331c61f86af0d661ad46638cf114f232046798c8319ce1ae4af14c838d661abc57a8c832a822e62641c6b30d5e32046798cf10d7257fc42087eb0d6a331c34a8c8319ba15348be8c2699071abc3598c270d661abc6408cf319e21ae4aff88410fd62bd453c86950cf619d48be83890a962d642a1925303aa55aa640c6af0d661ad46638c7f8cea31c63818c5b838a1c4261fcc271be231ea562cc291be231f2515d4ed182d243e51387899be2284a143c2870905178e3c485e2817b31fc4878c810c5a1c7c8f38c830d721bfc8f38c83121e32045158c5b017a2b142ba8c3f2bf631c28f6d08327424aca8f3c90f190202f4562871b23cd28ae8f680bd158a53d438e8c81190631fc35c8c71247a20fc87b90e7145547ce271849e8f2b117c3ca51ed817a2b148f3cc71145606440bd8f6e96533b3c0da8f44817b2ca405e94f518b531e6234952498cf0d1434e86da97ef19d438840bd965202f461f88278aea598205ecc7f017a319c2768b290a9a1a6c4138c710a0e0fd463c86330d5656448f6881e904f1f2c413869b017a319c2a6917d17ed2e06392925683fb11ac3229524817b02f49eb8c83170231e463881fd0d6247cc64090fd187e15c48f351f3a9ea07f66388c5b017a4f5c64181fd23221c9c4228c7f189f1ae43824b8198e22e04640861f27ae320c87d80bc970353d45c08c810c3e4f5c64180bd21f631c25c0c71f03fa4f5c6418c5b18fe1ae48348575187e43c463845b78d6216da05ecb2929ea02f2486c2ef0d52204a05ec90d189e02f4594cc81121f0e3451540bda38202f4268846d121e15d4594871f03d652aa594c71f23e5243661f81fd18e24f5c6418c5b21e21ae463f478b8d8a4e923bac541039a130a26cc423098507f60fe8b810c8e4f5c64141fd83fa4d9cadb8c830c8a313c26d84d9047a56dc6418645189e030c26086192c860b84515838916511366adb8c830c8a136462741fdab6e320c3228c4f03fa136626d82e301861304a70861904ba590a0fed5b71906191462780c3121e24340fe81db09b2108c3ba81ed00ed1dd606181eb03b513662a084c308ba05c426f807683fb56dc6418645189e030c486890f027a07f426184df09b107f609f813d026256dc6418645189e030c5fb86c5121e24341d184230eea01dc26082e50c2a1864308910f29c2590c2ec822503fa14ec34a8c7f068253b43c583388eeb56dc641864509b6313a15fc25903f60afc11c476d89861304239948a8eb30ea45184245848a1db2006c7590eea0032aa7c459007a011c074819297c705a48524b1986020dba39bc62f09c6197a339c6730e6e0e1caad47378ce656bc5f646738ce65a545039681177a0e2458c82750c7611e40e2909725fe2f9c0bb95510c420804aa78be28ce75a541c282ef2d021afc0e28a73212e1a6c5188a7b0b3613bc37387370ce61fd4393955902ee4bfc959820513a95a56b4b969514855a5e1c28bc92d2b0714870569385f21bbc13d954106da534c0c75691815a548c140836cad1f00840358128ad1b0f2c85d568b89a61f7ab44c4f123115a1ea8a917724ad5a162228449298d55f613882e12af958d613882e12c6a0a82b40c6e92d0253d4b364003a2de000c399568386ea0dcc4ea557daafa0b42b40cdf10dd20dd453055b58c5e56d2b3fc4690fe559f63d894c6ac131a3cb04512d8dde44b2ac3c3772b0d04ee02e813aab9f18acae7567b8d8658e2ad1c59f2b454ace35292b2ac171b04b0556798d9e1c4ab3bc6a123a9572e31795caa3eb1a948fa52c78c464b1ab3ad09f00ee011c26144a78086129a876c6ef21d9483634c920cace717642ed85d119ed1f362ed87cd0ffd59be2f291d2a3cf13dc2ac91e6a9d70b84a7555b589c61982a55c62f0cb652ac330550f8d5e4772a43c2c52bb94cc631995b4a65b17942dc522b818613126f8d33106ee0dd4b3786e9038a44c4b3983410d36140417984ef14ce3fa42a6881f265a543c6e38df1245629fa998c37306ee0dc4b3786e9038a44c4b3983410d3614045f08b5519ae4cc42a6932d0b36371c6f88ce7290e4a4a915c17324561592b39d66f2ce318b438c86fb0cea4f6ab37c6e92cda0dd40e2837106e65952b36c37506ee2a1ab2ac9d52ca2281ab29cb572ca22f8ab03c2e105a1452e226916e8dd31ba48a547cd8f9a594aaf7c2012ca94e4e17094da8dd30ebc35f82f3108220fc3c787eb0dd257bc1a08373066a0ccc09882252cda140434d83711fd253b48be85d90a960dd44de89c92cde1abc31985b52726581ab37c69b29da17641a08fe90d7e27344e4859b0bb64a34a998a6cacdb0dccaf786e92cda15cc1ba89c6acdb1ba4afa83732bde1ba435686af06e22c32b30c62d0e3e1bfaaf7c6e90c765984af786950d321a6c34e87010df659b49c985812cde0dd452c566f8c724a4c22d837514ae529c87c8a44acdb0dd44fc55ef8dd218ecb3786bf108259b43f594ed0bb20dc4374863b0e3e46041ba95eeacdb1ba431d966d2cdf1c7c960566dacc259ae1ba837113f15986374906f8c76) (ReplayFast.packedGroup 6 0xe8c1a0861b18be0ccc66084650ce215bc0bb94e8945721043f580970d5e1ad434a8a2aa32f31d464ec6e9184532066169237183d304e3748c2c9803448491d44b389c618bc35986b50cf219dc236918b299254b425e829109652ffe874950097ef4244b084603a32e180a58ecb1d19021abc35a8c17012e2c7464086b906b61abc6028c23210648b487887e3183e18fc32287eb185a2fdc6074b6b8d721c143228bee963b025c64082870d720d6c35a867d193a2c746008bff24ea436c0bb95ff2a562daa600cb1d19021ad46094b1d993a025c64086b92472300404b86b924721a541ad861f2cee4aa441b882f072a1ec483892530e0a17fc58e913b142532761ad809706ee187c64086b90d6a1a5464e923917e9327635c87032a3e4aa2640c09716e2320404b86b906b61abc35a86950cea0e8c1a092e1108220fc3c787eb21ee53b43ff85d91996174c11283330ce2323c8de8cc09903320404b86b906b61abc34a867b0cea0e8c1a089dd25c2152c2a688410f1e1faca7687ff0bb248d4afe8c9d198e325291ac67b0cea33a466b8cc7ab3e174a640c09716e30d6c34a861f0d720e8c9544aab98a61ba460742bd8dd23012143d23515561abc14382bd278e20fc87b92b702ee55ac5b88a93071226da5b8c2bd050e2aac9e3883f21ee4adc0bb956b2322420c91a86b30d5e1ad40bd8a512a5a290215ec287246a331c55586af15920af49628b70857b20fc87b92b702f628ba143d235012e0d6c3578695278e21043f5828719d2176ca768c22850f1abc91a93bf278e2bc442087eb10861fd404b8aab0d721b941ad859b0d2a19d491b8cd717ee32bc61194ed0bb2174c15e8b972a2e326431083f525660a1c6408b54aa2f1a5404b94ed0bb219f439b82c523f14f1e91a80970d721c2435783a907462ad29dfd235198e1abc63a4b71a46a331c5b8539f8e124b561d483a3134548d634a835b012e2aac35c92390c3e4aa41d483a3155d472e21484bc857b4a342e88225057941d63748a1a99e31ba455a4cc786ee025c37486af06ea286a640c3f50c4218c433c867729fe0b84138846526b20a841008095273e4aca601c6e9182d2aae35a86af15562b946408841107e1e3c3f590f7182e1ad43578ae50752025c35c835b0d2a19d41a094ed0ffe176466585d3044a0ccc19c86712cca4b24652918919812aae04b86b906b61a5430f8c0325520e8c5554c81a49a025a62ec38d1469300e04b86b906b61a5430f93c6857b105415e4b718d5e2fea555c6b515552b8e41a925691df0ddc51648eb83224d2413a82a08f2f2dc41d78b82850f1ec423382870f2d178e0779348812f0d6c04b8783277e025c91a8c8106b6187c35a85e318ba33c463490fb18a2136c4778ac70752549c2ff88ea91df23bc5c180c309862fe42178adb8746442c05e48ef8e0e2fe22f1d235277e331c04b86b50bc62b8c91c86c51565178e04b923522864efc6638adb06b61ad434a8831247a549c96286010bc523ae83a872725a9178ea8b88ef11d630ac60e85e32546300a56dc09706b6187c35a869523962b6c9628c0ca397491c8e58ae2998f48d466383a70c8e1c2a663d3bf012e48d41ad861f0d6a19f4ad08b71182a54ac0bb90fb0e26331c60655a1a46a556e1d187eca77f29bc1c68096a46b025c402838d15094336318956b215a05dc232953a99030ddc04b498f9de2051a04bc6af012e33e4402c6750c091f26365835e8c0b1c7438840978d5e18145ce8097076a30c2259c53d2b95025e3578ced06b61ad466792350c0a2e743238c81190a12cc33c8cb7277e166c37290cd16ba025c359952c812f1abc35a8ccf09de18145ce8647246a1b944c7898b06b6166c34a8ca107ea11a43f98609100a1f243d287ad243e141c95991f525ca11fc0ac844d0406025c8bc50cdaad6441c0bb90cca77f18843118ca1220e2d72259c4ef0dca166c23593a50fe6188c5ae956b02ee12cc61853a588d613bc3f28568a4cf17c4331521f89de0fd42854c818d5e30c43578605173a1ad4667835b0d2a1c1c17986c50b3620fca998cec8c0b1abc3028c8506ea2a0a302c6af19021812866d0cd1941181635792350d6a0d6c34a921f19da333c650898f1316178e23484ef0c420fd4372859b23da420c30287e50fc61fd43d887f30f8e47d4241847f0c7e142c127844b01ba05642f1521f84f61abc35a8ccf0cf219dca648cb719da1914235921ea46b1abc64086af0c02181c67686b5199e487e2778c310d8a487c86c44b38ade1b1425947b387ea1ecc95951e7813239b2678c6c32471331e601954d16e1320e3628c3099030e8c61847bb8d8e1eea63fc4ef0c3e4efa61fd52d0af10d6e359835b187e0e3453b435b8d660d6c35a8c3f071a29625fbc6950cf648d21adc35b0d7230fc359838d247229aa1adc35b190229d60e292448e275564864967686b71c4c61f86b30d2a2fdc35c8c7f2bfe0e2c41f8a75139a29ac1ad92672b4228a2640c6b314f631fe1c68c3e97ef1acc61f8c7f19050d6e1d886bb2c52442c1ad883e96df07145fb47138d661c4c5b78c3f1be20e344ed4b9588be17c2562c62f22591c4e6408b950d6619f438991f915891c4e5ca8675038a1c4a640c6b3187e2e546638b950d6632045624cc7877a320a5cacb95198e0e5461f86b30d2a0e3453a8a152216)))) (q (q (q (ReplayFast.packedGroup 6 0x44848c88a73070231da2f0c35b0966187c34a8287020207c4271862f24ae20dc41a882f0fea1fac89095150b56464410083f312d617e4082831b067617822fcd19b29f2063c879955c8bc3040414380970d2a178436d44b38d5e0a1c33c8677299232ec25987e30fd61a5404b810128cd174616b85f90c462d7c1709283174112ce8c88cee884f0a449da41f1850e1abc0f88c35071a07c41438a1c861f0c3c8fa41f1812e37c4080828706b61abc33e86bd104a207c41487f521ee1c943ce91f5084e1b540f881c519de17442598ba119760e7c1a095b505ae0f84543819d2ad11b5692b8c888d7b025c080869529d9178635f8c248ba35534a9595b11975109e92b8ca283e3495c1ad4101850e1ad434a835b012e07c42e88427020223c42f0846924ae20bc890896115ce174421386950d6a0d6c04b828703e20404478861f24ae20dc2f086d50dc6166c33e86bd02ee49d236ac35b084e1a5435a8097050e07c42e8810111e217842ec8ca72592473465f45e1acee20bc2efd121210504062f085db0bbe0c0c64f8987130633341fa84ef0c3e59dc3898837106a1dfc3fa87b10f8e1b54a6392e5243e141c08080dd02b246e22e8c35b012e176c1438ceb0ba2109c47881f10bb20a1c04b835b0f5e4b242df8cd88f5f17440f8842711e20a1c47a8cb08d6737c460845d1850e1ad466144278bb20a1c35a84270f5e330a213c62f06b6025c2ed85d9050e1acc35a86750f6a33342e8853d09c6197c2138ca708da1dba213c46b0c5e17641ad80970bb60a1c35a87b5199a138c32f81f124ae20dc41791212d1232fc2138ae712c315b40bd8a608f6b176414387af838a4f0a3b7c9e9095f19e433b861b0942519414880a6884f0a1c35a894f0cea17642e982592b5217441ad81f10c3e1b8c2cd92c9084e329c235876f00ee0b9417484ae8edf19ec33a855f027a150a35ec46b0d7a3184b408c188d7b55aca9584af969643145c842358d7a4862103cc891be230d20f8c2870d5e025c1ad85db19ee176435a8cd3038a4f0c651867503e2196c30685d312f6198c10384c119761accb39853d12c1081e07482c72bb907c61ad82870d5e025c2718ca30c42136c65d84c70d661ad433a96730a7a17642ed8cf719a6166c0f895b90f5a081c11a8ba104da585a11ac35b0d6a0a1c3578cd309c6328c31084db1976131cadc87af0fd61f1c1fa86750ba6265c4cd80970d2a19ec11a9167186a0d0425785071fd2404c2a58ce502ca150a257c6b5050e1abc66984ef19dd081e1fa8dd483e30a1c357809706b6138c65184db19761ad46698621098e19d42ec85db19ee174c4cb899b16be18c49f0865d04b2459cadc814b0d5e0a1c5d0864908ce19d404b835b0bb2176c67b85d32ce6105435a8cd3132a26642f085df06061ebc3d687a50f6a4acc25780b30e5e1dbc10381f1047125ee31881c50cb525861ad85d907ea11e414386af11ea2a1c331865b0c622d7caa491e692bb0724a5848f586b6187c92b88370f6256e426383f5050e1abc0e284790d661ad433d85792092551c20884132052163a478c28711ea1ad4648809711e231146f88c0691eb23c435a88f512ba0ddc61c495da48a0a1c0e248f591e2025c35786b5191e310c6f88c0491e30a1c35786b50cea23c46518c5b191d23c614388f10d6a32441ad867924ae0e2c4178b392242433464d48f191e20a1c5b748f18d6a32341ad86b50cf20e2c92b8b33105e18c4856956b224211940bb856c8c07180c8854821982602f2406c4150bb620323c1c837106a1ff43f5960f06521ffa2dfc54d0b7d181ea808ce88b7f0fd4b3b923124c9154e1d1941d29d915461c68a26861f45dcb3b42f597fe1c1a15bc341141d0a1e35a8097050e2c7415b82f506ee1ae41c5830f0e1257fc1ca83a30aa22c049298b7a8aa35534aa08b6a849b1784126951485eb025c35c82b7061e1c14323864505ea48e458e8287181655345b6430f86b61e0c15b42f5812e2dc415bcb1d08f20a1c04b86b90dca0d6c35786950cf619d451582b70dd20e8c1a089dd25c2152c2a885530a9a210c42087eb0ffe53b42f082f5017a3384674897f12f6138c2778543027a0c3c80c900b03b2073ca3095e522a90c3e33d86af19d20d6c2cd86b30d6a19e433b8675061e5034aa0950b17362d6ca96862304da56ac65a42f5812e1a5415b83a325c221043f594ed0bb21e3c4ee854b06821ae433d8675198e025c1ad8695056e0e8c97088410fd653b42f085d9108e1e743c78287163a28ac4ee854d0aa6154435c83410dd206b42cd86af0cea31ac4ae896119ae174c39b95d3044a545c16b82f506722e4c1f0882127f2034c8f242b78d5e025c1438b1d14560adc5b986b92a9a308c6078347a43a584215bca2b012e1ae41ad86af0d2a19ec33a95ff074e21043f582b7185a176c98c86d9213210542a5853f183d0ade04b86b92bfe20fc87b88410fd6210c3dc87810d5e0d6c1d3864711e223d45158b1d08f21a5433d86750b7e320466586d90dba17642ef85e1068e4b242e987370ba2303c11282d7082a0adc15d86070166455c2564ccb8a964edc6079191184528ae04b86b90d5e1ad451587090746305a515cb1d0c5e025c35c835b0d5e1ad433e86790cee19d4420883f0f1e43dc51585d90bb6332c2e98737044a096460b82bf0dd2) (ReplayFast.packedGroup 6 0x2e6c6d989e5055a34926eac6130d1e0db26d1c5a10b4a0a9c1208da306960f646d24d3f9afe069ca1893df1a7d33d675f8dba840f081c669498999ea30cc1148b9e86970d2c4c49321296526261a69423069600f4346859f0b464c544c48dd506a601cc02e840d0ae2595a88ac59f0c16168c33c90cb23ba104286fca851bfb2874b408a309ba337446c24ddf9bbe11342258de09bbf4c9c6f7448f8b3e168c2474dd19af217046c94cbf997e37f2664c61f0d3e52d492b4c818b4216949e4434b9bbe0d2ca11868d0c1619e466481c51902149428f816b0b023742664cddf0696508c346860b0cf21974a06816b0a4a352c640c59f0b4232046644ddfa84626226e8d40d0cbd26260b9860b281a262432e4cbf9b5e17046ef434ba846182c6fe834b02e650344c4c5870cbd0d2e4c49313069532c6867952a9313508c1328dbb07ba32fc6c9434ba84637446f790df131216842d2823d284636b488a834b02de05ac6c98d49034e1414530434b99620d2a88ac6130b42011cb0388ca9963182c309942f00ee0ba4a6d8cb1053926264c4868d0c261a3c30586790a4a05ac1a583150966433415193df06d9437ea0b90dea19b43344cd50dfa84616942cf821d1bde374434686790a4a437a4c4c68f0b3e169433c941b043a4c92465c8fb131208a446550df8d1e19e419193091a9214145ec4c7f98fe364a867c189219d434608292eea19f062c87250cd871a2222861c2d107952a5e5ba83a1152d4206309868f0b4a168c4648b7511960e5c5c390df06dd4156230900a99a33344814c1a5033634da805c26710513afe2cf85a5182537562cf85a300ea099439b840c9b63167c2d082691b61374e9e9840c9b63116c2f84d4b9ba6352a6bacd151abe1cec6ba48b3a30a22ca6c1ccff1af60a246bb4ceb8f022c7266ccd4d1a3a06d46b143079aee0c1c6bf4cd1a31e34e2666c2592201332e033806305d5331e0e28cd299870fcc2924cbf8c1619742c6865e996300ec309860b0542084c0788076892312442064cad8b42168c29b8434993f145c6164c9b82c607ba64bc68d0b3e168c33c913d280605cc0b585250a4632362b8840c990333342ed8cd098ff360c6bb4c5b81ca01da627c25d220130b622c94b2984b040c8d84c199b625092609c25f04393046308868d0b3e182c2d1867908ae1164251852308212ffe085943e973736f46d983df1b01260e27b85590d5a47fa48dca8514f6176c54049138c1e1972484c983107d241e1c8839327e123fe22d94a691fb13c4921434791fa0174030834729ea15921a3c5591206241c47f83471211241e02680470a8d0d1e4898b9b27ae0d1c48d48fd920e011c02688fd17fe23fc5b8857d1817417476584ab20a9241e27188fd922e23f448d871d120d23f647e8047009a151c47f90fd12112dc6831905709563b3a483c047009a151c47f8b71226202f48978906980b01340238bff88da44e25cdc6b90d76246c5b880bc972319146274b718d9a56a25b7c46b2a492db6895911496d7114c22e84bc969718c417091510cc202c4b0a4b39807651c258ec26d228d2c0636283a323052b9e04b820f2c452b7e024804d0a912b5e31e9136945717648f14801815202bc31894648e53192417983970d9608a435e88010e521e4c86890ce93d318ec38042bba2da1af215ac2bb0c020ad24ccc2ef0d520cf4a7349958c7609d497c8700930f05dcb0f4983a1ee1aba4bfc0c524164a1a4bdc1b11d7d258688590e9101d23d622884348d7b1b1c35e48f188ea030426248298b42167c2f848258626149a3dac09726a208e412d831c8f5f098c10e477f8c564ecc89691f907ce19f410d477d84b64c923b7c09706460c7c13092728e2709b416c88068dab4484838856d0ad617fc33590d88d7b190486146b589e24f12357c46b0ad919de09693fd25ed17e6ab582f9256247c484095708ba3020c01645c7a4b615b226ac1dd01120782259d66d14620e3464444af812e00ec01c832086b713548eb4327812e019c01d803900ca54ba18cc097063a0c6419142f79d763cdc0da8f96850f2b046f88aae849b010c122422b988e5a2462b41f58bb620620f8c4f1030a15ba04bc805012e1ad41438a610d5e0e3466941018c624af204bc4b30dc612bc0f88101050e025c1ad83030d2a19ec33a9257106e20d441787f50ffa1fac89091f52a2a426456b88f11936325c64f84ef0d761ffc95f86d9049a07d42a5853f082a170c2e385ff0c860c9c115856f0ee606140c082f689671abc14380970d2a0d6c08084af194647d43fa882528cd0a0e0fc8282895f0404143835b0d5e1a542578cef0c3e174414384b30c3218bc1f984e3038a1dbc33045e18c3e17469959256895f12bc2f081f1050e19e433b81c5298912be259835b0d2a31fc14386af03e22bfc317835b09c6071433084af0ba2486c3be44af8c5e138c3578287038a19848d3861904d64e94271862f02020a1c1ad859b0d5e1a543fa95ab0b562e841f982e5095d17860808287012e0d6c3578cbb24ae20dc41a87f50fd6545484c8201195a178435f8c108bc3025c35a86950cf619d436c86db0a960cecb1644b38c5e07c4143835b0cfa19e433b94c9096617846588adf24ae20bc89085f92a76119430d45f982ee06141b68c548bc30d6c25982870cfa17841b69257105e)) (q (ReplayFast.packedGroup 6 0x218c8a989df2102132a39cc45b2015178622d82a7189e17846d582ad201636da2f0c59f0b46116c9a3441f8b3e168c6c38457091e1244a59840d19fe11e4017807b01a202749a1873d0e7206b43a180bb054e107c6278d79055a195c6bd441f8e9e1e7c280803f1b2611042f08d89193e34e43ed8d4f083e35fc0ab82550e61107e6408d93088210546e8841f0a564eea2f0c441007e1a3433c854b28be148c6bf94111aee093ca7192971a9d080e20a843b0162184426384bf0406373c6c584150b3e168c5258c2d0bb2116c8d685e114a130b62d08a4d0c1637446de865e8407184420a80b1098e12fc21d8dcf040637d407686810d1a4fcc24b80af283629442c2853f0e222924523822111fa293a101cdcf0876184420a80b1098e12fc1018df527e61a04346853f227a455a101c611082a02c426384bf1b9e218c01e860b236245b410184a3228d080e6e784150c2202c426384bf10c600f48d8916d185a332407c80d7007e4fcc6f68501138a167c52585a51a8e51741218203043a3672616c6810d1a30b4522853f148e37b42a68a4ea2db1054340868d193e040c2a29157a7c6291a664c611097e506c528859f1496184c3058cc90545451e346859f0b4619e4208840d08b2148a88ac5db149d420612e82d09adb03b4a5d443b9b9e420421d8d631ada362c2cf85a3282a43360d08d389adb358c0d18cfe887742040588dcf0c22451c21d93f3091e35b425f90cd22ae146ca1393e31bb644528abcd711a8e067c68950cd9ada4fcc340868d0a7d35b62478c118c2216848aa443b816200f4308859f0c1616842d19157217e4334030843b08ae116460891b1094603e408184110a024f8c6b68deb1ab606ec8b750cd8c1618442cf85a3081a43342515153807a1a342cf85a300e601c402e806b02e252cc8a9840ca2af184405884c50c22167c30585a3089e103426884a2a2ab130485f5147a102451a8a9d6570d1a19e4202852302d251ac09451479b9e35c42cf85a30342351ca0a8df4a273168425490bf1bb512462cf85a308ae1242840d0812272451c6e791011be9451e6e786110d1a167c30585a30cf2451c60894b3081a148c2c484a2a28f02c46e786110b42123c26090bf228e376e6f284ab1bb5451e6e793f30b4242fc34686810a7e44f49f191148bc31a7c2f051159b9e161488a838d195544f60b192dca27342046e78d391b1644040d58cfea203167c2d18083092e49e4a4445d18092042c2e850e5891e362a6e9c68d0b3e168c33c845b1ba65232840cdcf020a420428d8df4a19b16346fb5081a96601cc0954dd5808e4a726ddc10321c9368eaca80a69b33011c6cc4cc98402332247ac5a10b4623d22e8c5a50b4600dc2e84d538f5e197a67ac25901370b1c880407d80fa036c04d4c298592516a603c0ed175f05bcac94b9b81ce42825b2c16f1f1d2cbe021824b0e592c863478679063e4cea54bc3a316c923ee06980df1a45232e6d181af0362346a1a5c04700960b52110c8cb11f62a5c1a58221072e2ef41c38c88952f232c1ca86130d1e0d9a1a5c8fb11960e7c1a588cb072a420454b434b91960e5430985a10696106416782e11d7d0d2e1a5868f0cf20c724c2c3a1072e2b2a110d41b173623ec46583950696184c347859f0b4a0d9c63e8b2f073e2e1c5908221130a2ef2590c6130d1e19e4b04831d1d7e0b3a47dcc07186a2ebc47d8b7505c20e2c5904c07975e30a432a8679175e506c59088cb072a184c6de88fb16ea0b5450e94551a2e02648ee8c06985330a4465834b079a3712614c5a1185e167c8668c28975f1684617859f1852232c1a58baf219a37141e98dba975f232c1ca86131aa60b3c5ba88fb91f223ec46583950c261a3c1cc83a506de433c55b4af983a207ba465caf91196182c33c86fb1baa30d257cccf51196167c1a5868f0b4a19e45d78c3528361ebc18e8af8975f17642cf8c292d0e080432a8bae99eb16844658c2f0b3e30a467a90cd8bb630ca67ac8cb219a30d4a0d834b1b8a1a3c33c8af907b233d418e50cd919637561c68a1c975f0d2c309868f0c1619e414e831d16420e445d74dbd8b42169412c823c996332c40258dbc93df27bc6bf4dbd8c260eec8a98cb18d1e32c26d9c0e72975368e6a781bb1a3d366601c85a50b460224082802c95e756fc57989b89aa716842d28d2584ba08f2612c68f0b3e169433c84af063a0c7c4088c249197232c57ccaf9283654fa57cd5af2b0526261c38a06919719e41a5868f063a167c2d288cb00be0874a0d90cc91971a3c465861313120db457c86f109652be63478613119626241b685a10cf20d2c18e841917362e1c644941b1d7e306416882cf03a20f1a4c4c98915f22e6eb41941b2cd92be61a5868f095e184c57c8b8706ce433c1e54af986961a3c2578679063e041487280890b420c7420c861305a20b5475f82df2836322454383bb15fe4a5ca5d81e71a7e27be9f58d7893130d2c3478679063e4f7c1c6838b13de04044ea48cb8b421694153824111960f146d3834b131236f2465c6130d1e232c1b64989868226224c2c33d040a3662465c5a10b4a0a9c120834b119636946d383cb03960f6c6bc48cb97360a9c1a585a1119608a44c290cf07962be45408dbd03ce0cb46c08d5302c63e3a5cdc2a7069616846d188cb045226146ea90cf0796) (ReplayFast.packedGroup 6 0x63a78dcf1bea123c6ef809b0b3e168c0008de100f2146ca0a816b1a1a4d346b58187284e356203cc0010e8a37643a7822f0136373c6fa848f1bc203846f78ddf0b3e168ca1c8d4500624d6c396873d0e9a01e4280841108f2125c04e8d0c80f300046a2809b28721d3c3a2822f1b9e37d42478de101c2377c3a98d6b00f2440468640798002026c6e78df5091e377ca1c8d451bc203843a78745045e00c4396874d1bde37649ad8767034a03ec0aa81e91ab203e40d6920480031d3c6e78df5091e377c3a2809b0b3e168c00084790822146c08d80791a8e08bc0ae833b0e961cb43a6815d023e0694689411f8a02182c090865f0606325a03ccdf51b9e123c6ef874f0e8a168c2cf800108f21044280851b02361dc4206807300de08bc04d815d220251dc054802100f2047c01887530e621ccc6b38d1d0e8e14ac29694471a9a06b40a1411f9a8234dc68c84ab08b61d243e184cc8237373c247809b023e51dca0c40019b9e37d4247809b0ebe37d46e7848f1bbe1d3c3a28001045e026c0ae833b0ed61f6c3a5811b0e5a01648ae87c30ef2123c48e851b02d6133c3a8491d899e350a08dc22f0136057419d874b00b21f0c08d47db9b9e123c2cf85a3282a125c6a18d41095651dc68c476b9bea373c2478ddf0e9e1d14117809b02ba00c402c87c3099e1dc208dcdcf091e133c685409d8e9e026c6e781a5013a001c0aa811b0a020c0ca0194b2800308bc04d815d0676373c247803d0b3e168c3b58501296610440308073092e50643a5872d00b245743e184c91bae342c3bc87511ad2069404e94a50002349c2968bff1aad1de60cd947c8e9700c4019802f0e9633ea117cc81045d1dae04d8dcf091e1dac3b884c90f86057430884bd0ef215c449a8937266d1de648e892100b11dc66e7848f1bc91d4e0cc87528ed7373c247809b0ebf033c08f9419010252223a2cdcf0e8a37d23a9c0fd286d1d3e3a78dc28ea3350c9a68d688e9f0f6c04d47458b3e168c3a2474b9a025044684472f809236ea253c8110639116e0d8875e883f017c414430b835e0282127c0df01b23412122c15d029e3562117c045008636a20abc15b1b7d047e070943c8177184425e9408813737d404d8585083d028607f916e8137107c05d8dcf1a3e026c32a8db121ca373c05d8d1f0142026c22d88291afe35ec1288d8701c634e40ab80310b46167ca46850108b61034023803d0c22182c2d2825d04c635e46bb830b008608bc6c493f30946020401680f9023e1d443a9913328a242c41968cad1a9d08be0218d7b01c634e4018854b0892374c3a782448143168c2cf809b0e96523204dd0e508b202846c3859f0b46026c06e8cff282a362a04dc09b1aee33d46bc81f301d2028464f8d891b26361c225824f0066011c01e85a50b4608bc67f8081005a03e40818d4f02a6129c196940f1afd08be6bc80431b26361c2258d77049e00cc2cf85a30fb61cbc3bc87711afe1dac04a8d791b26093c308859f0c16128c28d853d284e37441178d4e8ee3364c2258d77049e35e402180330fb61cbc3bc809503e6184c13290b7089e36149b68771054e450417547db993e36240af81531afe353c13290b70ee21014a1347718b3e168c3b5c4110e97146c6c540a19b26361c2258d39014233fc06e84590e96055c0ac8d7f2a9e36223a5c09b1aee33d46bc81f30086364c1278033007a167c2d1872d22ba1d343b58d63291e1d2c9a5476b99ea35e407480470b4a168c0448bff005a353c07c84a7066230a46c0474b8a0211e420844919b0235dc67a8d7903e603e404080e51a72184c34786791a9e0cc43b8832306ce1d2c3b5830d261a046c1be8ba281431244a3b409b9b16364c04d8d7f04aa43946c3844b0b3e16942d193f31b12057c22c8b2110223afc28d8d9919fe0a14208853d1ac6037423c8d850346011405044598c16197a04dcd9321ca361c2cf85a504c24f9ca08821d060634e422c8d8902b2362c04d849728ed026e01882850896184c3058cff054203740d5934f165e026c6bc4459808e00f4308859f0c16168c22c93f302e6103462d84a28f5f09a485b474f8b3e169414287af1b05107e6e787db0e9e107a4efc59f0b46116c646948c8fb7373c2478df68f3f16942d18047010200b4346868f039a072408a474f88b61ce23a2c44f191a14f239cc60b0e71107e305865a817702ec6e7841f22711d0e305865b0e73402c33045e19bce12ac6ee443b90ba21e43748858883f373c2cf85a3083d080e65f8956817710ec05d82028923125c6c542039b9e167c2d18203083f115c9a342038162373c30885a122aa184405884bf0b3e373c101845b0b4217c4058861304ce09746da8da905a20ab44ef42038162184460884bf1bba167c2d085e0817710ec0588dcf0c22167c2d084150406107c05d8491097e379c2f0ca4d222a292a248c68d0cf2115c24794b309221624291449182d212442cf85a308ae103423c9343035a03d40f744918922123c68740bb882a02ec06880d50bc2124432b8d048bc3167c2d1845b081a02c430884bf1a16125c8a988630996099c12e87431b6e0ab46d540bb8b46167c22d840d082a02c42f08739017601ec3a740bb8162105439c85e10b3e168c22d840d08f202ec3a2915d013a1d3e27187438b3e168c22d840d0c22184c25f8d0b092e))) (q (q (ReplayFast.packedGroup 6 0x3d3a0a2c24f045a093c0a28013002206520a2c24f0e3a0d7c48088e500ca004c8989361028a250c44781331e4225121afc41d122223b4898936112b222443658451131a1a841af896488a304d44b789650d4a1f2220ec06500d244c42b2936108a237c420e445180ca004c0a28039006e2384482888b0a9a04cc76b8e1b1e36067c42d441d807200dc473854d1ed23c3473a819f10ad106e8c288ac87c723cc6f8891487030d646f8890b026a24521acc8e9026a23ca127d123049d0c1e30f8627115109e647988db067e2632127c94f045f23e44c982090ce508b647c894f132637c448c4209932623e4193968105f224620f9c037007604d44ba8885040a026472141938d4a37ca0c3c3f520f9055601c803d0ab2148209ac6ab26610486138863b285d047e02580470c320b5208dc44f2ccd03ee0c483012a55038e07584510972513c21940cfa5fa025c18b40b380e201d4097812b012e539204ed0751505026e148924e80ab53b45044053812e27cc02b8055144a28b404d86b9012e27cc1a286950cf619d435686ab00a6288c514809d0dba1ffc36d854b017a176429f85430a7a1f7494693691df502762cd86b9144e207c37284ef121a282202aca2d01361b9404b89f30d2a027451786ad0d56288c51484ed0a9a166c02a409d812e0e1c4f9409b900a28c202bc387145d0156ae38a0880a71ab435585750dee1bd45118a29143e0fd49ce904a809f4104255903c801f015c0078d4f013a00041f986110c1605546ab80d71a3651dc24e85851ac1003e007811b001e0274067804f0136014c0b78055006e1e7c8504055a81a015204dc00107e61844305849d28ee378c06b8d2a80a7013c007800107e61a3433c80530afe1492029c00f013a014c97a807fa83615e2029c04f001e027400083f30d021a34347859f0b4a19e40298811064215d42bf85850a861c441108d3b1a962f445e78bd511fa2f5a029c04f001e027401b80cf00aa02043cf933f018a1a04308860b0b42168c2bf8279097a404421a404f801e02743478679009e01fc9ff831d013a003c0278053019e0084305861100020fcc054849d0b3e169440885852b6901fe305861100020fcc06780530042484c054405382d21a3c2cf85a50cf202ec09484a700a9013e007809d0c261a3c0278c0701060414028c3670329013e0078169013a033c34086110d1a16842d1804f01764dbc028805504ca026c260854308724f8c029807f01ae378204dc00107e6184430593410ac21274a3480a880ff34a42c58d3280ab50ac69180d71b6d014e2808055019e07bc0d680a080a3347406b8d68809f003c067809d0042184ca0895f11035003e04e8057019e00041f986810c221a34309868f0b3e182c2d280fb00a2358c0078d8701ae038c68f8d7b008e020467a80bb28ee20446bc8115093a35dc1b6811f27ba3624027826527d242dc28082091b26026c22a8d811b0a15141ac83310a5a2fca027c30713de2e8c1c089f0801f015c0288d6301fe048402b8d63013a00dc067800107e6167c2d280bb1a3e232c06a807f1af6204432b8d7718fe36f4007804d11ea11449fb81db032627bc558400f8002015c6c283e31b26013c02980351af237440f9800f0e421eac3b9841b016608b2028c057013a014409a8d8680a3027402b805100a6033c2cf85a5045d03ee04e805700a2014c067859f0b4a03ec0c38d87045f035c0718d1f1af602ec6cc8811185212420c3c09d01f6015c09ad4d71b1503ee04e805700020fcc2cf860b0b4a19e407d81350176347c06a8d7b1022195c63f818728361e8c24986590df1061e6b188cb0b3e076c57a413581f6048602b809d00424cbc6c540fb80ae358c04e80cf00021a34309868f0b3e16946c380d701c6347c6bd808119ea02eca2a88111af20454a0d8d7706da047c07d85010412364c04d8d8106620d645fd411f8d1e19e418e8123281903ee9f489ef060e2eb205dc0370b4a168c6ea409d813a015c05d80fb0b1215ec6c540fb81ba015c6c3858b1bd102ee340868d0a86027402b80bb01f6048409a811f1a9e05562c18d5a826b36242c18dea824300041f986110c1612942c185811b29047e06d80d100ae014402a80010b3e168408d8d1f1af6361432b8cf507c614b46e8841d1926336c3d383f50fae155208dc58d0b0637da07dc09d01ba379205dc09d01ba23d46f2409d80ae33fc68b85851a1d015e06c80571a25026e13380370d021a342d085a3059202eca45909f02da150a02bc0e11bca015c069809b0cb234ca04dc081265e37d203cc7770269015e06f80e111f6093c6db8081265e36e2000cdcf00024fcc6fa40019b9e37d44ef80010e9e03ec0008079049602743a7809b00ae32043a740578236015c02982430b3e169469e94051a06365c6a881a527ce08741818285269e1cec3b28d6503d206d40db8d21023e369a08dc05700a6090c2cf85a5190234f46818d9727ce08741818285280a06949a7876503d232041e88da7035a184c34785a10b4a202c903836d1aca0f0c0d882c91a4101e604e800100ae014c121874f0136184c2cf860b0b4a352403c93e7043a0c0c14281a702363454150934f0eca07a41e88dcd263a357c6ba81b51a5e047e0748c2882371d3c00080fb80f2167c2d288111902501204ec0010e9e504403ccc811b2d) (ReplayFast.packedGroup 6 0x1a6410494f527ae22e445d88bd27b613bc2a686cd1be6176c46040118242004c00a803d00ce00444c9820929ea24bc4a583f527b61b3411d897911da08a47ec40118e3e048400980650072019c034801119960824a7a965106aa005c499892311a205549eb83450aca576c492401780ce019438f80130022332cb28835529ea048401e8069002e2214432885327ae0fd41a28565201e21a200bc71f00260044665941b29ea18b401b803b06ea005c480954b2159005e00b822fa7b619d49694017824208ba008c71f275e09e400085750ae6166c38f81350dd60484008801700ce01a4316963f08ee19742ec85f1064e24cc4a7894112d6186c31091f50c92119c373826b2b1509e62ba85730e3e04d4033806904f10c9e38f924484f318b413c865d248a17c213cc12112660fd44a742098aea464a0aac2091245051604b908c82430554090814482ab0e0c0a2c155070218b4a89832f04f250bc13a8145119d09e60aa82790702544c3168013040a226445686990d72332c193432faa260dc41974381915e18c4a17951304ea236c1b88914865f0dd44294327868a57fc42087eb0db61764b1e4279aa26055400988c5116a18b44278013071e225c009837b285e09d445b4155864e09e40aa827900ca018c0338069120d0c9ea8983770c6250bc13a8387119d0c1e315803b007a4cb213cc377064e0e3442d420990be04644684205915e04d44544145870a216a0a0c6292275004e009838b002646140a28141113637c444e832702ab0e1c44c4145828a46144514141802646141c588ac802700dc01d80130282055449788ad04e245020aac1412a260814033806506aa0d140aa871f204908168c2889882ab05048c288ae82830e0c090c06500c6019c034951307124fc2009c155002604d4032806706a605044b788e907020d0419388d7024222a44378039006e026408c8e0a8283082420d820900260fd4033806506a600ec01e8279028223641028fbe84f300e401d831a8413004c1fa806700ca0d4c01e9185041209e444d42098026019c0328353007200ec18d83f500ce01941a9803d0412233413cc3410e3e404a104c03b007a08142538fbe80270514009894b11ca1ba4480832711a646141c188a283e719148784155828a25344c6869b00261ae43728065007200dc01e806711e60f8c19388db06a209e40aa8e571c16341c2818505279d05560a2894d131a0f8c193827900ce01941a888db007200f40f98155007200f477d847d202e161c81141f3828a25344c683e3064e09e4033806506a2236c0f9847d00723f3477b85811dfd07ce01c803d02ab3f3477a414582aa05140f9845b0d6253d44b88205012e082443e809900ca00dc01d806706a209e47214145828a07ce1c58154828b0554a7a814506e624520a2c01329ea07cc0a286b911e60c9c1d188db0e124c3ca6e41f3860e0554a7a81f30716259a0f9c03d007617641fd94f50026051435c82090dca07cc27891cf12e2166c34c88f30dd20e8c48a8709064e210496188da83e700f401d85d907f60554a7a81450412004c4a8895f0bb643f44aa893903e60c9c1c888d4860f00e401e84f70ab214920aad4f5028a08240098155230a114401c803d115e0c1c454869721fa475445088fd114a13dc2ac963b0a4a22ac04b85db099a44320aad185114d051610480130dca00e401e81550ae625944c6887708d243f4312893d028a256427b85592c7614944bc86750d2a167431f910d0a7e47541ca8415106e20bc3fe87f32242582c13590e7044a53c444841458d8613c4920869f028905560a2815529ea26320aac20902aa256434f91cd12c908261978209125d0cbe197820908a224a2197c2090d32166c00986b90a8a152c2ac832f105e4614a7a889f1262188c379432f924a004c37290710f52249c27891270e121cd419788e28a8b1a6401c803d0a4215cc493893111fa187c379892521f620dc27b891f0ffa1494b1d86751256203429f432785f20c9a266c8370f061fd444d92c71199116e04b86ad11b507ce00992c9120a1ba4473414588a225ba009c145002607cc49982098ae2464a0f9c145002622cc4c9806500ce116c4cb88f90412237c1a8833f03e5116e0a2801308b6082446f445b828a004c1c888b288a300ec01e86b1095d0d7e2cd9160849f0e84ade4013802611441af824f1091114601c803d26c24ab433a868308a2116a257c62b0b79124633a8524832f3ba471c819f1e99004e0d6806500c607bca898012828706ec7944013835a0d7c0098143119e0ddc2b988da828706b41af814100ca019c1aa814303ce0dc442d4143807200ec772830d1ee5050625388d9067a23b2009c1ad0026116c38b8711007200f4290835f0022156438d858b02820b240cb81432b12561a0a0c03d0072148422d87110b161c6c2ac806700ca0d4c24881ad06be0502253c341068a23320a0c1ad002600440c681410285124601c803d012e12bc34885268283019c0328353035a004c0a0957306ee09e2247c3772cd10d7e1af92b508b700e401e86750d06149a228c57d0a490d7e1de8039007a0d7c33e84510d221492228c6850afa440a1afc27b002600440c7836e8287004c03281ad028600e401b890511c20d7c42d441d9e924bb4791435f83ce04cc8db424f86ea222a116ceeb2b76)) (q (ReplayFast.packedGroup 6 0x28c41cb85bd105e41c43f645bd85f228243f88a310d8a0e5c1768825144616f45134825925a0be4348867d0ae2495c514907f08122092496c2f9143e49fc516492b87fe00b2494c69729d91fc638e86850e210e5e17c8397141224a4342839f0746276c9568a30872f1fc41bb83968fe31a1449583950fe10e5e1cb8a1a92570e5c1ce8a1c925324a41cd8397134524a617c89a507422822493c4f123fa5a22492c1ed05d5248e35492e292431de486e435982de03d41ac491f89e215aa48ed28f0e0d246627b855b0a49245608292f092231c64b28490d8cfa1a4428f490b889a057439945b38b66532c9d44907892e4d223ecc15d0fb1050e0d88142920b1b2c50e490184ba07fa299c4ed0d9614ca47dcedd1e92069471348f980524fba47ac131233a06bc0da8e9a91e72bcc56548f1aa3620f2476c19f03363b9a474c0e900ed239e73b8f6b033e3c3a472c04b04ba01da471cf1303323eda470c1d70981237e27884ef1689236e0d581a91dd9137626e84d700ed23661fa87e50fc61ec43e392e503561a921d7ca27075e284a46bc68506cd0a3614685a911750d2e307834a91ab00d4019802f1c8d234e362833291a305fc35748cfa8d251ac0ca48cd9e3e06d474e48c9976e0bbc5fa48c5859612dc30d48c389c647aa460c09705f252e245fc5d918cd22f617d821c9177273445d8385162522ee4e688b3071a2d6245cc1330e9122de26d8596916b1a4c28f83f3000122ce38f93d090270e8417786e709e204cc409878d25b522be180818906d11e96082818e8b5b1a643d287eb0b5a1b6c100833b063922b672481a91eed22ae72c81a91f1922a60d58e32832715340c948a7a16a228c20c48a584c609a419048a38bca524a450d33317ca1aa4662489f84e652da3a3c26504c20a6a2fdc62d0e32196a246c31d05f608e2149c0f105260fdea32949c82b700bc06d9132816f038436e86d902b6497203cc5ff0bf648a2006c60d091a5194a414009a8fe11f41fb4007848e00343a380b7000e002403c489d83ba4cd40ed489b84be0c721f4c11b07d2570429f4899a38250d4abf489788d24f048ea44df89be475a05cd08701712246a3280aa8b9b173420c488f8dce59fa445c46f07e1221605680af00424b3243ec02f006a39ac72b86d71cd121d67108e750a5a39ba1c8c391071a21d243bc3bf0e290e464c5839129ea25221c8c98b104e262c4b1802f006624b41c8896d10df1c7c84b486987465792432c1eb03da01da42fc81921d246fa3a8c3b50ea1216e1dd800a8bf318dc13a956b043217e4aa8472f8d8e105c320846b09e244fc256401180221cba42bc01117fd214e0088cb0909f004486748498022595a41ec0112ce920b600892aa90530044b1344018022100240bc0112bed10b6008842c901b00448b3480b80225332402c01121251f6e00892508faf004484747c980224a9a3ddc01126351ece00891b28f57004487647a9802246d23d3c01123611e7e00890ea8f2f00448ac4795802220f23c1c011221d1de600890f28eef004488b47738022429a3b8c011213d1dae008882c805b00440164077802201da3b2c6ef03211d46114875087631e5c1da83b117f11336a6e84cd10391d7e30f869924ae1e0c886475380221a2c18082ff04ea4aaa3a8c6bd21d259ea005c4db02aa44ac061861905a60b542a382e305ca108c00581eb0e9f04f40f0474d8b361a9c17788128e97511437d40b3816601c403a812b025e00a410b840e819f05b4067424d806609323a4c6bf2c9d1d16318957c8e7b18c4b1a45b98d9616e239ac3a313091cb634d929a86b711b41ad47218e0629d2352c6a5243d1c5e32087ba872318843d940fd81fa0e4213cc0eb04f113f627e96188df3025c93646f7812e498218ec09706390c8e04b8322863f025c18f46f583922792364c09726a51a5631793b08c93025c90645e9812e4ce22dec6a12c5116e627888168aab11b485545458d92540a281c0972c45133634e939a89731a7496143d5ab3a0f52253c09727091296008846104ce4562193c38d064d119e008840909f6445c87980a30949116e7a181bb1d9911460d88e9082b705740ad86dc8837420c9d091f487f70b84a2a43e3ad16466413384d308da12f4a62845510510e460d08d9e8643025c19043818bd6197203ec28b034601f21acc0110f290cbe0d78136864f0e1c1c589bc860f05ac91142798972031a11dc4b513c5082637782f927a9081606183bb241d055600886d1085e175c91588f1046e443c8d9813f0a9104d607a94ba82430ac41568fd480d33ad475782ab1d79019e0128029032901960ea920680c7025c17e8322809f0faca45403d802201248ba403b8c5e138401cc5e90cb50046a898010802b11f481340138c321282008c0130022236c00a8377119d0056009801111b60e2c44c863104ea50ba009c0110242004c1c3899680270e1c0088013007600f4462801512e218ac18385b912fa17648c38358802b019c03283550e3a004400988c5002a019c11c88f31f7249144be403784521af200bc04f1d85004609a86f102420194031803900ce01a438f801112ee25bc437820929ea4f5c494894712a215942a6801701320814b2888d706aa04641a28ef8802f04d44a38039006e383c08c93d111ad004600980111186004c09088c9117e) (q (ReplayFast.packedGroup 6 0x118422e8662974b0d041a28ba4959733e46449681186912fe00d8019008e01240c78acb1196212a161c2c3097d351e023804d09851426277850885cb0b8c17280769a8b0b9c17480769a870efcb3c4d4183225742144c2891efd21a636288689a7b18bcaf544298852476269bc04903b534be30f88ba9a574bd473d4d27885200b23d3c2c50bad0b06160861a8563012409f81d90f4d0aae76082ab05623aca691cf051cce067c7b0492d94a6293c51086e9141923363c184bc8287050c466892c9a4311b48d4432f81fe0cba68fd1710985346e68d8d909a3b2ca47db4d07936a26e44d286e913451d4e3478752860f49ec68342ff83120bfa0a1c1770285041e0838306865f053c1974cfd81da33f22d9c2630b65003630a800c90af011c42b44fd88e613f23d5c3630f55000e0a980028eff167c3bf4c2580923092389c39f0e2520a636888289a37372c0d98d728eb30e6c3ac40e183c254e4085802c81bf037c0708ffa829b27444e086e9137d02e673d8f111d9a3d0c05c814c9a331844260445388a610ca68bc53903c10a2671a82891ee90ca619583291e5930ce2369354973f40e481283d320050ec682e8e7708fa411a1d5c3b1173e321c1d58c32973f0ec45cf443b887622225b3c3a716cd34561ec8f929a274cfca1a947728aa11b495c495f87e600041658498842b08544af42dfa77a076a16ec2df05ba01da687c04903b6212a627cc4f1dd606747704c4f834e313a685c5bd063d34260ce8d6e9a0f4d4412082fb0639088e45e8222992f325c7d84d039a063eda682c0eb2415340e7b781af1e8934067da8e7b03363db267ed3fb26dd33ee0e591a2851b3ffc1468e5299eb1c5416094bc99b72dc44d44cd9a692076a64fc9710e292316462882a82e7327c0b9831e993f0c7c9048322925f07444bc40dba31a24bc64f8ee281a3036c0684b219642066c0cc8e0a99a33db4788819f1cf52cbe5978f86851b3eec1468ff899971bdc0c84cc990160c8a17fc18b05fe00b2662c9b51356268c6f889a4997f561c4e0838b145d32c60fd82389197232c66c40db81be036a656c63d0541327e0d28e2e960f4c1c1c48b0698b70cc4196900c97473cf479783291e6d116e22d8f6c92e30b2488249398d0a045247acea512e206c40d78e8e845b24e41164451974623d4228919c82433c447da81991ed901a6090806918b63fca64bcf6b035e3d024bbc18f0f0625da649cf2703823aa2633cc671f0911d6a2a84c11e1611d40564151834639e2003c151000d004e307801294eb0be4b484a4d949a067453a4c8da6ba0c7a640c375071a0e2459644d589aa06540ee4c7f84d24d7245ec8bd063d24ae19389d307062812022c7791256011249ed3b3115e24f245ec8bd0635319e0d48e5298b70acc7e349cd8dda044c4e6958e989f06847a749498d1e507c4a44c2da4961e0a614d359098130469d9802c981b38c41ec8e32800f0cb40034bff9f0a0f647c84bd787b6393a5b5c16d269910d65b58434979f01d45e7493184a224c43984bcf80e215925d1c8f51e392d661eb9008965f3cc40d78f5892733d2c770819b1c2117862f08d2e926b24e449a8e231db12c8671281a51db52c4e1ba838d15912b2e6688cff205233ec0cc8cfc9563099c4744a75835238aa526ce3b03463d3a4b7cf271f3606f47a74121824201a24b6c96f12d9292e05180a526a927be305861305450a5e14882970c3527961ed83dd1fdd277e3058613054127361df818e92fb25f47d94997a6aa02a24c9c07728d6466c8888194931b23bc541498b931606a40d38e1093173bac0d58e3a930b0efc0f0497d835239e2370c453086d1b7e19e8c0c8ccb1b7c33286e08e6b1cd4554839d156d257e358936a85330a64a5043f18c1a569a022c02d0eee0fc201fc045008600fc7564435886a12f20f4c95f03d125e6261845312c925de04484c092670cac1988fce883b24cc20e4975a7724f3419249638082258a4b8ce99036a3c624b7c3db07ba3f9a4b6cf8107b23e324b2c4c1098611cc21a49318082259220ec41d12623a540e08f1492d706bc0db8f5e92cf0f9c0164965808a010c7954963808600fc745495f87b653ba4acc955042e046a4a2c95f12b100262218008928725144a148e9808e23a24afc95f036206bc73f495f9daa06ec7414933926224cc0dc81b71d0d252e07f894a81a3257c74f80d11c61036606c896301ba035c6ff49639c6e034475340d981b203840698e028643097c132832092bf03640698e008f271e4c3f449599d023b640da8ed2887b10f48294955809a113c03b49518da2106206dc0d501b637fa4a7c16528f12536317913692970cac1a449499ac635fc69c8613063e0db418481a113e624dca0d848e928f182c30884a084a738e40d18f4c84a309444a38253048e3f424a3c2511f8a092c7f74251849209541288fc8928b092c12a8f7692873dec1248f94813b0274517494184b208e249ed287005924e60d48e0691a70cfc11488d286870d0c19a81530db924de98389f306e626f249ac1a103463822499cf171e9206d474b4931926206fc0d981bd1d1124c620e81b1035e3a32003c2ad000d24be0cd81991c29050e4968143035e3a4a496cf5102863aaa412d0611cf611f482447f19be229121cbc2f9072e28bc2dec67d27550e5e17c8a090fe2) (ReplayFast.packedGroup 6 0x13c22a88650b96165c06788da8b9318b42e444d38e3e004a23ec63b08fa31b463486410e3e59445da964116fa57fc42091810fd622fa23ec71f2ca211f41c28bbc88fb18ec86582352c8218ecb2886412196506c37584db2302134c40088ff20c639f436c847d20951b6636c8c388e5b0e145db46d998822ec45bb854d16ce579c98790768d8f08bc35ec71b26c218b4a7a85c9ac7e460411a9112845f1c6c117450782da5212269c57509a50d6e42087c70f0d0aee9fe93491abd08d6a2592028457004c1ba82350e364d8492280bd0b3a141c37393db0e2a53d435b8395045613bc15d835b16fa2fcc114899907122ed44888b24857716745bc8bef045226641c48bb312222c8a115cc57188e2dec5f882bb0455141e38d9245017a4d846258c6316fe2fd463983410d7a23241c48911164d0d6e36384172d12249c3f2854d0ffa2e0c01b8bf8846b0dd400985c906b631546368c610e3e31dc8c887e30f8e1f4464385f70e5a08d408c83f3082e2ef405e80972a1e228c622922d18f90d6e2e483750026141c36c835b189231a461bd191125f1c9c4228b9086b7004c1ba85c90a0e1b640fe8c510e3e438431684ef186e48b48de8c4d06b61f8a36cc50718ae07f4623450798c6312c3208c590e3e43842768c73187a1a6c2a691bf10821f1c3f585070db20fcc1fa85d923c231ba2e4d4f5002514be35c86c518390d6e3e387eb0d565642009c5c9071a0dd429786ed0e060d6c62f81c518e21c8434084db002624ba297c38d06ea1724644852f2a9a310c6358c7509e246f4393884522be4b84642452f871a0dd46358c890d8617245c2852f18be13b46f591d9190a10542a6911b2bfd37ae5c28c89074e31ac2978c5f0c8e310c6f58c74923b24745fd4deb8d8647ba297cc6b18ea13c436183a72bfe210441f87d121ee46f462184d10ae247048ec84150a5e152c2c881d12069004e009857886b736a426d871d0e2a0d6c0e884c10986013c6e9435b8e3a1c5426d892f06b6165c4bc851528ee075c49a4da98e3a49126afcd5f1ddd32e673d81ab1e2130ce40094771b5124be38e92450e2a136c2c7892f2cb5004e8ec846d238253248cc909b1b6a004a1adc4d1238215c41ad91d9018230cc84d926903a2075c2c88517189d327617094db2152573c2e74a978d2e1b623fcc3a7152d190635c86c318d1172664e871d0c0a4d8492286b7071a0dd46358c53170a2fec05e8641082e08a42e48deb0ff1329eafc87f8993b0e346f78c9d06ea31ac62984f110d22fea64ecc9d18e9119e2b188c2842341fc919821108cd300e6018cce971f2dcc3748b9c97171ae4af346b399721acc6534b69971e2e2c3748b68857708a415d4def86ea32226f5d0f72d1231d264ecc9d19d92aae5558cb688cf18f42334de987d6533a6f3d5cb213647626f2c6b129251af63658229073e452435e4987930e55aa6f1c4f924dd1ef642980fb07762b149d9811f0ef1035e06b87bd26512c8684891bc833f2c840cf4ddf815e029c6d8849b093218bc043849c9bbb09ecb154dd98d2e13c444b4dd7846e1e0a6ead2fd189d34de170952091f70b9c46748ed85ce35144748d3691c723ec4768e3503323832272c8e31edd06e60dc84e4833f3b94719819f1e8d236e46d8e3d034e384a003c0d5000d374e306865a9b53185426042d39b720b4a4b5cda912d63e72661c6790d1a330c000494780020fcc4a34dd1868a0cf45594215823608544aa43d1a7023fcc1e88f849b9f558c4bf47478e8e0a6c18a83549b9b17bc2f680769b7f115caa14dbda6e20d841408115005903f68018e7d1e26409407e873f00f936ee306865e9b5325ac6d44d5d9ed63d040de903499271134224905e87bf401c7c18f9907be3fc2197d3e3065e35724bdc279004a526a0dcc3dd07b63fb20d9c1b9036625ea0dccf5f03723a724b5cc9312d63c7a6dcc60f0cbd2f5e1ee8bd69b6f0f748014c93836606bc79d489181de0a5c44847558eee49bc01641b5836a324cae644118826104403a87549b6303c46d887a29b6b0a5ca2a4db1a49e121a6d4cf51037a3ca26d3c46b2795367e341851e9b3b3ec40d38f0e9b2f3ed40d38f109b2b1b0c3628a109b271104826499f9cb6386c1968e4a877351949da43b3933e0ecc1dc89da9a5f189c69742838c3651941414cb184b632c2103c20719f10af662182bd194125be517896f1505362e5818b1f123a2d6a6c3c69725a1361630782d09b071ae49be86da9a2b58c435c89d90e0933c66788afa99d74e649f7865e958754144fc4ab9957a2b0c1fa8ab8997f33ac4214c81990232fa272cd151f0d138627284e100ed35ee139802c9af304148b94d779aee0f3c1e68f7c9aef3e241ec8f7e89a7134ca64957f0522548218cc20f063135d60c49551041e20b23f0c46b0fc258e26b5c125024e00b46a2924a9ad326c44da85db1365355e6ab8a849acf18343304cf199e22b22161c4d3058646626b2d455015a1e8c04384c09ac33c4c6afce7d034a3eda6adcf6f1cfa067c789496fa0ea2a1a1eac3d512de3e426abcd5714c1356622e92669aaf28c46f88a1c9a9b3d04ad68f6a9a97193430d4b598236573c85f496f87aa2d647f541b79a9625ba0dacd4d036e06d475e4d4d9e7206e47484d4b9a9606dc0d78f5c9a973c740d98f389a9333b48cb8cee88bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12245d286de90fb04fcacb45578dae155a223c9391116416c223903e872321f41c8449189ee124484441a5834a383c0cd8ede834b06940cc8e2896032c047d484451f412c0622484431f451326264893988922c023ebc7b30fae24e40164b17a11204ea585d0890da2591c219807321491ace3598c54960f046c85c442d810610b2580c44308964112573d0d326a1222e222844d208500c601880351e0d10b69b387bb027e0652070c1892a724ecc07087b3085a222a4ecc3c503c526661d186c522ca1e2a4c3d44d0a7925a6a049658924f0c9c8b148a991523b92464cedb033a3b92451c4ef10d11fe61ce87f890a74f5c11a483d82320d7a15dc385057501460418050901f1f749ee85428fdb1124399413b825e04b497e813a8f6f4ecc9b342a786ea2c1a11ac2a7085608d2297c341174d12265d28bca813703bc04d849a88fb148c2448524885721dc00942a7846a1c6c153435f867a0d1460a4235846a0d7a15dc375071a2eea11ac0cf05765514215945921c2033c11a82bb071211f42974787804617c403780a88eff300c62f474d8dca191c13690fe8e172e3c5c246d9980a09d4883884f2c4117261c99257117514269ff8cd088fb11f4284452f96222d4c59f8b47169a1aa435c854d068a2764464447d8c8a07f423e450996622d0459d8b0b167a11a434e854d0232142223ecb4f166a2d1435c90f088571c7c1534425815a5a3c05742bb84ea18ec837871f29ee4bfc87081cb084a0a8417482ba884b4d24a86944b0b2d08d600982a70e3e1094297823503da136c316963f2226196a11ac013054e1c7c2978013054e109438f84db0c5a53d4b1f865b0b2e08d4778826708c220f2212c71f29ee4bfc8709459039608d415d42a7864a07d600981f506be0e3417c809709b6351c23e8669084a10ac15386d92a822dcc5818b890746026473242a789b6351c6728c3516be33e46518cef0682026423482a7174203ec06190d5040a54ac297912b29be19540bb8cc70f06278411b81f70fc633dc2db87eb2a790a9e15382d9073e3944ac08e548857025c26d8d4708fa10941ca83bb0e161b645c98b7317122e5c2788b210fd9109633484db08da18bc8ec95291bce572c4a3842b0ae2109420795cf2a6e172236cc64707121b645aa470b89b6351c23e95768db32d4463c8b368cd351548e08d648a5f136c06182052256151c8518dd288fb55ac42786ef04ea55ac31891071ae90d7e1c681f5002619ac29784db06be19a4a98834d0db2370c23e46d9aa621b945ce8b6316e62e5c34e82ef074613c49708dc1242111f6aff8389107e43dc23e84f1237a0e145e39107162d19ae1c6942886bf351c07d820506be0fc2320c6d917520d045ef452f8d8614ba2e4c4c1215a2db2233c59d05de08a419e839f29cd0fc61dd90d5040a0b8c83c91f886bf375c895434f85ae36ea192c22b002507d600981f504570efc110c71d0e2907d6009838d044207d4aa0942883eb004c110838d0b9207d417c952b02ee08ac4518caa8457088400985c9071a07d417c952b02ee13c46d382f90e1507d61c685c9002608841dd885303ea1bbc1a78cab08d608ac32284d32c9a4f84170915129fe2d2c11285d928ee0fc43db83250ff647dc4078ce0869f1b0c27883bb04f6214c373834f08d61914b4487e50fc61ee45a5836b23f21ef40c582ed0c82119c1af886917591906315877f08ee44b2233c869184d0d3e1c28bcc84430e342e481f500261d341a78ce519765a24abb87e50ffa1fd45d0899b1976088413a85f92ad618c46798189031630d401b8cf7215a33e4320846715ce2482320c6311946510caf78640869f58c43c38cab17260e9c3358b51069e18a43118927192a337427584e32b464c2c369466b88d655ac0bb89270ada19ac39388452bfd1e1eb188b6f2c62261c3c3474d871a17243a68ce519765a243f184f117da1b9c67c8345186a0d346e084b88e9b0e343a68668924f21a460f4669870a2f721a7c26d08d61b9c334866b0cde0d3cb1c466988d61b9c8c495e50fca19a48624467807656d41738d4510ca119a3a6c5c9071a07d4b188b6f0d8613c43738bcd171a57fc420883f0f1e43dc8de8c0f19162c04114874d09c632d49858cb292230e7c321929092132fdc35744a389c618bc25148c9a37e2e4466a46d9868a3082269c2e12b6907d600984d30b920e3436c8ce52aee32ec23584f1198e494cab583bb039605dc0c5856f0fca1f8c3fe81f50ae23ec46ce83dd07b6049c7fe940d204107d661a86cb0bf233ccab582751976088417c8ca30c4218c467c81f50b5a33dc2ec864121591b6636c878703fa0e245a848a39212556c60f478787122d0a385d52b02ee32ac278856b0e4e2114aad8c0e8db3494cab58395077605dcb18870b107e43dc35796312ad605dcb0f8caa8d8f452c3a445c989a6004c1c68cef2ac209d492985f92ad60eec0e5818b172e58c46118caf19ae25a467387070ea2213c4208ce90fd633b431883410d3242b46c18d151fd217642a58cc10c82138c2e446418c62554423b935107d617522e4c5710b21134e269838d28520e145ee8bcd175a13c443444d3871a11f61c28be084572f741c78b508027004c11586c7019f134c009822b06ea11f437590e129ea17240618d6509b618b4b1f91810a8e351c8958d1905c6) (ReplayFast.packedGroup 6 0x7b400180510c76432c9ff8d5b21c2506c3759552866340945a590388567000c028827d29ee18ec865958d056608d46b0887d03c24384a3b42b383be036c090857528ed09f6028863b0006432c11c81eb025e07b40e58d5b20d2506c31d86eb0aea554a11cc003204a0f6c7db420da04a20f4789413b86623f4a070c0e12c663d4a070c19d035238ba028c051041a014415d82350006350c3ee813b1ac2365c077823902ee062c0ea81d32692535c48385971a3e03841594239800601443ee84e481c7139c6a2405181c609f411c82bb0006014465c427d847204ec0718235000615fc2a0804d04fa108c43282672d16514c08d84910af109f611a80e30afe1504026827d03960e4421082bb115e062c6084391846a038c2bf8541009a04ec0f58b6284fb08d411c96470af208d4071857f0a82013409d80f3000609f403a8b3d057509f62bf8541009a219413393c28473038c11a8003162e4ffc33a867f0d0a08e42ac86d88473038c0f58129003608d49ff8559162e1b445f1813b01e6000c15d8b3d0e7a01d4133860f23020eaa071c235000604ec0718d9d046a000c09d80e311b609f411a80030276038c11c857909c6165c2ae87430dde026a159cb3f085909f611a80030276038c13e83f1027608d400180e3047215e42718235000604ec071827d274e165c2ae88db01de23eca6c427d846a000c071823903b61094159893507f602042bc93a7276a476421188ec81c72c5c071867f0d021b442ac85970a82139c26d823b08665124012802903b607841b28194827704ec1c8820d838e073c5a74051846a07b40f5800304fa213c42985590b1206940e581c903160624a57961b27660d9c02889090cfa1a1456f820d0a91214e427873d0396235c445484f84ea493a13ed3ff04fa2c5c09485590cea00842c794210a3d0e461c88b308f771cf40e5818b27660d9c34287ba8e7b15040268b3a8db322d426d858e872304ec11a80030db20e4439e858909c64cf4a098b3a8e7b08d409d81ed03d6000c331823f06da1a1434889270a922ce4a854391846a000c1c8813a8db356d4b0d439183d607b436c83912262276236cd5b525ea1cf4a908635a7c2139c472442d9f2e069c77f42b3856624d2212c2350006164c2ac8dd487e318d42ca950d13150e46a2a947709a64664a04413b8006468a071d3fd0fba422c3ee812f12724bf409d93a701c615021c0c4f70a5e4a042a042ff8cfa13dcb2290b8834b3c440d08f6c832f06940cb42b3892615e2071c6d101c509f633d86890d061a3427b827c85572da45bc424185563fdc7e582b31d6d08e62ac88b72c8d066e0cd8238847f183c330419b87020902003cf431fc2408c80080071d9904b67b4819b1ce9027e21291c70259000e1a6809f0db2000c0e382351266162c2a0804d0a5e193c38082bb124e213caaf82fe813f1614001c0030db208d44f58d9c8007000c3ee809e8007000c04fc42d11b5000e2be82350a8210b436c89330c9e195432c852b035a4ff48528105101e140428d807300e201ac0a5867f0d021b441c884472c3a377430d91ab09520fc425d82eb047e03641428963013e0f6c001409f92861ccc8bc8fa88007258c06c8447115a22ac04f81a91cb6397c70c824b0005027e7198ea1013e3e2a216c6d91266193c11a857d10a601242e8842d1645214e36c893301de4d2411a885329b20b9c327857127fa15f40bb8541009a05d42168077164658bc2118b3f1a7d1b664a48b450db21f7447346d9968a24cc36c858b046a252432a81eb16a6239a5b1cd45124d2d4e297854101e62c5c9ff867f0d0a489c45a89552afe097c3ae811a968b1b645a281cf0e3e2d3e49392fb05752d1611a89330db2162c07988530e3e249c1488b4506d60aea5a2c541009a0b841738b3d07891b664a48a4d129224cc42986d90fba313a4a4c58512912cf66ee8b3ba7062d124a4cb3b126a2cec499864f0e3e0aec3778949164703bc59146d9a116077436c81da901f2cf44074b3b846a214c49987dd211607740ed93dd0a82193c8bd83c50e3e2c5c34091bb167612ea36cc3fb28aa51dc36c83c496971fe45f543fb87f65022591c09b2aa524ce38f8b22916b13dc45a851f2c921502096c12f025a01aca48448b891655d2194c93306523cca591cb2316630aec4938b0b84ea58324f5c7dd27fa27ac2a0852f229e164426d8b0a96472d2c59181c7046a0724b0d91c10b161504026852f17c6591c0f5858d01da52bc0e58b31057606249d9820c969b4894a6d470b8e162e82106c0a3041a127a1fbc0f107ed2d2e15d8b311696162c5a681cf25f6249a5a6c2350a8201345a2868516760db25a5c235149a313c3ee8b1703b61a143ea9454968b150c29786910f912d067ad81a31cb922a67f288a8967f2fac32086df8d721b1436f4b3d89ee04ea1d5c7dd27ba4e44900854087331fe41d5839916ea5a045c348c99192069cab6442d8dde19fc2164b3b84ea249a598c58516470d340dc46bb8d7630ba525c5410a861b4421949398fba4ff40ed49099a8e349c26147bb8a8201343dd488b8396071c02885428a5f19d433d854285ff072c17f9262893f127c3bc8a4a86bf0d7c2978bd48dbf1b0461546418c822fac4848488841b0134a40844f07ca255485f840f0802179c10694a280a31a4427f80508913)) (q (ReplayFast.packedGroup 6 0x18e422cc38b13a9070e1d081c2888b0e745604443941e1ba451144398ce62872219c9a1070e26da20fc3c7126a51dc0d943ed8d721b0c57541b387da06cc7a881bf1d550fb60d98f9c876b55ac53a43938eb20d461ce89a486870e34ab7432facd6288a15fc1c514c10ac6a3b8143028e56640a4429b92822d32146c559092109169eb86bc842b0854a4042039a8e233203fc2ef00fd066e15f819a83d30a9c49b41ab8c621d4a028c6b900a106a6043848a82af12146df4103a8d2264a06cc29b0519024e35f834280cb0194af6407f876a234a03cc6cb102501962fe807880b3011c68740358c422362007ca3f07ea29da000cdf5001e000402d8019006a15cca0d8575107a029c0d588d6806b000420f804d00960124340868d0b422b7c01a857b0b024f8c10140358002011c308804d098a1a343408adf083e01242cf85a1006a15f49f1895b12a6255c49d85db0bc100d600080470c220134262868d0d022b7c02e801b00c21c442cb8565268215c469994131bb612fc0fa8862800300042c08dfa800300042be860b006a415432d40358c161e6a000c0010e3e000430586790df500460e6929680030004007c5851bf50006309868f00b2003c2cb807f0fba000401a80111d7e019418e40118fba1a3c2cf860b0b4a004401a86130d1e01960328367190100466a9831c8003509c280816100020fcc2d085a313be27bc32a941102ae004442b80d91a3204046a28ccd08c6502c48484390a56250a008c9ef2822004430886130d1e0db4049871d0202241ca3182b10791003e02c86810d1a16842d185970a8601fc00780351b32346421c93e3020622d452341038b2e168c2d0868d0d02150c03f8059001e00d46cc8d1908724f8c6cc871d03ea221201ac6130d1e0db4640400f8d1a1a042a18245001e110c00080350c26182c2d085a50b46277c4f78655282242cc45589090e621d9c0818d991a3210e49f18d8f03d237e40d485571a7d040e4ef868f0c260db4483871d27c901fe499805980b24f7c03f9427002205843ee85710102040ca068c24825f2c4c05d41038022020468c8c1902061a0434686130c1616842d19411053a02bc03784330a7e47ea03fc59700b24f7c2218001006a1a0434686130d1e1a1c2cf860b0b42169433c800f048a150c1a883930caa2044a07831d216622ac484872300fe1d5c2b8812f00e60fb4197439380b24f7c1a886130c1623b414e43518d1a1a042a1868f0c260db42d085a328aa232c68c81db08724f8c5478393135902ee4db837713490166309868f0b3e169402c85d111160db405d88110646200c69d824d891e27ca05dcc190c1624f202cc8f90886000401a86130b3e182c2d085a5001e02ec1a884450caa20442f194d908f20a1422c8d3b216622ac48480590f86133c6d5824d1b351166347859f0b4a2044191834c888b1164a118c1886a3167c30585a512722044a6c865b050a1a3c191800f11f2110c30985a10b4a0d443f38d3b088902ee340868d0d1e16842d1888b022a02ec46585431a32076c21c88ac86a31ce4039826706a1250e2218001006a1ccc6f6407f8d1a1a042a182450886000401a85a10b4651dc03f8d1903b6050c28084391aaa4f8c3998ad91bb634a249ed38b0cbd24ce4a389329273182c3304933998615e2484c90904aa092c6d249099b8a09246d64907a88236041e68d7e91af00042cf88d691f729e41bb8a2891af21c443383f510c122b69f189ac888b36841268dae848b0914456415791ae055c6c444438002110c2228de091f350e48b548f18746283a476d41118312396131831c835306a46c448d782be05746bf48858b46168468c8439116a22146c7432f9b1e0cbc6b8488583ce2b6203fc07f110922d66ed8d2c915b36240a98d4e9157010c0208d50835306a4686488ba83e43346b14299800607ba141c299050521f6a9194cf0531214e14a9396907b006c02e812a813703bc04d8800892703c424988008eef34246c647758c5a4eb23b8cbd718191d0e0c8934521750e4e1be839315911cf603b962f0479107e030841e8db3025c0928967244d1aee013812a8d174a5c06d432b88d2171a09dcba3065604ea320c62b216904b60968fae8a47185c3078d788337183c0cd44e58eee148a21ec68b02225872216cdd115320d045524425884a1afc3628afc884b2acc35c8ab68357501c67f81ab1a711086318955301e24fd21fdc17f158d0fc67eb8c5b1e790eae001819083333e7c78281991ec107ee3318bfd0cc1066e0fd819a857b0af465143918896112421e425384a606a40ce8e288587572c236909b05850cc649e818b005909f635c93a30db908e6a3b8cd880070d3400142358aba1502106d2ff25a653dc0ea852e839358fc31684db23024e9c6a38267039207b425287710ee90726b1f862d2302099c26d93a70b2e1574478842f212e17c205cc2e50f35014635f86ba8007014400182350a5606b413e823903d60cc49ff839102ee071c0e581c9295e59e4812820d095202e42c1857f075508365f5820d1e8a40e4320832b0d722eaa1d5c52f29be1bea1c8c2350006014411c81eb06624ffc6ad82390006014413e90e125e90cc68e386ad130647442b985590252163c47c9226856714ec2a3427d8006014413e94f707220acc0e482352cf2454419843918566) (ReplayFast.packedGroup 6 0x18449db85e30262591a10dcc850ffe31ec94982190bb2258430582250e8a1c2a0d5d12120e242148858c53276e184201ec0090a3602b401e81ab000607d417c956b24a60c8c0c4818b03aa083c1c0802c83570d0c17c956b0bf20c7c8779321081900f6004851b015a00f4001834d085a2324a9188a8807b002428d80ad05f217240fa9541028a1be40d585b304c24c8498a957b1b7600f46dc964711c242ea0d9c403043906aeb488934815b15e40d680090a3602b40c881ad083d02b600080090a32143428d86ef043602b43188275035606cc17094ff29b60f9c0d493a9053d06ce13a81ad05660f2c0d9836f220a2d6485c42b3835a19ca0d5c00104ea18c437781ad035653f4349836908e60f2c17094db19d6573c9d486d3053e12eca3b82b2815b00043778935015a02bcae2802500de0cda25dc0010286150408d862b0975086e004851b035a43bc10d863104ea143c17094db27520a72287c0010012146c10d8631035a43bc28781ad03560f2c93143378c56103210dd52311b5002600481838e3a165a0c0c0010dda026c400806f00da07ea004c21b0af214042cb86870a560cdc5438a4114e22a0c23486b9001206b450d809d07460d040c08a510c8a43e4b0888690b8e27746c188410ce211343c787eb0bed060627b93b714fe442c42188410ffa1fac3ff8a790c56478c2ec8655232a43544f6400995061ae45208a7108d215e42958501136e0ea491e85c7108220fc3c790f7148211a42b48671136e060c0c081770012286a19bc5790d0e086c19b86fb0d1a23ba2cfd3b70b3e1c8e1bb8a088df715e427b868d0b491b2634b86b9035a14ac8ea882f20e21a3caff89bb2a5605dc2d186bd9492284c322878a8b471a5c8ea882f224220d43f5878f106e1ec423490fd0ade283433884f50746168a347d1d5105e41c4aff885b13751a3634b86b909ee174450583a30682361c2f986db0c3a28acb2f45d18d2e18948ea8d87105e41c45c89143074617422d2ca3f14de12fc50c862508d24edc1d18a7d2216443441f86670d4643dc2b78a0302ee55ac1fc428d947e29bc4da84bf0c4a0ea49db90db05190cde10d8a8514861a5c8ea88350f1e1fac6fe821b150a1a1c2bc8a1d29da1afc1a085d91bca246c36882090ba64224503822502620bbc19b4009801206bc2d2468784361a345438a4114e2299c27884690d0d1a3610d868f075e1af22f0c377144d0ebe34685fd0c4a361c1d783770bc11af61bb8a308d1f13cc23184b38d1e12cc25f468f9b2a1a3434b85fd20f64754417907122861c142ff8647137644ac942820501f605dc3c1856d046e29b2346ca3f14de436caad8a1889e7118c27985fd0c4a4b546c3445988b255ac4c446878ad21c9c422955b143513ce51f8a6f09e62992259c69709662e4441f872523aa17f62fe8a38899f189c31289c2897f28fc53790fd149d12ce5248a47239e28ca1fcc38b13a10bd651f8a6f238a2992146d10b1b0e29f210dc21b03ea000c2bc84f7051a32042598639071a0dd45fd82f50da24edc84481310bc50bd663d8bfb190a12fc05e82f50e150a36000821b000615e404b81f507f213dc37784cf0dee0824aa086b7060e0e3434391a107120d9c42187fd051a18c413a92532ad61e640ea882d0a8237a4856468799ee55dc6518cf9186a18c431c83410ed633cc10087cc8bc731d46428c530682191443486711331167e1bb8ada897f0b84080827129b651dc168825d0f0e34921b3d5ff0f162dca146cb5d163e2d6c5818d8b2a020a32198d3b306610a362ec94931175086e0008579043604bc1a185c90dde541c1fc956b24a618c413a955121de0f2c416887d0201086e2bc838d06ea0e141c486870752167c35c821b18ea12fc621421b84360e342bc838507121a1c2cf86b90752133c2f180010dde4c040bb90ef051a533c9a28367079653fc5aa832b166d1a1e00084b317da2d7c1fc92530c625a4c1e545e38bc64c02267c2f9099d17de3a480a122f9167e676817b0b3d178e14686868437086c2bc41178a9a17dc08b81968b930e34ab2448b871a2bea158cac115de5a04557421b8436122c2e48673025e0ac42f14673aad60d0c5a783cb056204022e4c0010c620644877850fa99e42b2245c001043618c428785c9057604bc1fc848b0bc651dc04d8c2d0981178e49a81012a320f244b545c983561f52287c631032253e434381ab09f60414292876b11b61b24a3b85e329c1086e640821b2606249a10dc6ef0002086ca9181770ce6249c46d87430a1e332c1ca86b70d1a1c2441f90f70e4a172433c95608d1b0e34abb4687a9f225da339c10511b5086e00094f90c561ac410d94d30ce51a06a7c8c1305f2051418e8127281919e62b6880908d23252339c3f9031d184e4a2850511e918464108cf68c17247464445fd948623f451b45e1944a23f451845d1941a4edc50b45a587421d22279d1cd0d461a7c5018a77071618e44e84009960215a47d68fa51f5613cc08e80091dda38f494b94770285168e8be87492d0a45ba2d0d0c9123d167e67c8ca108d215b439388450aaf4b14618428d820a042c14644cf8cfa1a14407919e82bf057c3f644c582f623ca25fc17b065512461bb8a1e8917079c6c843b5876a0382242ca71148231e45334463950e290c5348a73239a1a8c34f8a0714f6))) (q (q (ReplayFast.packedGroup 6 0x1a4a0bec0010af214041c680090b021bbc0be8183035a000c0fa82f9259e082429586b709b609bc420883f0fd643dc150817707690a863578c8b196e32d460795550c7e0e8c1a086670ce213d419986da84df584418c8cb4830705f41c680090b0202c4274818315f62b745c88fb7107e43dc0ce86ae83070004377849302f63dbc7db8d6123b64a5c594417d80021bbc2bc838d0012060c00181f5041255dc13a956b02fa494a0c1c38d0012160404e8afe82fb18c40ea94d7054208ec2a040b189b6002204ec1e71f6d00260048571013a02c45388a5703061c0c0be418394e617840c1882f20e209bc4d782b91376553435e42b98e0e284a137c3a9248e442c4188a4914da4a8c53141838716495c4e58a6b070e17e44fe40b1830602740048571057e2a1c52f830b145e0e740588a512322424488e40b1950e13bc33689b7073a55344f6826f0c8e2a0c35c91c123b257fc0588415108621043c087fd0fd60ae416b87370bb242642e18a67249229fa185c57114be2a1c54186b9061630dc528430b800218bc23691c1225a441c05889bb13a6191c1d38cbf2bfd0afe004809d057e0c2c1469238861715c4185837714450c2e2b88a5d0d2e1ae492192990cde159c18580010c5e11b489691071376271c313874c86571ad4351869f13f229641c585f9138d0c2e52290fb07160e1c30f89c713f217e452c42bf801215c404e82bf0b2d07f62218a5c838b574462c417d838a165a05bc5330fa62062059d3d7002502760c180090ae2027405b838d02fa0c2c6a48af119da1ae40598c23195e0e8c32290d910861ff40fe87bd172d07f6611800307122d540fe85f90da2181c673430b80120e340be80b7013a35240f383a9035a33b42b88cc10d360c2c65792471082211c3f5879d1f3a000461183cb068253b456283e10bb20d3a185c001254611b4674863f2216210c8e08ac50f0202c48838b97163a2d520bec38d016e027400485710616165c0be832b05ea0cdc35c961118a65a04607432ba546476420a8b132a9a468417a86b906ce210c3fe870b0c220dd48ad960a85eb0dd4642417d8a5602cc091832b0d720bd44218841107e1ff43c790f7066a0d041d183570c8a464435790f9231209f46c1817d0ce21b1a1abc3570f7a2e321abc00307122d0c0fe85f90da232cca808cb485eb0004aff961106322e3465a80fb07762b1417a87788657333c65b88a31861048e57d832b125e2b72059c0010dde4a8c23691d90852532436f910704fe0a04a968669005a572c1ab800309be062409f87d7024625546e680b286af0004883846d0c5e44b457b8a9515262ad4114870c861715c40d6817b03ce0c2c0c88f508617079c1d4817b06ae0c2c3938845249a155a1abc0010dde3d447ce836529910cde41f90f706ea317c8c88c52866b303c8c88c1683fb000437b82f90dde07f2195cae523222b7218cc6c10c7e58443c58c0e86171abc95b8ca485eb55e432a9376850f2bbc1438ae083fb55ac18c818b0f6504760bd856a816f00242b8838d198e165a04ec0090ae207d42cb811d071a02746608cd715e233b42a681e71f59027623c809d15f62b941f6889511262bb4277854d0d3607f46009059016e3eb204ec17b06161ae404e8cbd05ea5782185cce30d8648fa17ac3a90bfe171a08ec38d198d02de40e80b6813b247c39388452499024e1bb8a248013060c0048578807b0e9c9c74009807a00242868093023a437c04e82bd91de12442f0869721fa4754496882f20e2167a10dca0b0dd228fa08ec093007a437c1d78a4114e2299c5418a2f09e20e748de909125c1024e004850d0a36140401e8093043614ac15e828d05ea29045388a8314360e8c1a084692ab6171c420883f0f1e1fac87b91bd0cce19c427a89dd29da0cd4226830b023a3bb217ac2bd0b4a092e2e88a0b0746092c6c342bd88b22a1a10dc21b1b2a0af45208a7114ce121427881fd0c8e46f452889bb0e4e4a14422939e857b086c6ca82bd107e12cc9cf424b899e55ac19b41ab835628dc0fe8a32835743f486d955b1419024e004850d0a3600f40bb8093049606ac146832b05e90cce13e89990bba45ba195c28d0a0216941958333070e27f2199c333066f0e1c4fa43338d2e14ac0d6868f0b450cae34b83570a020e5c10486c9141628f41d1875f221a28ec2fc84ce835705dc125852b035a14041f98a87148629cc5428a1d0c4a11a434b834123aa225c41b883509ea1ec43f594c7090645f4a76844b01ba1f6408e916f1daa3b940ea81ab0699092e1258d9509660bd65208a7108d2171c1d18a1a849729a45438a4314e63764542409382ee00242868501007a0fcc17a852b0126092c146c6b90d8a2862125d2d5049629041958a7084974b5414692890ba228e2049ca871106290c4438a7313722874542862508d21afc1a0869707421bcc44b8837106a19c43d8878f0fd6120ca638333012653b48be80dd0896092c39942f58436365417a883f273d0bd610d90f7057a19e453842bd8e4a43dc17a927f0bf90ace53886af14a1086e5348a87148629cc8e78a848367183c32d41ab8312494c0a286f906621edc13081b2815b05240a3802100d6031a01ec1830af202b400483f30a36143401e8b13000607d41c68acb22be0dd46a482bd17f632141a081ab0f5a20749658b2d0436) (ReplayFast.packedGroup 6 0xd7c3f18d7d0971051e38d9072823b024c01b838515110276000871f013a04740a38a2707f612120a3c001013a047438f85750ae612141429651028e269421cc3711341051e0a3818509160cbc95b8727108a0dc421c448b86e25952242c62d0e3e07a696081e8854f0dcc4e341479462287c511875921061c9c42292e11459047638f811d054e2b040a38ac106fa2a42153c11d03221c7c15396510e5a05e4240c1e71ea10a9e2ba871f023a35043168c3d164e079c04c96051c7d047638f85750ae60474153965106ea1c7c24284ef1536122c3f1848089171f1c49190971571121655e837b15410a9e316871f054d12068c884158b2e136c55d42a7a5820a9a08ec1910e3e575a04ec0010e3e15d42b988b30126105404e811d035727f40c3c3831395047638f80931166047424089a71342267484187e50fc61c9c3fa87eb108a061c4d889b5068a30dc8a181ab135257cc4d944818e3e024c08e88b3090227d41c189c2890313bc45990830e4e211421c86a90902493450c448185de425221cd24d140504764598ac2813b000408e85750e3e024c1c288b3013904760008415087222cc316871f0aea13bc240811d153a2b4c35c8c3718022b3440e88bf2301047627788b3023a1c9c4228385249a2f12240c4150aea1c7c04988b3090212141c7871f154a30dc45b8a9e890b1c7c544811921061f8c3e386a5212e22ea240c46909de1c7c04988b3023a1f9439387b1108a12040a09097070a49345f2448189de04743938845070a493458a4439800215d438f8093116615cc21c8b33071e2efa21cc0010aea1c7c04988b30ae610e45e8838f168d10e600085750e3e024c459857308722a841c18a8c887311a4459817b0ada1c9c4228439071e49345a4443987122c3220ac575116615cc06d871f012622ccaa243fbaca256120a3d65106e22a8a06dca61016310e45424037aa0e00da04ec3891621024ea83863b04ea4bfcaa8874b00da097c4754037a12e17a4975400982f60fea000c0090b020274922800126c202c49eb84db09c6004c06d803714fe286c0a38a66806f0524049869706ee02f45108a09143e329c01b414994fa28645168a4f0e5229920a3ca510e5228ba06dc9ed06ee276a05dc08929a902c62c088768003027400480b10002051c05d86050b021c541e186830cea136c27393d709c61bb406d92972776052401485790a4a46bc206862b19ea468a125ca0d0fe228820a3c001016200242c0809d248a1bb483984e909ce4f5c26d84e3086e121c8e484152776051c0a48071235e092c8d14415828626dc4d989ad1352105c43a8fa70716105479f400180020642231ca65142229546f88a248567024c5334001816200242c0809d0dda41cc68284db27ae138c38a911906ca04c4000836f26fe34744db838b133904c687794ce825b153409640db828612dc1f68c808163002404e80b109c60644376858109d2121c07040b18012138c00480b1013a160483986ed09d2139c9eb86050e2a121c34281310566036a20ac73b1ec9036e8e4814301b61054231891306d9118e3d791a2882b195cb1290c109150ace94b89348263472487794cf22320d941b7960d1a3a172204ec131056629c400484e30af202c404e800303ea0acc0988009098e33bc64c8caf184619146768d49041233a43c58341108621043d887eb0ffe339c2fc848116a90276159813114e20acc09880090b02027457842bda4163472159c1310012136c271838d14e628e45248a6f14261894322869724b21e2a125cddd06dd06ae4d689ab1fd226d20bec0eb23b504c60048581098e04c40be8a8709b6138c528857908d6191428081ab0a562a0c5c88fb720ce210c41f87b921ee12c425682b30362034c21f87d883572a1c5288645090905f609880090b02131c26d84e30af205f427b81ab097e0af434b86b90af213dc94c8177049506ae2bc8a4314a62a14312869723aa20dc41a87b10fd653041f98a1d29da5a041a085d91462379448d8a7b04124a342d4834d12ea3f020bec1ab14d213c4521846908c615a41f9967d0fc904c600484e3071a0024263817d0aae07d4565915f09b62aac23586450ace210c420883f0f721e3c87b84ad2312234420a867117f632142a081310e91159eb1c92e11905155e0be838d001216040c8817f0aae05fc8af83c71ec1155e6448aff07364b9a0bfc17b02fe2b22000c0010c95026e000809a87ef00041fb443d800210f2161c0010585108600084208a470004291453b800230ca299c0011bbd14660008890877300041dc429780020a5a288c0011b61143e0008d4a8a1b00046da428380020a0a160c001058113d6000955289bf000446244cf8002571225dc001139912ce000892089370004b0e429380020a4a006c001001908ee000823a8933000424c449380025252248c0011589121e000880089070004b4944738002530a22cc0011059110e0009106883f000489644038002534a1f6c00129fd0f9e0008510876b00048dd43af800253221d0c0010ded0e06000946482270004089431780020c5a1b7c00113c50d9e000853a821f0004087435780024de21a7c00126f50cde000935e866b000424d433380024c8a18cc001090d0c2e00087aa857f000441541098002042215cc00110450a8600090ac84df000430d41838002)) (q (ReplayFast.packedGroup 6 0x133c71744ad8006280a245c5410a5e13dcb259226890b0b647fa448188e200840d8826e886b1ab4afa442ba32a537450044218fca210c842410f821e14e40b344158cea367a1fdc00304190fae08581c724d50e9601283eb132d0e3ea3b833728a90df60ee81db28120b2c18c43799d7240642559014828b051480e437389d24fd21afc62f08da46641c0829727690cfe41e804d008e219c4318017802e3c2428290508657298452a832b14ad0cce05e8c5718b22af438b8c4685e303bc42942e5800616142bf8541002610ac97581f4857b190c11485c480cb04cc032410f821e42f215ac0010b25080e12c820285431c7c143d0e1012509de02491a4819f033c0fa426d84da325438f826d192a09dc4598bc084ef28dc13b826d192a0c0c001828701262cd2143c38f146d09de51b8c3b04da32541bd8bc106fa594459a426d871a28da129c0010b21092e356939481c7072cab540cda4aa038c066421b843637c44f88379137d086e4fc8379138d08364ed83770f09080e9a8848c83fb0fb41e241f38d86438c278911a83cf36544828a68819f000c46080ce838b134423684c10c5e1bb438e850d231506c613b8d7a83333b2c7d881b11ed506060ed81dd078203220a2c52d202904c65798a31098a31da046c001011a04c4376857b179e49140d5809b0e2a051437885790c5e0f8c3ef81c506661b8423085f102da336c5e7935d2896060483982eb0bf210b44544181832224d20a2c57b179e49140d5871502ce1bc42bc862f06663472098c6f1026200040468bcf26ba15e40a2816d038905160a290250df210b20a2c191033104c6000808d2896059c37885791a0634740e181911a421242046c1e70002158428a85710af604c40a2924520e6060404689790dc22dc46b089a8828b04c40f380010ac2144c2b885630de213cc0a283cb03e63514929834d234507ce37885c8828b15ec3788d370b9104c60f386ef0002158428a85710af6059c0f992450e2a41cc0468979028604c41b2826f0c6218ac19386811ab205141318662811b4914046806d01d207ea0f9c0010a2a144c2b881670de213cc68e94771ac1079e00081910ac214542b1857b03e60664922871507860b940f380b883330f1c6838735033107ce0c8857b02ce25ac0a183c707860b24922879b03cf198ca5491a2838b159423093c2811b032c0628025011a10d20e1c2bd1a0506ae22e81fa830f025ca884185858219820bac6310541052605a82b4823b1e0c8e5802c816713fc11b820280f340c481385051e05019635f92d88003000403c8065013a1c6c9b0924501660bc45098a6d27ae1c5445b8a63077e29243948a26813b019403c80010ae602745398a13023a284c38f8a57116627f4537833f069a407c2a68a63041a061a096c8b30005047651386e914dd019603c80010ae60274032871b26c249142cb82f1098e4f5c38a88b7077e118c0968175023a05220baca45141e1ca452d412d944628b405e8a210a9a1cba08ecdf10a9a092c3978a1681c702341374065800215d404e80650e3e15cc6ab81fd116e0a3407181f31259045e501968113e1038e10d8a1e80cb000438f8001116602742ba8573022e0a340718a3513ea282c27786a905de0192071c0010ae601e404e88b3069a0474a7b827525fe07542cb867729ae58340ba80e2823b22cc2b98ac3051a18b48418727108a57fc17883bb04f6451208bc8b30ae6036a059c71b10ee02ca04ec079000622cc0004079800215cc03c8117013a09b4513409d822e000403c8573050e0dd4000809d00f2064437585750e3618b41538117023a4f5c6318c730a9a094a08ec71b0ae6071208bc079000215d42b981170386045c00080790ae63314000809d00f2045c2ba8573023a06140d5411d822e000404e807927ae15cc5118a2521061f8c3e88a2d24fa282208bc0010dd615d404e871b00f218b415393d7032215cc08b811d159e2b440968ad2823b15d42b9817b03ce3d341ba93d70239045e00086eb0aea027438d80790c5a0a9c0c8837527ae1c6c1af8373157e2b1c08b87c522425a2420a4373a7ae1c6c0bd955907121f8c3e383850736045c1b9439b964a59445da437397725944595435f8ae62af40bd8480854f1084b02426d94ae1e2453741c3946a287c5058df1147d06161b895c906e61f8c3f4878f0ec60e6c0c2871b226209b4b2889f1038627ea136c39b030a26fc4e481c385e604cc36587bf038506ae511871b22620d7cb2882a6823b30e4620854d187501e6000809d0e3615d42b98093006e051c9eb80790356024c08e838915210476049862d2c0a00dc08e8385178504760498037070a079c5888ba916c22f6c16c80990266385c4c78e3080f3000404e871b0ae615d40498037023a01e44ce8383134101e6000809d023a4f5c38d85730aea024c01b835f09de09b44fa8a0b146e1aa496f8079253e1e32136c0010ae615d404e871b012600dc9eb811d028e0bc41af826d070626fc4e492df0f26420a136c469074a1b9c4de89f104da0b6431488070e4228021afca3513f2283c52a84f125be1e4c8de411d8002027438d85750ae60d7c1c4811c86bf4f5c38d8093006e0d7c1c4817b07f61fa4aac891f16690fee0f3817b0ec60e1458281c3161d0d7e1c481e702f61b9c5998b0d1636237caaa8b49069a) (q (ReplayFast.packedGroup 6 0x26e221cc20d08671c1c4d1441d9166268420e83831339107615089a5116610e220bc5810b0a15f412944018de20e2c92b899d136210042fc812e88031bc421943d5a4a655ac04b86ed0c62100c25d437f8e3a051a19bc047066d051e89889ad248a26cc1bf81471352105c1ea905720d6426c2004147828e26dc37683e3134e26d489889ad239e26ba200cde51ad10f564d689b313524d8c897437f86fe4f5c4d6437f935626d4662854d028e26dc35089a322fa207c87b8725071659dc4ce89a7088626a48c889ae828f1c6438889af0dce53d44d593d7135a13b438c86b70d9a26d44d18cc513661a6c9e881471342119c106401980320dfa1acc01909010ad600c82b48423006410842538032094a0d8c0190361047600c811c8173006405c409d80320272046c0190119000600c800086630064198435580320d621a5c0190db10d1e00c873c867f0064272430b8032127a183c01910c90bde00c8dbc85eb00646e642ef80321d52175c0191ad50b9600c84e085bb00646a242c380320b72151c0192a690a5e00c8cc8808b00640224291803212ca005c0190015055600c815484ef0064a4c425d80321292122c0190f5d08be00c884884570064a55421b8032116210cc0190801065e00c8816831b0064406412d8032202a094c0190995047e00c880480ff00643ed4077803244d2030c0190f91017e00c87b280bb0064185405b80321ea202cc0190f3d013600c8796809700643ca404980321e0a023c0190ef100b600c802c803f006403b401d86be0b0a00dc3650a1d006600c838d0095006600c804b00360dd448b401b8032017402d804d008e006c0f78547127e08ac02d804b00ba07bc0268047009207d42a085890b162dc200dc01b23360064025804d003a011c0249539130a0eec4cd81f511ee580446380590d8a2604aff870d132201fc458401b8032012c1c288dd2ad60e2445840198096017402d801b0032007c023804900c2047c02f81ef031a04a4a7a8575107a02a4205812d111a0d1c4818613032d04b61ba804a8253006c08f801900be063402d805d03de012ca7a883d189d017e0258003012e57d4023805b00ba017c08f8061119e01240ed804b009a0124172411f809604b408f80970eea006c00c818f2605047e02d80190e3e4384054919b00be01741aa801b009604a402d81ef008e01240cf8143085901fe420878f10861ff4a80807f12e617e446e41039b6e3eda053c6c32bd101664638981045223da025c04b11021c7c00f80610096220402c90e1212e1034a2c804d008e4ebc2a385830afe0cfa02cc11f072a012c44086eb00ba016c026801d00be018442c80590c76040c84b92d32ca21d2c37f88710cea21e49f881d7014e0bbc1068545271a21ca081c04b0e3e2202053c271053a026c151405980ba017c1a980a700b2216408f805b008e012402f91a305d621e421d834107760bdc42540a7909a017402d805f00c2029c1c193f0814f017c02e804b11020d4c02c843b0c5a2224372805b0032029c4268859003600742de8d0b0206061c09586530caa08742bb848312da1dc42f28861041a21cc314847b0e25040e04b804b1102017400d801d00be342c18e812b043a4f64319851b0b69016642c811f00ba016c023804900be018443c83530682086438795730206016210cc05f00ba0d4c43c811f0096220402d91a305d60ef43ba945910ba025c10d411f823e017402d801b003208640f7819513ad047e117834b023e107a117c05b045e2224025888100be08341d3871f29ee21341758484845f012c440871b0e29086610c9539109508660238049035a0914117841c80970134023854710c60864444825d10b219143c588410fd609dc025886a84ef09dc43c854b255d09760238049109609148cd8142848b017402d81ee809721b4278821911121b0c371804d0096216412288730baa175c2ec85e510f21a144388b910b36187c266864910a9091642c821911120174026805f082e1d44428887908760d4c1dd834107464012117c1ad2335086602d805d043207bc425871d008e012468e42198e3a1c541df837710b9064e3458d02817f1b4488492c92b520974230855f09ba01dc3028547097a546c05f80e701d218343cd935d07960f5208ac22f045609148988325022a08bc11593610e2a1c443428193038a0d041ca820d05760c1c10c82f3052247c447d854506ee29fa148d36524e64d7445b4219943e02f41148fd326ca061c10082190f9a23ea117c22f032509164c6838d05e907169eb81c50e3a49146f341d786820cf401a4193848a08ac64040ab81e202aa08ac28f1b52045438e91c108da1bb4b458715233244c41339305052e379a08acda90dda181433a86850d061b3c0eb93950e3218b438a83bf0ae6460408a80131426176450a8463141e282c50c84ef0325075e0eb822b0c0a1b3c0098a1a851f1c749b041d784561c7489883250e45045626d8d470c56514c8c585ef0bda0eb44328965056a075c0ec8ab1260a05b444f811508b21e0c148828f097a379ca4084ae86ff025c405818284e718f4139826e8577123c1bf82bb145d0dfe15d838706ee27ca01ad11f06fe43d45f486ff0e562ee42568aa5140605e425c8be521ea2fa488f837f17be432c2ba8bd5178a00d4aac44b9a1ea2fa488f90968963) (ReplayFast.packedGroup 6 0xc31e82c905960a746278315033a2ffa06cd09d06ad0106008808101ca51dc6b7835703a2076402080cf838a0602020c0111ade0d5c0e88f4f03b23c740a7804128aa000cab581ad28ee0f1444e908b059a257c1be8f5701be3d543cc8f6306163d9c12380f9285a033c3ad82a48023293406c88e7002203fc7ab81d11eba05a4a0683cd1eb5041e2ac848a81ff004406c81d1079e3d7206cc8e71b662932008c0111499033e19280ce8023004447380e702d22be2050c67f0d12150a008c8e7149a039c0b482990142004419482c7040502864738a4d01ce004412d810721424fb400183152649004624288e7036e025c52680e702d24a2c0088463008203fc0a88311062a42842c6858b035a004c23f852b0a82054c09b93890eb61d5c64980a10a024dbc2dd9325281a4c84014840f0486036446a949702b639c20a8c8e7036e2934008928b01ce12140bc858b02a20952194c1a307a509560b48541002607ba0bcc1ad02f605e494b8bf5065240d20a8c47f168206dc4738a4d02d2039c181844f1672054412a86d70892118c07f894b069210b47ea444f91ce29340b480e7036e025c18e83ef270e1a449b78011229e147c096844f03de03042a18430885b0ca479c832d201106de47384810fba0d340db8003085a555a240c48111cd12160d18e7a890305a40738298862f1a0c27b831688ff068c73944638346387222bc0032516004a224c0e7039a326a21cd31f03dd0f4e7298e6307a6397220ec45727de534420543ef85fa0c721cdc169003d097e12f804c86f7160c000407784ce01da161c0952cb9069e224819d034e3b72052c2c304e218f4656829d014a084c00f433387420f1a0aec76902ba053c89340db81b629ea159c2b329ea118a198c8af066102762c1809c849f18c42b185610b0e0b7432f40db94e602c612780b101b6209c33542e3aa0e087a150c09d0b21036e19980db18c20b8c150839a86670ccc1fa84ef05c61a9c1bd87e50fc61fd43e392b3061a142a1bdd08306670ccc17140db81b60b8c1f785a9083a1f141bd8c91148613bc491437b883a1f141f782e306f60c34352441d883a0dec171441d85c6177c20e437b86f6298220ec37b14850fbe171837b14860b8c1bd91ed14c10d1605f93b681b70b8c06d834507370e1c669434581b60b8c1508a6106f6318206dc2e301b60cce1c28a4281b70b8c8fa87f70f960fd4277892301b50b8e5e4862117b20fd4234908308361f9439385d90f6220e423f84c705c6495c5f642e38e3e18b432d42bda9ea0a820ebc1d71432075c1a289f0854f26ec50e82bd15010a86459828f851e000c4fc8a5d068a1c7cb31428f851e0a84561428f85420e2421c424f94c20e145ec419f9de23e3a0c2d2eb082e23020bfc46d083d050634d869d0d322f4a05bc46127fe0002027d1cd144d002638e8008802f55d423b83ef0a3d00269b0817f0c5a4ebc00481410a561bb423c85730322067c12785830afe491438a85fb0cc2061405e85d905923e3c027854700e605a41999543016e005c5f740b78f9e02dc625424f8002059c3cd87150592050a0cfc191275e15cc31684790dda0a9c00481410a562aa420e8341049e00045e7857b26ba17ec283819e849f00240a093af0ae62af42a6841d155218b423c86ed054e14ac97985830afe1c5469b866115160b8c162809924e6267a004c14117f24d845638c73049e1d84004424f98e613c487b91bc82ff05040bf8c73238a1fa43b18c73051e2b1c5fc8009945a0024127417f851e05041cd8481032205fa240c39b239e05021cdc55118e905fe2958bfb145e2b24099817f0b723c7c2a592f305690506240913118d60504a7a8c56828344c46319361157e1bb4512819102820a141c2839a82832894277817b2aaa1f943d8846908f22c9404c814118ca18cc2584481a2620e34512447b871a0832233c003070a0dd454d4461a9ea4bf222cc7dd162d11267a481a11dcd10eeb288417092910e65868385138d03ae07584de886710cc5df8385146900e62738038886731744598c8e86ab08fc1aa8912884b295c21988b3084910ce52b838517a10406a8e82f9012e09ec377863102ea0b8408095092496012402c9473030625441684425871a3302200c90f14dd0fa60c681fa856f156415b93d714c10ade2ac8a5d0a961ae447882b707d2207483890d92216296c32280bf14890fa635c9077152e27e44598a5e856f15644788a5d0d72152c2ec83e921b20adc4208a5f0fd641dc45989f8856f156452e86970bb20fa42a582b704f90fa631f864514b64b2452240bf885e02fa1d8c449089a413a1bfc60f01d60afa1a8c37f13720d44106841d136e1004417907108650d4620e89b7080220bc838837f13720d444d48b9113690d464d78425087626cc21c841d06a226b436895f3254658ec1f48669187e0ec44d34351883a26dc200882f20e244841bf89b90d8647144d3846d0e1212441a84425883a26dc200882f20e20dfc4dc84db135219142128704887710744db8401105e41c41bf8459137110e61bf8d0704ea10e421d960c88b34b54885443b88760b841064439883a26dc200882f20e20dfc4dc84390dde0d5c13a841d136e1004417907106fe26e44d192d50f16442c32289b3135218c41fb8c9d0a8d10ee20e89b7080220bc838837f0866))))) (q (q (q (ReplayFast.packedGroup 6 0x5c413a86ef2c360c6419a858e840f2c2c07682750dde4bec92992630106124ca37830125762b9c0c78003041a081c120422587fe15c4293420796164bec377849301da09d4a3792bb24a6020c9318301031e000c1068ae70b0a01a20e4d49f05c506de0bc8350833b3c3c1849020830718bc250414d8efe081a013d493004d0526156820c822f43bc20541158656297a077d0bb175e0db204fc2dd26fd01fe0008598809702342ca4047808e27542b895290096102403f404b8ae2011c4ea804b00ff1bb48f9812101de0392025c571008e275412589d3080a138c38e93d7024208f491782670be21b342eb914d216a1e9ca438327262a1232023c0470aee274a023c571008e22ec204894d138a274435c966f139e474c2ec86971722217c42089c90fd613dc9194047829a15c402389c5129a10141ff83f30aaa55fc23689d10d72169c31786ef092209bc08a838101ca083413f807f033a01b4323802d0e0a34f418088430bb217c42e587f503064854356861f13a5011e4e885a70b3618bc04f86e708d6191402394f513a634bc5c888430fe609ac13786ef1901011e30c80470c8a027c23589d10d321ae42d3859b0dce53d44e98d2f1722210c420883f0fe643dc02589c909e2278440a835d05da0db44e0404b88e218642b88501056e0534025836c808f027c23584a913a215c42808177029211c4a7a89d3172220fc87b89e10ade272427582b7036e011c0c781170f6d06de082847d012e0c9a0a4c9d10d32169c317857109c653d4251849d13a652b41f98d2f172201b442187f50b5e0c9c1008377072e061a08ac35f2afd027e04f94f514e1027e1c589ca803b002c08a89f2801700d40a4809f041a002c4fb801d140e1ae4b0888410fd606dc5028697071626f417087370bb2075c36d41b7904e052600e8a07006a1ae400589f513fa27dc32290fd21e22814a7a89f8813f002c4fb89fd003a281c04f8a05029243f44fa414993fa002c4fb801d140e027c502842121f61ff430f89ff006a30dc5c889f91082474cb3787eb0bb2095208bc1d5020d027e00e8a07074e002c4fb89fd223a20fc87b91910579002e00e800b082e02744fe809f140a18b4a7a85750cb627e44fa85d9022e27ec841841b0fc627fc3e387eb0d56564401a41178016027c502857513ea53d44fc801d082e27f450380350d7257ec0e48350813f00745038035022e27fc92b882f20e2027c500875f13e1045e08b89fb006a1a5c00e800b082e281caf99453140217642a989f0822f27f400e8a0711fa00d208ac01d022d002e08a9661140a002c4fa84430499002e01a89fd0c4a007450386b90d2e23f48ea89fb105e41c404f95ff247a28041068351221a0e540054115937a136c08a838b1409027e00e8a07029227e4b1d89fb21c64b84323809f0419052600e8a070d7248e44fe4115abea18b438f882729ea1aacb02939d104a27d204fc9fd003a281c01a91cf13ea11b4aa68491036d007638e801c80771c443668114803b00744f893d713f621dc9b0924513e6083450081150e5227da00ec9fd0dda4f5c01d89f7248a00744fa835113f627c401a87cf13f2473ca7a8a04803b18bc00e403ba7ae27ec1388a05095209744fc80350d2e0d448e689f50ae256d49e182d70bb21c5c500966f0d9a00ec8a689ff072a187c13988c31f1e05a429083f307fe48bc2d5809f0f4e1fbc112820d0ef60522139c56307160b744de425d86a246443f187d1006a4f5c12e89fa84e30d449eb89fb29ea209c01a84f113f227d48de87e30fa2097629889f084ab10ac4f84247870e0dc40298701145d08f638e87de82431c74ada409f8bae53ec2e94095812a18ec37f409588f21bf404a81e5013e02540f295d5012a079468086fd28ae4ff204fd523013e048211ac6fd08c2166204ac235012a3ed411e86fd086a142211ecfb5046a08f437e8003013211e4a7a92172036104c45d91e9051d08f637e83aa846b11e46958fb4840703d4079866083d3193c16041d983d232020dbc7030725067632783b881ff1ac407f41818cf60c5a0bcc0030685056e21f83b082b3185c1bf409d8af602720a0c1411141054e2bd837a82a305640d0959a829f18c4175413b86ca0bda09bc16b0e8d04761498510821318bc24e40ff880e0bd4a4940f982760fc2072d24f0a65033e12e811f0b1d029680690330dae40ea013c8bd0256009c60983ee810342a492782d080830f941d240118022515402092fb01020d5c68986ed1ade372409883a916250206008945500824bec06780a501021bb41cc8dc881bf162c81b4081a8ee502423694550006025c97d863d01020394139828309a207ac89b91d908ae0f944aa811d01fe0fbc0928986819f1ddc06740a5802251dca2a80410892029430a81eb01bd0296a2a94770c7a000c07c8271012e02041c7833708de0bf407f81690212029403a84570da208f40c38295059d03fe00182fd052e0c7c109927281bf000c31e80a5215e08d422b40cf819e000c008945500824bec7cd80df189d033e001801128aa010497d81e51a12313c06780df81be077207cd24b058e1e6206fc09728aa0394a3b93bd02c2509c18b80d9014a51ec1cc40d980ea156c11740cf833a3d72020c01128aa51dc04080e501b2000c0e881d92ad6033c1e2801128ee010406c81d128aa) (ReplayFast.packedGroup 6 0x100c2c084e309b6025c00b850f04fe1e9419f405b84c60e6a01ec71d007a00fe08182b4807b0be443b81350edd00ce10e8186804f4f5c01382f900660db402f86ef007a0dbca85960d042603c41729348807b00f401385f905f200cc1b690bb00be040c048803f0df20c74082821302020f2c0ea824d041e4d444148b94807f4d941a9402780be0be401e803f00b6009c18e8187281a09a4b1b4027807a00fc02d810305f200cc1b6805f22d207dc85d83cb0dde009c9ea841905a208640c64027a1760f2c17c809702ae229c168811f04325034013405b8dde00cc1b782f906da42ec02f8103079645a413781f71b0a09040898186807f00f417c803306da42ec0818164807b0be4019836d2176040c37786530a1e00f4aa081d50a82093425a82090a0500f637780330c9a196417c90bb00be03ac0c68241218500ce019827b079600cc02f82f9251606343a1810500c6098418f403385f2025c02d86d10d6e09fc13d87b504ea0a04307826b00be14ac08186ef01560cc445785111166136c04e818d29aa090c10c80f706760984134944d094e19748a7858d01a200fc280811d006601ac4be803d00e101ae068803f00d601ec01e83cf18cd01ee7bf8ea305123de471a807b055a597416d406b827604f4161806b123504f64858e60827700f41eb8c66823b047409d813d1c8a0f3c720413d8a0200bc4858fc282770f747de411d9eea0f3c7b840f785f208641218331251609fc13d80970f6a14ac37c831d269a098c280848b229e071c01f80d11aee1dc41ef89e5005e242a063c2f901ee08646ee40ab85f2031c18e810300be09d413d81c9023a0d941ca809700b61b4435b828104d60004459818d04c6085c05583db17fd047630781cf01ea150459c858d0cb9031e307805f281a0d4c134865d0b1a025c02f940d0c1e0d4c13482f9289a0cec1b2839500b61b4435b827b04ea0a041358103030a02ae39b80ab00022934038c20d00d6246c4ea82d9054d01ae03583f9150501ae0358a79071622ea035d31114fe0e2c4e7405f85f2025c038806b018e0474140827f04f6016c02f86d1033a04f410f8365030e3774489851d03a205ac0b7813b09fa53540ed41d184ea074210fc13d05f2025c02d86d104f609d4035833104761be418e81690392087a11dc13d0da201ac038809702de4c94abd821f9226147427e95de833b047413d8275018e01ac081823b043e05ac0b7957b109e00044c5819c843f047413d82f904ea031c37c831d02d2087a11dd25f023b0be41b690bb018e040c08e816583960ad208ed68d05f20db4063807102061bbcaa08187022604740b281610475059608e831f02ca08ee0fb82d1047615020fbc08904f2150208ed109251a05f432b82d082270be41b690bb012e1bbc16281f7083247dc368821d02260402063c06b02060be404b86ef0cb2194c326811d02d6059419184db04960db42878403049a550406382d103ee106402f92a4849b4d44946824c84970594038827504fe09ec65892a1251a42fc2a0411d8c9a040c17c80970dde1be418e8161024e047427184db0495093625a854084971934329865900e22c2c2a094812542229c015928d297d07e6015802303f211dc287424184b6095c18e421f8392468a081c2f902e605b40c681030433099444d41038b0e040a103c55916d5040e2c4810283a30be418e83bb039233ec1b682f9063a072437c891304c606340b491a2839303dc9cb40ef81de1c7c07781b7a7a20d32077c1b7069a0be40b79273281a4c5413480ef0c1e197c2c68912836f05bc939940d04d232049b2858d29b500f6106803d073e28720ced3b32a3a0be4106897f0f6a090201ac3850069052e2e4835082930f0c38a403182de00c209cc3e3082e226208ac0030039035606a8e76810745fc041930481ab161473e4083859218c423940818b0a356a018c003087100366ce8ffd1fbe052476540078062003410383bb03a2020c0e7956b035a542c2bf858b01024d440034083806209d41b6867d01064b4c2c289e8810709d40068207039e1eec018956b00060efc1b6867d16161bbc34282b9010618f4005829d0102067433e869127a6125c2c292210229020e13a80312ad60db433e8b0b0dde1a1415c8691010644942929483004a16140a9950b2752198a041c0830af241a2041c00d006255ac13a836d0cfa2c2c37786850572542c04080030b0a0674005408182de20ca006c27500620db4180937105222c2c076827500620db433e868503de05c4040858525fe0034348901b0dde55ac15c80a90af2009429290c70819020613a803106da1a44342830124d62c2c07681ef02e2150c80d949f0dde0d5c850956b26e22654040821f10360094041858d185210c460584892041020e22d81b6810309d4018836d16161bbc076830126e218dc14e811d0c6e13d405182188063081c58580ed039600c41e586ef092609d4a378c07122a1be4125858d01da02040e495cf083100c610381cb1616092c2c290ef0b1a03b40f781710296301c48a86f92036586c31e8479280209d4a3786ef0926020c14291230e1e4d4424c84bb12c607242d8852f0b4e4d5c06a80311ff903567428e931d923b0c7588eb91d8a0cb409c403180620354223825112621f043a08fdd099212ac7ed424b961603b410381cb03de)) (q (ReplayFast.packedGroup 6 0x2d427184db0b0604d4a86803d086e32e40eb807082f708fc88981b2828308841df86cf25e60ef438e80b50d9a1a14a4f901b0266050426d8583086e09fa0a0d49f203607ec3ea819e8267162402681fa819b0d04099822912221e4419c40b582fe1b3c11d86cf0e3a08841df82830dda1b3414081410c6203340ba906d050a3f8c232817b05ce09145b8865704da306c66f8ae9068202d475d834d24e6005a136c229155a02d476385c11da109166548229181105ee38e86cd0d9e1adc801812126fe09b42ec8fe3055e0ab41548d351a620a1c122822902f50a1e31286090ff61fac14391951252337a143cc1d0d2e0f6436d4285875a0014b1b42838dda1b3c366871d04420efc1408141006b18c41b982bf006905060a0838d13910a063678389071607e211dc47b047505fe34295c282731bbc317817f027101460d7828114f6187c542820905f2246c02885ad15c50a060d790df0bf20e1c00e421189b60a82059c571042100fe059803e8293287c1c6814884fb152c13e416b82d629ca13fcf4124e241920b5c38d02d5038e071925283773dbc7a281bb1d9d09ce4aa811b217e179c10a427184f649520dac1ad252e06d2134c4550f4105363278518801f003c0a64265801e24aa0a5c00f0295098600782ba84bb003c4b74257801e2aaa091c00f024505e60078178825f003c0974255801e249a0fac00f03e909460078cf0849b003cb18424b801e21ea122c00f183d090e0078aec8477003c5c94235801e2b72111c00f1569087e0078a82843b003c57d4217801e29c2107c00f13a5080e0078a1a83f3003c53341f7801e28ba0f4c00f14bd07660078a7e83a3003c52841c9801e29020e3c00f10fd070e0078af0836f003c57241b1801e2bfa0d7c00f150d06760078b728327003c57b418b801e30c20c2c00f173905f60078ba082f7003c670416b801e33ba0b2c00f154d055e0078ad48293003c6214145801e2c0a0a0c00f16a104f60078a928277003c57a411f801e2e6208ec00f14f104660078578822f38f470f81af1c590456225844d1b25015e007801d091e24ac97d80568227003c2bc85590001040e0e183508203138c09082670479021611f8085084d03de7b784171ed5036e0088450818f003ca9840b3868a442421780b2816326fc007838d163d027e2ae842309b207342a04099801e320204ac4db0e3a34dc0a44047808e270a049c1b1249d018e00f85eb013d017604b925300ba55aa02dc59d0c7e223a007d671001d00de330879b06f500d626d876d2301003e38f90e100b622cc01a806329ea025401b886f0e3e02c40eb801d028202641868fc10822404c00786b9012502c6459834c813306dc77f4063a9ea040c459871f00c64ffc11a40939b8e0c1418695331f82207c20895d90db900d602d8095116600dc38f8003006a1ae41c483850132024c58495fb1511026604a80371166016c01a86b9013257ec233405ba9ea02544598037051e10cc1978469006a1ae402d8466813322cc1c2837517610256459803710de53d405880db070a2f9a01bc095006e2d5c1c48a72806f1c7c07b862d012a543c04c86fd0ae600dc21284010562031cb0281910326080ca5d83c71a4503de04a80d116220e144e540d187120e0c00e40958e3e438404a81030e3e34dc38f965100c618ec865842501320a1c14280f70792040408c965301a240e2080c3c903223b8c09880c71e09025638f8099050e594407b80950201040e04e966082032f0c1b88c3c819f16542c78d671ba605c4067409990de1c7c04c88b3000627f4535862d29ea1094509833d0706272c870827525fe28e4aa8834d07ea104480940f781ee27f204cc71f013210ec31681d8813302641b88114813302640018a26813321bc38f86fd0876543c2b98a27164e30f404c842518de0fd438f862d2c0a4e7473640f786e2289a068c39d01a103c61a0931081a30ea454d40c787521112007c00f14b902fe1e5836b1b9e186426040bb882e400a01bc287006d02de1d1834104f902ae1cc90d680ff087435d822280f70bec3cc820f063a096c0c34071828a3cd2035c2f90edd018e2b980b680c3197ca6d86411b09011e02389c680bf3d740d18e6280b705ec1d485c6807f10bc05f9603098615049ba8252804f1bbc044818b01220f2c0f482d08037085c07f801e802f005c17c800d0036198c22e802702da00fc036935d0036468a01fc01f048a2392013c2f9001a006c33188a51919006e00d82f90432025c00b803f28da1454ab5836d004e3774a2593d700c214e40ed9300807f00342ca402785f2086407493051bba42ea00dc01705f20c7c10c935c802f01fc006c00d007e005c00682f90036031c489845f004e03d41aa876f00b60c72013c00d007d006e006810305f242ec0b2836c802f03d485081350df1003600686590b1a06e2006c00d00be55042c084e309b6163432680270206025c3778063080602ec4a7801700360782031d54105f2025c1b6937105020cfca6a82de801b017caa0858109b6163432c802705f2018c1b68281196253540ed93bd0019018eaa080bb2ae2140c9a8800c80bf160426d858d0cb200f417c8097260205f402f877d07a20d94861405f89c60be427484e7007a4c0426d810300be193432986590dde09840fc811711d64a8202fc64d0dde) (ReplayFast.packedGroup 6 0x84c003805526ba06e2091c11f04ea42ecab582e70caa0b8401a83bf00aa4d741278b6b0df100d613a90bb006a0f2a003c0e30242001a08fc01701c6047c090cb651f1e05a437c411f800e005a031c96b03ba01ca01cc6310072018a081d0351d9607047a040d9a07206fc767408d8ab2489c20a8521012e1162039c00b0119007e039862b05ea007ca1985b6811b088c09381b7011a090c09088410fd6569410e408d82060364093808d0272048c0e140d9824e06dc06c813b044602341d18157043a070c301811f0245049e11181270c5e0484423879d10821fac06c813b011a0e8c36284e3043a0d0434c917d0db6152c2ec865f05ae0f840f28252824f0d440bc80d90276040c1118127011a0e8c10e83412622064c0e1820909e2090a093c1570446070c590812081b303640a54121aab6023208fc03f0325036608185f902ca0e141a840c78016031a03dc00b0dde04840a2827501b218c41ca83bf02fa06740c28341041a000cab585f901c601ec0c4811f043600ec34c824d04f904861c4820c81b3494c1fd409f89ae027a01bc417006d01be03780d8806b00d41ea411589f20892081c251011903fe12a826480e701cc07f41018d12060207dc32503e903be17c831c80af4a2c02b407d80fa1cfc0a840e19e0206847ae40c586ae24d40628db306ae434420b80e0818b36cc1ab90d11499008607381cd24d6008406240cd82f603a411f404984f603ec377821b21aa0124328912a819740e476781c11e890306183855d03e902f60b8940d0b16162463f8662816f002c107408d811a06c205ac0ed0a7502ce17c8017043224940cf40b184260a7a04ad1f70bde0fa2046c053025d0156071803a80a31c749eb8877064a0022023c0350e2100ee00682a080170e1c01d838d00160e2c02a808d2a82083402889cb13a2275434b86b9074e57fc32385f3107e1c948ea86f30162270c023861d016e53b42718c370a9617644e282a123021614a94408d871a01541a88051071a0e2c4e589d113aa1ae41d48529247a436c0234051871a01541c3803b001655ac92985f902ee0e5404a9253072a55ac0bb85f900a205ac53786b90119014692983952ad605dc2fc883b00a220bc92b8a7725c229ea028d253072a55ac0bb91210daa4adc0288a60812b079c046816b14f629a42d09256811b1c24944883f170229aa02ac03b00a700d4302404f801a05ea01dc38d00130234027821f001200ec0e8821700a611ac110839500aa0d440f887e30f1e080c17988b880ab1c7411083c100aa080a01dc099012a0d44046871d0075025604681ad01290236027825c80ab4914106872903b1014e9eb82b2809f0ddc004403f89b600fa004c0cd0196014c50f8a2d03ee0e1c04c801d09b60e5c02a8a2900120a84027830f0b7e176c159803f0179013e0298a1f03ee28b434b82b7009d00261cb8009019a014c50f81f7145a1a5c077831d04260c1c04f804f809e0aca02ac63925264ac48f888ff0a2e03bc150405380a60234518405380aa28a40598a230012014c510954d041a28b435c81f70d2e289c2778099074e17d41c395ff05da0d6c00e40558166014c51085a700aa4764a9684170a7a2b5a059c1f700a628848948a290c3e00242b8894d080a0ffc1f9954d041a28b435c8697238254a406083872bfe0074421814f0fea470c14b4053945a1ae40fb8697144e584491c80991082288c3f58052801302cc110808d143e00241e140b3819a07dc5168697146202cc02a8a1f0c4a289c8e690db1b0e0acc8a183b3016a02f2059ca31019a0d4420b8a27145a1ae426d81f70d2e48e491e838b1446210c42090db13821fd43f5814901662b5c236957f14520fcc1ff84050146187c2d78695070e080416e801d024e0a5a066c1f7145a1a5c51080cb14621ae4b0888410fd6289c87e92390292288c1c589c100a702cc514861f00a5032e0fb8a2d0d2e4f5c04682b3009e287a05ac1550eb20d42029c62f00a602342b88a31145a1ae402a8247003a0e5c32485d90e6e093c17382e91bc608bc34484fb06b201ec1774055945a1ae40fb8a270d2e015451092392c22288c42087eb013202cc514861f070e00741cb86490bb24f0a02ad68b0bb228b40fb86970132134c10687f9171621043f58054811b02340e28a20811b1c740fb809909a604840808387003a0e5c04682f1030d023638e84e30c5e026426981210dda12a41da93d7011a060c9178b70811b18bc271871d0132134c09086ed09520ed49eb823d08de53ec5b84071812e043a036c4170119011617e82fb025a0f94022403d872204540ad905a806b1bb4110803509c613a424383bf077a1c7401e82b50af61b3c0b38103131605b4680804b802e429201ac221077e1c74367803d00960ef41ca80b50d9a1adc376806d006a01c4065820d0406083c10f80cd03b1032e366871d04420ef41df86cf007a012c376806d006a11d42ca82b5002e0d3406393dd115101c6038814680db08841df871d0d9e00f402582b502ce0ef436686e100da032c1a680c72ae60de411a40cb8e3a00f400b406d993e032c03681aa80e30e2409e403d84420efc1de871d016a1b34367868525e6527c80d814124e604cc37a803d03f62594079843729762dc4038876f091100f611081410d9a1c741df949f203604cc93986cf25e6))) (q (q (ReplayFast.packedGroup 6 0x8c4031823300920f141cc8d3d089242fc792803d1eba40ac06b8ebc80cb00d402d805103ea000c00980ed02d2509c6d180a101c60fb4024405f806a004c0768169019e08aa02dc0351ada004a01ac03500e64a5c06d403580a2004c00181f5012e00d415a82530ca6138c27487a30c9a4cf41fb82390cfe1a24a1381610a7e0854913403580a207d42ac94270069004e52680210006004cabf816923e6128c07d84e303da185430c846f08e20404067812d0032162c36890bf0a82509c1a5822f041607fc03182590e6d004e0108a4d002207b402d801302d201fc74d8f5700be3d5c0018311264204dc3b9809900ca3d5203fc0030346394c702805f06224c8409b877301323934032d52b055a01ea02fc3d91681016e6b781a31a21004e009858d20d1004e00180fb02d2503402d80110b1e193c32a805f00ca0be4189801280cb50340f680fb00a2000c04b831d04320d9c4ac81e3011a16d403f80e327c9017e5a080fb0a82073c1e6805e80b7025c2ac855d04be4e1c1a7401f8a8e136c00f4049878a0e64023403f8ab213dc525400f8016003a01ac01103b500769458098802b07f404c40098016087c005803503a201440d786b9002a01cc041820f007e58e4421878100124b5c1064009806a002c02881af03a21ae401f9639107e43dc00e8083041e0024068401d8016085c0e8846b002a07e404589e08013002c10b803503a200fc00e811d00121bbc13d82f9009207a4315826f23be46bc2414049801601440d786b92c72002413d883f21ee016a00ec051001606bc35c846b2c72210c004827b107e43dc32286e50106083c2cd86230fe6007405682f9009207a402dd56902ee0db2024c051001600240d78209040603c40ec401d801607e44f3801c807f0054039800b00a200fc0d74035802a01cc0058051035e00d401fc3b7040500d600a808b0069007600581f900a206bc35c801500e60024135860121b221043c7820300ca4a5400e403580121bbc01a826b075e00fa01ac035015900fe0058217039211a402881af0d72171a01ac00b042e00d400581f900a2029c0d74035801601440d786b9002a085c9cf88430406002c02881af0d720024377801500e6020c1078035041a09ec1d781c90c5257ec02d81e92c76076201ac0350011005600480ad001601440d78217002a0a3410180352a82083201ac00b00a206bc1d182f9012e020c107870d04520764368803f032e0e840e8817709d61f8200ac00b042e02b417c81ad00a206bc041820f0496071c0fc86c3006a0e8c00a820d0c8e0b6438695ff044e210c42088470f021f443f5879d163a087c1a083e101a605742a78665088207ca00ac00b042e07e42788051035e1b0c041952b077605dc3f081d109b655340248205018619a4261902d039208dc732909b002902b60418264811705dc0104083800e0022040c3650a4501f6130800704a9004e1308097063a4e1c18d83ef0eba0bec21e834f054600844868b07002501c60b48f8e80c7098c480405d864222943314057819601ca029c19100b90146028805300ab0644010404d8016062a023c063008e161481c401f803e046a023c04700e6088402681f500ae0022026c04700e6078c02680110011013603180df262e0da2023c1ad004301740268163252e406ca4f8129010201740268021008e015493583cb021a09ec1b640558012017402692972036058ca4f81290101008602e804d00e24a5c010805506ae020202ac05d01ee01cc03e81bf00aa40d203ec0f700e6017476580558b0a0362010c05500ba013407b80730012008406c40558442013407b805d00e6105c81a81bf1d96022c039404d80e601346ae804d00e603dc02e85851e8a06f481c404d809a03dc038805d293e01541ab8db31736020c06a81a3015a02ec145807d016e0c0c5858260817702ec7fe40ad9dfa0f64779405580e601540dd40818102239a045c0210eb101360269067082e4192026c05d02e207bc073901b293e01342c580bd04ee03dc03981bb252e03f202ac4171a99011e38e804700110086010827b00a901c684e86ef0dda01cc6e58d73075204c202ec07300ba1bbc37683c71a350176038805d00e600040cc407180e601740a1807104c201cc02e814300e201b600380fe80bb01cc02e9297015a017494b82530002031c2c9405d86ae01740368001045a0022036c06d00ba0984038806327ae0f1a02ec0bf02a6048c03680c5017e054c25b859301160174287408b896e09e4045850e817f01b405f8253018b03ac29b805d06d902fe036807327ae0a84056cd030afa325a036c35700e602b4130810f023e018c08b80c5017e2cbc585828b041e01b464b40bf92e20b240748053017d047e087816704a5043e056835704c225ec02e810f023e0b2458580fe823f014c1e5410fa5d2018a056c11f021e164c2c880ad018f031c03140ad823e043c2c884db0159043e08f810e8247325c039410f812e01cc0878c96823f105c0398d0300e20002075c67d021d031e32680ea80bb1864138827b02b212f202cc00704c101561f58b1924d500d60058202800f00d420b8007069a031c8104035800e0d340639024800f09d4377956b2176047c318800d02465834a85924b00ba001c1ab817529b6016401a83330b9a0b42003c11f0c62048c925805d2a16) (ReplayFast.packedGroup 5 0x3674082800b036900461e38d9d000a02043b2810506c6001c00894f9031e009c201807d048218ac0194011800a012c0b682b4801f001c37c80fe80174bbc002c013000a002c20b8c4e80170074318801300160b8401b81a48017003c00e80052ad60144318801900460f148c596130041001600e800f2ad6002c0288013004203ec0f581ed0022105c04e857f007234dc0248449027e005400282dd0f32027c3b7802d05fe51d408c401580a200740088417013a5482008c02103da07ac07d801d001e55ac04b8051002a004c93b8011004a0f140e793e505a200a431a8d368053162c2c680a10a824e4ca7585ce804b0074007956b00a2004c008915107320382007c0590039002e00e805900a20074ab5800b004203ec0078417013a044c69b8429005d003e0058013189d002e010801d2ad600940288015002607ac0f6800b015200a400784171a6e0e641e28d22805318c4273818d05ba02c2007c00b03da0094054801311cd002e0f680fb003a55ac04b802b00520144318801309c60454214800f054601040088c0b0d66002c12b400f83d6007420b800f07fa0b74ada400f89c6007420b8d372ad601441e283990afe025c009811500f2003a017c9690031008e00e801327ca0e640d3401d802a03fc94a80988033004c1e2839911c5005630c8617002a00640118015003a03fa011c00707da01441cc40158026014400a827b06c20f2c001806b189e05cc000401580a2186430b80148033004c00c841701c1006600980e10c32185c3078013006e054c04d81b30042238c133800301f607ac0f68307012e01dc48c81830231004e009805102a6105c010800301f64e9c00c8023010a08fc0cd940d006a00f41cc802e807b08fc0d98267000e377406680f303bd00d602883c5000e02ca017c52b205e3f5c80680471cce010c1249427287600bc06e850102be40ca011c0190026105c0288023078a0e6481c402380424a5400140198026054c20b8d370042000cad980988027004c01a80ed02d2014402d800303ea006427184e70b1a1e8c0c68cfd01520b74109808d004a107404a93ee803300d40b4805100b607d40808003002603b400c80b519fa51dc05780a90ab2023408380e30046021c2c78273039e14fc8a8867f05360e640a68f2500d20aaa00cc03502d2014402d81f50202000c00980ed00be162c01e861508de11b423881a90032039404680e3284e15040248269272500f601a805f0b1605a4028805b03ea04040018097002603b40848065024a01bc6f1822f012600f4a948107039e0dac04c403d81da000c04b8de3012611e40d680e301460b7402282ef0f32)) (q (ReplayFast.packedGroup 4 0x3c0054015801600140b7938926e60b4cab3807b082e01a412d927280230014082816902564dcc0088015000a0fac07d81ed020e02348e0801e802b004420b800517c607b4009c00b24a6550402790ba802301c4a4f92730022105c5cf4011800a05a41f59373020601ca005c0510002002c002817126e616241f582610b1615fc02a80cf00ce07b407d80c10022081c02e86850d22152422980390131002e0028001001605a49b994f3020a0fac02a81f500ce4d9c0ca81cb03da15048448091011e004401f8269091601d49908417068e004c16a83988027001400083eb014a03e4026401189b61302005c00500020fac130805503ea4c5c3b7400180a2002c0008053082e005c03640018016105c00180170022002c07d81130c5e105c04e93a70002157405c83c48023002c07d8113002218bc20b809d274e00042ae80b900060014a368d1703c2042c29a83a12b2e02aa008c00b01f6044c20b809d274e00042ae8003000a51b40448017032a044402e88e92b69002e0028d9d020a002c07d820704220ad42c884e909c61934009801103a6022406484d50a8237a420f4013800600140ea800d0142126a008c00b1b3a001407d8207056a164432984e309d2000c0f0874f284e0234008803b00cd004620e801b27dd002e0398011000a) (q (ReplayFast.packedGroup 2 0x4140b4812b1b66018486185cd07ce229a003c0070015003e00580050006072c02883cb02420b8407f4003801e000c00a8011001600c417c805d24e5000e07a8015000a0fac26d895d00ae004c0014015802e163400a4017abe2002c008801700163e3c0038ef12a3a03fa00bc6f90005005600a800f8022) (ReplayFast.packedGroup 1 0x4800100161bbc002800303960d8c1b2956700a20f2c007800701fe025c37c800d01de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30083 : (runProg 6 (evenMask 217) (s30083,get4 s30083 0) p30083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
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
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h47 h64 h78 h91 h96 h109 h111 h112 h119 h120 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30083 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3792,(R (R Z7684 u46 46) u64 64),(R u1 Z4 1)⟩,⟨Z864,(R Z4794 u78 78),Z864,Z864⟩,⟨Z1744,(R (R Z5446 u91 91) u109 109),Z1744,Z1744⟩,⟨(R u53 Z2729 53),Z6719,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4044 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z4897 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1948 u46 46),Z5579,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2936 121),Z6885,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4382,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),Z5063,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z5974,Z2136,Z2136⟩,⟨(R Z3209 u94 94),(R Z7141 u46 46),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z612,Z4704,Z612,Z612⟩,⟨(R u30 Z1510 30),Z5230,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2494 112),Z6314,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3540,Z7428,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R (R (R Z7727 u46 46) u47 47) u111 111),(R u65 Z28 65)⟩,⟨Z915,(R Z4815 u78 78),Z915,Z915⟩,⟨Z1793,(R (R (R Z5485 u91 91) u109 109) u124 124),Z1793,Z1793⟩,⟨(R u53 Z2759 53),(R Z6763 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z254,Z4146,Z254,Z254⟩,⟨(R Z1126 u94 94),Z4942,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1973,(R Z5705 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2952 57),Z6935,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z466,Z4471,Z466,Z466⟩,⟨Z1338,(R Z5101 u91 91),Z1338,Z1338⟩,⟨Z2184,Z6050,Z2184,Z2184⟩,⟨Z3319,(R Z7187 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u30 Z658 30),(R Z4735 u78 78),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u32 Z1559 32),Z5312,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3637,Z7462,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R (R Z7805 u47 47) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u91 91),(R Z4847 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1828 4),(R Z5529 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2818 53),Z6794,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z322,Z4234,Z322,Z322⟩,⟨Z1157,(R Z4971 u109 109),Z1157,Z1157⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5766 u109 109),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 Z3010 57),(R Z7008 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4550,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1401 32),(R Z5145 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2237 u111 111),Z6142,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3380,(R (R (R Z7287 u46 46) u47 47) u111 111),Z3380,Z3380⟩⟩,⟨⟨Z722,(R Z4754 u78 78),Z722,Z722⟩,⟨Z1599,Z5354,Z1599,Z1599⟩,⟨Z2623,(R (R Z6521 u47 47) u111 111),Z2623,Z2623⟩,⟨Z3691,(R Z7521 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4004 u78 78),(R (R Z7839 u46 46) u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R Z4867 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1864 68),Z5550,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z6851,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4314 u91 91),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1212 120),(R Z5013 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2068 120),Z5809,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3078 u64 64),(R Z7064 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4615,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1484,(R Z5200 u109 109),Z1484,Z1484⟩,⟨(R u112 Z2279 112),(R Z6230 u64 64),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3462,(R Z7369 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z756 u111 111),(R Z4774 u78 78),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5395 u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2681,Z6654,Z2681,Z2681⟩,⟨Z3735,(R (R Z7629 u46 46) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3805,(R Z7701 u46 46),(R u1 Z13 1)⟩,⟨Z887,(R (R Z4799 u78 78) u91 91),Z887,Z887⟩,⟨Z1755,(R Z5455 u91 91),Z1755,Z1755⟩,⟨(R u53 Z2736 53),Z6733,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4048 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,Z4905,Z1088,Z1088⟩,⟨Z1955,Z5586,Z1955,Z1955⟩,⟨(R u121 Z2940 121),Z6902,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4392 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1300 30),Z5076,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2159 u46 46),Z5986,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7155 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z637,Z4708,Z637,Z637⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5256,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2498 112),Z6330,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3555,Z7435,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R (R Z7779 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z935,(R Z4820 u78 78),Z935,Z935⟩,⟨Z1802,(R Z5498 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2763 53),Z6774,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z276 u78 78),Z4166,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1130,(R Z4952 u91 91),Z1130,Z1130⟩,⟨Z1977,Z5720,Z1977,Z1977⟩,⟨(R u57 Z2956 57),(R Z6942 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4490,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1346,Z5110,Z1346,Z1346⟩,⟨Z2188,Z6082,Z2188,Z2188⟩,⟨Z3339,(R (R Z7199 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u30 Z666 30),(R Z4740 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u32 Z1563 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2576,Z6422,Z2576,Z2576⟩,⟨Z3645,Z7474,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3974 u78 78),(R (R Z7814 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4851 u78 78) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1836 4),Z5533,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2822 53),Z6807,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨Z1163,Z4977,Z1163,Z1163⟩,⟨(R Z2052 u48 48),Z5778,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z7028 u47 47) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4577 u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1418,(R Z5154 u124 124),Z1418,Z1418⟩,⟨(R Z2241 u111 111),Z6162,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3390,Z7298,Z3390,Z3390⟩⟩,⟨⟨Z733,(R Z4759 u78 78),Z733,Z733⟩,⟨(R Z1603 u96 96),Z5362,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2639,(R Z6588 u46 46),Z2639,Z2639⟩,⟨Z3712,Z7576,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4014 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R Z4875 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1879 53),(R Z5556 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),Z6858,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4346 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1224 120),Z5024,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z5830 u109 109),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7077,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4644 u109 109),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u94 94),(R Z5211 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6270,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3472,(R Z7391 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R Z780 u48 48),(R Z4779 u78 78),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u65 Z1694 65),(R Z5415 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2698 120),(R Z6670 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3741,Z7638,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,(R Z7708 u46 46),(R u65 Z20 65)⟩,⟨Z897,(R (R Z4804 u78 78) u91 91),Z897,Z897⟩,⟨Z1763,(R Z5463 u91 91),Z1763,Z1763⟩,⟨(R u117 Z2747 117),(R Z6744 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4110 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,(R Z4913 u109 109),Z1105,Z1105⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨(R u121 Z2944 121),(R Z6913 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4410 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,(R Z5080 u109 109),Z1317,Z1317⟩,⟨Z2171,(R Z6016 u46 46),Z2171,Z2171⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z7169 u46 46) u64 64),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4724 u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u30 Z1518 30),Z5276,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R (R Z6340 u47 47) u111 111),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3577,(R Z7440 u46 46),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R (R Z7788 u47 47) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z944,(R Z4825 u78 78),Z944,Z944⟩,⟨Z1813,(R (R Z5506 u91 91) u124 124),Z1813,Z1813⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6781,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z281,Z4184,Z281,Z281⟩,⟨Z1137,(R Z4960 u91 91),Z1137,Z1137⟩,⟨(R Z2001 u47 47),(R Z5731 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u121 Z2980 121),(R (R Z6968 u47 47) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z493,Z4506,Z493,Z493⟩,⟨Z1358,Z5127,Z1358,Z1358⟩,⟨(R Z2212 u47 47),(R Z6097 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3353,(R (R Z7235 u47 47) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z707,(R Z4745 u78 78),Z707,Z707⟩,⟨Z1568,Z5328,Z1568,Z1568⟩,⟨Z2601,Z6450,Z2601,Z2601⟩,⟨Z3675,(R (R (R Z7483 u46 46) u47 47) u111 111),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3984 u78 78),(R (R Z7824 u47 47) u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z4857 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),(R Z5539 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2901 120),Z6820,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4266,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1178 u119 119),Z4993,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u112 Z2058 112),(R Z5787 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z3039 121),(R Z7036 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4598,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5163,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2256,Z6182,Z2256,Z2256⟩,⟨Z3417,(R (R Z7304 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z739,(R (R Z4765 u78 78) u124 124),Z739,Z739⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5374 u109 109),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2660 u119 119),Z6622,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3719,Z7586,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4028 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1053 117),(R (R Z4881 u78 78) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z5561 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R Z6870 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4361 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5034 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),(R Z5860 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,Z7109,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z590 68),Z4686,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5219 u91 91) u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R u112 Z2385 112),(R (R Z6282 u47 47) u111 111),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3498,Z7399,Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R Z4784 u78 78) u91 91),Z811,Z811⟩,⟨Z1706,(R Z5421 u91 91),Z1706,Z1706⟩,⟨(R Z2716 u124 124),(R Z6685 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3776,Z7655,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R (R Z7720 u47 47) u111 111),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z4810 u78 78) u91 91) u124 124),Z908,Z908⟩,⟨Z1787,(R Z5472 u91 91),Z1787,Z1787⟩,⟨(R u117 Z2751 117),Z6753,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z248,Z4126,Z248,Z248⟩,⟨Z1121,(R Z4937 u91 91),Z1121,Z1121⟩,⟨Z1969,(R Z5685 u109 109),Z1969,Z1969⟩,⟨(R u57 Z2948 57),Z6924,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z459,Z4418,Z459,Z459⟩,⟨Z1330,Z5087,Z1330,Z1330⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨(R u120 Z3292 120),Z7180,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z653,Z4731,Z653,Z653⟩,⟨(R u32 Z1555 32),Z5301,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2506 112),Z6358,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3596,Z7456,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,(R (R (R Z7795 u47 47) u64 64) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4841 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1817,Z5522,Z1817,Z1817⟩,⟨(R u117 Z2787 117),Z6788,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z303,Z4206,Z303,Z303⟩,⟨Z1153,Z4967,Z1153,Z1153⟩,⟨Z2010,(R Z5751 u124 124),Z2010,Z2010⟩,⟨(R u57 Z3000 57),(R (R Z6989 u47 47) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z517,Z4518,Z517,Z517⟩,⟨Z1366,Z5137,Z1366,Z1366⟩,⟨Z2225,Z6110,Z2225,Z2225⟩,⟨Z3372,(R Z7261 u46 46),Z3372,Z3372⟩⟩,⟨⟨Z713,(R Z4750 u78 78),Z713,Z713⟩,⟨Z1573,(R Z5337 u124 124),Z1573,Z1573⟩,⟨Z2609,(R Z6478 u46 46),Z2609,Z2609⟩,⟨Z3684,Z7490,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3992 u78 78) u91 91),(R (R Z7834 u47 47) u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R Z4862 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1859 68),(R Z5543 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2905 120),Z6833,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4302 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1184 32),Z5003,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u120 Z2062 120),(R Z5795 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R Z3073 u64 64),Z7053,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4610 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u30 Z1450 30),Z5181,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u112 Z2269 112),Z6214,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3425,(R (R Z7340 u47 47) u111 111),Z3425,Z3425⟩⟩,⟨⟨Z748,(R (R Z4769 u78 78) u91 91),Z748,Z748⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5381,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2666,Z6634,Z2666,Z2666⟩,⟨Z3727,(R (R Z7609 u47 47) u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4040 u78 78) u124 124),Z175,Z175⟩,⟨(R u117 Z1062 117),(R Z4892 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨(R u121 Z2932 121),(R Z6879 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z387,(R Z4366 u91 91),Z387,Z387⟩,⟨(R u121 Z1268 121),Z5050,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R Z5872 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3205,Z7123,Z3205,Z3205⟩⟩,⟨⟨Z602,(R Z4698 u124 124),Z602,Z602⟩,⟨(R u30 Z1505 30),Z5224,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6298,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3505,Z7414,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R Z4789 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,(R (R Z5428 u91 91) u124 124),Z1736,Z1736⟩,⟨(R u53 Z2725 53),(R (R Z6702 u47 47) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3786,(R Z7663 u46 46),Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R (R (R Z7686 u47 47) u64 64) u111 111),(R u1 Z5 1)⟩,⟨Z877,(R (R Z4796 u78 78) u124 124),Z877,Z877⟩,⟨Z1746,(R (R Z5451 u91 91) u124 124),Z1746,Z1746⟩,⟨(R u53 Z2731 53),Z6725,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4045 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1070,(R (R Z4901 u78 78) u124 124),Z1070,Z1070⟩,⟨(R Z1949 u46 46),Z5580,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2937 121),Z6886,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4384,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5071,Z1288,Z1288⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨Z3211,(R (R Z7142 u47 47) u111 111),Z3211,Z3211⟩⟩,⟨⟨Z614,Z4705,Z614,Z614⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5232 u124 124),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 Z2495 112),Z6318,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3543,Z7429,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7729 u46 46) u64 64),(R u65 Z29 65)⟩,⟨Z916,(R Z4816 u78 78),Z916,Z916⟩,⟨Z1796,(R (R Z5486 u91 91) u109 109),Z1796,Z1796⟩,⟨(R u53 Z2760 53),Z6764,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z264,Z4150,Z264,Z264⟩,⟨(R Z1127 u94 94),(R Z4944 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1974,Z5707,Z1974,Z1974⟩,⟨(R u57 Z2953 57),Z6937,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z469,Z4474,Z469,Z469⟩,⟨(R Z1339 u94 94),Z5104,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2185,Z6054,Z2185,Z2185⟩,⟨Z3327,Z7193,Z3327,Z3327⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4736 u78 78) u91 91),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u32 Z1560 32),(R Z5313 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6402,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3639,Z7463,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,Z7806,(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R Z4848 u78 78),Z970,Z970⟩,⟨(R u4 Z1831 4),Z5530,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2819 53),Z6795,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z327,(R Z4242 u124 124),Z327,Z327⟩,⟨Z1158,Z4973,Z1158,Z1158⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z5767 u109 109),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u57 Z3011 57),(R (R Z7013 u47 47) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,Z4554,Z541,Z541⟩,⟨Z1404,Z5146,Z1404,Z1404⟩,⟨(R Z2238 u111 111),Z6146,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3382,(R (R Z7289 u46 46) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R Z728 u47 47),(R Z4756 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5355 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2634,(R (R Z6522 u47 47) u111 111),Z2634,Z2634⟩,⟨Z3696,(R Z7557 u46 46),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4008 u78 78),(R (R (R Z7841 u47 47) u64 64) u111 111),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1865,(R Z5551 u109 109),Z1865,Z1865⟩,⟨(R u120 (R Z2910 u119 119) 120),(R Z6852 u46 46),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4322 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),(R Z5018 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z5814 u124 124),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4637 u109 109) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1485,Z5206,Z1485,Z1485⟩,⟨(R u112 Z2281 112),Z6234,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3467,(R Z7373 u46 46),Z3467,Z3467⟩⟩,⟨⟨(R Z757 u111 111),(R Z4775 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5396 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u56 56),(R Z6658 u46 46),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3737,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R (R Z7702 u47 47) u111 111),(R u1 Z14 1)⟩,⟨Z892,(R (R Z4801 u78 78) u91 91),Z892,Z892⟩,⟨Z1760,(R (R Z5456 u91 91) u109 109),Z1760,Z1760⟩,⟨(R u117 Z2738 117),Z6737,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4066,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u30 Z1090 30),Z4907,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u121 Z2941 121),Z6904,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4398,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5077,Z1302,Z1302⟩,⟨(R Z2161 u46 46),Z6006,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7160 u47 47) u111 111),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z639,(R Z4721 u124 124),Z639,Z639⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5265 u124 124),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2499 112),(R Z6334 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R Z7783 u46 46),(R u65 Z33 65)⟩,⟨Z938,(R Z4821 u78 78),Z938,Z938⟩,⟨Z1803,(R (R Z5500 u91 91) u124 124),Z1803,Z1803⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6775 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z277,Z4170,Z277,Z277⟩,⟨Z1134,(R Z4956 u91 91),Z1134,Z1134⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨(R u121 Z2977 121),(R (R Z6943 u47 47) u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4494,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1347,(R Z5112 u124 124),Z1347,Z1347⟩,⟨Z2189,(R Z6086 u46 46),Z2189,Z2189⟩,⟨Z3341,Z7220,Z3341,Z3341⟩⟩,⟨⟨(R u30 Z669 30),(R Z4741 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1564,(R (R Z5324 u91 91) u124 124),Z1564,Z1564⟩,⟨Z2581,Z6426,Z2581,Z2581⟩,⟨Z3651,(R (R Z7476 u47 47) u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3976 u78 78),(R (R (R Z7816 u47 47) u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z4853 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),(R Z5534 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2897 120),Z6813,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z332,Z4252,Z332,Z332⟩,⟨Z1169,Z4978,Z1169,Z1169⟩,⟨(R Z2053 u56 56),Z5781,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3015 57),(R (R (R Z7031 u46 46) u47 47) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z546,(R Z4578 u124 124),Z546,Z546⟩,⟨(R (R Z1441 u91 91) u96 96),Z5156,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2242,(R Z6166 u64 64),Z2242,Z2242⟩,⟨Z3412,Z7299,Z3412,Z3412⟩⟩,⟨⟨Z734,(R (R Z4760 u78 78) u109 109),Z734,Z734⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5370 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2647,(R (R Z6592 u47 47) u111 111),Z2647,Z2647⟩,⟨Z3713,(R Z7577 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4016 u78 78),(R (R (R Z7852 u47 47) u64 64) u111 111),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z4877 u78 78) u109 109),Z1023,Z1023⟩,⟨(R u53 Z1885 53),Z5557,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),Z6861,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4357 u91 91) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),(R Z5026 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2083,(R Z5831 u109 109),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7078 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4646 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1497 u94 94),(R Z5212 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6274,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3488,(R (R (R Z7392 u46 46) u47 47) u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4781 u78 78) u124 124),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u65 Z1698 65),(R Z5416 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2699 120),(R Z6674 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3756,(R Z7639 u46 46),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R Z7711 u64 64),(R u65 Z21 65)⟩,⟨Z901,(R (R (R Z4805 u78 78) u91 91) u109 109),Z901,Z901⟩,⟨Z1764,(R (R Z5465 u91 91) u109 109),Z1764,Z1764⟩,⟨(R u117 Z2748 117),(R (R Z6745 u47 47) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z225,Z4113,Z225,Z225⟩,⟨Z1108,Z4919,Z1108,Z1108⟩,⟨Z1965,Z5675,Z1965,Z1965⟩,⟨(R u121 Z2945 121),(R (R Z6914 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4412 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5082,Z1322,Z1322⟩,⟨Z2173,(R (R Z6018 u47 47) u111 111),Z2173,Z2173⟩,⟨(R Z3259 u119 119),(R (R (R Z7171 u47 47) u64 64) u111 111),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4726 u124 124),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u30 Z1520 30),Z5283,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6342,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3579,(R (R Z7441 u47 47) u111 111),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R Z7790 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,(R Z4838 u78 78),Z947,Z947⟩,⟨Z1814,(R (R Z5507 u91 91) u124 124),Z1814,Z1814⟩,⟨(R u117 Z2784 117),Z6782,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z291,Z4186,Z291,Z291⟩,⟨Z1146,(R (R Z4963 u91 91) u124 124),Z1146,Z1146⟩,⟨(R Z2003 u47 47),Z5741,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2981 121),(R Z6970 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨Z1363,Z5128,Z1363,Z1363⟩,⟨(R Z2215 u47 47),(R Z6098 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3355,(R Z7244 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z708,(R Z4746 u78 78),Z708,Z708⟩,⟨Z1569,Z5329,Z1569,Z1569⟩,⟨Z2602,Z6458,Z2602,Z2602⟩,⟨Z3677,(R Z7484 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3986 u78 78),Z7825,(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R Z4858 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z5540,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2902 120),(R Z6825 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4274,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1179 u119 119),(R Z4999 u124 124),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u120 Z2059 120),Z5788,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7037,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4600,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5169 u109 109) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2258,Z6198,Z2258,Z2258⟩,⟨Z3418,(R Z7306 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z742,(R Z4766 u78 78),Z742,Z742⟩,⟨(R u32 Z1611 32),Z5376,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2661 u119 119),(R Z6626 u64 64),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3721,(R Z7587 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R (R Z4882 u78 78) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R (R Z5563 u109 109) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),(R Z6874 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4362 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R Z5035 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5862,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7115 u47 47) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4688,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5220 u91 91),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 Z2386 112),(R (R Z6284 u47 47) u111 111),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3500,Z7400,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z814 1),(R Z4785 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5422 u91 91),Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z6686 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3778,(R Z7656 u46 46),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7723 u46 46),(R u65 Z25 65)⟩,⟨Z911,(R (R Z4811 u78 78) u91 91),Z911,Z911⟩,⟨Z1788,(R Z5476 u91 91),Z1788,Z1788⟩,⟨(R (R u117 Z2752 117) u119 119),Z6759,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨Z249,(R Z4130 u91 91),Z249,Z249⟩,⟨(R Z1123 u94 94),Z4938,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1970,(R Z5686 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2949 57),(R Z6928 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z461,Z4420,Z461,Z461⟩,⟨(R Z1335 u94 94),(R Z5092 u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2180,Z6034,Z2180,Z2180⟩,⟨(R u112 Z3293 112),Z7183,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z654,Z4732,Z654,Z654⟩,⟨(R u32 Z1556 32),Z5305,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6378,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3613,(R Z7457 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R Z7796 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z966,(R Z4843 u78 78),Z966,Z966⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨(R u117 Z2788 117),(R Z6789 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z304,Z4214,Z304,Z304⟩,⟨Z1154,Z4968,Z1154,Z1154⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨(R u57 Z3001 57),(R Z6991 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z523,Z4520,Z523,Z523⟩,⟨Z1394,Z5138,Z1394,Z1394⟩,⟨Z2230,Z6114,Z2230,Z2230⟩,⟨Z3373,(R (R Z7262 u47 47) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z716,(R Z4751 u78 78),Z716,Z716⟩,⟨Z1593,Z5338,Z1593,Z1593⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,⟨Z3686,(R Z7508 u46 46),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3994 u78 78),Z7835,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z4863 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5546,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R Z2906 u119 119) 120),Z6834,(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z4306,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1205 u56 56),(R Z5009 u124 124),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z5802,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R Z3074 u64 64),Z7057,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4612 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u30 Z1453 30),Z5185,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2270,(R Z6218 u46 46),Z2270,Z2270⟩,⟨Z3427,(R Z7349 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R Z753 u111 111),(R Z4770 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5382 u109 109),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2668,(R (R Z6642 u47 47) u111 111),Z2668,Z2668⟩,⟨Z3729,(R (R Z7615 u47 47) u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4041 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1064 117),(R Z4893 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1928,Z5575,Z1928,Z1928⟩,⟨(R u121 Z2933 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4368 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5054 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z5958,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3206 u94 94),(R Z7124 u46 46),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z603,Z4701,Z603,Z603⟩,⟨(R u30 Z1506 30),Z5225,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 Z2491 112),Z6302,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3536,Z7421,Z3536,Z3536⟩⟩,⟨⟨(R u65 Z849 65),(R Z4790 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R Z5429 u91 91),Z1738,Z1738⟩,⟨(R u53 Z2726 53),(R (R (R Z6706 u47 47) u64 64) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3787,(R Z7674 u46 46),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3801,Z7698,(R u1 Z8 1)⟩,⟨Z882,(R Z4797 u78 78),Z882,Z882⟩,⟨Z1749,(R Z5452 u91 91),Z1749,Z1749⟩,⟨(R u53 Z2732 53),(R Z6727 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4046 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1076,(R (R Z4902 u78 78) u124 124),Z1076,Z1076⟩,⟨Z1951,(R Z5584 u124 124),Z1951,Z1951⟩,⟨(R u121 Z2938 121),(R (R Z6898 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4386,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1294 30),(R Z5073 u91 91),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2151,Z5982,Z2151,Z2151⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7144 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z615,Z4706,Z615,Z615⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5233,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2496 112),Z6322,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3546,(R Z7430 u46 46),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3862,(R (R (R Z7731 u47 47) u64 64) u111 111),(R u65 Z30 65)⟩,⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨Z1797,(R (R Z5487 u91 91) u109 109),Z1797,Z1797⟩,⟨(R u53 Z2761 53),Z6768,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨(R Z1128 u94 94),(R Z4949 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨(R u57 Z2954 57),Z6938,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z476,Z4478,Z476,Z476⟩,⟨(R Z1340 u94 94),Z5106,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2186,Z6066,Z2186,Z2186⟩,⟨Z3331,Z7194,Z3331,Z3331⟩⟩,⟨⟨Z663,(R Z4737 u78 78),Z663,Z663⟩,⟨(R u32 Z1561 32),(R Z5316 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6406,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3641,(R (R Z7465 u47 47) u111 111),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3885,Z7810,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R Z4849 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z5531,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2820 53),Z6797,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z328,Z4246,Z328,Z328⟩,⟨Z1160,Z4974,Z1160,Z1160⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5776 u124 124),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u57 Z3012 57),(R (R Z7019 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4558 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1407 32),Z5148,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2239,Z6150,Z2239,Z2239⟩,⟨Z3384,(R (R (R Z7291 u47 47) u64 64) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R Z729 u47 47),(R Z4757 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5360 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2635,Z6526,Z2635,Z2635⟩,⟨Z3707,Z7567,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4010 u78 78),(R (R (R Z7843 u46 46) u47 47) u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z4873 u78 78) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,Z5553,Z1871,Z1871⟩,⟨(R u57 Z2914 57),(R (R Z6853 u47 47) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4330 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),Z5019,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2072 120),Z5816,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4638 u109 109) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1487,(R Z5208 u91 91),Z1487,Z1487⟩,⟨(R Z2292 u124 124),Z6242,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3470,(R Z7382 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z758,(R (R Z4776 u78 78) u109 109),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5405 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2693 120),(R (R Z6662 u47 47) u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3738,Z7634,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R Z7704 u64 64),(R u1 Z15 1)⟩,⟨Z894,(R (R Z4802 u78 78) u91 91),Z894,Z894⟩,⟨Z1761,(R (R Z5461 u91 91) u124 124),Z1761,Z1761⟩,⟨(R u117 Z2740 117),Z6739,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4068,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u30 Z1093 30),Z4911,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1959,(R Z5664 u109 109),Z1959,Z1959⟩,⟨(R u121 Z2942 121),Z6908,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4402,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1305 30),Z5078,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2167,Z6010,Z2167,Z2167⟩,⟨(R Z3237 u47 47),(R Z7166 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4722 u124 124),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5266,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 Z2500 112),(R Z6336 u46 46),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3574,Z7438,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R (R Z7784 u47 47) u111 111),(R u65 Z34 65)⟩,⟨Z940,(R (R Z4823 u78 78) u124 124),Z940,Z940⟩,⟨Z1805,(R Z5501 u91 91),Z1805,Z1805⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z6776 u47 47) u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4178 u124 124),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1135,(R Z4957 u91 91),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z5724,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2978 121),Z6964,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4501 u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1349,Z5113,Z1349,Z1349⟩,⟨Z2198,(R (R Z6090 u47 47) u111 111),Z2198,Z2198⟩,⟨Z3351,(R Z7223 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z705,(R Z4742 u78 78),Z705,Z705⟩,⟨Z1565,(R Z5325 u91 91),Z1565,Z1565⟩,⟨Z2582,Z6442,Z2582,Z2582⟩,⟨Z3671,(R (R Z7480 u47 47) u111 111),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3980 u78 78),Z7818,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z4854 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5536,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2899 120),(R Z6814 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z333,(R Z4254 u91 91),Z333,Z333⟩,⟨Z1172,Z4991,Z1172,Z1172⟩,⟨(R (R Z2055 u48 48) u56 56),Z5782,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3036 121),(R (R Z7033 u46 46) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4582,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5157 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2245,Z6170,Z2245,Z2245⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩,⟨⟨Z736,(R Z4762 u78 78),Z736,Z736⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5371,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2648,Z6594,Z2648,Z2648⟩,⟨Z3716,Z7580,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4020 u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z4878 u78 78) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1900 117),Z5558,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),(R Z6862 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4358 u91 91) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R (R Z5835 u109 109) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7079 u47 47) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4681 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1498 u94 94),(R (R Z5214 u91 91) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6278 u46 46),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3489,(R (R Z7394 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u112 Z793 112),(R Z4782 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2704 120),(R (R Z6678 u47 47) u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3763,(R (R Z7640 u47 47) u111 111),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R (R Z7715 u47 47) u111 111),(R u65 Z22 65)⟩,⟨Z903,(R (R Z4807 u78 78) u91 91),Z903,Z903⟩,⟨Z1765,(R (R Z5470 u91 91) u124 124),Z1765,Z1765⟩,⟨(R u117 Z2749 117),(R Z6747 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z228,Z4115,Z228,Z228⟩,⟨Z1114,Z4935,Z1114,Z1114⟩,⟨Z1966,Z5678,Z1966,Z1966⟩,⟨Z2946,Z6917,Z2946,Z2946⟩⟩,⟨⟨Z436,Z4414,Z436,Z436⟩,⟨Z1328,(R Z5085 u124 124),Z1328,Z1328⟩,⟨Z2175,Z6022,Z2175,Z2175⟩,⟨(R (R Z3261 u111 111) u119 119),Z7173,(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4729,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1553,(R Z5286 u109 109),Z1553,Z1553⟩,⟨(R u112 (R Z2504 u111 111) 112),(R Z6346 u64 64),(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R (R (R Z7791 u46 46) u47 47) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z950,(R Z4839 u78 78),Z950,Z950⟩,⟨Z1815,(R Z5508 u91 91),Z1815,Z1815⟩,⟨(R u117 Z2785 117),Z6784,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z301,Z4190,Z301,Z301⟩,⟨Z1150,(R Z4964 u91 91),Z1150,Z1150⟩,⟨Z2004,Z5745,Z2004,Z2004⟩,⟨(R u121 Z2982 121),(R Z6978 u46 46),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z514,Z4513,Z514,Z514⟩,⟨Z1364,Z5129,Z1364,Z1364⟩,⟨Z2219,(R Z6099 u64 64),Z2219,Z2219⟩,⟨Z3357,(R (R Z7245 u47 47) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z710,(R (R Z4748 u78 78) u124 124),Z710,Z710⟩,⟨Z1571,Z5331,Z1571,Z1571⟩,⟨Z2607,Z6466,Z2607,Z2607⟩,⟨Z3680,(R (R Z7485 u46 46) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3988 u78 78),(R (R (R Z7827 u46 46) u47 47) u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4859 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z5541,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2903 120),Z6830,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z340 4),Z4278,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1181 u119 119),Z5000,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z2060,(R (R Z5793 u109 109) u124 124),Z2060,Z2060⟩,⟨Z3060,Z7038,Z3060,Z3060⟩⟩,⟨⟨(R u4 Z557 4),Z4602,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5170 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2264 u48 48),Z6206,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3420,(R Z7328 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z743,(R Z4767 u78 78),Z743,Z743⟩,⟨(R u32 Z1612 32),(R Z5379 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2662 u119 119),(R Z6627 u64 64),(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3722,(R Z7601 u46 46),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4037 u78 78) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R Z4889 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),(R Z5564 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2930 121),(R Z6877 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4363 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1251 57),Z5045,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2102 57),(R Z5867 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3196,Z7120,Z3196,Z3196⟩⟩,⟨⟨Z595,Z4690,Z595,Z595⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z5221 u91 91),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u112 Z2388 112),Z6286,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3501,Z7402,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z819 1),(R Z4787 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1729,(R (R Z5423 u91 91) u109 109),Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R (R (R Z6690 u46 46) u47 47) u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3780,(R (R Z7657 u47 47) u111 111),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R (R Z7724 u47 47) u111 111),(R u65 Z26 65)⟩,⟨Z913,(R (R Z4812 u78 78) u91 91),Z913,Z913⟩,⟨Z1789,(R (R Z5478 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2753,(R Z6760 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z250,Z4134,Z250,Z250⟩,⟨(R Z1124 u94 94),Z4940,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨(R u57 Z2950 57),(R (R Z6929 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z462,Z4469,Z462,Z462⟩,⟨(R Z1336 u94 94),(R (R Z5094 u91 91) u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2182,Z6038,Z2182,Z2182⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7184 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4733 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u32 Z1557 32),(R Z5310 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6390 u47 47) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3619,(R (R Z7458 u47 47) u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R (R Z7800 u47 47) u111 111),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z967 u91 91),(R Z4844 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1825 4),(R Z5524 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2789 117),(R (R Z6790 u47 47) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z316,Z4218,Z316,Z316⟩,⟨Z1155,Z4969,Z1155,Z1155⟩,⟨(R (R Z2024 u111 111) u119 119),Z5759,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u57 Z3002 57),(R Z7005 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z526,(R Z4542 u124 124),Z526,Z526⟩,⟨(R u32 Z1395 32),Z5139,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2235,Z6118,Z2235,Z2235⟩,⟨Z3375,(R Z7264 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z717,(R Z4752 u78 78),Z717,Z717⟩,⟨Z1594,Z5339,Z1594,Z1594⟩,⟨Z2611,Z6498,Z2611,Z2611⟩,⟨Z3689,Z7510,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3996 u78 78),(R (R (R Z7837 u46 46) u47 47) u111 111),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4865 u78 78) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1862 68),(R Z5548 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z6835 u46 46),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4308,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1209,Z5010,Z1209,Z1209⟩,⟨(R u112 Z2065 112),Z5805,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3075 u64 64),Z7059,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4613,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u30 Z1455 30),(R Z5190 u124 124),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u112 Z2273 112),(R (R Z6222 u47 47) u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3428,(R Z7366 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R Z754 u111 111),(R Z4772 u78 78),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5388,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2674,Z6646,Z2674,Z2674⟩,⟨Z3732,(R (R Z7620 u47 47) u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4042 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1065 117),(R (R Z4895 u78 78) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5576,Z1937,Z1937⟩,⟨(R u121 Z2934 121),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4376,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5055 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z5966,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3207 u94 94),(R (R Z7125 u47 47) u111 111),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z606,Z4702,Z606,Z606⟩,⟨(R u30 Z1508 30),Z5226,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u112 Z2492 112),Z6305,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3538,Z7423,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4791 u78 78) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1739,(R Z5430 u91 91),Z1739,Z1739⟩,⟨(R u53 Z2727 53),(R Z6710 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3789,(R (R (R Z7682 u46 46) u47 47) u111 111),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3803,Z7700,(R u1 Z12 1)⟩,⟨Z885,(R Z4798 u78 78),Z885,Z885⟩,⟨Z1752,(R Z5453 u91 91),Z1752,Z1752⟩,⟨(R u53 Z2735 53),Z6732,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4047 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1082,(R Z4903 u78 78),Z1082,Z1082⟩,⟨Z1954,(R Z5585 u124 124),Z1954,Z1954⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4388,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1299 30),Z5074,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2157 u46 46),Z5985,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7149 u47 47) u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,Z4707,Z620,Z620⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5234,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2497 112),Z6326,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3550,(R (R Z7431 u47 47) u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3863,(R (R Z7773 u47 47) u111 111),(R u65 Z31 65)⟩,⟨Z922,(R (R Z4818 u78 78) u109 109),Z922,Z922⟩,⟨Z1799,(R Z5497 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2762 53),Z6770,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4158 u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨Z1976,Z5716,Z1976,Z1976⟩,⟨(R u57 Z2955 57),Z6940,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z482,(R Z4482 u109 109),Z482,Z482⟩,⟨Z1343,(R Z5107 u109 109),Z1343,Z1343⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨Z3337,(R Z7198 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u30 Z664 30),(R Z4739 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u32 Z1562 32),(R Z5317 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,Z6414,Z2560,Z2560⟩,⟨Z3642,(R Z7473 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3886,(R (R (R Z7812 u46 46) u47 47) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z4850 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),Z5532,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2821 53),Z6798,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z329,Z4248,Z329,Z329⟩,⟨Z1161,(R Z4976 u124 124),Z1161,Z1161⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,⟨(R u57 Z3013 57),(R Z7021 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4566,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1413 32),(R Z5149 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2240 u111 111),(R (R Z6158 u47 47) u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3385,Z7296,Z3385,Z3385⟩⟩,⟨⟨Z732,(R Z4758 u78 78),Z732,Z732⟩,⟨(R (R Z1602 u91 91) u96 96),Z5361,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2637,(R Z6529 u64 64),Z2637,Z2637⟩,⟨Z3710,(R Z7574 u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4012 u78 78),(R (R (R Z7847 u47 47) u64 64) u111 111),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z4874 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z5554,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R Z6855 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4334 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),Z5020,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z5826 u109 109),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7073,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4642 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1495 u94 94),(R Z5210 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2313,Z6266,Z2313,Z2313⟩,⟨Z3471,(R Z7384 u46 46),Z3471,Z3471⟩⟩,⟨⟨(R u32 Z761 32),(R Z4778 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u65 Z1692 65),Z5407,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2696,Z6666,Z2696,Z2696⟩,⟨Z3739,Z7637,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7707,(R u1 Z18 1)⟩,⟨Z895,(R (R Z4803 u78 78) u91 91),Z895,Z895⟩,⟨Z1762,(R Z5462 u91 91),Z1762,Z1762⟩,⟨(R u117 Z2741 117),Z6743,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4082,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1103,Z4912,Z1103,Z1103⟩,⟨Z1961,Z5670,Z1961,Z1961⟩,⟨(R u121 Z2943 121),Z6909,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5079,Z1316,Z1316⟩,⟨Z2169,(R Z6014 u46 46),Z2169,Z2169⟩,⟨Z3244,(R (R (R Z7167 u46 46) u47 47) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4723 u124 124),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u30 Z1517 30),Z5267,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 (R Z2501 u111 111) 112),(R (R Z6338 u47 47) u111 111),(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R Z7786 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,(R Z4824 u78 78),Z941,Z941⟩,⟨Z1808,(R Z5502 u91 91),Z1808,Z1808⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6778 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z280 u78 78),Z4182,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1136,(R (R Z4958 u91 91) u109 109),Z1136,Z1136⟩,⟨Z2000,(R Z5730 u109 109),Z2000,Z2000⟩,⟨(R u121 Z2979 121),(R Z6967 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4502 u124 124),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨(R Z2210 u47 47),Z6094,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3352,(R Z7226 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z706,(R (R Z4743 u78 78) u109 109),Z706,Z706⟩,⟨Z1566,(R Z5326 u91 91),Z1566,Z1566⟩,⟨Z2585,(R Z6446 u64 64),Z2585,Z2585⟩,⟨Z3674,(R Z7482 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3982 u78 78),Z7821,(R u4 Z144 4)⟩,⟨(R u4 Z986 4),(R (R Z4856 u78 78) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5537,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2900 120),Z6818,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨(R Z1177 u119 119),Z4992,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z5786 u124 124),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z3037 121),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4586,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5162 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2250,Z6174,Z2250,Z2250⟩,⟨Z3415,(R Z7303 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z737,(R Z4763 u78 78),Z737,Z737⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5373,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2649,(R (R Z6618 u47 47) u111 111),Z2649,Z2649⟩,⟨Z3718,(R Z7584 u46 46),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4026 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4880 u78 78) u109 109) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),(R Z5560 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),(R Z6868 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4359 u91 91) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5033 u109 109) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5837 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7081 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4682 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1499,(R Z5216 u91 91),Z1499,Z1499⟩,⟨(R Z2320 u46 46),(R Z6280 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3495,(R (R (R Z7396 u47 47) u64 64) u111 111),Z3495,Z3495⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4783 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u65 Z1703 65),(R Z5420 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2705 120),Z6682,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3775,Z7641,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R Z7719 u46 46),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4808 u78 78) u91 91),Z905,Z905⟩,⟨Z1782,(R Z5471 u91 91),Z1782,Z1782⟩,⟨(R u117 Z2750 117),Z6749,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z244,Z4122,Z244,Z244⟩,⟨Z1118,Z4936,Z1118,Z1118⟩,⟨Z1968,Z5679,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z6923,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨Z1329,Z5086,Z1329,Z1329⟩,⟨Z2177,(R Z6026 u64 64),Z2177,Z2177⟩,⟨(R (R Z3263 u111 111) u119 119),Z7179,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨(R Z651 u109 109),Z4730,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1554 32),(R Z5290 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6350,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3593,(R Z7443 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R (R Z7793 u46 46) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z956,(R Z4840 u78 78),Z956,Z956⟩,⟨Z1816,Z5521,Z1816,Z1816⟩,⟨(R u117 Z2786 117),Z6787,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z302,Z4198,Z302,Z302⟩,⟨Z1151,(R Z4965 u91 91),Z1151,Z1151⟩,⟨Z2007,(R Z5750 u124 124),Z2007,Z2007⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z515,Z4515,Z515,Z515⟩,⟨Z1365,Z5136,Z1365,Z1365⟩,⟨Z2224,Z6106,Z2224,Z2224⟩,⟨Z3359,(R Z7247 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z711,(R Z4749 u78 78),Z711,Z711⟩,⟨Z1572,(R Z5332 u109 109),Z1572,Z1572⟩,⟨Z2608,Z6470,Z2608,Z2608⟩,⟨Z3683,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3990 u78 78) u91 91),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R (R Z4860 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z5542,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2904 120),Z6831,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4290,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,Z5001,Z1182,Z1182⟩,⟨(R u112 Z2061 112),(R Z5794 u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3072,Z7048,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5171 u109 109),Z1447,Z1447⟩,⟨(R Z2267 u48 48),Z6210,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3422,(R Z7339 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z745,(R Z4768 u78 78),Z745,Z745⟩,⟨(R u32 Z1614 32),Z5380,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2665 u119 119),Z6630,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3725,(R Z7604 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4038 u78 78) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R Z4891 u78 78) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u109 109),(R Z5565 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2931 121),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4364 u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1256,Z5049,Z1256,Z1256⟩,⟨(R u121 Z2112 121),Z5868,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3201,Z7122,Z3201,Z3201⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5223,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2391,Z6294,Z2391,Z2391⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R Z4788 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z5426 u91 91),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3782,(R Z7659 u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R Z7726 u64 64),(R u65 Z27 65)⟩,⟨Z914,(R Z4814 u78 78),Z914,Z914⟩,⟨Z1790,(R Z5479 u91 91),Z1790,Z1790⟩,⟨(R u53 Z2758 53),(R (R Z6761 u47 47) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z251,Z4142,Z251,Z251⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨Z1972,Z5701,Z1972,Z1972⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z464,Z4470,Z464,Z464⟩,⟨(R Z1337 u94 94),(R Z5100 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2183,Z6042,Z2183,Z2183⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7185 u47 47) u111 111),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z657,(R Z4734 u78 78),Z657,Z657⟩,⟨(R u32 Z1558 32),(R Z5311 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6394,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7460 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,Z7803,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4846 u78 78) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1827 4),Z5527,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2817 53),(R Z6792 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z317,(R Z4222 u109 109),Z317,Z317⟩,⟨Z1156,Z4970,Z1156,Z1156⟩,⟨(R Z2026 u119 119),Z5760,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z3003 57),(R (R Z7006 u47 47) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z532,Z4548,Z532,Z532⟩,⟨Z1398,(R Z5140 u109 109),Z1398,Z1398⟩,⟨(R Z2236 u111 111),Z6126,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3376,(R Z7277 u64 64),Z3376,Z3376⟩⟩,⟨⟨Z719,(R (R Z4753 u78 78) u91 91),Z719,Z719⟩,⟨Z1595,Z5353,Z1595,Z1595⟩,⟨Z2613,Z6514,Z2613,Z2613⟩,⟨Z3690,Z7514,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4002 u78 78),(R Z7838 u46 46),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R Z4866 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1863 68),Z5549,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z6837,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4310,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1211,Z5011,Z1211,Z1211⟩,⟨(R u120 Z2066 120),(R Z5808 u124 124),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R Z3077 u64 64),Z7063,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4614,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5192,Z1473,Z1473⟩,⟨(R u112 Z2275 112),Z6226,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3441,(R (R Z7367 u47 47) u111 111),Z3441,Z3441⟩⟩,⟨⟨(R Z755 u111 111),(R Z4773 u78 78),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1623 32),(R (R Z5394 u109 109) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2680,(R Z6650 u64 64),Z2680,Z2680⟩,⟨Z3733,(R (R (R Z7627 u46 46) u47 47) u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4043 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R Z4896 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R Z5578 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2935 121),Z6884,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5056,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3208 u94 94),(R Z7127 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z609,Z4703,Z609,Z609⟩,⟨(R u30 Z1509 30),(R Z5227 u109 109),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 Z2493 112),Z6306,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3539,Z7425,Z3539,Z3539⟩⟩,⟨⟨Z859,(R Z4793 u78 78),Z859,Z859⟩,⟨Z1743,(R Z5444 u91 91),Z1743,Z1743⟩,⟨(R u53 Z2728 53),Z6716,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3791,(R Z7683 u46 46),Z3791,Z3791⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30083 ok30083)
