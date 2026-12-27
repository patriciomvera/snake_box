import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 14227816532) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 8560081973902582349860) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2072813)) (node (node (lf 2885902347) (lf 16912449541) (lf 2885902347) (lf 2885902347)) (node (lf 105015240155303) (lf 1022413883576811558) (lf 105015240155303) (lf 105015240155303)) (lf 1728595) (lf 2023635)) (node (node (lf 12013723795) (lf 927828391100006430) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 7305793436785970806798) (lf 3825639465) (lf 3825639465)) (lf 9076798001593970114710) (lf 141304358756543)) (node (node (lf 52228882915343) (lf 1144013269855109172) (lf 52228882915343) (lf 52228882915343)) (node (lf 117111747289283) (lf 14765293604) (lf 117111747289283) (lf 117111747289283)) (lf 107598678076773038304280644) (lf 3244337))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 16912449626) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 936852087726800934) (lf 121509793800333) (lf 121509793800333)) (lf 1958119)) (node (node (lf 112711552835723) (lf 3892756508) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 140752723837016) (lf 1450033) (lf 1450033)) (lf 12544308434414017740820) (lf 16980549861)) (node (node (lf 954862087049461892) (lf 139648580960286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138551150149804) (lf 990882087907393556) (lf 138551150149804) (lf 138551150149804)) (lf 12765696388194831515674) (lf 3514795)) (node (node (lf 855771350710796430) (lf 14362001462) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 118759067680816) (lf 127008023060679) (lf 127008023060679)) (lf 135805324288167) (lf 3408193))) (node (node (node (lf 122887) (lf 1105948) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 1022424877485293588) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300615) (lf 8191327247407931654200) (lf 114912858300615) (lf 114912858300615)) (lf 15906709713)) (node (node (lf 96217938911371) (lf 13825064988) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691405347) (lf 127552744914956) (lf 3691405347) (lf 3691405347)) (lf 8117540287063797563540) (lf 139654554501334)) (node (node (lf 3825410071) (lf 11677384750) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 17181098006) (lf 34638576148527) (lf 34638576148527)) (lf 69825498701903) (lf 3326223)) (node (node (lf 88255274378863047984037892) (lf 6443188282) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 14899707998) (lf 5973286981) (lf 5973286981)) (lf 909421) (lf 3391829))) (node (node (node (lf 1646727) (lf 1089590) (lf 1646727) (lf 1646727)) (node (lf 8707655931444491223180) (lf 15235268670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 1153030369411907652) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 958547)) (node (node (lf 11879456911) (lf 6641602572536254922782) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025301) (lf 96766553096206) (lf 134702591025301) (lf 134702591025301)) (lf 122610110881943) (lf 141304224522429)) (node (node (lf 50031738724379) (lf 138550143057966) (lf 50031738724379) (lf 50031738724379)) (node (lf 21475344440) (lf 104463939911706) (lf 21475344440) (lf 21475344440)) (lf 122609909481630) (lf 3195173)) (node (node (lf 88859811120682653817520134) (lf 116562057658446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 118760544075846) (lf 1663051) (lf 1663051)) (lf 1958115) (lf 3490139)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 11879653543) (lf 139652204838996) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301387) (lf 8560118002699601379364) (lf 121510062301387) (lf 121510062301387)) (lf 15906676941)) (node (node (lf 13624254603) (lf 918821190502694940) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 1022421580829409328) (lf 131403519221903) (lf 131403519221903)) (lf 6107586627) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 963857187716382750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 1153040261392826382) (lf 12416614568) (lf 12416614568)) (lf 12691760790363645214744) (lf 9445881521099734106334)) (node (node (lf 52231030431767) (lf 116553870164022) (lf 52231030431767) (lf 52231030431767)) (node (lf 125908377247941) (lf 101166210285606) (lf 125908377247941) (lf 125908377247941)) (lf 128108474179749) (lf 3473719))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 16912449632) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 8560118009296671146032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114718439)) (node (node (lf 7527046280383705464964) (lf 6442893340) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526761) (lf 6051198665889813790732) (lf 97318524526761) (lf 97318524526761)) (lf 117112149942421) (lf 16443547829)) (node (node (lf 84022336846697872777953286) (lf 11543167020) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 138551150149804) (lf 120958896734228) (lf 138551150149804) (lf 138551150149804)) (lf 14832795852) (lf 3211529)) (node (node (lf 999903581552427150) (lf 15301640246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 127008023109831) (lf 104465953177656) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266394310) (lf 3342661))) (node (node (node (lf 1171591) (lf 11543085063) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 15234940950) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858267791) (lf 882809993186279486) (lf 114912858267791) (lf 114912858267791)) (lf 17248886993)) (node (node (lf 7600770206283894702214) (lf 1144031961552699420) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482805) (lf 990883186882166796) (lf 1482805) (lf 1482805)) (lf 9003002018649834291348) (lf 1007675)) (node (node (lf 5973155865) (lf 1144009971319914542) (lf 5973155865) (lf 5973155865)) (node (lf 69823216705567) (lf 846777895082197014) (lf 69823216705567) (lf 69823216705567)) (lf 69825364451415) (lf 3277077)) (node (node (lf 99517413531813) (lf 786490) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 108864402407486) (lf 7047159881) (lf 7047159881)) (lf 909411) (lf 3408215))) (node (node (node (lf 1646725) (lf 14228168788) (lf 1646725) (lf 1646725)) (node (lf 1433647) (lf 15235416144) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1153040265016705092) (lf 1712209) (lf 1712209)) (lf 974899)) (node (node (lf 936845489248256140) (lf 783713200473751582) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9002857885867424759956) (lf 118756785979406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122609976631495) (lf 9445872513900345131196)) (node (node (lf 86871821664394) (lf 963869282075623476) (lf 86871821664394) (lf 86871821664394)) (node (lf 13356277955) (lf 122056126218266) (lf 13356277955) (lf 13356277955)) (lf 1585320401457315920) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 9371909873022863589454) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107521091) (lf 14765654096) (lf 6107521091) (lf 6107521091)) (lf 1859787) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 14362083414) (lf 12416524453) (lf 12416524453)) (node (lf 121509793849485) (lf 1153049058962374692) (lf 121509793849485) (lf 121509793849485)) (lf 15906480301)) (node (node (lf 11476885643) (lf 94561624227868) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 1022425979412856888) (lf 105015105872015) (lf 105015105872015)) (lf 14295916691) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 1026907583170691102) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115739) (lf 12617678868) (lf 34638576115739) (lf 34638576115739)) (lf 119311374647496) (lf 9408965512754617893054)) (node (node (lf 122606218076311) (lf 1026932871938015286) (lf 122606218076311) (lf 122606218076311)) (node (lf 8412670172895966150788) (lf 14765309990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8707908163813707907236) (lf 3359035))) (node (node (node (lf 106501) (lf 3506559) (lf 106501) (lf 106501)) (node (lf 11745452171) (lf 138553901154406) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 999920075367235632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718383)) (node (node (lf 25840603766799) (lf 139646432886812) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 101164465455116) (lf 11879702673) (lf 11879702673)) (lf 134704738771141) (lf 8523800663)) (node (node (lf 118208171532435) (lf 8412679162496524402732) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228341791) (lf 96767089967126) (lf 4228341791) (lf 4228341791)) (lf 1826911) (lf 3326217)) (node (node (lf 12013838499) (lf 13690830906) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 127555697705016) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908841) (lf 3260743))) (node (node (node (lf 139271) (lf 1026916381478387758) (lf 139271) (lf 139271)) (node (lf 130304812916909) (lf 1022439171270885398) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609439695047) (lf 140750240579646) (lf 122609439695047) (lf 122609439695047)) (lf 1153052362330144976)) (node (node (lf 1187857) (lf 138546787336220) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 990899679556829196) (lf 101716973740181) (lf 101716973740181)) (lf 48934106488855) (lf 1711436586065756268)) (node (node (lf 12416393365) (lf 963865983809404974) (lf 12416393365) (lf 12416393365)) (node (lf 12819218590) (lf 1153025968278323222) (lf 12819218590) (lf 12819218590)) (lf 69825364451359) (lf 3227927)) (node (node (lf 8412490009117514285188) (lf 17046683706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012103) (lf 122058542137406) (lf 15638012103) (lf 15638012103)) (lf 811051) (lf 3178841))) (node (node (node (lf 1384601) (lf 1089626) (lf 1384601) (lf 1384601)) (node (lf 34637770711055) (lf 15235530846) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396576851988690042896) (lf 8560262142076933308496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 111830139851395718072385586)) (node (node (lf 1812127763) (lf 1026907583170396190) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930791) (lf 7305649321597894688782) (lf 34638441930791) (lf 34638441930791)) (lf 122609976533143) (lf 14093884496544902529118)) (node (node (lf 86871821664394) (lf 963869282344288308) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 936852086921494554) (lf 14161633475) (lf 14161633475)) (lf 827491) (lf 3309863)) (node (node (lf 1384489) (lf 13825212494) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 14899970142) (lf 13893198019) (lf 13893198019)) (lf 9224444023323630321834) (lf 3424613)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 139652339056726) (lf 15637881001) (lf 15637881001)) (node (lf 130306960662733) (lf 846777896155938854) (lf 130306960662733) (lf 130306960662733)) (lf 7449927727)) (node (node (lf 42334217805837) (lf 1135001672419213340) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 1022435875957178438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1744981) (lf 8389566517)) (node (node (lf 117110136283283) (lf 1144001175227203614) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104749883086422042) (lf 14765162516) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 119311240331416) (lf 3195139)) (node (node (lf 105014031999119) (lf 14227767350) (lf 105014031999119) (lf 105014031999119)) (node (lf 98530627489893313900199942) (lf 12617908272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108203214782563847118798918) (lf 3506491))) (node (node (node (lf 1155205) (lf 125351036682247) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292772) (lf 140752723214348) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784527) (lf 140750106329144) (lf 52232238784527) (lf 52232238784527)) (lf 17248936145)) (node (node (lf 81605370651179753903570950) (lf 112156226453532) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1466419) (lf 114358605185036) (lf 1466419) (lf 1466419)) (lf 121510330671253) (lf 7986667575)) (node (node (lf 963857191877664902) (lf 125355869110316) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341879) (lf 114359276273686) (lf 8523341879) (lf 8523341879)) (lf 53332690034719) (lf 3162383)) (node (node (lf 8338730055520019054755) (lf 117653784674362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 13289095238) (lf 5436416071) (lf 5436416071)) (lf 15638257893) (lf 3490125))) (node (node (node (lf 79791760605869320014184452) (lf 98964972716084) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 15235153968) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439662223) (lf 140752388063326) (lf 122609439662223) (lf 122609439662223)) (lf 1153052362061512880)) (node (node (lf 3288473613) (lf 15301640220) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 6124994650483552600078) (lf 103916265447589) (lf 103916265447589)) (lf 122610110882003) (lf 141304224719069)) (node (node (lf 1269787) (lf 1144009971320176686) (lf 1269787) (lf 1269787)) (node (lf 139650795946142) (lf 1153035863883120662) (lf 139650795946142) (lf 139650795946142)) (lf 122609976598687) (lf 3277083)) (node (node (lf 1368103) (lf 13690994764) (lf 1368103) (lf 1368103)) (node (lf 14564335817) (lf 118760409858116) (lf 14564335817) (lf 14564335817)) (lf 1941731) (lf 3359067))) (node (node (node (lf 1138699) (lf 15301910628) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 1022413883442593828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14027448465) (lf 2007251)) (node (node (lf 10403094675) (lf 10603675678) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 7674638246268285353998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8191327264458147414166) (lf 115457101795695841518534718)) (node (node (lf 17044242358287) (lf 98962489688116) (lf 17044242358287) (lf 17044242358287)) (node (lf 55531042086981) (lf 101166076067876) (lf 55531042086981) (lf 55531042086981)) (lf 1859779) (lf 3359023)) (node (node (lf 7046766631) (lf 138552290541646) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 6789149506826970382372) (lf 44535388921869) (lf 44535388921869)) (lf 8389501005) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 7046832169) (lf 14227865684) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 1153018272636338212) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1941709)) (node (node (lf 9597722763) (lf 16912523388) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1022421580158320678) (lf 97318524477583) (lf 97318524477583)) (lf 5839167571) (lf 2023603)) (node (node (lf 14161207443) (lf 113260301500446) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 1153029266276384782) (lf 3825639449) (lf 3825639449)) (lf 1777753) (lf 140204310388959)) (node (node (lf 52231030431771) (lf 126455917625396) (lf 52231030431771) (lf 52231030431771)) (node (lf 125907840311491) (lf 127554355527716) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076773038304280612) (lf 3309873))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 3154468899) (lf 17046683738) (lf 3154468899) (lf 3154468899)) (node (lf 130305886822541) (lf 8191210143922015158310) (lf 130305886822541) (lf 130305886822541)) (lf 2089199)) (node (node (lf 112711552868493) (lf 113254932594716) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719405) (lf 17181728988) (lf 3288719405) (lf 3288719405)) (lf 119311307530389) (lf 16980549845)) (node (node (lf 954862087250813060) (lf 783720897055146028) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16912982196) (lf 846777894947979284) (lf 16912982196) (lf 16912982196)) (lf 104576584825607806998102042) (lf 3547567)) (node (node (lf 999886538786652302) (lf 1135024762163740726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 118211393151171) (lf 14765391920) (lf 118211393151171) (lf 118211393151171)) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 188423) (lf 10604290078) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 1130511268542185492) (lf 103915460059301) (lf 103915460059301)) (node (lf 122609573945547) (lf 999920075904106552) (lf 122609573945547) (lf 122609573945547)) (lf 17248919761)) (node (node (lf 113810124955787) (lf 1144027563506122780) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170915) (lf 17181016076) (lf 12148170915) (lf 12148170915)) (lf 9003002018649834406036) (lf 1024123)) (node (node (lf 5972893719) (lf 918829986595946542) (lf 5972893719) (lf 5972893719)) (node (lf 34638576148511) (lf 1153011674626949142) (lf 34638576148511) (lf 34638576148511)) (lf 53332689936415) (lf 3178773)) (node (node (lf 88255274414891845003001860) (lf 125351037190202) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 15570796648) (lf 7047028805) (lf 7047028805)) (lf 893027) (lf 3424597))) (node (node (node (lf 1187973) (lf 1089594) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486540) (lf 16845881406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297806) (lf 7969930296323065118788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 958515)) (node (node (lf 14026940559) (lf 94568603549726) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 12617629710) (lf 103915996881045) (lf 103915996881045)) (lf 135804250415303) (lf 139104664395965)) (node (node (lf 50029859659787) (lf 139649654702126) (lf 50029859659787) (lf 50029859659787)) (node (lf 21475344432) (lf 114359544709146) (lf 21475344432) (lf 21475344432)) (lf 139652943757470) (lf 3227941)) (node (node (lf 96218610196643) (lf 963883575995449422) (lf 96218610196643) (lf 96218610196643)) (node (lf 5302231115) (lf 14765572166) (lf 5302231115) (lf 5302231115)) (lf 2056431) (lf 3539291)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 117654187360342) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 855787294299766820) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 10403045515) (lf 1035914782559158300) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904807) (lf 1044959919931719728) (lf 105015105904807) (lf 105015105904807)) (lf 6107586579) (lf 1859795)) (node (node (lf 1220629) (lf 117658348077086) (lf 1220629) (lf 1220629)) (node (lf 12416614552) (lf 82473304375316) (lf 12416614552) (lf 12416614552)) (lf 12691792317210438467608) (lf 9445881521099734106302)) (node (node (lf 52231030431759) (lf 475190) (lf 52231030431759) (lf 52231030431759)) (node (lf 7822338331541218279556) (lf 12617826342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 134705543946405) (lf 3522871))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 17046683744) (lf 11611234467) (lf 11611234467)) (node (lf 8707800064226900869260) (lf 855787295105073200) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 918828891447050372) (lf 126450682740764) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524526737) (lf 84671790792716) (lf 97318524526737) (lf 97318524526737)) (lf 121510599237829) (lf 16443416757)) (node (node (lf 84023517438318590189256710) (lf 11543199788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564735) (lf 140750106034196) (lf 1564735) (lf 1564735)) (lf 16913244372) (lf 3227913)) (node (node (lf 2617548835) (lf 15435874358) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 118759604551736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076870068535266394278) (lf 3162439))) (node (node (node (lf 1237127) (lf 95666437537838) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1022421579084578838) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606508239) (lf 120959031279678) (lf 131406606508239) (lf 131406606508239)) (lf 17248886961)) (node (node (lf 7600842263877932630150) (lf 6443188252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 846777894411108364) (lf 31339638464533) (lf 31339638464533)) (lf 1761367) (lf 2072827)) (node (node (lf 10268893333) (lf 112161863598126) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672815) (lf 855787293360242710) (lf 69823216672815) (lf 69823216672815)) (lf 52232909938719) (lf 3293461)) (node (node (lf 125906229469349) (lf 15301640250) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512069) (lf 114361960628286) (lf 13490512069) (lf 13490512069)) (lf 909387) (lf 3424599))) (node (node (node (lf 1253521) (lf 1035945571099918422) (lf 1253521) (lf 1253521)) (node (lf 34637904994343) (lf 15235481688) (lf 34637904994343) (lf 34637904994343)) (node (lf 53331750412365) (lf 999920076709412932) (lf 53331750412365) (lf 53331750412365)) (lf 811091)) (node (node (lf 1204243) (lf 810734797969588254) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 14765113358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122609976631447) (lf 9445872513899808129212)) (node (node (lf 10604470418) (lf 12080070708) (lf 10604470418) (lf 10604470418)) (node (lf 13624713411) (lf 17181130778) (lf 13624713411) (lf 13624713411)) (lf 1585320401457315920) (lf 3211559)) (node (node (lf 1035920284480454790) (lf 113256140849230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 17181573200) (lf 13893214411) (lf 13893214411)) (lf 1859755) (lf 3440993)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1144031961552781398) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301381) (lf 6789194543922755797030) (lf 121510062301381) (lf 121510062301381)) (lf 1957999)) (node (node (lf 13624369291) (lf 94561892663324) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 17181925564) (lf 131404458745999) (lf 131404458745999)) (lf 14430134467) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 10603937822) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 104463537258516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 977398781112287384) (lf 17249067261)) (node (node (lf 105014032031887) (lf 13690830902) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172896167501956) (lf 127554489745446) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9003074083391570215076) (lf 3391803))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 783720904639398026) (lf 139653412798566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 855787295641944120) (lf 1695823) (lf 1695823)) (lf 16040714415)) (node (node (lf 43433863553039) (lf 112155286781980) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 12617613324) (lf 11879686313) (lf 11879686313)) (lf 119311307415701) (lf 8523800631)) (node (node (lf 711652314142883974) (lf 117659287601196) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341883) (lf 101165136543766) (lf 8523341883) (lf 8523341883)) (lf 53332690034775) (lf 3178765)) (node (node (lf 11476983971) (lf 13825065018) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 17181376568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273498665) (lf 3342663))) (node (node (node (lf 335889) (lf 11678031918) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 15234973722) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 972885284268736580) (lf 113813078204559) (lf 113813078204559)) (lf 1153052362330144944)) (node (node (lf 1140973581) (lf 139646433181724) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 990900779068473356) (lf 103915996995749) (lf 103915996995749)) (lf 52232641372183) (lf 208915598884980)) (node (node (lf 14563877013) (lf 117659421818926) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 1153029266813255702) (lf 17047216302) (lf 17047216302)) (lf 69825364418639) (lf 3277079)) (node (node (lf 8412526037914533249156) (lf 116561923440716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399365) (lf 127556100358206) (lf 14027399365) (lf 14027399365)) (lf 614443) (lf 3211609))) (node (node (node (lf 1646745) (lf 737287) (lf 1646745) (lf 1646745)) (node (lf 91276186993368266130636814) (lf 15571116136) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027448525) (lf 1153040265822011472) (lf 14027448525) (lf 14027448525)) (lf 2023669)) (node (node (lf 3422773267) (lf 10603642910) (lf 3422773267) (lf 3422773267)) (node (lf 34638441930775) (lf 990882087504740366) (lf 34638441930775) (lf 34638441930775)) (lf 135804653068439) (lf 14093884496544902529086)) (node (node (lf 15944730714125) (lf 963869282746941492) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 120958896783386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 843875) (lf 3375405)) (node (node (lf 2751782949) (lf 1144027563506270286) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 15571058792) (lf 13893197963) (lf 13893197963)) (lf 8389501029) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123428) (lf 786522) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510062301325) (lf 7231952430489609371686) (lf 121510062301325) (lf 121510062301325)) (lf 8523735119)) (node (node (lf 80999653353768227677749252) (lf 1144008871808172060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 1022439174492110918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 48933972254741) (lf 7852564565)) (node (node (lf 117110136316053) (lf 125354929586206) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 122055723565076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12765696389844703002698) (lf 3260675)) (node (node (lf 122606218043535) (lf 1144030862041055286) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217785703672605851654) (lf 104465416306736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 108203214782563847118798886) (lf 3522875))) (node (node (node (lf 1220741) (lf 229381) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292748) (lf 15234875406) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104501263) (lf 8191210153817619808312) (lf 52232104501263) (lf 52232104501263)) (lf 17248936113)) (node (node (lf 81605370723237347941498886) (lf 13690830876) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691421747) (lf 118756651761676) (lf 3691421747) (lf 3691421747)) (lf 134705007206549) (lf 17114783975)) (node (node (lf 963857191810515078) (lf 126455380754476) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 118757322850326) (lf 4228243487) (lf 4228243487)) (lf 53332690001999) (lf 3211535)) (node (node (lf 1351717) (lf 117654187327546) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 13960183888) (lf 5973286983) (lf 5973286983)) (lf 15638257865) (lf 3457359))) (node (node (node (lf 1187975) (lf 12080685108) (lf 1187975) (lf 1187975)) (node (lf 130304812884109) (lf 15235219512) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 8191246185913173721150) (lf 131405532684431) (lf 131405532684431)) (lf 1153051262549885104)) (node (node (lf 5435957261) (lf 15435874332) (lf 5435957261) (lf 5435957261)) (node (lf 103916265447573) (lf 7305586271203111387150) (lf 103916265447573) (lf 103916265447573)) (lf 119311441748167) (lf 141304224719037)) (node (node (lf 32437673631771) (lf 11677728814) (lf 32437673631771) (lf 32437673631771)) (node (lf 139650795946142) (lf 96767358402586) (lf 139650795946142) (lf 139650795946142)) (lf 140202699579551) (lf 3490077)) (node (node (lf 56628540203047) (lf 126457528238156) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 14765555780) (lf 15638077641) (lf 15638077641)) (lf 2056429) (lf 3391835))) (node (node (node (lf 1006739467) (lf 15301640199) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 1022418281489170468) (lf 97318524510375) (lf 97318524510375)) (lf 14027432137) (lf 2007219)) (node (node (lf 12013707411) (lf 1144001175226892318) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 855787292823371790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9076798002144061571222) (lf 141304358953183)) (node (node (lf 34636696870935) (lf 12080332852) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926090784102505085681668) (lf 12617809956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1859747) (lf 3408175)) (node (node (lf 3288670245) (lf 139651802185806) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 8560036937906308562980) (lf 44535388872717) (lf 44535388872717)) (lf 8389500973) (lf 3539303))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 125358553464916) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 7231952429390097743908) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1941677)) (node (node (lf 10403029131) (lf 16912449543) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155279) (lf 1044959919260631078) (lf 105015240155279) (lf 105015240155279)) (lf 6107603027) (lf 2056419)) (node (node (lf 12013756563) (lf 9371873817837565493278) (lf 12013756563) (lf 12013756563)) (node (lf 11511025036863824265240) (lf 990900779202691086) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 53332287348821) (lf 140204310257855)) (node (node (lf 34636696838159) (lf 138550545711156) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377182403) (lf 17181212708) (lf 125908377182403) (lf 125908377182403)) (lf 107598678076771388835266596) (lf 3408183))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 15301640288) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 1153025969352065062) (lf 130306960629901) (lf 130306960629901)) (lf 1958095)) (node (node (lf 774698310208405636) (lf 117653515976732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703017) (lf 78074720927756) (lf 3288703017) (lf 3288703017)) (lf 121510330785989) (lf 16980549813)) (node (node (lf 1237015) (lf 7895990184446622285868) (lf 1237015) (lf 1237015)) (node (lf 16912982188) (lf 855787293226024980) (lf 16912982188) (lf 16912982188)) (lf 139103053717709) (lf 3383707)) (node (node (lf 999903581552459926) (lf 737334) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127007486173379) (lf 17181311024) (lf 127007486173379) (lf 127007486173379)) (lf 131407143297191) (lf 3547567))) (node (node (node (lf 319495) (lf 10604306462) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1022425976996937748) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1044956072177893432) (lf 114912858300559) (lf 114912858300559)) (lf 17248919729)) (node (node (lf 113811198828687) (lf 14227767324) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 7231862344203410636812) (lf 12148170899) (lf 12148170899)) (lf 9002984002601856041108) (lf 1040507)) (node (node (lf 3825410069) (lf 963865983540740142) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705591) (lf 846767999477399574) (lf 69823216705591) (lf 69823216705591)) (lf 69825498701855) (lf 3195157)) (node (node (lf 99517413499043) (lf 737338) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 2097340) (lf 5973352521) (lf 5973352521)) (lf 893003) (lf 3490133))) (node (node (node (lf 1253509) (lf 13691297868) (lf 1253509) (lf 1253509)) (node (lf 8707709974640019669132) (lf 15235317828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125265038) (lf 8560226106682844512324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 974947)) (node (node (lf 11879456909) (lf 9297933719155262193694) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 104463134605326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311441649815) (lf 139104127525053)) (node (node (lf 50031738740763) (lf 98959939256372) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 118757591285786) (lf 1597507) (lf 1597507)) (lf 139652943691934) (lf 3309861)) (node (node (lf 127005338427555) (lf 963883576398102606) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 17181491270) (lf 6107537483) (lf 6107537483)) (lf 1958091) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 14362034262) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849541) (lf 140750106165284) (lf 121509793849541) (lf 121509793849541)) (lf 16980484301)) (node (node (lf 11476787339) (lf 10603446300) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 140752723509296) (lf 96218744414351) (lf 96218744414351)) (lf 14430150867) (lf 1859763)) (node (node (lf 46731190509587) (lf 9371909846634584522782) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416516248) (lf 84672327663636) (lf 12416516248) (lf 12416516248)) (lf 119311441764553) (lf 9445881521099733975230)) (node (node (lf 10551960982613777367054) (lf 139646432919606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 104464745218086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041039229124) (lf 3277113))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 11611234443) (lf 138553766936676) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 936852088397889584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 918828891648401540) (lf 442396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702701) (lf 91268860657676) (lf 11879702701) (lf 11879702701)) (lf 134705007239381) (lf 2023543)) (node (node (lf 84023517546404981246148614) (lf 112161729380396) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341815) (lf 84672461881366) (lf 4228341815) (lf 4228341815)) (lf 16913244364) (lf 3260681)) (node (node (lf 11208532131) (lf 16912449590) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 14765457464) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8781695141208057757862) (lf 3211591))) (node (node (node (lf 1368199) (lf 95666437570606) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1022425977131155478) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945487) (lf 999903583498125374) (lf 122609573945487) (lf 122609573945487)) (lf 15638077617)) (node (node (lf 7600842271574581174406) (lf 126450683035676) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447603) (lf 855787292689154060) (lf 103916265447603) (lf 103916265447603)) (lf 52232775721031) (lf 2089211)) (node (node (lf 12416393367) (lf 113261375242286) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672799) (lf 936852086653059094) (lf 69823216672799) (lf 69823216672799)) (lf 69825364451407) (lf 3162391)) (node (node (lf 125906229502117) (lf 15435874362) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 118760007204926) (lf 14027399367) (lf 14027399367)) (lf 909355) (lf 3490135))) (node (node (node (lf 1384593) (lf 14362386518) (lf 1384593) (lf 1384593)) (node (lf 26941189316623) (lf 1859804) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 990910678565584966) (lf 53331750412361) (lf 53331750412361)) (lf 811059)) (node (node (lf 1543675923) (lf 98966650126366) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 122055320911886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 9335178535360133824700)) (node (node (lf 10604470410) (lf 113261777895476) (lf 10604470410) (lf 10604470410)) (node (lf 13624729795) (lf 846777895350632474) (lf 13624729795) (lf 13624729795)) (lf 193520556818520) (lf 3227943)) (node (node (lf 1035923583082487942) (lf 13825163342) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13758980291) (lf 14765719640) (lf 13758980291) (lf 13758980291)) (lf 2056363) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 125358687682646) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 846773498109362214) (lf 130306155323589) (lf 130306155323589)) (lf 8523735143)) (node (node (lf 7453250302387237781643) (lf 954857684640038940) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 1022425980218163268) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14430134419) (lf 8389566565)) (node (node (lf 83418980732527781374738436) (lf 1144001175227154462) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909018) (lf 114359142055956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 119311374647448) (lf 17249059068)) (node (node (lf 122606218076303) (lf 963883575726948406) (lf 122606218076303) (lf 122606218076303)) (node (lf 1630279) (lf 17181229094) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3440955))) (node (node (node (lf 303109) (lf 95666437472284) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 52232238784583) (lf 936852088934760504) (lf 52232238784583) (lf 52232238784583)) (lf 17248936169)) (node (node (lf 43433863667727) (lf 475164) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 104463000387596) (lf 11879686289) (lf 11879686289)) (lf 134704738771093) (lf 7986798679)) (node (node (lf 7895918115861830975622) (lf 11543461932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 12617695254) (lf 4228309039) (lf 4228309039)) (lf 53332690034767) (lf 3195149)) (node (node (lf 12013854883) (lf 14227767354) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 12752224318) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3375437))) (node (node (node (lf 598041) (lf 98964972421172) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 15235055652) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439694991) (lf 1044942878306795588) (lf 122609439694991) (lf 122609439694991)) (lf 1071986469257216176)) (node (node (lf 3288473615) (lf 786460) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 1044956069225103372) (lf 103915996995733) (lf 103915996995733)) (lf 103367511432038939215151174) (lf 208915598884972)) (node (node (lf 14564139161) (lf 9371909855430677545006) (lf 14564139161) (lf 14564139161)) (node (lf 17047216286) (lf 990900779739562006) (lf 17047216286) (lf 17047216286)) (lf 69825364353055) (lf 3293463)) (node (node (lf 8412526040113556504708) (lf 117661435084876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270277) (lf 17181425726) (lf 14564270277) (lf 14564270277)) (lf 109412288176133264657432618) (lf 3227993))) (node (node (node (lf 1646761) (lf 1089632) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 2097379) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 1044956073788506192) (lf 114912858316945) (lf 114912858316945)) (lf 2056437)) (node (node (lf 5570256915) (lf 1144001175226859550) (lf 5570256915) (lf 5570256915)) (node (lf 31339772698647) (lf 846767998940528654) (lf 31339772698647) (lf 31339772698647)) (lf 135804116066455) (lf 14093884496544902398014)) (node (node (lf 156132597514252) (lf 117659824472116) (lf 156132597514252) (lf 156132597514252)) (node (lf 1613893) (lf 91270471270436) (lf 1613893) (lf 1613893)) (lf 1876195) (lf 3391789)) (node (node (lf 3288670247) (lf 125358150811726) (lf 3288670247) (lf 3288670247)) (node (lf 927853687049044106) (lf 2097372) (lf 927853687049044106) (lf 927853687049044106)) (lf 7315693645) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139646433230938) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8560118003799113007142) (lf 130306155323533) (lf 130306155323533)) (lf 8523735087)) (node (node (lf 81000833945388945089052676) (lf 11677319196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 1044959921408114758) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12544308436063486623812) (lf 7852564533)) (node (node (lf 810731505810817156) (lf 126454441230366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100905971885) (lf 17181081620) (lf 139100905971885) (lf 139100905971885)) (lf 12765696389844703002650) (lf 3326211)) (node (node (lf 122608365592727) (lf 117653784674358) (lf 122608365592727) (lf 122608365592727)) (node (lf 98531217821735768226848774) (lf 108863462883376) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 108203214782563297027211302) (lf 3350935))) (node (node (node (lf 1351813) (lf 1089564) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 1022421578547707918) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1153025970560024632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040730801)) (node (node (lf 81605370723245044590043142) (lf 113255738097692) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959857203) (lf 14765096972) (lf 3959857203) (lf 3959857203)) (lf 134704470204565) (lf 17114783959)) (node (node (lf 1253401) (lf 138550008840236) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 14765178902) (lf 8523341871) (lf 8523341871)) (lf 69825498701911) (lf 3244303)) (node (node (lf 55528894341157) (lf 14362001466) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 14497054808) (lf 7047028807) (lf 7047028807)) (lf 15638257833) (lf 3178833))) (node (node (node (lf 1253511) (lf 8925954102) (lf 1253511) (lf 1253511)) (node (lf 6936768500368374268044) (lf 1859772) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131406606491791) (lf 990910678028714046) (lf 131406606491791) (lf 131406606491791)) (lf 974965)) (node (node (lf 5436219409) (lf 16912449564) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 1153003977508569102) (lf 101716973625493) (lf 101716973625493)) (lf 122610110881991) (lf 141304224653533)) (node (node (lf 50029859676187) (lf 125356003328046) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228325425) (lf 101165404979226) (lf 4228325425) (lf 4228325425)) (lf 140202699514015) (lf 3522845)) (node (node (lf 88858040197222780681601030) (lf 138552156323916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 17181474884) (lf 15638143177) (lf 15638143177)) (lf 1941707) (lf 3440987))) (node (node (node (lf 1812045835) (lf 15435874309) (lf 1812045835) (lf 1812045835)) (node (lf 105015240155307) (lf 1022425978070679588) (lf 105015240155307) (lf 105015240155307)) (lf 14027432081) (lf 2056439)) (node (node (lf 14161191059) (lf 112160789856286) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 936852086116188174) (lf 1515577) (lf 1515577)) (lf 9076770979996205891734) (lf 141304358953151)) (node (node (lf 52228882915351) (lf 1144013269855060020) (lf 52228882915351) (lf 52228882915351)) (node (lf 97926681079912863791333380) (lf 104464611000356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876069) (lf 3457327)) (node (node (lf 3825541157) (lf 117661971955796) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 1153012775078117412) (lf 59928820162573) (lf 59928820162573)) (lf 7315497005) (lf 3309929))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 138552693194836) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 990893084097576996) (lf 114912724082885) (lf 114912724082885)) (lf 16980484325)) (node (node (lf 11476770955) (lf 17046741118) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 1022418282294476848) (lf 131404458762415) (lf 131404458762415)) (lf 6107619411) (lf 2056403)) (node (node (lf 14161240211) (lf 116558836432926) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 8560181040999756775438) (lf 101716906541208) (lf 101716906541208)) (lf 53332287332377) (lf 140203773386943)) (node (node (lf 52228882882575) (lf 139650057355316) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 96768163708966) (lf 117111747322053) (lf 117111747322053)) (lf 134705812644037) (lf 3424567))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 15435874400) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898132676) (lf 1153043561538371622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958063)) (node (node (lf 918813498284261508) (lf 6040240156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 5534689831825006821388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 121510330785941) (lf 16443547861)) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 138551150149804) (lf 936852086518841364) (lf 138551150149804) (lf 138551150149804)) (lf 138553297895628) (lf 3178761)) (node (node (lf 999903581552459918) (lf 786486) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023044291) (lf 12617973816) (lf 127008023044291) (lf 127008023044291)) (lf 135805189808295) (lf 3195205))) (node (node (node (lf 581639) (lf 11543814188) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 140752723279892) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609573945543) (lf 140752253812792) (lf 122609573945543) (lf 122609573945543)) (lf 15906513073)) (node (node (lf 6420178585566483398790) (lf 14362001436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 98968060313746) (lf 990882087370522636) (lf 98968060313746) (lf 98968060313746)) (lf 9003002017000365523092) (lf 1007707)) (node (node (lf 5972893717) (lf 11677417518) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705583) (lf 6789194535126662774806) (lf 69823216705583) (lf 69823216705583)) (lf 52232909938767) (lf 3227925)) (node (node (lf 125906229436579) (lf 139646433181754) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 107764890763326) (lf 7047094345) (lf 7047094345)) (lf 892971) (lf 3359063))) (node (node (node (lf 1384581) (lf 13825515598) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488437388) (lf 15235334214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 8560262135479863541828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974931)) (node (node (lf 14026940557) (lf 783713200205316126) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 114358739402766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 135804250415255) (lf 9445872513900345131228)) (node (node (lf 85231410240267290920763402) (lf 12080037940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 14765211674) (lf 4765294659) (lf 4765294659)) (lf 53332690018385) (lf 3326245)) (node (node (lf 783718705347707014) (lf 117661569302606) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107553867) (lf 118761215164496) (lf 6107553867) (lf 6107553867)) (lf 1958059) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1144031961552732246) (lf 11879653541) (lf 11879653541)) (node (lf 112713566560397) (lf 1044956070835716132) (lf 112713566560397) (lf 112713566560397)) (lf 16980484269)) (node (node (lf 13624270987) (lf 1144001175226662940) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 1022421581366280248) (lf 105015105904783) (lf 105015105904783)) (lf 14295916739) (lf 1728691)) (node (node (lf 46731190542357) (lf 86867861782558) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716906541208) (lf 101165002326036) (lf 101716906541208) (lf 101716906541208)) (lf 119311441764505) (lf 9445881521099197104318)) (node (node (lf 105014032031895) (lf 963882476215304246) (lf 105014032031895) (lf 105014032031895)) (node (lf 8412670170696942895236) (lf 118758396592166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074085041039229092) (lf 3309881))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452195) (lf 139653278580836) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 1153025970023153712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718415)) (node (node (lf 1171471) (lf 138546787041308) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 96766418878476) (lf 11879702697) (lf 11879702697)) (lf 121510599237781) (lf 8523800679)) (node (node (lf 118208171548823) (lf 116559775957036) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 91269531746326) (lf 4228341807) (lf 4228341807)) (lf 138553297895628) (lf 3293449)) (node (node (lf 11476967587) (lf 17046683702) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 122058139484216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9076870067985174806694) (lf 3227975))) (node (node (node (lf 1630343) (lf 95666437832750) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 1022435872735952918) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1044939579771912254) (lf 131405666967695) (lf 131405666967695)) (lf 17248690353)) (node (node (lf 7600842271574514024582) (lf 737308) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 101716973740197) (lf 936852085981970444) (lf 101716973740197) (lf 101716973740197)) (lf 52232775720983) (lf 1711436586065756268)) (node (node (lf 14563877015) (lf 116559910174766) (lf 14563877015) (lf 14563877015)) (node (lf 140200551768223) (lf 8191210135125922136086) (lf 140200551768223) (lf 140200551768223)) (lf 52232909873183) (lf 3211543)) (node (node (lf 6641602578041397330052) (lf 16912449594) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 14765506622) (lf 14564270279) (lf 14564270279)) (lf 811083) (lf 3539287))) (node (node (node (lf 1646737) (lf 737285) (lf 1646737) (lf 1646737)) (node (lf 34637904994319) (lf 2056412) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 1153040265150922822) (lf 53331750412305) (lf 53331750412305)) (lf 679987)) (node (node (lf 1812111379) (lf 86865311350814) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 17181032462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804653068487) (lf 2089087)) (node (node (lf 10403070090) (lf 116560312827956) (lf 10403070090) (lf 10403070090)) (node (lf 14161600707) (lf 855787293628678170) (lf 14161600707) (lf 14161600707)) (lf 193520556818512) (lf 3260711)) (node (node (lf 1035923583015338118) (lf 1144027563506221134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 17181638744) (lf 13758980235) (lf 13758980235)) (lf 1663147) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 138552827412566) (lf 15637815465) (lf 15637815465)) (node (lf 114912724033677) (lf 8560081975002093977638) (lf 114912724033677) (lf 114912724033677)) (lf 7449927759)) (node (node (lf 1155085) (lf 11543085084) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 140752723673156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963886882651390098) (lf 8389566549)) (node (node (lf 83418980840614172431630340) (lf 10603986974) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 118757188632596) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 119311374549144) (lf 3162371)) (node (node (lf 122608365592731) (lf 13825065014) (lf 122608365592731) (lf 122608365592731)) (node (lf 56630687948871) (lf 101166881374256) (lf 56630687948871) (lf 56630687948871)) (lf 57731273252903) (lf 3473723))) (node (node (node (lf 565253) (lf 117656670355484) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 15234859020) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 120958897029176) (lf 44535523106831) (lf 44535523106831)) (lf 16040927441)) (node (node (lf 81604190059559036492267526) (lf 139646432919580) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 797232803100295312) (lf 108861046964236) (lf 797232803100295312) (lf 797232803100295312)) (lf 134705007206597) (lf 7986798647)) (node (node (lf 963853893275631750) (lf 11543511084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309023) (lf 104463671476246) (lf 4228309023) (lf 4228309023)) (lf 69825498701915) (lf 3244301)) (node (node (lf 12013887651) (lf 1144030862041055290) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 13154877508) (lf 4899528773) (lf 4899528773)) (lf 1621353597059530792) (lf 3457357))) (node (node (node (lf 598057) (lf 98964972453940) (lf 598057) (lf 598057)) (node (lf 130304812884133) (lf 15235072038) (lf 130304812884133) (lf 130304812884133)) (node (lf 131406606491847) (lf 122060556173406) (lf 131406606491847) (lf 131406606491847)) (lf 1153052362329948336)) (node (node (lf 5435957263) (lf 139646433230876) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 82472901722126) (lf 99517816152213) (lf 99517816152213)) (lf 103367511432038939215151126) (lf 1711436586065756268)) (node (node (lf 972878684850667668) (lf 11677679662) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 139650795946142) (lf 1153030366324899862) (lf 139650795946142) (lf 139650795946142)) (lf 140202699579599) (lf 3326231)) (node (node (lf 8412526040113757855876) (lf 13690945612) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012101) (lf 114362363281476) (lf 15638012101) (lf 15638012101)) (lf 1958125) (lf 3277145))) (node (node (node (lf 7379454317793767374980) (lf 1106016) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 2097403) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448521) (lf 1044956074325377112) (lf 14027448521) (lf 14027448521)) (lf 2007267)) (node (node (lf 10134659219) (lf 1026907583170428958) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 846773496498749454) (lf 34638307581975) (lf 34638307581975)) (lf 9076798002144061571270) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 9371909858729212428340) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 96768029491236) (lf 55531042054213) (lf 55531042054213)) (lf 1892579) (lf 3457325)) (node (node (lf 3825541159) (lf 126457662455886) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 17181687902) (lf 1679437) (lf 1679437)) (lf 7315693613) (lf 3408231)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 15435874394) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 855787294433984550) (lf 130306960629957) (lf 130306960629957)) (lf 7449731119)) (node (node (lf 81000834017446539126980612) (lf 12080021532) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 1022439175700070488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12544308436063486623764) (lf 7852433461)) (node (node (lf 954846693886673028) (lf 138549069316126) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685050028) (lf 7231862348601457147924) (lf 12685050028) (lf 12685050028)) (lf 12765696389844702937114) (lf 3416479)) (node (node (lf 122608365592719) (lf 1035945568885194806) (lf 122608365592719) (lf 122608365592719)) (node (lf 118211393167559) (lf 114361021104176) (lf 118211393167559) (lf 118211393167559)) (lf 135805324288199) (lf 3375425))) (node (node (node (lf 1613957) (lf 229383) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 15234924564) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364644899552838074382) (lf 990910677626060856) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17248919785)) (node (node (lf 113810124972175) (lf 113256140750876) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959873587) (lf 122055186694156) (lf 3959873587) (lf 3959873587)) (lf 9003002018649834406084) (lf 16577781975)) (node (node (lf 1677910037) (lf 139649520484396) (lf 1677910037) (lf 1677910037)) (node (lf 8523341855) (lf 122055857782806) (lf 8523341855) (lf 8523341855)) (lf 53332690001951) (lf 3260687)) (node (node (lf 88253503491431971867082756) (lf 1144031961552699450) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1802428) (lf 5436416069) (lf 5436416069)) (lf 1049465172316979368) (lf 3244369))) (node (node (node (lf 1384583) (lf 8926216246) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486564) (lf 2056380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297862) (lf 7674737355146901635140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958563)) (node (node (lf 9731956877) (lf 17046683676) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 84671925010446) (lf 134702591025317) (lf 134702591025317)) (lf 135804653084887) (lf 141304224653501)) (node (node (lf 50029725442067) (lf 126455514972206) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926021652528) (lf 12617728026) (lf 175926021652528) (lf 175926021652528)) (lf 139652943757518) (lf 3522847)) (node (node (lf 88859811084653856798556166) (lf 139651667968076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 114362497499206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941675) (lf 3473755))) (node (node (node (lf 1812062219) (lf 15436128358) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 140752723410980) (lf 97318524510351) (lf 97318524510351)) (lf 941365585509941392) (lf 2023651)) (node (node (lf 10403111059) (lf 927828390697353246) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 1153025967741452302) (lf 3825655861) (lf 3825655861)) (lf 9076798002144061472918) (lf 141304358887647)) (node (node (lf 34636696870927) (lf 12080382004) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681115943860034904068) (lf 107763145932836) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 57731139018789) (lf 3178801)) (node (node (lf 7046766629) (lf 9371909876321398472788) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 6789194542823244169252) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1941733) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p26251 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e26a0c3e71909320651f8a3717f305cc52947799a821de23fdcc8106c11e2e19a82bb05fe15c430c86b703b62fe417c85b10f16166c3d287fa9b2708946a746d38d861b4a646c2251919364611f85f099eb2c74561817316d5313e3108652904f1b4467a88269893312462747bb900a1eea624c57f1891363e2a486f09b1b2acc0b98b5e8daf1b5c3c84d8b89b61a426c4c8331a2d1e263c48d829b0f08846a74d85807200f4156822904c1360e15d82ff05f136062f386569aff1df43cb4cb5996a19c260dc6230e152fe601e803f17f230742bf8c1a9afb18842d54d7b8ab634e26bcccad0f3d1fce40287f29aef1b3414283569aeb1b3414283528e57204439580589ad335a402c4d6d80b235b40df4a138fe2204c40f47d18fa21d3640a874c9013207440486708fa71f4c3a2c8170e89282e076812a93d3282c29985350a6e27a2505ca0b13e6151c5094a0b8a9215344f2455393d6154c5054d73941e14ec4f749e38a7a15044f14d718d9a0d526b7c14f02651e1e40987869017204c40586708fab20443ea4739902a1ce239ac8170e6935b63b087289ad70b6c1914d698e5620443df476390221d8a3f0c15500ed05b63588549090e14743f087ef0f3220c418b85cd0df105ae0b6802302d5359e12783249acb0ab46b1c627053532f664286971979358618b8d5d0a4513260fd81be8983130433c84c89abf17ec36a4c998d8e0afc0b28c990a3a35763cd87a50fc5356e36686bb0c521c2a6acc6c9068a32fa655c56f0fb332ac3ec42278442089c0df47cb90261f2a6abc7a50f351e263c487f9900a1fe267cc6c9068a33e26aac6c9057e0d0c1894827904e1e44379c6c50de619a41894d538fd215b26a8ccad1031353e364832d19f132ee364833102ca320c18a85d31975353624385330a35352e36481650a72147a641c3311905352640e87e899fb15cc67e4d478d5e18543784d4581c203222ccc3970b31341e3f68d069a87189c2f84d4190521e7a69fc47308c134f61f584268e5b1cb402c4d3b87ba01da3c7c7e50f1d135e24384d68ee7168c2df47258e4a1dca67dc6030ca1200667d86f08bab20042ea4d398c461c2269bc627052d34d635e87088e3f1c7c40d4cfb8d8e209c41587250e3e20643ed8cfb0b8a1b52699c3eb1a6303142314d2f90521f62683c6c70a3e14742e58d069a5b1b845fb46f78d8a1bda695c61b0ded34a6311870e9a4f206c40e87a0997f1acc37a47ed8d86209c41587250e3e20643ed8cbe8e431c843f64d258c0217c2691c6a30985145628284d68a23144403985149a43123c248802e89ff085c15b44f989fe1a0427c4d1f8c3a1b14359834b0de53476312845e9a3718942f84d1987e60fc40174d178d8a1abc30a86f28b3b15cc2ce4d158aee18ac1d486bf0b5d344e389870a9a2315dc2bd81e88fff175413a87ff103a1dea687c7210fc11b3e2a686c51a1a1b3c40c87250fb2209c64d4d0d8a9a0f9c30d86c50cba19843788ca90a35342e40e87da9a130fbc1f6802e995332a43ed4d078cce1bc2682c5790af600ba3dbc8050f6d340e36286f29a0315d435086070b1d33fe67a882686170c2c2ea4cfd872e167267dc6c70a3619843694cf9857e0c4a3dac48309a91bc636286f08803146c20087d910521ed267bc7d919eb20a440c477d900a1df2679c77d100a20ba678c1e70c5a07aa396c8030e5933be1b483ac85df00f410381ad03a50b96172867b05dd33b602682090502079a052c039049e029207ec0fd01f61a42675c627015a02943018089046217c226cc4d909be1a425f0cbdf17c20ee45f34bdf87760f145ef4ce98076054403b45a58aee16942f84ce7835a0742672c04f06da0fac1d54ce397920ef45e94ce18412081c12f4cdf94ce0ee45344cdd99b633741d883af088e0da42134cdd87960f342134cdb88a231e2669c15507ba334a66cc62b19af0fac2f84b7583ea07ec5ba4cd599aa2e4c0f98b8299ab07e40ff8b74815300e412c841d0151334e026820b00ed334607c811c999f0d44318835489d313bc2748690999b1c041aa4ccb809e0f4403b4cc98aee1b3435d8690998f00e40524761902e1d82662c207009a06b40f54cc38502013410481ec800b002c002800100b20e6439387ab902a1eaa36bc72510321b5a660c6c30f221e64392872110321f8465fc51d0a3e198465ec5c50dad32ee337852099731b2c30386a10dd132de65b86d710321c943c88807062617443384cb78b86171c3388313196b202c4098794996703dc0904cb18906141426a4caf8c66119a656c8290f2132ae41487e699531c7c4154ca788d60f8c2004ca5874600ba651c46b0add32861518362993f069414281a28b1b15d42c64c9d8ea2204439e423983760a8411c4c9b8d8a186c1f386f10cce146a3d1c83306c61c8e39187a29933059418d4c97839a32562ba83890b25324e36286f50dee19742e086d099170c543318c8a991f1514362815b191e1c9440c86d30cba198c37a8315192320ac3c9c81d0f25323e3628791104e0c5433486f4991b0af4189456988d615a2645c3170b8e1b42644c6c50fb21f6c392871f103220ac36785c10de1321e2ea882b061720743ff4309861601c41844c858d8e121428d4c838d8e059418b4c818f3e31fe414882698fb1a8c3764c7b813205d263cc36d0765) (q (ReplayFast.packedGroup 6 0x163a715c1db04e938a635f85aa9c4f15cc35b880a9c4b1fb437a4c978d4e325a711c6990da51cbe39788189c4301d403885188a2b120c28a4e1f8bde098a26bc1270d72141426b4e1d857e0c5270dc14f027138661f585609c2f082c0f64c31854630c270ac48d0985384e1c084be9c2305ac5b44e0f84ae17c2706c7450e4d382e0e68e098c16164a703c06b0a3136de34b8db719ee3212702c221062d323e1a48c8e9c071b4c40d856c9ad335a423840cf811a033a700c087198d205e0e2825e8eb7121440b41758eb605d26fec3a908bd322635d86290e11205e34b88171912146c4158dfc9bff31fc28d8dfd8b961bc26fdcd0f0a3933fe67f86d09bf306c40e74df786d20eaa6fac6d11be7354418a4df1891a12fa6f7c395024a13f26f6cbeb17ca10dc5774deb841a079a6f4c8230da1379e0da81e69bcb342c28d4de386f61e7402c4de18c0e1a843734ddf903a11826eecbef17ca13445a04ddb9a1e1cc26e0c6071b81372e1bc8dca9bb3022c0634dd784220c326eac1550a2d374e0aa85189aa7141440b8d529ba30a6c14e822f03d5373e0a8811c9b9b03f408e4c9b8bea326a6e5ccbf190937262fd86d0902f342c38f88169b8f04b46e2c74d0e39370e353858c9b831a842c64dbf8c1a1b9a6dec3e50ff91f663ec856c9b7712743e287f49b7314a43734db78bf21b426dac6090d4e0e242c64db399ee1b426d3c0e3019935ee3178d349ac3183429286e69abf137428b4d4d87ca146a689c525071d33ae10781d699bb0f9c28d4cbf893a32f63e187dc99370de42c04c998c5e1c22646c0e10199322e1b483ae990b0f946424a0b8d923582200c6c7080120a63618cb6903b01246d94343868632620b6c6c902d9205e3618cbc902b00e467548138d86322a2ccc6b50b3120460278cdc901f153464d480d8812369a403c6c9191920160218a0a90071b346bd4227806a089a3fec6c71a99132601a84c88fe31b0c6af47ef8d9a344a3e3c6c5197d0c5e36483168b0315c42c041138066044a0e0c0350381070e01a81c2837f00d40df437d806e0df21bdc03706f5027e018809e813700c404d409d80620272096c043025904ae021812a8253010c09441178066045a05bc041016d02ee02080ba8173010405c40bd808202f20efc04503bd078602281e083bb01140ee437f806e0dfa08ac03302290e6e023839a8733011c1cc439d808e0e7237ac6c50de91dd640e87748f8320743e0472f90521cba3d8c8290f8d1c6e401871a8edf200c3b7473f90061cfa3d7c8030f611db6408876c8ea320443a8474790221d1a3d2c8110f5d1d7e3d2875e8ebb1e943ae47cd8fde1f323e2c7ef0f891ee63f787b88eb71fbc3ad45d5900a17523e1c8130f851ea640987f08f3b1e743d447b38f3a1eca3f2c7e50ff91e0e3f287828ee31f943b847658fca1d9238cc8170e311e9e40b87a68e2f205438b4769902a1da2338c80f0ce11cc640686708e5f201c33840598e620162394c72f00b11c9e39480588e3b1c9c02c40118e3a004238dc71b00211c6638c80108fb715441a48165062a19bc36283170ba619a42e686f9105620743ed85229a571b1469543138d920c4a18dc6c906350c56364831486331b2418c46d58d861b5237cc6c50df1147e363851e8a471b1c291451b8d8e146a28ec6c70a39148636385208b0715c42c145858ae216126d1c04f1b45110602784409b4301246d048278c0a209a6b7c04b1add306e3668c1a9a8b01246a24d7d8aee35f26ccc4731b3135263018d489acb08a46b24d298d9a34a269cc6cd1a7134d63668d3499e3013467840a581ca029263ec6cb18f933be0278cee99b7013c66d4ce7840e339a668c03b19a102a607380a883cf01340f341e9809a07a20f5c04d03d507be02681ee875f013c1d743b3809e0eca1d6c04f07590eae02783aa8763013c1d84c79809e31e2386c6cd0e191c2e366870a8e1f1b3438747098d9a1c22388c6cd0e2107b602681ec83a300f40e840ab807202aa053c039014d06e62bd81b886e715e41b941218076048208fc03b023d047601d811c8197012406540cf8092033a2d7c5770b5d32ce01d8cb2826b012c09a4137809604da09dc04b027504e60258138819b012406640c78092031a064c049019102b601c80ac8267012c09941238076048a2c7c5750b1d16b62bb85ac8b5715dc2d545a98aee16a20e7c03d039d075e01e81d683a700f40e941d5807a07521c6c03f07190e2e01f838a872300fc1c8438f807e0e3a1c9c03f072516462ba85908b2715d42c946ed8d961bb2375c6cb0dd51ba636586e88dcf1b2c3734da5809236926c2c6051b0934460268d108e2f1c5c0084db3818e02346d8c08f0be10dbe1d7857906de1a426d7c691021236aa6d6c493092a00ba6d5c5eb0bd202546824da98056008c1fa4da7888611fa6d2c0e3088a3682220c4411b470db41d64da1811e032221ec3e308d610f2413c2b5104d367e5ed857f1701367624684c49b37055418344658c4a11926ccc62507d6118a6cbcbc915ca10dc5e54d9596ce2cf40bc8aea9b13006c00e81689a9318942398656904f189423c86568f371e6c3d28d888daf1b0c36b459b8ae6186435b859a9037352440d459b83b6166a3c8c6c3104d1c963928790981b1a542f986d18d861b423bbc8050eed2cae6068b2b0596) (ReplayFast.packedGroup 6 0x19ec2c781e700ba019403882290462073c162802e8b1706cc5e88ba9166e2984531869103ce162c3548229051a2df457281a9059608dc0c388e09d330f0c1df8ea117a53a4e74c8e931d433a345e54e93876a0ee41df8e9317913a661da8bd319c60f0c749c3a307162f1a746c64917a93a2603d80ba9cff12bc08f4e7b80d6145a31bc3b514c2298c23f86030be218dc31083ad19c5161e2558bce8963161c258838e8f43020c06f80c88de71e843cf879318fe1bca336c6c90cca17543cb882f0de51996332866d1cf3340c739cc91062538960438ced81ce029a652cdad1d2613dc0988ca49863083c0e94a439a3239ca3bcc5371c490dbe39e875102550d66019803714850bf6312847307d639e423182fd0d9a0d4c062835485fb189423983eb1cf2118c30183590be20a3c22f8ced0caa0bf4618877906de0c22618c6fd06a51de631284730c060fac73c845f08c633b432a821906b217c40468e95009e39ec749822b0c4a11cc30183eb1cf2118c1ac85f105fa0a3c3bc83530e262734518893b135612de3f88d511b0d0bf6312847307d639e4231860306b217c422f8ced0caa0f4410c804f1cf60ea41d2859f0b7212dc06f8ce905fa30c42134d758a6e2542618c08d051e037c1a987130612331c295822b12631aac69084c485fb023406f8ce9012e180c73d8421071e0bf438a8c7d048e331a17ec28f011a087419582fd0e260c2435584c3090234841158931127a28b44b085f71d1924c661889311d1217ec6ba82a3128239fc4ae493192a624cc4988e8d854635d2744c939125239fe34a8e6b8d720afc4144d75847639ac1af4c31928e27244e289bd125614cc61846698cd20c4a25bc28f011a10ac216838f094a12dc3488309059e0b341618267046533b6312847307d639e4231845f06b2180c325821501c239f46ba85f104563a2467686fd0b563a326bac62508e60fac73c8d7508c539e623986250c0639e432a870106b20fac74486cb0e2939e61f5860308e6189410c8e9908c20f4473f847307d6189474c846107a2013c10c870106b2180c73d83a50b721c543658e810be239e421684270dda021c1c78ea31d413a9606a8b9e9d47054416d830e9d43130c690822f06a53a7e03f80b89d37035c5704e7987d6189430183590e2a1b2c2f8847308c20f4410c8525071e39e42154e8b8ea204a2741c033006e00d458f4e79861a0d4c035822910290d661f584730c4a15dc2ba868b0cfe0d6410c85bf07a2118422f819f1d350d6633f86850aee15ec239860307d639ec312865506b239e402480e1050a067c061819908be3a4c74583529cf3189423986030caa0d642bb82150cfe0fac73c846086b30d6474183eb199a118a74ec15105d93a0e33f86850aee0fac22c80e1050a3a0c0638c8b010610aa1acc3eb08c2117c142870106b13a6e38082191d2a13f42b1477988e60fac312877908c2117c74cc19f199935de07082851aee207274bc07300ea0c3273fce7f0b7d3a3e0368e8e9d2301b4035830e9d17180c23986250dfa0c241b78e8d0ca90dbe645804f04320f442df86a906dd1de6027859507d6180c23986251d16195410c83d10b7e15d473f84631d221b3438986fd0be20c24354877919160dbe1b782cf0b251de674a804f0ef213ea74ac14d06191de6046828f043a02bc1f58e7b06560bf4240848d1b5a08ac74b877912c225044a38e95129d3a5e49e892b125e24a474ac2bf0d2e1adc41447798c320a8c13b877906bd3a4623986250c063a2c32a859507a2086474885be9d2736b427d4e9187d639fc2318575061a01ac0a68e911d2a19f47494e9589f61a1c749c5f1051e0d4a748c3090d52322c1d7842b0b26009c0e68cc69cff0fac38087150d420c247488c8b0d82164c1678e7e9d2315641aa4e8b842a3a2c747c06b06193a2e32585950c0611cc3128e8b1d1b08541f586cd0e021bf423182851cfa3a0c645842b0482020c2f880c71cf339e4742c0730619322e1e58c8a9d07085402783eb1cf60e8c1cf8077029a13ec33c868f0d1612347418e85071e10aa745c2150b2a0fac30184730c4a1c54365830d00e63a2433f8e7906a93a262f8827d06a53a1e12581d09d0b13a42f88463048239f2741c04f0aea163c27485f10d2206bc231808d1b593a0636c86a30d420e3c2134e7f8d96013c1b78c8b0db2109a73ec28501c20ada498c5f30bf624c273dc03f007210aa73cc5790d160ebc2ac8463033213ea73bc153024539d628281110906127a089c1130e8a1d3a739c62b0be139c604581689cdf037c0564e6d82f22b92735c7750f4139a615d8e268f6314143d885149ccf14142b645858bea1612732c2bd06291f5e39687d70a11398e3f5856c9cc317e436a4e5f81fe04d23d8c56d0f621f9a72ec6670b96146a409c1650662204a72dc60f0dd1396635586909ca31f8c6878d571062394272bc06b023d395631586bf075216a2729c34d0f8d39461a486f706371bd42e686690635393e30e86f69c9b1a5c3694e4b8d4a1ba2724c22904c5391e114829a9c8b08a42f84e4382ca0c62720c4850a3916161bc85849c7f07341764e3d89d211826f7c18d1bde0f9c30f843e9c7734642f84dfd8c5637f271cc6a90b1938de2e7851a9c6b16c42cd4e338f821f22718c083005d05b60b0816c9c5f052c0994e2d839a))) (q (q (ReplayFast.packedGroup 6 0x1bc28b848d0a313e461b5838c9f1f011c1b38de29f1b08642df4f8b820e05ba7c4c087011217c272fc4e11cbd3c261038f089f0f10dc05c4f8582f23a7a7b4c0331ed10e6e1b38597073537660c98dd89e6f181479b4e5f829e397a7c1c0df198d3e0624685009eff111422785f08f5b0edc1b3839906f61e9c3d64d7b8c5e1c4222dc32f100d114e2ab8d7a883b0c7420e428988a6116c2f8427f84fe0a242f8476589a204aa09ac14f09c204d20dfc1ab0ee21d940df82a303b9368622a8da09efb1b8438a4f7b804e032a73fc1531cfd3de610c82110b1d10be301842e9eef023413f80ca9eeb00dc1e0872c9ee701fc05b4f7184be099407280a69edf022c6824f6d8bd6099461882629ed712bc7b24f698e5a1d2408a4f6781be020c0634c318aea15ec6184bd382a62f4a689cd1307193d960a580f7023d3d8e2bb85751d0b086474285be9ec3106c0534f2d9e5a297274ec3091d3a0c326b6c1ab1ad93d7e25c842107212906019803714813d7600d805b014d3c8616e8f209eb70544545c21506192a1604180ca95032a0454581f515092a0610181f915013cce1e78f329eb329ac538856714d13d5e0398075061d3d564628a0102c226d27a9c0f902413d46069872c9e1f052c7874435886a35a2790c5750af63c827a7c57f14c93d360658f4b86a606827a4c047008629327a3c0a7004604727a2c67f0d1615dc2bc84fd09f6111c1d64f4387ba16fa7a0c0bf08c53cfe2bb857b03d53cf63708a6c9e7715d42bd821303a52a861098260952f2a5c24d8aa09e7314cc243851c9e6f0ad432b4f358aea15e4255838e8fcb1f943944f338aee15e426e83ae8f131adc19a859b03b61e22798c4131e5f0f4c1c64f2d94da3cae3708a749e530bd45244f2792f60bfc4d24f1d80763c721bfc1510245016602c879d06fd3c96415879306293c8e073847e8ed31da438e4f218422074a2a9c6ef13d2154a54fca5b14aa0b2c51f4a9b855a0d4a528ca9b153e13445284f1f855a194a183c219060d3c7607c80851a093c6e2578e769e331f8c6ab83149e2f0f9c28f4f158e2634e2789c32d134d38b61968d871af335e41b149c18d5238b24ddc5490a6e26ea4dcc9b90a7a27023b9c3d10ee53c460da82c685df0bbc784860b8c1616322c5c14f0b153c3e07b811c8ee708343b9487b8afe21ea27ac369071d13b627684f50d213c3610581ea9e1703dc0a581369e1306b40e74d618d463582783c0e5198d30561388c149e0b16bc6f585a89e07164c109858c9e031844132464782a6334231ec6470c7a17c277fc3eb08e637f277ec7131dbd3bee2bb86bf0cb5396626284210985196e2468e588cb3196c2eb86588b3315cc2cc4ef98da233dc66e4ef78052079a77ac14d02713bce1d486bf09ed363e3588d8e9de3149463e4cd98aee3362777c3750b013bb66ab88331a0532563538c949dd71c4c3744ee9858a03f41764ee78a7215b2772cd030b9a0c4a771c107092d3b8635f85a89dbf188c69a4edd8fe61f7a76dc3d707253b661eb838c9daf337476acd0f10461b52769c7130dcd0d7e6bc835e99731c4c65c4ed184420c4a767c14d04320c3264bc611192d3b361c083729d970e24304859305c6131a764c1cd0c16097a763c48d0a2d3b161338263038a08b40174d758a7a35d2761c389098d38b63058e2c9d831a5c3684ebf826e040e08181010d213af604180df198e029c3d080c71d770fac3198e8c8e831ecc3a04eb59d6a1c7275cc49b01da045a218c5d70bca10aa214c4310bba10a2212c425082217c269dc2191a753ade2cb81de9d6b1d343b4812903ba05dc13480c69d6700c406d871c9d6300a4012816e9a77007c00b81551a753abe2df85930bfe16fa66bc6a90b25168e1e885a30c06335c1d647578f661d5a756c36706f53aae31487109d531ca43c182a69d4f0cf44c6c32f066a2632750c07500e2145a006c129001a077274cc6730d02130a749c631069e1c3a497c92f0a0a24ca746c6111c89338e0aa830c97a712bc28c4bc78bba17bc12f441d8c1e1a94376440b881610742f84b7d83fa00d402181410e59298e22480ca91d70414470c08502dd1cee08286908c8303b408a46378362074a1dac4e50a2d015e10381e680ab2f3c74c8bc700ae2f3402a83b5095614622c5c4e5026d161e35386410b2515f607c811e89b703bc0b9811480ab01545e68057878a2f2c1e4805683870214053405580aa070c5e583bf178e161c28841c38386015428841e185ea06ac0f044b180f602e404e84158e6a1cea0e1ce8d17a60f0c2c38bc680af3a345e9405580d60ed428780551d2611fc5e583b9077e2f245e383690715015674c8bc700aa2f2c2098bce80ab01541f58e99178e143c0a98b1302aa2ea40a78b3700ba019403883b514c2298c1dc83c717922f4c26d84e309ba0da41d48bd109620e3c30186910b1218946cc8b7d0be2023416581b7005e04141628b61034a07ac0be8b8d05ea23aa02ace99178e143c265814f166e054c58980ed02aa2ea402a8057076a10545e583b9078e2f245e9836919de0e3c2d1857d0b122e345be82f503560b2c09681c30eca1d5220ace99178e143c0a98b1302aa053c0358071076a101c20a8417156a3a3467184db09c613741b48cef071e18dc31085ab036623842c581e704f62e6a470c1b300e2) (ReplayFast.packedGroup 6 0x42be35e84f6a15b14d46a050ab8c623d5e1a787109b9712146e54dd39eae374a854c05b005d429e5598bbb07f62eda11cc2390b1d42960fd8ea8938316e44e050a384960b92063c3eb0c4a180c22f8d9909ea031c21550a19f061182063c0a10146031a84fc21f054608ea7d3cf89015516367d3858c99ef33dc6064cb78d860cb415f86b9196d20a615f8697090620a284ec16502b6234a1bec57f06f9426e0b98abca13335446e4509785b20c8a84ac61f0ba920a635c8828a12705848315073995a34bc242816120e542466568d2f1975423e026804f0b5d42362f782608edf07743b78752a11701d40f450898a9e3502843c0c508c942161ae8bce8227044c094505382ca414a841c0fd024142066ae8e64a0ff3e54175507d8d920afc6c386b919690c5e1978225062d41ee6848426a0f30cb470e4731893a1f1439850779d1e205283ace8f014d41ce29090718ba60c5a837c73b02dd41b60b08914a0d7049428050698b622702810c2c32041419e31486bb0b55419670e89aca0c712141f38520a04308ac810506187d610b271fc6a91c7d417e35f8d7c8f0b15cc3c2423b813217f411d505d80e201ac15b4cd78bfe335a82dc215056d41661b583f4a0af2d745d7817d166541560a8857ca0a712142a783e70a4541464c282ff1359108e20784230be11e160ed8784a09f0f94290504d9f12029a825c7391ff9412607280ac8b6b0f1c2da5047930e0bfc4d7504581ce3f226efc5e70bd617bc6ef50439e0a17941b95041809601240d4503f80d6032a81ec371092d351614b8d45053d40ee78485a10b1d40e6015838aa06f1b1c2428808a06b17142905033861a0baa818c0710416047c1754f038b263c0c0e7502f8c0618941f58d9908be3e0c27a842a9a6318cc6984de5867e154437a4d8f9b1e121c2a48de5105526de04280aa9337181432b48178456205a4c4c98906660cb44cd4989936e0ce44c440bf817e1192816c6b318fe32b468185cd1a9d40ae1508658a05317cc34a8582a04f00f4033803b00ca0c3417250259d3a0b9a811c02f009e4042810c1c50371407e30087ef0ce61ba280ec225181a35446a7501b8da2206465683330d66353c2e68cfea01720642e6900aa03308a430285f0a02f15440b286f70dea17342e5866714153fc61e883aa99ff33fc6814ed1857a3b427bac3bb1ee9290e2bb8a42994b15646524c878d8a321a0dfc1fd037d04560a381149f1f0edc7c7478f82821e3a76bc5351dad3a063068e8088030f942004eed8d663bb27c2c3c91fe126ee0bc8f84937326ec4dc4e2f81ee38ba765c6a91d9519962e486649aa714cc6a94dcb8d36372a809c2bf202540463149010825b050c09647d381ae1f4a1cdc3c307351d960a187648963034c2584eb982863ae275bc1f91d6d394e2a28e529f7b053c7de44bd842612f22c4c2130b113f1e1f78fc6926304644984f6d8bb23db22ccc6170b313a260698e889d0f083c7434ea581ae3a9274dc0dd1d35201609f880490071af440147ef8c461fba7c1c0831f053dde0708f76a02b010457744f5879613d2542c0df15093cd61ea8f349d571aec7554e0b8d52382a778c60d1de137de1e58df688830f342204cef879633ba673c03d19cd3bb61a28eed19f1404e11083450625404635d8f04990f15cc6438d16835b0b140d6500f865e0d7c22d4e49855a3922806cd57104a1b4a805ccad062540260b0851e9c970c7472550078a9a147a802c33302c23bb418b5003890e282a800c5c10b8e39e27ffc41b0cad1f8610a87e09f7b139c09b478590121e1417c42e182a2048c1708f9487170e2c7de838e9ffb0f1406e871c9ff7039c056458787b6161c7c64fb3879a111c1d844bd87ae3eca254c4a9097a1a42096c4d101e204b27bac037008e050c7fc81851eea1cf43a980b7000e1d927fcc04302861caa71cc1cf1c7207420e0c1f90afe06ac0e04ff781c2032c7bb8db09feb08342d085be9fe718cc23045898b12074a7f8c20502921caa7f7c6050ca93fb60728fc89fd7039c20d81c29fd30a3c2f84fe78bae179c12f4fe581c6032a048c093012217c27f1c09307e906b6161802e80af06b402b4fe1889a3f7e071847e9fbb18941f58fdb8c0617c27ecc5f907ca0ffa7ebc6bd18353f5616182c51a313f4e13f8fd181c220727e7c3e307fd3ed61e683ac9f0b3e140788fb49cf71ce43a680b9000e04a214ec06f1cf50a5614e85e705293f3641986f69f9715e42ba838e9f9302146634fc7814208b404a4fc58c4216a2320c13f0c813f0e2ff858e9f8317fc2c8478f860a1e3c09445b58fca16d239dc1070e753efe03d8fbe992b182464a4fbf81a602727dec6090b1d3eee12285f09f7306ac0ee4f878816029a7b0c037077e1cb23e9c07f1f0d045608a87d30a110c1e0738f6084cf0554183425d84ba177c1334fb787ba14621dac14f076924c6011801d002a00a44984fb5993a04a27d9c5890b7d3ec62ff858c9f5f008c663407d82e601f27d6c3d7071d3eae1e883ae9f530f7428b460b839e182c0e94fa786d20f2c1c5451387aa144a03ec07d01393e9635e85571af51e3e3c787549f4701ec06980b89f4303fc09b4f9f8106037c0534f9d87b2145a7cdc015003a01da7ccc1b1058d3e5e009801b00ed3e5607e811e85bf0b7c16786909cbf064472f4f9380d6)) (q (ReplayFast.packedGroup 6 0x1aac5039065110a220434984a1144116de29b8a2889430f9424285f506f21b142b88de9190a372c3ef87dd0fe61edc2ea87c31936100c1ff8615094207fc1e380db028e16da832c6a50d56281c51084850ba6273c46e8161066614843f18d5720c90bee33c86730f2e1e543fc87870b3a0bec1ca906a996b1b1415f8cb519f1424e1a289a49dbb0d144d34e278666262a635c37918d5172635985c8942b1534695882b1a16424c46e44d78a72135a509c2bf1c4d281664d8a130da127ae4cc901d1369272e2f98ef89237121448d495d8aba326248dc5351df11f9635489a90fca1aa434989cb123628bc35989ea92371aa43f2869313961aac50288d9065a0afc7268df3105220640ad8a15195a246c6c98f5712b937f672a86491bf9399e72a911d21da44226bcc4e10a2128b670282a31af11f9635486a514591bc630d854d0de10d361a6898a8b6f1f942db4de9990a3b742c247ed8a7e399a3f4c7e90fce342c63f8d4d0cce1bd23bcc7ed1a0e1de437b8d0f0cba17046f4515b82ba2da2200c5fd013210026c7c3e70c36363a8acc6010dcd455e2ad8efca2ab1a9c2c751538be206dc163475b8a6e1d6a8a8c2bb0d3e20228a7c52b084d453632a86590c021c5213dc209036609ec0f34d6d867e22da3b6c1f31ad900363a8876d0019452e03d80b6a293093c7f64f0984923c228a3c0e11fa21894066514587aa00fc02480e10fc1126e5ee8bef09362c72706c14701de38328a1c3eb08e6109a83dc0231bb701ac08e47598d8e36f42438dda8e3718ec7c441678e361d640b34cfb88e6189467d4f1786da0fd2765c4870a8e33726dac1610a6a3c5a0e3c6010a4a3bc46b08db5192a0e247658649038e124483d5141974e1b845d65069833e0d52126c62704520ab41268262847317fc83485b90471426684c8d86a27f1e84130513d890e32da680cd011e1216aa80bc349202d0df61e1837c8b0b1a6c2c2470d8d7a1c32860c603218139163658e4499371a6c64d501f8e26407a75ac0451d6944ee3018652a273183c63e51378b7236d2879c2bf21e6364a89ac6731e2944ce1ec847ea263189c82e512f87c20e542ae912d88e6117a6dfc6a51b7d44ae0d981eea163181c8584fcf86f23f3a2c8c5b90b2144a6035847e9c0f01bc7034caf818a32ba7e7c46b1f9d35466a88d9298f7180431386cb1e5a10741568229063a31ea893c225062537ce6f986d2a2131afc88451258e8e190278fc6050c4e3c7a891c62508c144862348654994715046514eef8caa109c2d88eee9c77189471d51178d5612fc2618387222d33b67c48ceca23f1b2430e82250ba944762ac8ef28b930afc3648537090a1722880c6cb2201446e1a981a6a2330f54263458d8c42163288bc11b00ed44561ba84c69c97183c7254e478c66391a80bc7db1922405a889c2290c4e0ab414b51119aae20cc3cc8d0f090e152437c85cb0a45443e31382989c1b383408b4d4d8a6e353270ec1611c39443677d83a9018a3f54657510b82c2413a2b4c5410ad144261d48500a20f186c2a686f893d70afc1a289eaa20b08a414c51038bba1794329417582ea1e62126cf9f053108f611e824d0be116a66fb85ac874316ec35f8621074216a2398c57106f21cc21c1c6091a1200bc1c1842699ff400467f440587d61012880c6331c8943fe0e68e0b08420972770c62d1dc143f63028652a1f70f6c79146d78dae0c4a834c62120d1162611585889ce30654738472f8ae21cbc60650f987460dca87bc04b0092068281dc673207516362ff85b90b1943d61108eeca1e7076c3ca878705f116362c685aca1e3053c7db50ef820604ea876c12f1f6d43ae14a820d1ba143a60a68136a0d317fc8744ec9998a0a5a71bc2291d9117266ac8e37105a1724405459ba0d2166a865c20d03d940be048816ea0570fac8654e378d8e1bc44168e3710551dde239902e880b1894239867109ea109a11dc09906f217dc3f987b70eee326c202823b0b6211a48154e79868e18741128e78997b127c65e851aa1d316e4329509587ce4252873c5e704c543963028260a1c718141314edb9046388a1c9cedb07260f4c32a50e18d42163a86fc6bd0d213b4e3008ed29c57188c388466d843e0a8c71543e38c360f8c33650dd846617c286dc3a90d7e18ac7824901867a2402643c615190d436634187108fff15cc30c81db0ffd435e30086eca1ab16e472a50a182ca1544728851c9bc314a46f04db98d4a36e2806cd0f19093b962a68d409c6f202c6858e3693e7189423986548ccb1b1433249eba002406a48cc0c51b31240630e8d028ce311cc85090608ccb1744338880b1aae20b477245d18ba219922aac901123215542a889ea923328742a789f2921f06a40d2808b0195201e806880692032464487854d120140663139018a1a70f5428c50d189f613e424983aca19f2a140d150cd84120ada865c4730ab234c2864c6a10b25431e2988c888e1b156c38650c58a562fd2063c473018d4186301847320c134ce311855d08e634ca861cd5d1c81430623990bf87d610aa85ec1a10e02068a3ecc5350fb242b2089c0ed027e044a85dc34f217315746bd506f812241ba63dc42504c51d763f1875d18f539163078f2d1c893d5e35e86311ead42de2ad8710a16b157475550b389b214427abc55b1ead42c601f803d0b25) (ReplayFast.packedGroup 6 0x28ac2828a188a97069404581a88a8702c401e803b05d511d623a8f408a4f27a46b945078162019c01e803b00ca40ca26bc0b105ce0b841764207840e40c226ac3eb22591276022876c88df0594721866f0a3911b6337852288bf188478243e987a20eb21f0c6051c910e4e0d7823286ef1c5432b43118bce180c04380a51ffd0c2e070828321990c162a189ee85f7186c18542c19a5e37fa063d0ad016b32a437840b1818e0bec05880b50622323c3f28305181a206469782c112250c1605880c7016a0bec3f28c0d103234bc18882c118fe0ddc2a0853d13da0c14506437781621f9405a80c705f60c4460688191a5e0b0463f8d5913490b060b082c086c30ce43e34311818e02c405a86ab136a262c359875b13890c1605a86ab0cf2156473390931a2e287a17dc6ab018e02d445a8693118a233c2e488ac858314dc6834227867a393a05ac0b10d5602d450487e50be63b0405a822713be180c3558a09018e1a9440c8d2f05820dd451190ad13f611cc1f5914e858302d434986ab1412031c05888210fe61f942f985810b622064697822713be1a9438a8cfb13f642b451142278d5602d450487e5018e02c43498377144506364a08345128d031e06389c882c71bdc37a85cd0cd1031e05880b50fca17cc3498a2b2036269a05ac18d016a1aac50080b10fca058c60688250e46208c39088210f6e1fcc05a86230be61aa435286ab0d260b0419887ed06c60a8450680c713ae149c1bc8fcf0b0a0bec4f684530aae089c3028643126a117c231823709ea39bc568422785420e4c5ed40c7858202c43f28163181a208c39087ed016a2834437887302ee188c35486ab05921a4c33b86750c06089c4f6847307d63f747d2855708c60a3c063422786623034412872306c20d8c10082a110461c8440c8cad10421fcc2a1856f1c0611a4236846f0a0e1954393872d0b621d843c69029060a089c6aa42fb87c217742f98379140a0ffc2d89120858302c40b180b50582244c4d28f57065a20a450642c18162058c05a87e5134a40744ab418d816a286a0b1c9c5016b02d40b187e5016217cc3558693136a246c4e440b582c61aac05887e50be61b0c2b886930da2208440c818d1a5e32b47658cbb016a253c4fe8f57120d02d63498673016a42b4298895b2156245a0c6c2252129058e17d818d02c61aac05887e50d521a4c1888917120e0ddc47e80c70aae0b021bbcc0d103e1f0c41087b7090a0de46db8fd90ace1272188c18d01621f94355831113d6253a188c6ab01621f9433982fb181a206440f90b9065615740c686930cf21214188907306ee399c1f48953196e25021f4d01d1342354c4d343778d860ddc4a08a1312bd0dde80e88ac8623121435580b10fca19cc17d8c0d103e1f0c41087f90aba42e40c686930cf2251c4e4898b1aa626f473389cd0c321adc0ed859d072a42bc2808503033212746cc837913610bee0c680b10fca25344d9901d132d06360b186ab016219cc0c682fb13e2240c7ab8d5313cd0bee33986ab02c6063424280b10d861f943498679217623cc47c82bf0e5e32dc35b890b123a155c779910921e23952160cd531215063648390bb13c1058e05887e502c63034848881882c71aac4da816302ee02c435486ab0cee19d40c689c9136614e42ab8db713623f74063828f1b3106367d289b282c70634160848501e602c40b187e48583063405889c91aa626f20c6c0f30d5602c43f289fd090e26d40b1c16519ee1472079c5390a96284205acdb31a8102c63528a2105f605dc3ed8311146a1aac50387e50d5202c45148539016a372c4ee80f313f2155c06340f3a15a34bc3f38ee6816b0bec3528a21062228d4514853902ee1f6c4b087d90d56281c3f286a90cf2140c07980b513f103ce5038557018e42bc4ee852709ea31aa063c0c70eed02d629c86790ce602d485687df0fc61eec3af8dee81630bec35287db12c21f643558a07110a22043f28693142e26b451481270d72152c24286c70ae2141426b8dcb0f921f3c3e58d0b0f8220243af87eb211239043fe85b701e60b040c6856b02c60fa41bb871701621ef423842fb8d4a273c352891f135a1a9451082bf0d921a941888a3514521aac50387e50ae21a4c26a8a170ab61a9434987e50ae21aac5038311146a28a436482bf09aa285c3ed89610fb219e43ac90ad13f2399c51886190d6e076c17d8d928eb31a943ec87e31aae387446e44d5890a1ae440587dd206e1f2424286230a6614143ac90ad0ffa13544ee912f13f11f6e3ec86a5062228d43558a070fb6247c7ab834f142e144451485050a5631723edc6a50fb21aac4e788dd02b605dc510816b0fb628a450ac53916d11f6e50388dd14421214298851d0fc6355c70e89ac8fb31a941888a350c461aac503867306561c4451487d9066e26b23ecc91f0aba156c5108a1713f214143ec43118d4a0c444e745b7890616da250cc4918150c4635289ad0d4a0c444b086ab140e1f943498d1f057e1acc2b8882b206e2882188c6a50d56281c4e78311144227e41998a148623128435289cf0d56281c3f285710d2611cc5108311123e15440b290c30fb50c4624283eb018a34c45148ff30a6215641ca8a170d62141426a87c90f96342c81b882d1c821ff418885cb0df116de282849c8943128435285b71441128635289dd0fca)))) (q (q (ReplayFast.packedGroup 6 0x1dea40fc2170cc9202e2f485750bb215e4689842d07192026037847b014d1ff62ba857704321ff23ffce5907191ff61eb85be8fdb2a5c52347eb946e296411b8a548fcf018c85447e597f228fa3edc06700c60ada3ecc1fd040229e23e7c375098908e61f38238882f105c1c644e58aee15e427283ae87ab12cc1ea47c99e9e29523e0ca7f151a08dc51c47bd841a34421f4c5770af20fa21eac3d51f951e6e2ba857b04921e4610781d08f1b29f454e857f15291e1607f8f6e8ef70f6c33247758bbe179c329476197022e8c11b8abc8e632e14561823717491c963ba877a8e47123469146d18c4a013c02483eb1a7d1ade02e80610a2d162e1e7858b09ca00ac1d546a58d660ce46c146698096013c280427f84fe2072333c0a7015a18147c4461787d6105c1b484608b9b0fac1c090f88b87170c48985451445170e29b8539124105d604c81751c0916de34d873084f30ccc768427384f2173413942758c3209d22b9c61d0f21153e59f87011681119e2dc90e088070f341d740f381e6286a1a0c6b50c2d0c5635b90f281e70c5423380f2862b100c4e488d502c216dc51487bd1a1e199c86b86a31c82280a079c9c911aa05840798a2b0f7a343c18a8a03090a14842e985cb20090c560798a2b0a9a27c42a889170a62100c4e488d502c20ccc1a08a110b6e28a436587bd1a1e21dc43a8ef113b2442c33783151aae20cc2a78d171202289c886895a8a9f272446a80f314560ccc0b087bd1a1e100c2db8a291de22764885866f062a355c419834114221234351854d13e214c4365854e8807272446a816101e628ac1998341142215cc51386bf080625fc73287951aae1e1c4198467220e27c41d4862b0b5e07646c189a6880715cc51380f3145616dc514831d126e19a41a08a11139203cc515833311aa05847028d571066441c4f88e55075202c42db8a290c02100c37386490e4637944808531122e421c4ad44038682284486a8a250bee18ac1d486bf0aee272446a816101e628ac2db8a290d961ef43dc8d0f10ee21d433385310aa23bfc48b89d90a520fcc1f28099091a196c0d684031faa0dd41b94573939223540798a2b0b6e28a430a86af0ae60c7449b8221200915ce4bf80f31456272419988d502c21e6c732454f8a46345c51345238aee1afc1d4862b22121a442d781031e21119e079866914550fce1f980c308cd0d060798a2b0f7a343c4e488d506661524358848702c2148c888907081e716dc514860101e508e62a7851e81e716dc51487130b6e28a411c89371e5a1b4436589c90d921ef46878e4b12fe0af407985cf07ca0f9c4ec89f11ac23aec501895b090a116c3ca880b0d5a257464c89170a62059428e40f38b6e28a43de8d0f139203cc4f885731422200c2e140f3939208e449b85b71452392c4bf82bd0da21b242298a11090e0d0407989170aba25744d38c891d261ab417f8a270f0a256a079ca11090e1ef468789c902ca03cc29145c3922e0594829854f1406199c35186e68ae71ef468789c9090e151c3b085228473272436885b7145208e42e783e507ce27644f885731ac2114c5018a11090a41f44d345738b6e1c4c51442398da216dc51487130d4a245c4e482210b6e28a43e085710ae6170c4d38a25144e361c350872504711a964e482210b6e28a40b283310e261a944e485730cd6289c8638a0a8d4b16dc51487bd1a1e272438987c1122e0594352878d0a463b4c24286a314051f062db8a290e2627244018a11134e121c83e478d8b6e28a438987bd1a1e27240b286a50ccd1b463de8d0f1392198436887cf13b11b4633085b714521ef468789c90da2280c34f869b12fe289446a816120c639044f885210ba6172c3c68937063a32e23c6c5b714521c4c317853113921c3c2298c8901e6289c48b89a7069e256c15182748da316dc51486a98e2635822dbc6d1122e16dc35489d913921e3436987c91032284465687c08f1b272434c86970d2a25fc5018a25192e24dc3f88819195a1e32368c9c90f7a343c0b28cbb1aae209436986d50cc240d2354c5f907ca1ef468789c90da2245c0b2851f0a421aa4330866f065637d2368c7d90da11f2624387c88fb327243de8d0f0cc21f3e88588d48da317e44e486d1103232b43e7866f090e28442ad86bd1eae38ac4ad832b224d1f3e2fc89c90da2206465687c914221f067ab87c112b51f264e483411cd6269a332c5770aea16fa2dbc9c90b6e171c2e08a2b1dda269a2dbca2b13923b7451589c90f92173430a85b70c36289c4f889a7057e1acc67c86651aae1a544128833144a324c86a8a110a92286a3e4ca2b0daa206463f86691a051e463c887c90cc639ca3e4cd030cba1e423e0cd93134d1ef63cc88d5143627240b09079134d1e366c389a68e47272419987228eef343c41887e31aae0ccc0b145ab8b5e16ac1b68ff086833c4c4e442758682364c0ed8d7f04e91d860b088d48ebf02c402b81e704160b9a3aec21303a11d6e7c480a48e2f0f9438b46a98d521af4079475984163a72397c21f05461ffa391c7c7134d1c5e3ae851e8de31c4c74946178c2e33f236bc3e7200d1aae37486eb0d4614a2354c5310a9e35ec4f846a58a623b7c07946698d66269a333ce410a3e280c1f2852513b116de33786610b9a170436b459d8cde199c3308333200233fc80586d08ad7) (q (ReplayFast.packedGroup 6 0x422c1d644e581c60f342248f7b0759136e01880411ea1128e19f83311291105e73b80b11f29100e03880750246047c058903887371b2c19141df894612d434840b384823802008c0111491014e20d852c80a3093c1944011882e13943208a5301e215e452984170072034403e83750aea15ec26d8a3b12fe035403f8a591d0e193452a87c9136600440278403077a0f3422383d503461f8448d88f0802301f4533836714e60144029803714ae22140d580110e321ecc3b5839b0166077a320c4170e5219045344729882e035c06e8a3b14b2136c4ad87a48c833fac53645b3888e0ef22bcc41700460c1c53644e594d2035c06e8a3b14b227ac52e44db807215ec2bc8a1287ab19fc34583d509f9105e51b841701b629a220bca3701b2296420ac64f14e90f561e68f44877b15dc2bc8fb487230d9c1cc43878ede04a20dfc5770af607c40f58a8081770ef439640978096282a045c05f0cc901f620a80bb14ca28ec03e864b0ffa27d453280bb1476022c03e83d70cca296c52c820114d2037451f8145006615e42ba8fad09320f5c1c68049007e17a42ec857b041a084c52b8a55153e011404b8a6b1e6a10b4041802f01d6045c3a4874b0e5a06fc66f82f509ca292204bc04514b2037451f80330a060f143ff84170ed9022e2bc857500fa286c7d6407d93ea16cc03e8a690aea15e404580db146e3d7c536408b8c8229545008a570356038403e83d514d629cc53483c703fe00d4024803f0af615e40458a37010600bc07580f71492050c75a82f51eb6296a045ca57008a29cc53483c714aa07fc01a85750af20e1c39487710722296c045809714ae29cc0ff85e90aea176421684b909ea3d9444281e114910e4653983c714aa07fc52b8045006a0e1c3948771012e06ac2f5821519d20f2c5338eb7072209a47518f01056d0e1e1ea8a6b0292050c52d8a49042a33a41c883871ec90e462ba85790117286c1c8407d94e629a41e38a3f0e6628dc06d85b300fa05140a38a5b228a29aa03ec64114aa280452b81ab008a29cc0ff8035007e15d42bc87270e6a1d140458a5300fa1ef426d408b9402295c07080490af615e40458785005e29240758eb505ee27c453047bd89320fdc1c847a58d161a34084914914b91cce3998f9e8c8327d42d9879b14b916ce2f085d90ca9142610c8ce889630b8c79d44178aea15ec11a875d0fd5105653284b1082e1052258ca6511aa2a8a20bc3d70bc2176425844158bc2176432840bb94ca105420b80ba8963207c32b443b886615042aa44178aee10cc677803f0aea15e45338437087629a453883d311aa105c7e5838d146e12641fb8fbf0e6e1d1c3ea84b107aa29ac1dd85b3149213440a185088b6702bc02580f71b56064471744b189321a2c33b8a3f09861904524814f13f902ee20a8a650176299c25885750af20f2c1c684f50aee322c67780af0bc217a423184f1149216cc399c42114d916ce1fb84990bd2176451b842d1f7e12e439b9125147d12c62ba857914ce0f2c1c683f709ea15dc677868b0cee235420b8447146e29c4258818702ee29242728e2f098502ee20a8a650b6615d42bc8a6907a6235420b8fcb071a28dc1fb803100f6034c04e84b10e6e1ccc0bb8739017609a43d287bd14ae09b43268a588f4b1d1c3d28499008229cc1de87e514d60f5451f86411492220452d8145040a1caa440c88114e60ef41ca8885073a132c77a47e5877a010434586770a063e142618a5b1e4229540ff8ff91c5e29222d9c415072a17a42f080af08d21184460441594ca10542d98a6d082e17842ba85791e6a3d7c21087ff071a01bc52e80ad049e3fba2d9c041015e17842f485750af228dc01887e501a60f545368a5d14d623544f184b906fe2f7c534846114ce0e447d68a5b086e0fdc53981490b65278e46a803f0bc217a4345868d0aea15dc0278cef191613d46d58463097213c408444178aea15e41e984168aa7278c2a944cd94a2279426684cf1499279654c84d3149d105620a80af14ca19fc2f085e90d1615dc53889f508c629a4677843914ce29b479a8a6b1eb213dc26689e4882b299420a89f591aa29b220aca65082a3cd45364415815e29942f085e90aee10542308c8b0ab205aa3ffc68b0aea15e433b83d70ffe3eb220ac57714ca33bc5338a6b082a15d42bc8a5d14da289c1c683f714d210dc1e28a3f028e035c01980410aea15dc4fa8d6903e216fa4faca69086e0f1406b804114e629a42f085d90caa35a43cd81ff14a916ce2ba857713ee27d42d98d68944f289c1c38a7514531b842954a2794ea2896370852c882b299407c8415143712e453644159f9601cc08f409b882a026a509c0491c6114be20d852e9423054c7ce4a0b81ee3412503c4af0a5528160cd84fc9407106c7fd495b8092256a201c5770af2100a500c209050634424fec4e10a2d27c61428dd893df09547c149eb810602920eec1f705ea07724ecc29f13660a6a4e4c337065a23ea4d9c5770af608240f549a794a625fe52481791475257e2f085d90ca5256e01d857b0af2022c07c802e911f4274836888e929b15dc2bd8937841a07aa48dca5b1e52295a48bcf2d122d22164428a66922f1c5453a48d58aea15e4798488594ae165c53948818aee15ec786487785b60c221bfc2db06fd1f263e48a7290e70f7440f486f8432) (ReplayFast.packedGroup 6 0xedc1c845cd8e261a92249c4930b991ef6069914a85cf02c417342ed81620bb2174c0b105d11ed63018eee8ce30fac33844058c0610123d9c02d20851e962ef8dde8f3b1a64403478ba10a2e8a3c4c33920591e1601b8f8e8edf02c4774476d865a38723b5c2e31e111d9e1258fec8e971a7c73a47298e52211239fc1651ca2352a394c049009636246ca4709957a2fa41fdc3fb17b51b761eb83890b7d1b3e1568f828d27117422a85f084af095c121828885d702c41754629920e03cc282890a82730534099813909e6040a2f9cc8d08ba3f42066c5bd189d03266d280cd019211fc04686271fb51716219843b0aaa14d448a41df82a6077c20b400b8e7e1ebc05c800b073116ee27586908b6f07ec1358fb88b5f00c4069871c8b2312cc0a990d287e71b9436e8bc483cb004c31986bf075216bc65783f303ca34646d681310a01153e013802b02dd150e5ea835d176514860718a628a0f050c0a08c3e86bf184411680a104c10a7e00986830d1e19a487c802e83d302c416282ec83a7050c09540698f32355c68788250a42019e2e286d4807f183c12e8263035e074a01ece1d1aba413a01dc0d7086e02f200cc6030c4211ec2dd8650802f00dc1fd83bf1bc5004e0098017003200f442840198026005c426884b057e006401d85f30d2a37d42db88348033004c00b884d065a212a00bc863003200fc00b8e0b10f200ec80e88608033005c00c854e807b00f401f8cd7002d01962f7842a802f216c349803d007e01a47e0806700ca0c3c034859110fe005c00981e910a621e43c5886080d300ec2d8829f00d221e214fc01310a6141c43f878910c101a6606801310a62064656845b10c500ee4418019853e019c00c902700ca0c3c034803b007a2caa14fc019204e216a034c7130d25006634987130d26004c00b801900d20a7c31486bb1912356c2a18f04853f0d7c14f806700d216fa18ac32d06290d7e349835f00260c743ed86a48b23004c00b806703ce419a1afc6930026005c00c806906be18a435d8f050e261fbc78a854386a225742ad83aa86bf019c349829f00d216fc30087130c46194c150859110c6150c1af900f10a90d7e196835f1b2509d611282748d271a4c44346a58c02188c329469390c6164430e82251dda21822dbc161109d15ce1a385728b23004c4294573844a15ca283c5ff007a00fc2c8437d83b61a9211dc5370eee353201cc7771b69004e009803906fa21a434b8d85108e17ec430901b10c500e61be8013007200f411d850711061b2c4348865108e08a47808f2d10e20c7475d883d10c6121442d886702c20ccc15e854d0c81141e44185070ae20df400988690d36218c1108871090a21843598cb48a0f0a7c43c423b91060a7c43c85b70a0e0de40338065061a00f401f823b0a86216c0de8c048477218428383790d3600ec01c803d007e0b944318d87044220f43cb809904761b84568450786fa21a2237c0431b8d0df6237801301e60df44418c0d103231fc438853710c23564431437d8a0e2194351837d107a00e46c28693108d11be23788788d27026456186e11565141e0098507007a325401c803f218221e444188670be61b3c438450780ca00ec01f80690d46141a1bec065007600fc034837c8a0f14941bec4c11d8e131a009c37d0026221a237c03d007e1a9c2c94013802611bc28390bb1085141e032803b007e01a4394446f80ca00ec01e803f00d211bc4418507091a145c260886d10ce21c47658d0f1046303443c8c950a59164e2ff85928a0f141c0098065007600fc03484c50a2e3d5c421454f864a409a283c46f1106004c33986930d4e210c7ab90ab0a6221b4433887910e2121c4e5446f8026210c3518065007600fc0348f57069e145c26286810fdd0cde6558eca82e3121c76b4127962e2aec0b98b64802b352c2e9846e8027004c00a8126826b06040bc8b3e80c72bb40be8ad6802b409c6c283248027049c81380b1026a05dc318806500c600ec00a8013007e01a40b886e10266141c341868f0e121c2c26285310a2e155c0648aef0a9e05e45b5412780ce01941878543024e21740bb8015002605c43a5885e824f05dc2a1806700ca0c3c00a8013024e215c0b8874b10b1049e0bb8543002e005416380650266019c187812706462e9a093c33702ee1b3401d8039002a004c01e86a302e2415c5998a9f16ba2ac45878ba90e0a049c3488173091a20da3a5c16516b9150e42d82ff10c104d6032803b007e019c03484c1026a0c342a18517091a131c3518d85064221c443a85391781150e01d803f0162150c3a4c68f098d1cde722831e826b00540bb803b007e130409a806500d2145c0bb8063002a004c2ab817101923652399c6730d02131a394c6730d021af428b84c48e331a3c26246c996c239b459b46419e3214722d2cb1921362d9a241cd9f17e50df6443837d10d203cc318886310c21694229886d10e2120c44186972279169643388610b4a361c2dbcd85108d16963cc8d0f215a21c21bec86906fa218a241c29f10f21a6c2b882bf0d92120c35c85050b6e41f4432884707d639121becd850e26211c44186972132218204dc3970f6901ee03d80d30136452a14fc6a12161070602680490bde179414f409f81b208dc0e087670ec61e7439b837d0016027a2bcc0cb004e0094046808f0b4a))) (q (q (ReplayFast.packedGroup 6 0x36c06b8aa494032ae40698ae682f32dac5778179168127f67528e9b15f127de107821505d527d61188db1053127c606a8ae693d7084417649e9846e24e24f2c04115b5278e06a80d91549272e85580ca9393051c09f8b3a8177011c05d49bf89e204ea4c0c369005d25fe3019142915322a453b486d81fe23822a4c54910d90ed61e783b49237053c28b48a98d961b3438a43058a720c1241ec53713d920ce380871487170b5c1c547d38bb217a42154741886e1f4c3a083908fb7066471747a99782159c5de476581620b5c34841f58eca1ea410181f518391ea63b28c1303f230a23b2c1f7040a080460b473f83f208145c446ed972607dc5d8466b972207dc5d6465f81f240ba1cec4d10eca1d5c1ce45c1890a17022e4c6bf09f915c65718b5f02f22cd20c3cd8d162104d6364817f02f62b5a003c26d000d018e0c3813500c5061e56f8b2d030e2da21f1c26f05ee001a15cc1fd0402300a14fc8ad116a0f8c72582c3058a0ae438988df10821acc079829f118a15c44608625103e391473c889c8b070e9422f4571818e233a14fc3e31c96107445a871311be03cc420860f12fa149446788bb07ca14dc18d87db0e7e343c48d8dbd118e0a7c65188c0853f0b0c162868d0d061a2433d881f109e1564116883d09560a7a1f1c8ad0d0622d41f1857111be3c54298889701e608846c387991a1e160c46088cf1d960f9c4638d4b100622322c1c45312ba233c463888d090e0d0a2b8c8b512fa0ae442085710d66225c07982212026355c7768e791066185430d889d1ab2394c46d88c10a7a22340f288c68ae30ae444888a904420c4c6ab88330ae10f8e38988ad116a237c42082c3058a0ae4359889701e6361c1f190f51cf2355c45d861b113a20cc40388c11ab2394c23985311a6222322b8c00d114d06ee169867b0c021ba438988df115a0b4c33d86010dda22d44be80f30376149446288cf0b92003434d882b11b21e4c0e68d87112d06ee169867b0c021ba445a80f30cbe1ea40dd897d0d1a1a2445d83e3112e073446c85710bea233c18d83e50a6e0034687851b105e198488f8583113a16c41f082ad0c4e19542fec0e70ccd0f8e42088b512fa08842fe8d871dda0f8c6ab8615118220cc46d884b1ab214c429e8dfd118d197e4be882d001a233a30fc381005d087e2fd821f0d860f9c30f865f0baa1f7c4108cdd0cc2372232fc66b0cbe3be24bec8b512f30cb44564977900e10aa4b9c6bb0fdd246e370891b1225256e3708b6a9293123428684c4923723e4446816b02c22d7a48ac7131c9520f6246883d036e1a42122c245039f06bc0e7450b81e20f14285490d894e14aa000c0431cf602e4000871c92130a0c7fb43878662352c0b2908085830b0440c83868d731ae44584879804a21e247fc1b503d523ee0b0864091e3223c47d48d580520472443c1a1034a03142af4883937e14cc4e3488182e62c4a43fc3eb0c56118243cc023058d21d6026820d00ed21c60d881d48a93152429b853d12e115264bc854912e521b64c0897d0a6625da29fc86d0a8a14fc29c8a0e90db21b448a8533121921b629e8537121121a601b803500622b1217cc6b305f1206e0b08533090e1902400c53302c20f94801452793d2149a3fdc02b005a0b1a21dc43b0a6e151447f45539f2e3e6c0b745278aa6149c50e466f851e36942f8451d8f26342c0b090090a3a174c3374779869215140b287788feb0b0c0e847b9857a0c4a2b7c56f10361b522c2c5571df90ffe1ba807c86f312141f283790b0a37a43fd87f50ace1ee41ff47fb86f236ec2c247c38f86398a3c4c3390d660afc3c4900110321b523b1cce70ec633123c0c5f91daa36f23b1c5b91f61132688c84c2801303543c0877f0ec61ce42648009016d1f4610a821104b91be630086230e261942362c0e7048a19767c48f86825b010c09683bb1b89142e0a1850b0fa2074a2e7c3390ff60d822e0c31b0a6e37ea289c31b0a6e40321c3c6d50da6170432e8800801b14dc18d86f50dee343c72e400783ea003439e80b7000e00241c344b382a612cc28945cb8d660c6c68785370d8a121428d85cb0b9e1be48a8882a90cf0f342248fde90cb13742af431b906214dc3e3831b1316218e0b088ac90c3225c44f8ed111690c6e18d88310a6e1f1c4c5431b8a6e20c43cc831b0a6e20c437b485f8d9618846924317862e355c03488250cc21b4a42ec4791e81216e10b82091af9216635184c48b431684662485787da0dca42ac0ab015a008c72b4853806200d401b803316422aa42108b1e8ed32b4c564859715a919be33783188b6f00d402287690b6d025e0f681ef00ea00b41d640138026025a428c013222d213e0098e3a838f004c0e3438380260e0a426c0132045212e0098fd4835b004c0d647e180261f82423c0131d89210e0098a42907b004c6524837802636b241ac0131b5d207e0098d18900f004c68447ff802634823fec0131a091fa60098cd28697004c665402f802600ba03bc01300ed06360c6834b068e262a3f2c68b222a01f2201c6cd21bd0e3e0a081288397100c0388075023e048c01581cb071d105e0a98416893b00d424e47db8a6e1fa23eac32f14590936302824c8ce3189433847a58bda1e92103c0b1040d07962ac81e488771bbc21d46a5867227222d5c5e50b5511d61f584748723) (ReplayFast.packedGroup 6 0x31f63008c7c93ff121c11d4237846e2dea2b5c56b13fe141450445078a0e2cf265acbed17e2159c5f44caf88fa11ec03b4cab80e644a2654c22b005d32960e284d69947149c2af8bf08b5f1ce42d74c9d835a0bb440bc119023600bc604881699371c545fa4c9981c644ca635c63918d532563028d1a94fb17742f2865680b301f402c878514f9217e2f585d90aee15ec0f78cc5227e217a0ffc6bd016218bc0ff44618c4a11cc2308d48992711f407444ab8a5614b425590c090bb156440f885c991f028430f4bfd8816195a550c6110bc617b4550913a9637028c23e8bfc896b12d473b4abf96362afc0b98b68991b1e2c5d646098c123c0a064c0e301913216311899a98d7190c2f84c5d94aa09841168a52989f2d9c5f18aeb17b61d045f44c498c4e43ac3294c4587ba0f6432a4c3f9746036455e4c3187b23f82614c3dd07b2196260ec07d07860edc54e4bfd8c062ff2002c3b7086e0012230cfd308c130666ab8fcc982f121465e4c13867e2f42607c2af056201da606c32518130acc15a8076980f0af405c456f8bf211ac2b7459d8812195a033c59d066614dc00687771056146c38f806693e7180c4f94c05865e449a5fec4310cad2e4e2428cbf21592d8e1d184d4961b343436988191a5e31fc40745cf85fe173a28ec51d06662c322b6c56d0e420c6a597c3390b952c36415800c93230bd44c8462d8c5a41ba581c52d17e92b5e1f780ca885b17942eb842d086212ac29549d9886e2f8a13ec27d050e17c2482c18115c921fe64e87bc8f570ea443f4641836e00ba136cad704da2cba319c63306a517165778beb16d62f743a08be48aab201409580f1161902e60b28640801720140058752800b405439580050e3a1cf43d580b907222c0a20cc41916c5077e4ec81de887717142aa843b1209276633d8bfc91df385c5c94093812605ba42ec62510b916be02085ae83c307cc0f0485f8bc227622bfc2010afd119e30084668e5f15dc42f44d58c4a1352291c5590a4511960198e0c802f036c00b40158a72005219bc533066d118e19a872e83ff11940ff8463009e212a182c55508760c12251c335065e23ba19dc33b09452cae7c48b2a98070cc46b647ad97ca1eb45ee4ba58352410407f802e960b011c0208b0495a70c747c148d7808e2b4a0d9c1b3035e086a469c6bd216d232e0d084e1034d230e13483528a87150c5d241ff88ca362c2f485e108c507d60fa81fe917f156423248bd917e232c46185371179232e29a854111a522fe46b88bf0a9a232a600cba515de03540034b2b9656331a5ffc5ef0372207a5fec6890d1a2ac25fcc6a71d85291e5238b7703fa2e5a5efc18d131b26345e5c18d12c52ec64d8892d13be43d44c947a18f423d9c7cf8f8307d644025cfc37500fa0a4c147842285573ef40d142a985560aa403b4b9380ae07bc16182e697133e6416381b704bd1fd610787f487f70fec55e4aab9d3e3e8c55541b5809a06d430f47f58fea075a5c1cb67167a05f45f84b799d26433a399c7330a212d96192832304aa0baa5b1c66f10392d566eb82ec8c8312143204a0b83fa07dc5fe49e393c6282a54acb63152a2c52003cba515de2d245a0800717292d265d98b4105ea2e520c2cd5b0309079e0d981e69657184412385f094d319fc2128a68964318441158260963f2dac5a0817b17a92c3e78581a0896b12d4558427f88aa09fa57cc24f20912b9e147835095c310ac2964adb97962ce40bd8b629487050452140658bbe019256cc3ef0129152e2a5816f03492b5610c8ce295a7010c5aa4ad18bb217a42134ac986ba2e623fac7f505d1187e403861f14a51fd63fa82e493b317ac4ec4ac5829e04223fec68d0d161ff255dc1ad05d129c617482e50d1a0962521c2f5000d267e2bb8a7114b6299c5248a57110a134c17a899e93cb010c4f24a3f84a236420ffca3f14862ffc0ff8c2895731a44121835f03592ac60ef82d515192aa659e8bcf02f62d9a47fc2e304c1082610488fe84a7090412985f0954b17642f582629547021407c816e953f177470f4a998bae439a54bc6cd20dd090e1218e0e952b05cc55c4a8d82a6373253fceab0c623b2253cc2ff132d29a6211873294cb02147c54a638c2210b247acfa103511a9635288ef066623d2530cb4918660bdc60c425984b23eea52ac5dd2119294e01787ff06e50b2e1658b10828b05147b446379862083c1248df90d210bbe305863705dd279602389e48ddb1bb45858141161d28fe5218a3e808b01140218b2e941f283c06e80d915711fae3e487eb127128b61e78d5e945728ac51647e58cee1f92528c2f305ee2e22527cf670aba2a123a4c67b0e911ff608487fc949b05ec5af49cb81be020c4e587a0946b010c51a46c99d5606163188dd0826b1b2409a8adf030a2cb24fec2f1165d27c64f889fc948f07ec1008b7893e303744f84a43840607ec10081f5181128fe0fa857e947721c40ea82ef8af61a420fac1f105de07d22bfc1fd040a300202cc0350afe0f0c02c4a398b5e1ce47444a35808a010456c4a2d980e07fc6224a2b83fa08146074a2783fa08145c1473f80861cfa165cba705962dea50ec7430e723e8a39fc04115ad1bb60a2813f1665077639f86ec835706ac0ee4a1b999e3fa41a84a13841e08541724a0f955e036c5cf4a0b95c2034c5574a019402)) (q (ReplayFast.packedGroup 6 0x2945e283231e5a420c3718bf4814b180c0888bc5063e3cb47e38cf5014a091c5fe4303839e0c040b6855d1ab62f141818cb3024604840d0807100d600a401181eb1a0a032a181c16d039e2f142a486cd060618341888cf4860703cc0e78309060226520e7c309060205b407985310a921b3437d86ff0e02073c3a58a5b174e420c36d8322839f073c191860d18161b84536875b19190c060b6855d0a920c241808d6106062eca180c16d0a921b9c4b881770aba06540c88309131e0c02181c2ff10363c9c8288547132d0c0639f849907ee2ed45d38ac115c62cd418182ff0602193c5dd864b01ae2f0c1e38001086e2ee46fb8bb7006e378c7b0800f0ea60e3a373c7010dcd25c62a486e7061205b42ae85490d9a05dc37f89711e1e42f44c78998933b093c646499994ba2ed45d38ac116be2cd418183010c9e3ddc02180f11776192c1c78bbf17861d3421283c71d662aca4b8c6cd131e073e52e8ac10596061c5df820f0496073c21246e79ac225c2188c6230fde19cc33f86e7062210924cac5310a56311c3a5c2ff10361d2c4cc498f8e260c8a088c3230a562dcc59481111ea926360c382cb177e3e0c208825892e30c8c5e245498a9203ca48bc2ff1036265c4cc89ab0a7632c23d4c2ff133115be47d8469196a1b843d445498ade1524184891691f72fa43708bba8a9315bc47d830917660bfc79389970a92264a2b7c56f0e2605b24b4c309178234c45d348fb82da15bc184871311f6245e40d8bb291f71c4c2ae866d86122fdc6988bb28adf15bc47d80f3144227744fc846b066e285a2b7c0f311f614b4191866d0612245c2b7466d8a5a388c40c8d2f11f60c24336891785fe30da2b7c56f132a14d44ce48fb81e605b42ae83090a5a0c8c61b8c5710370bfc4d0456f931e26542b789a282db05b41918c3c8fa3189c11482ad1a3d05b60b680f28a9311ac19b416d82da28640b689d102da334c0b6898702da28640b6854913a2288c4c682bd10351f0e24388fa8a9305b4690816d122e1b2c75d8cd70abe1d2c5048525208e310a0b6c7c30a921f444b5816d12f51f464b4851d12e11f0e3e1853d0a6e28323e1c7c3141a14744de47c38b9e262c0b689a48d6b1f4404c892e81371ad404d474b8e9614143e149e18a0a27821a3c3471832449a658c3970e9638cc6584c578612315c61b8d318a663c9a690ca2313a2348449f4d25897214aa691c0c51ac9348615e822102c20c646ae8f389a3f184459f82629a37065c6464d198542323268bc0ab20f602b227fc4ff0ca1344e18485429a2306947878c0a99ff1ac467f40b5816a1b5a686c7f11cc224b2684c023207d310e1848c429a0f153c7714d05a2260c7a681c7e31aae1db44d7446d82c20f9c2a6846c99ff1acc4d0416d866605b201ec161007933f684b826099f31a04262403d865a00f2669c9af1446277c196816119a533de0a68ebe96df1ac44de42c1890e0b02236c77708da2dba1a0c3410fee342c765466d934a3b2c4cb461980d21db219ac3350c3219b2650d0c1191613522a3c4870a8e328466e4ce982320422673c61104b210aa650cd0f1db51c9619e8ca08cdb427c392866c99cb382c25c8e3e99bf1fe471a4cd79d76149a669c487007932fe7008cbe99970c8c0c34cbf815a331c3ab84250846180c044842699471bec5e24a7f8c0a0ab41148a7f04c10ffe30086cb15f2029412785251ac20224327871b07fe109a259c6010a220a7435b84b298eb188436044b3815a331c7008525004a008c25987e5109e328a61ec715178930ee3138a8495ff102463544b3942212cc0a98aff084d30be2af8b2c984b157c2938bc08c5718ac3604c238c4e0ab44cd4c0b8b4a1b840c34bab8d063afa5b7c3331e4a1bda5b6c6d11eb922065b0888115692d461918325058607141754b4f97e21b845e04b2d8a4e2fda592d0a3030d23d647a81a6948730ec5218b4e9647189c1a94aff9f521772521c2f51845035606a8a42894312846154acd96de2c940b98acc959730bc5a88aff187a290c6124ac995962c8c0b98b6c82fb2d7c0be8b3482f705ec5e8418995922d840c48b2c971f2b8c0c08b5e81a7034c4dd4b1793922c5a574c0d315dd2b6605890ee8f9f19dc34587cf00f91f4e03e83750fa523a63ff8d228947128c4744aa585fe23ca474c8e9065a239a4e9caa50eca09723e8c9d313a90c3e3e8825d05ba0c3a4f4cae917dd12862508c0b13d22b322eec5dd0bca1952118c23115b121d66fb8ce5085d0cee19d86a487af0f5c43a4b7f87920f1463a445d88ba3f4a59fc8a908492cce54c8fee90fb177c2f386548b2f00c42cb887c95d32fdc2b38bea959305f40c18b3693a714144e94ac1976a2b245d3427f88ba0384322827e871f0bcc1c74ab78ffe384c0174aad8a0a231a3fac24b0fe9000e0a18aac800339ec000871d0e7a000c745475781ce1d5c7fd4aad82922cca01ac037006a2dfa4dccab717422ba45d58b3b14862e3a3abce0108150e465b38bed167a13445f18bdb01e20e443ab81d282f72da40bd8b3e910726e44414597955a165c5604cbd97121a42452c6b10d66229255bcba101aa2ba23b4c0310ed221f22cbc597156d253e4a7850512a51c6e38d8f0699770e4c11981b705cd20264048f22997317c47c48392996f3b64797865489a32cf45f184d117d9) (ReplayFast.packedGroup 6 0x153620886350c06253438a86cb0be21534145828d03410b2e2108411031e192431a8603014a2bd436586e10db214941658131025e3edc52e85f11f120c04305c56f01e517061a98ac08603012c27584f309e2215c320869085972bd429286d90dc21b2c2108411031e192431a80a502ee17047228f830612068c14c83011c0201ac09182cb0dcd17060b6854d014909161228eae8a9b15341a981a48a9b15640ea418f82da063c38a86e1173205b438a85250dc2056418480f3174e3c9c82387a906ba1702216c6bf0cd9063e216818f1e1e182a0c7c42d031e05b405287150c061b2c36c852518163c6c0908123005201c477b86270caa0f5484186bf03d510b6301841b0caa189c4f9816d0e2a1b84216841b02da180c32a862713e607565428f4a831f07542a6818f15ad1d163708ac08a9b075478786030a9a189c32a841b0c17302c665454d83aa3c3c4f9816d0e2a1b84605842d90360c240ce8ac083ab10b42a686030c4e1954204841308360fdc0b687150dc237047228eb11732075404f454d82da1c54301842d0c4e1954209841b07ee1532216c60b085a27cc23e8745121d182e305819702da2b3a305c42d0826106c1fb816d0e2a153637086d90a4a302c0908123005201c4305809f173110b6052905f14f2180c32a89f302da21c44e48cef09f22bc421686e1169e374c2a68ba6885b10b427c4871814a417c53c8a4113e605b4542808510e12bd60b687149483180c32a89f3014a068c5428969139213e45208c0b08592b3e5788acf0a552bc6292871494f329e40cb8ad782da1c54567c6e1155f0c245604a7993e605b43a281a1150a272450c8a418972048468481229433302c38a474582da0d4a135c26b0e891d2e619874b1855282606b846e940b0a548898f828ceb1f3c26286751f1127e63eb814902862d1a04fcbb7013e2f0a1e4c3c907823152096cb9d155e2e6c5cb8ba116622d6c5c3803105e207dc001812c808b2ef40228bc090a7000c4dc43599482214c1ac8258824f159c09349cb9716263c59a409f97162dec04f8ab29393180c2ee842a83e72dd45c381f316ed0f0e1e483c317b1268e5718b3517322e2c06a8ba69333091c12d85f08873035c21c8e9e92df2dfc1e38c768f531ea44b746af8d5e26aa05acf27208e02d44b644f7940a13da2a6c54d1e4d15562aa8043167900ee5e78bed1632051c65a8177034213c401d455596322fb459e80331ffa1d342aa403b97d22c14575826f17c62c645f6803b0066412a1dcc3c5077231b23f2c7e509b126562718d8a8a9b25b42a6904692db29e44b6498f81aa2b8a4c6caeb17222cf45d680d51745259e4e48b1702862c2a48bc967122e31c41e18c6290f7011c0208af1160221ec583498393022f9c1e08bd693030f141df8bd892cf0f144b3496999de25a4215806f1b4525d652a861106be2c844c0842a92e307bc0f6802500da032a4b4d0bf15ae10aa144c0cb04660a224b3c3bf078e319a4b2c3bb0782317a48bc3c107923192438c54f1d620d4c5d2462d8aee18b240dca8522351fe6588814717791f0e1e283bf18a50c0661a8b4d185a0c0457e443797c22ee421b800a8c1303f465e4237956608dc5cc42cb94ba02942658177059618243dec4e909591d2e57d8b4b01aa307a3a2c26f15e905ce5b88b2702e62b3a304c871036218222cccb1516722f5c4028be70b321d3a373c4cb16222cd45dd8bb7095a04fc2aa84dd0e9e2ef42ccc7451d7112b65af8ae3176e1d045dc420384062c445718ab3177a272413787bd079216ba1d6c3bd0fa50c46115883686030354610416d8e260c44052855b06461af47158f570d9a14b4180816d1b323bfc0c9819914ba3f74895830906462e9c5c58b5f166a3c9c17a816112c905b6052852d0c0614ac246855b0c461af471586cd075a0c04052855b0d7a14ac24685990a5a38ac191816d030e066420d832312da2eec5e0843915c50c06052855b0d7a14ac24685990cd214b43118309064638ac36683011b32064c0cc80c30ffa2632180c603014a12342ad86230d7a1b3418083ad831e153c7c084fb079e12b433683ac860302942ad86bd091a1664184816d0332061c20d8300843f14d410f427195c62ed41388b8a8cdb15dc83745999e1e3c6c27d4337a2923232180cbc117762e9c57182ff0872265a0b6c1a31396061a022c5671775005e5db8bbb1566011400b40a581e60c04052816d0cda25d20b6c6e7060202940b6855d066e065c0e7c30916d62ecc0e78f26866f0c246ad8bb312ea3c9c4b68ecb066e1f7c23487f90df216c42cc89828dcf0c8c1808bc48a8f0afc3e1430182da1c4c191830101e602942a34549982a2bda2a3c96912e90c060b68713060214b4188c323177d0c06191816d014a1c0437f86cd02ee0c245df8ac1176a29745d3864b01663c9c5e1831103220c0459a4311840a2d7c0c3815f1e1e2cd4179878e860712e4215430185e6259a0e7c16112d502ce07280b308490446261840d09890296052854902da0c240888c8901e60c041918d610a2227a469c8473039d0c065e28111861202940b680f3131e2e9c4b4881a814b05b42ae80f3060202940cb83090222356c60d81cf8d5a245c5d9411186120c04079853102220c8c3a5914082231d2c5d340a582da0c042a486cd039e0c0c383819f0e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c400182af176a0bc400b83c50a520484841840d005203ac2778e390b2e45045598b35144e036c237401781823c3c001803f0c761914052855901ea05b432587150d961b841ea830b1de212e46e08ceb07ea0d9466a803f0c9e126407a801685e3298417982f116890f561f08f6d1fed03d657a86cb01ea00fc322863b177e29b43ad435d8d9e2a1207ac03f0c7605b438a86cb0dc203d452e80b281eb1b2c0728f2d0ccd0146184803f0c9e067c0288a01033a065c19580a50ab214c4325816d099605dc1ae8bad177e16941cd88330db63c9c823896d07ce2cf45f48d2b028220ac6858cdd0a3e120407a812b0ea60f541df896f00fa137c25a43d5975a05040218bbf16fa0f5431b8a2b158e136c57943d58d7e13bc66187690cd61cb21aec35d0dc220ca1aec051033a065c01f80a50ab21914325816d030e3c6c41986cb0db20d740c383530502417c52e90831b9a09f424680731b4613f21aec19f014a13bc33f8051032e00fc3278187106623ec365864502da132c0bb835304fa0d7429484b909590d7620684ac80a300fc322864f0c7601441ae839b0eb62be403e837515a1014601f835d0dc201421aec03f02da0d7441943c3816641321aec6cb0c8a0d4c1568a5d0e3509b659a83c308dd057e30086cb06b900fe0af803f02da120a0afc3d504da0c2401f8ba3175a3c9c61f8d1906122eb42d28f0f167a0504052855912da05b48238201177e14c42658177065634ac4158d0b0dae057c09587550f060c7c11a88c3054d09b601f816d04da120e18483e997e202fc5d643d5832e00fc1ea426d84da02942ac853115ea0fa436d803f02da0c7c1848bad0c021b2c79683d512da411c793832b06a634ac313901910563e242078d0b1dca1ea421fc48d098d09b655180a515ea0fa401f816d04da3c3c2ac86db0d9606847c18f9f150a3cb412382550c4e281421f84230816120a136c559033e09b418f44bd824604840358fae84db3c3c36d86010d963cb4123825506a6189c88290191f1210fc207826d0907120c8a6440f881e4162241ce091be2048c84180731fe910fe26f8a8c87d300fc5df43d5861232321cac761090624e21aec639051b039c32e426d8c720f5420585fc83e718e43ab41d79aca38046b1403f807e0a34370816d025b0c245a78ba7017f3c9c82380978a6e03ca01fc12d007e28940f94095a08e02d435986ae807f02fc01f8649012a04b42968c0b1e36182a04ac095033e2b5a04ac12d0a52029429680bf181612e4787803f144a0c2436586a30ab218d40b681770342025404b84ef07d213a46e680711bf2164c3b982ca812f02fc01f812d144a14b460585290972192447d80a5099605dc2564095953e079a01fc12d0a5a025401f80bf025a05b40528d111816066478d84f910ce2c8c8a64095807e02fc09681a31e1e302c296403f812a067c096852d0c0214a405f8a25030e12e46e1830902da025c7f08075007e075c2508b9906ba450204bc3090c0219543139141208e06345da4095817e04b451281871e363c3c052852d0d9614a43518559012a13bc04b81f599560f546e64097825a0c245128ba7025a14a405f8a25030e12e478d8917014a14b436586011b860254277848d0d462ccc51d88691e1e156432a862710fa17743978097146a278c18481f50bc2373409e872d0ea61cac39e8613072a068419584990a6205b426581771e4e411c4b686f707ce20bc41587bb1a1610fc66e86d700fe02dc07a89b913f2074c136409582da02fc0968a25030e3c3c78d80a50a5212340d081770a5a0c242ac860109fa025433f86cb195604746d48c6b030e3c3c1a9828b059502562ee887d0caa03a404a86271e9902fe05f86e1051b04b4296418f9e4e411c4b68b0d20a102fe096852d014a14a424686d90d96063c31f86490c6a3e7c7ae816d097a04c45dd8a5d209a3e247d3854d034e079c5e3828d017e21740d884ec851b04b405284cb02ee0a322a6c0a502621b2c2798cbc897b04b429680a50d96063c31f86490c6a3e7c0b684cb02ee068c0d08559177629747c48fa703ce0a361fa905906da12b20f3ce4506a5063e0f3812d0a5a18043658f9f02da069c52e818f0c7233b20c7c601031d079e052812d0a5a14a424686d90c021b2c0f3813109e629743488879171202aa0f3c0a50ab204b429686010d96079c31c80e722660f5482641e7825a3e7c0d0852d0c0205b40c7cb230ca904b60b68f7d031e19240f3812d0c6a05b438a81f3014a180c3e986cb0db202440ac816d01e605bc83781050d5a0c2436587d30ade265426a80b5174d07ce0cb8aae83cf05b47be8411025a063c31a816d014a1c5436586d90612079c7e48e450b81079e210860300de01b43328425048a1afc837412d831e19240b680a503ce1f4c0f98f0f025a1c5436586d90a4a048484180290d7e24da0f9c16d143104b60f380a502da063c38a86e10db219243e986cb0a4a302c84186bf0c060484014812300e601c42df828d097a04f478d88fb141e0c242a68d1109de04b45de8bb5078a2e2c59a81f316f629442db454d83ce05b40c787150c92302c78d860b06121b840bb819f05972e645c58b35131e4502146c42b153e3c0a0f3c18f0c6a180c0b680a508221084165820d0a9a04c44a687150d961b642f88f8903ce0a2c1468301034d) (q (ReplayFast.packedGroup 6 0x35c2b1846b0d96183c3058f890f423c3c02e867922723bc435184b91e360144183904d0c82191c2e08fef00de3a44122835503d60a6c09a833b0e950e6e00b826704de183c02e86eb0d56106c307860b00a2266a137c05d04ce0e6c38983e104dd0d6617a8b8c858f009400d8023045a213a137c01706ae0cec5da426781ae01741338c3d0d9a0e6c37f86fb177e14ac302803f0976129c304426781ae017452f8bbf07361c5437d82c681af017452e805d0cf22efc0c380d70d96183c1cd82670e021bfc01f8aae84cf035c02e8679002e2efc0c387a10c1e1b2c2b185650c1600fc7c483071fde099c294842108221eac75d825922460d5c864839f1f1a2b02133c1870c1e1b2c5df803f002e3bc48268e9106aa2b0206bc05d0cf2005c5df8187046a30f429686cd083610842088ebd17762b8c02080d7178a20cc37f8bb504a609641ac8b991fde09bc13387f90f863aa40fd8b7a84cf099c560415f9c4a057a1cdc05d178907b63028623209a039c79b41599d222b0208ec9991f12103a02ec32300ba1b8400b871302b2005c2b2832300ba1b843078f2d07361a4c1148357023905661aa8d65023b0cec5e740f58d7a1582069c7050a85017635783230c1e3cb41cd801700ba03d4356405d8d5e0c8c5fa86e31e5a0e6c00b805d01a61494841860b133608fc51f8fdd1c321af42b240d380ba2fd43578f1b1e1e0c8c371860f1e5a0e6c33c801703da188c6428249147e0acc15685f31d4614a425c84a701a615846d484cb08060474788813d1766282c0ac41f582c223e2069cf0f002e10cc1a8897301a507b65fa852900ba2fd43578f1b1e1e0c8c3078f2d0736005c253860b0ac615944cd8f370b8210cc15982ad103a3a8c069c1ed01a50176357832317ea1b8c796839b002e01742928473210618b4382856480bb2fd429483a10c462fd43578f1b06461b8c796839b002e07d42218a3f0646183c5fa86af09720e84311839b1e5a005c3718f1b03ea110c1218c950456111c2e6805d0e0a1aec2c3854283eb3c3c31685610e0a07d202ecdcd01fa017462e43a197ea14a45fa86af1e363c3c1918f2d073619e400b84b9094e182c2b185650b82209c2268443192a44041218a3f04561dd41ab89e30742161c09a833b1595073e6ee81ce8d5f0c8c3078f2d0736005c357867919e91abe12786ad848e182c4cc899b1f122ff422188088cf3005c0b546758df61bfc54b466d8c7628fa335d0a7013d197620d8f228cb31a8c3f2872284370a2c10d459f90fa167c8914647804a00a46ed80a68c8301b40388f468c6f14b4647852a864f17f447c40f5849e03d419342c79eda14b42958611094e12ec07e86911f320b1c0db82648c5b15847eb856481a705ac5f7800315862dac5778b4901a62d02309c52b0a9214b2305c6230c4a15922c4c67319f1097612e858904c510c62f28a631a4a10c22fec1611225173e6a48b6d0b9e14b4012802314de29b442745cf904e352405345c98f9e14ac53645c1875217222a4d0c10972418225ec0231b9e19d2135c26b0a9111b61af816e86cb1dd487241cf97c22c745778b411bda002c5f240bf9d620a5405f8f0c831f1cec47040178612005a05fc6bf0c5902960fe8205182102562948bf4802f029400b8803012a005c05f40399316269401c89968183030478b415996d62d045f5898301e212f205ac7a31a55025600b85b7002e063c29880a50ab615640e7819702b21b2c3078bc517662fd45ea80b5012a1b8c1b286ad0c59073e5d9896d1e4e411c30d846d039e173c4c545b7863e2f1205ac0b5176515362a081a106a6189c78f8bfd21f6266a05fcbf7017e2eca0c7c323014a005c401818f0a9a31620c7c0a5002e200c0528559002e0c8c0c7454d817e30e20c7c18f187115067cf8d4918762ff2178c2f114c22d2c17a8c1e89b72ba456144bd96822bbc01a8b49141112d65a0880516390e261c486a70989120e25c80f9012610aa240c541107907b60f681ef00e22352235c6790d0e1a04345848d210509de30e8276885b24a4495892704ea24ea1f4c6010d961afc310866c800b2d5c5a98add000a2d621ead13308fe0f4c42c43a183de37ac1d090db08fe19621e1ca0515090f062ef8d8082db288c29a89fa825b0eec1e08c60800f27c4376800681eb345c6b084bc802f0c240b6801707d205b438a86e1002e04b2028c6cb1e5a00fe07283c2802f0c240528051002e2eb40ac8559007e192c0b680f509be21947e2809481eb03d40528051002e2eb45df819102b2156401f816d02ae0e6c325863b0e2a1b6c04a85770d7e0e8442d908f1f8a38a46078de709d103d601f864f01ea029402880170c8a18ec0b68f5319a203e432387150d4637c403986cb101640ba028c0f5002e169400b8051014a156401f816d1e1e2efc0d087150736191431d831f02e70ab47968ff6802f0c240528559007e191431d816d0e2a1b2c37086d9002e05645d3842d0129005e052816d007e1c5437080f500a21564327801707aa2b34564817308d603cc793904712da1ea406386b31c4d11ae77880f3208e25b430d846b17610f560b687150dc203d41f0801700a22b345648365831a411a00bcf1b1e1e02940b6803f0c961c5436c86e10d9603d402885590c8a193c31d84cb11f606847bb83d50616417c52e8bbd1fee) (ReplayFast.packedGroup 6 0x3cc2d6851117de15ac19989b50a0a26f22d6c55f086605ac0c88b4100a206540bb82c909322c745618aef027e03b450e81168b47045c73d8742896b3a9c5618aef10fe12d22cec9af065a27422a9c0a30649120e0cb816a8833038c20c439b82f20e6a23ec52b08fa180c241454d8d9a014405889b7031e1bec381842517e91486312855e89773f742b244a58c0616742f8446d81622eaa232c4f31e15108e10281f703fa2fea1e1c3c512c90dc62f385ed0bbe197a1b2c153145a3ea42d6423f8bde179c2f685651c7a158a0f6c5ef0bce17b42ef8cb90ec60a520e0cb6b163a126c4c1846517dd047625790b281a712bc28840cf89c209ba066c9e113cd028e028831d019a1c5436686230146033c12385b6819f028c028831d019a1c54311860501621bec54b86cd1066033c2f8852d0a560fac1f783ed01a6156c87b81ad0d22129c3ff8491038a40845a88b21121243a485e40d387da0fbc08e82c305aa06b444080490382034a067c0a300a20c7406687150c46181405886fb152e1b3441985ef045608fc114822d0a5a14ac067855b21ee1ffc3488ab9058a0b541c0861f08561314290826f2179033e08e82c5019e0b540698880819f012406784590c3d047605886910cb61294860856081a70b142518135009626fc30f40a380a20c74066883301a6093c05182db1919028e028831d019a1c5431186fb01a6091c3668999049e18141468fef1f1209540588a97106608d45f48ba301ba07b42ad855d023a3a0c4ce82cd0d220dc41fa80a319ee068454283c304d2168c3f4898312ce235c8528b8083db014418e80cd0e2a188c30280b10df62a5c069824f17461b34123828d17d226644198ebd191a0b3409c8691026a07b470c8423099613a462741ed86e23af406e8f89209a0fd47c9843308a20ee458c84d117c62bac0058b3c81a7014418e80cd0e2a188c30280b10df62a5c36688330b4a0b6c16a82e3156203f45d6869101a609842f8864b0c9e0ab40f6855b0aba43dc81e8ff717e6046c2548a01040a303443483df18f22fa45f68aeb0b2a05240208d9f0b6907b62d28e2f0be604d42518bce81a7014418e80cd0e2a02c437d86230c0a2a5c2d282db106608fc64640cd819a096c127824701a61b3425d81ec836b2f7c56540d397ea014418e80cd048e096c127836508da06d416a890d01a629dc2ac805101621a44279854c81a729dc296855f00a202c40698690836b11b40bb8bf500a20c74066824f016214b429584210822028420d8a770aa6367427084d909ba0b0c16282cd036a294c02480068aa7014418e80cd048e096c12785cf0abd11b65fa8051063a0334127826686770cec5ea436597ea014418e80cd016214b42958aa311d610845328b65098a0c0453b84d886030554750830c81a7336436040cd81a609445fa80cd0d9a014418e80b106020b5448686911992100c38287031e1628fc66d852d0a560fac70c840907de046424181a121ee3fdc14190210c3d0c06069823f04a209245fa80cd00a20c7467a80510a5614b43668623056a11f4082865106020baa069cbf5019a1b34028831d01620d946b582d5121a034a1b2cbf5019a1b34028831d0c463214296852b0812104c121836519e9034e0698690860714b42958611060510c622c8a5286cb0144058835f02de24c4162873b09be3e740aa82ea819b014418e80cd055a0d9467a82d517ea08fc15a8605016211b453b847d0a5a14ac3098431094e157c2f8869107de13cc7a6447d8c7a1024296446d80a20c7406682ad06ca2fd467a83570c2618b21b2c0cd055a05ac0cb8bdf17a90c062f8902f081a007449883dd0fc104163448105205d03362a9846d0c0a014418e80b117ea33d4171826114aa0d942f6822b04520f0411683db0a5a352423e84131fca0d4c0d090f71eca052c07b807714a60c040668fb28aa7014418e826717e911b63028051063a05ac0cb819517ea14b42958c931a92157c23685e704c20b642a1446d891a02c44cd84130aa6131449882e308d9154e4cd847b0c0a137c287906f1542154a235c6010c4611ac7d346098c163e9a2dbc4250a59161e31a863f1f1112ee3118bfc88d7188c30187570eb6195a1d0c6030c4a1d6c6a4439f8cae266c30189b68737214c600435986b20bcc4fe435986b22cda178caa511d90a6e17a8b9084e305040a48b3a84df311448d42678aca352429642458f0a299a0acc78500b22a72091c1fd147103ee2218c6a81af0e3c553405180a20c7c52e80fb0d96014406b8f83063e005c300860b0eae3e9c7c48cc71e0e01bc03686570caa2efc36c87130842109412285630f56159207dc0d700a20c7c00b860b01f620cc38a86cd177e14b421280b302b2380207dc0170c16035c028831f177e30f4501852d0d9a180c059865681af005c06b80fb0e2619e4028831f030e3c3c1aa805d02431a945da40fb80a216da06bc051063e005c33c8187177e3c3c52f860b0a5a14ac3098603097612e425385650ac20c2435e840301fa3734039806b178a20cc02e80d7085601946d083ef1e220bc41388d4511cd035e406915280bb2ed45268b3480a3017452e839b04de099c30786cb01ae005c389860b0ac615947c4805102460484039806b005603ec0538fdd07d63aec23987a51d0213a2028c26f002e0e6c13387130aca))) (q (q (ReplayFast.packedGroup 6 0x2eb4646864b0c9e18ec15b8bf314022fa40488269040a0f1c0b7855f01d610cc05e8a390e7a1d1c3a8811701ad00e60838521205d00d601c89ae800b028c0028f830132066c0cf8177030a01441648cf517aa0b6c1718bb316d62d045c282f301e207f43c74005813205dc0c280a300a202c4002819d006a132c27984eb09e21a4416a82cd014a2fd467a8529140610842e240a5864a358467a8af90a8500d604c8005033a04940c280a30a6203cc01a8d791eca2fd467a8bd517de14ac052846b0ad502961998b6f136a1ec44de4035800a061405185531ac23c2c67a80ab015a008c003c06b026d001604c8177030a028c02880b10342029480a80b50996156c091839b1b7e183450184210822001c16d82d505c60474274835304fa2dac01a8bb313e2073c13882b9000a04b438e80f10e9a074a003c0a5024601441cd8dbf082210840518a030c1a026405a855b202a06140d080b10592001c1a9827d036a27c416982cd148e0702003c0a5024601441cd8dbf0822028c501860d02f2026405a855b030a06840bb80b109b2381c71082c3059a2cac6788353050e001a1cdc1792189073e5848c6918e61d046374123813202d42ad9015014a06140d08051016233d45fa82db05aa0b8c08e8bb309d209c40bc852b0c1a0d4c13481cf15862bbc5f08b851bda048a0e7cbf508120eac6a14179814a028c25a40b5814a061404c81a10146014405880b502f20d3c3828707064a36fc3068d61082210947c48cb9165608cc0358e8f058641fa0bcc0b50b6a029205ac0a5030a02640d080a300a202c467a82d5016a0d3c3828707064a1a4407e860d1ac205e205ac0510162061467a82d517ea047416d8bb304e22fbc171809901e6136c0d0832b014614c40e7856b125e1cc45b58b4115de0a841b180b50f3e26ec63f87c6839f061467a8bf5014a3584309855e82f3125c81e8027005a4372052c185013206840518051014a156c3828325039e05e404a40a5830a02640d081770146014405883bb16060fcc16a84d909d202940558af9015a2154012808700da3bec0f5910f06a5029617182db099640545fa8bb307aa2fbc372852904e21afc24c84b906a621a4864812d09b6029431385c50c9a0e6a052c0a50fad0e6e1cd865307b608342df43f397ea33d437280ab15f202b47fd8fa7004a01b47478cf1000d0eee0c280990342028c58183bb015602240438bf507e617c4319855e8777014458181cf05c60b5416d809901e640540bb8185014602c45fa8bb30dca04741388bef083212e42af8433077628045b58aef15862fac4c18b851d3e07f439c8eb288331ad456143bb8342110c22585f106a60eae13e828b0735073e04c8177030a028c5fa8cf50dca02ac57c80ad1ff63e9c01389f100de0a740e78457075505e605882d50d22129c7694099830a01442a9817915a602641d0ce2f19e90266028855302f22b4c04c818501620e846df860d1ac233d416a811d17de0eec2b086290d262b9c58f43bb8c463f5c20c8d770cad0e86028855302f22b4c04c8185016233d45fa82db05aa1b9429484a708061a442b0870508aa11742a141798aa60264051846b0aa60e846b080511b7e06140588cf505b60b541718e2f023a2ecc0bc8bef0c52132c2748be516d62b0c5a08b8507762ba40788b7d0ea6074a1d0c55301320614051805107421af423583d599ea2fd416a865b0a510e862a98099014611ac0288099030a02c467a8bf505b60b54717811d176605e45f78629094e1a443828bd516820bcc479409980a202c42a98563013215941d082d509d218341f58460874302642b28185074233d204cc3d50a52028c0c280510ac60f542a68e2f01620b5427484cb093212e42b280991f06280c57c8a7d224502661aa8b1f11c615942198ac301321eb22a6c55307aa1b940c280a319ea3e0c50180ab15f202b47d38025004601ac03683551d1e04cc6788b1f000d126e22a849a87ab01441ea8552893718942268fd30cad06d627484cb19ea3e0c501842102f217120c2c0a300a202c40c282db05aa0b8c07c81b509b213a40b58197032a0644386855315460f54372902f093635842be91310a85126e29484b917aa2b0c5a08aef17662e145f78bdd17ca3a9c57481fd1ee90f560589158800b2d0c0fe8004836b061407c805105aa02c40da83d5218a341c3488703205e1b945fa43d5830a06d45fa83710a523f742af41b5830a03e402882d5016206d42a98bf5094e1b943488703205d06d6028818501f20b54058855317ea129c372855f0d2218ac8174185814606d424d83d51f0602148a48fc900da05ac75881970a9a061411944b59ac20c9224dc55b02d50f560da8bf507aa14ac294851102d6065c0ca81910aba03cc2a78d5b0766259c0b5817707ee1b94311902f01d62d045f780cd1bba37b45f2812b08260eec3a78bdd09361e9c75643d5836a2fd405185530dca05ac2ae854f032e356c1d98d611fc606440ca81771d62126402882c90fde188c3408091205e17c4075823318920ac413d83d514022f545a08b9505ee2c745778ded027e168a0dac0a300a202c40b58177032e06540c88eb1096a45244db8fc9031e01b406885b50d7e3a3c0f58295036916d61d0855e8b5b3a3c17544b582d606440ca819702ee2f542d684cb096916b60b5819717aa) (ReplayFast.packedGroup 6 0x15dc0038e850ca9001e000803b000e014416c85eb0bb20c941308a6d08362892003c5e10bb2001c329403b8002022c3cd803900821c4c4d9864b0c9e01f41ba85e90bb20c94127842b144a00ea045c0010072010438988330bc217640518655129a02f2030c061011502f62f585e1052e1a34646805b16ca293c05b8aa3217902de2f585e1052e05ac05b40a38072010438988330002014432480a3006a004403e85eb0bb215dc19280bd0aba0ef4296852b07ee106c24c8261198a2a0412240bd82d601fc88980b51ece02de4d384a3151e292c5418a8901aa28f205ac5eb0bb209841718c808147010401c87131066323203fc5770af6217c0f7844d1c8d016e03e83750bd21764570404194ea000201dc5d90bd201f41ba84270aea296c52487c90e12264452b4039800229d479e8714806b296c0a08a48804306440b5400989320562003c86f0cad00163408e99098a104c29640018146000436583248003028c0028021000e028c0008f830072001402885310e2a1b8436f8c0b05b62eb4834800903361564646830b06b200d40794009a0d200242b240338dc20c92003c005000e028c010c7130649002622a845d1919001e0008039000a1c5437085630336067c4438bdf179d000600280a3064a1c4c00280a3064a1b7c3708021000e00e4028800103e61c6c004803305a60b5416680f31746291c02088cb0075010602882c505861a3c341819d06a62054313806f00da016c7038fa71f1219540d6838309fa0e9c2df403380a2028c0038005064a1b8436f8001007200240588033034213cc2dd4033800e014405884e909b2028c00283250dc21b7c00081f3007200240bb871b004206741a98ba3102a01b40358e8f00823e5408f86bf005200ca020cbe9175a080405a400981621ca42b2860b00123e2427483a3035900262b2860b0ce23e9a000c00501460c943708021000e00e402880b118160b6c16a82e31eca2eb426c84e9008205dc0d080090c96193c1a98bf3050208145008271167a0a6c00040099eca06840bb8bad05922e8c100835304d22e8c4f18aeb0ec22e0400482a68003279459e8be907722bac4ec8000804301440038039000a028c05883250dc21b7c01080b700fe07cc38d80bd05aa136432d8efb1be213cc0d08353102a189c0368fa70dba195205ec7230cb2232c26e82c3058a0d4c40a862700b63e9c7c4861e816f123405886ff08063e9c7c482c3058a0b543a483810fce331a03fc051016215940f986090c16124c5b68fdd1f1206b411f4021800a028c19286df0dc20144003848d0932132c01c80b118160b6c16a82e3175a1364274865b1df6100c279827113ca0084325864f140201040d08cc308462fa41dc8bed0ed21f5a020c355026a1a945e7402180a202c46f88c0b02362e8c01081770ab206841a98627008203a432a83d713190106324858f0082101c635828b131901061e9838d08fe00b4036803383d62632010c3551a31001e01c800501460c9437086df017a05dc07980070a22008402086ff217a1d5c3ad8f6513e200cc5d140418146001401c80bd000e008428880f302ee0c9436f86e100a207cc38d89f1174600cc17188550abe19c42028467102100ce5f48aeb16ce2fb458c807f125e00cc15182a5016e1ce402081471ff902d64b384d10aa9008628880f3064a1b846058f65217a157c8308bed0d6a2af2003c0bd000a028c19286df0072014405880210dfe1bec85e8103016a3e240038cc6816b00140108039017a42f405183251e16302a010c00501460c9436f86e100a200840f983ff0abe12cc3128b6d1f4e3e241f58d3d1fba185c66381ad013212a447481af0b59008600280bd01460c9401c8c0b161e00e400280a3064a1b840288c0b05b62eb408d82e305aa02f40bb86df033a035c28380210c96193c5f98a01040a157c2198aeb17d225bc55585af157900860ce80511816046c0bb80b10abe10cc3128021131a03a48a6820d07ae0d2c1c84021a0c2189432480fb08f211dc2c780ed0d0212fc65b80b50042009c119821b00ed03b6254839481af3a8414e81df0a2e035c31d82b705020d9436040d78a42311205ec00501460c943898562807302f401c84cb000a028c02880b101da154c37086df0cea05ac0bb81970322043c08682db01f2035c817410fa2923f247478c8c821b2bac5e789891d4e2cf458c8abd021e043443f812a81db00e400280510aa61b8436f816b02ee065c0c88eb101da0b6c16a80f91df640bc31d862703de2632076c6df0dc21964166810501af18ec6464039800a01440588039032a154c36f86750ac502f60ca816a8073001402880b10aa61b8436f867500720b6c07c85631a36029631d902e8073154c00286e1014600e47e4816b1d1e065c19b40398072144402880b1000a154c36f86750dc22bac0b58177032e06440798bcf12ce2fb42b58b3d06720cf458c8abd01da21fc0944099a246167c7d5887c807301442a980050dbe02c433a80390dc2028c04c8fc9053a2a8c261409980a2154c00286df016219d401c86e1013212fc26182d501f2029425440b587a600b400f81b3195e0e3204cc0510aa6001436f80b10cea1b84051816b013203e40ef80a598ea40ba04cc19702ee0a747508e5f09320144058867500720b245758bcf0082132428b813d02aa)) (q (ReplayFast.packedGroup 6 0x199c7478ac0808318e400fc0e70836199a005c4a3000f1c54628400580060214000805101620b240b58177032e06540028feb154623842a7801d058a07a455d876713e2001c29585290d9618042088421031e007c26584d909d202fc5ef8b130b3226045e48ae5166e365c005401f8abe02647ee4007800602140008051000a2a8c2a788e1003a2aec08382c51fd6001c36585db0bc60dda003c0850002001c7789074800f0144058852d0e2a352472c84d90abd0016000805101620102001c001000a2efc0c380510162000c01d890d0d9a001c00f852d0a56180c08c84b900be1bec419864f0d2243dc21582c3100d017e0008bc4803f01440588001000600ec5df801f0a5500ee3008eea803f014400f82c30d0600140008007030e046c0018bbf094e2a2c5d384af0972046431186cd014a306c3278645007613f4296804f12ed00ee0008bbf00763864296403b8be23f4c13d813506b223ca00fc005000201440c38003177e129c36680b10169000e02880b1000a00045e287150d96001c322864b0c9e0a845df81870006007c294803b21ee027c341868f05860b1416b8417100e3f0c5de842b09ea13f402f409f800a001c001801f00a200040c380b1178a1c543658bbf0a5200ec0d0864f11f61914325863b054204745de805f099615642748f7712123fdc77085970be210345da8b5f15662cd45c58bc301e2036c0a181f905ee09b202fc1a1015e03cc2af88870ad63f744a7818d19fe087413b8cf3120100ee325864f0162158c2b2827f21820fac89184e907960da41c5401f800201440588bc50e2a2efc32788fb0d9619141aa835302ee067c13e852904620fb420683eb0abe132c256804f035a13a2001c001000a01445e28715177e001c32788fb0d961914325863b030e126408c811b0972129c2578ef11516007c00181a121ee00ec34182c300be157c7bb8ff709ee03042f8405f88aa030c218403b81c202c4173820f00ee0f7c27484590abd000e5de8003174e193c3258917030e158c2b285c1086609fc500873f00760b5c10488690846429c6b4403b826a132c05887bc803f2ef4001891706aa0d4c0cf83e1055e0ac413e8281140228d40ee801f1c7221a439587bf007610cc2af84cb0fad00ee50090a708e1007e016801f004a01dc1fa845107bd001e0008005177e061c02880b1000e00ec3668623203e14b4295890d0c06046c02f82d1061a1a4410c86fb0ca5017e0008007158100ee0038001000a2e645df818700a202c401d82d102a20b7418687590432027c0028007007601440588001178a1c540c38151061a086416882dd0eb23a5c5df8b9909723bc402f81a11fc219aa02fc03b00a202c40008bc50e2a18040c38151061a3de410c82d105ba1d64187860b0aca45342268295014500ee0008ac0800f000401d8001000a2e645df818700a202c45e287150d96180400382d102a20b741aa83531d1e3a5c1868759033e189c02f821913ea0a6443e85ef045e02f404fc52903960fdc04f40bd823212e47788a53088e11fa003c00500022e9c1aa835302ee067c13489e3000e132c5af8ae3166a03c47b9814106dd001e0cf800500022e9c0288bc50e2a1b2c5cc8bbf0abe02f42948fdd0516001a05ecbbf030e0f840bb8bc50e2a046425c82cb0c021b2c058804d0ec60a2c17382c3109d02d66518690814b000401dc7011789001600080510906022c01d86cd0c46407c296852b0c06001432f8eb114261b3404880b102de04147c581e905d2338c1c48111047a1e42002c03b0d9a188c04584830002407c29686030cbe000480f86cd0c4614b430180910a56000402880b102de41bc33a810503d212941e082e90422338c002403b811600ec05a80f9000201441b880a5017a180c0678ef10e2a2a4c23e40cf81f215f4295905d0d96189c81740bd8a5a180405e40a581f205bc00d80930c0a02f406783030d96029472540cf856602c43278caf1cb6046c29540bd8a5a1aac36580a4816b01440008483011600ec07c8e711d6202c41b8816f21c6358c00d8ac105a20b7482a8e8f1d2e1d7c25c85090b26028e250826b179500ee0288001090605ac0ca80a301622f1438a864f11f6192c5e183c71402284c31d86010d9605dc5da810520de40bc17480eb1d1e2a2c671813d016a416c134803b099613a45888b35086e2b8a01dc73f178a192c5e18c25086600ec36085950866169c5de8b35073a2ee205ac2ad17bd028e241816b032a278c0008b9900a202c45e2871502ee2ed475880a307d22b047868b8b16222cd4571813f07c5028e051848302d60654000805101622f1438a86010d9605dc5da8eb1184a1894082906f05da0ba4360821119c607442dc8bc304062e62051c00109062ed41f08bde811700045df4041a1ae326a01dcb8b15c62acc0fc8a38800f15c44e5400180023cb401d8d67000200ec3cd800700a229b402083250296012c2f48c09060611ec296404194da012c346805b13ee0bac296814d195d00ee003800114da00ec02083250027004c050852c8083001c00080390b9100ee0008051007602d4192403b8002001c01c8a6d032214ac71787ce807317842ec80ce800f0004796805100760b6c01c8001000e29b40208d6700b501060008a6d0cfe193c60d84831902093c5014007807600042f085750bb2) (ReplayFast.packedGroup 6 0x1c00285e10bb2093c501800f00661942007c87300133d64079400794ba29d43708325000e003c0e48a750dc2002400780990bb21784002865500a614ac29687cf13e632bc1d6814f0a1e3cfc4cf400f94ea1b842ec85e10012195402985eb04c201f41ba85750fd5002652e8a750dc2192402d80090aea15ec01f40098d1a3d8c175800794ea1b84191400594ba001420a80070bc2176400486e10ca100261928005049e016a003c0050c9629d2002cf2d14ba003c2f085d9000a31145e940058bb2178400780110caa16cc53a800100fa007c0038021008e00140098a030116289429583f70011004e53a8833001e17ac2ec80131e3a0982010c2e30645004e2f585d906460b8c13083070026020c0d0807f016d007e010806e802329d400788330e2a0c9400884b10bc217ac2ec82611546004c4a68297149e068405b401184323a8a007ca5d1e56297400f8f3300823074000807d006e15dc4af80a5007228942958e5f07ee126400880351e9201646628a811bc61e140078a91028a291202ccf49006a0044002805914e500e600f8041014a3ccc60e800100fa00dc33f85e10d161a3434285d90cee02a432a8039013e004401a8f490ffa20d403c8c31037e0fdc3938735013a28da054c5e10bd61a342ec82eb065209840298654814b257c03e83750bc217ac2ba85d902aa02644198715188a195428b8fa50cba09843f54041803e0f743328e21093215d42bb8f8d007200d400881f11e6601f453a8a2507ee091200fca5d003e1f3c514401f8bc2176432980010f9e17842ec8657003e17842ec86570bd61dec10982610f9e0102051c3331169011e03e83750aea011c3c68838813f0954501409980fa0dd433f868b0d0a15d433b821105b20bba045ca5901b228da037c5eb0bb233f41924005800a1f640fd8a7a800f001c535404180fa0dd43f687c1112900fe12a875c804301f41ba85e10d1617641bf82db065212f412783071fdd007e796852e800f052452d40058fb22a1a001c05101620004002803b0c461b340018021000e007c2ad8f0b009602c45df805f0a5614b430184251f1209bc72c868f0ffe06bc176401f816200ec00386230d9a012c7178139177e0ba416182c5026626fc0358637197d001e0c38e2f0ab63c2a002c00b000e0004028800501622efc02f85d70c761ba461e4005800600fc7b28005033a0004028804109e6007c32d404180063c2c01fc007000600140cd819102ee00045df803f083610442108bbb0082132c27884ac8083066c0ce800100a2157c3128fdd13e63b3c05882e514e207b201fc00100060014003819d00a200fc27984eb15823a3c16f86671fce02b201fc00100060014028819d158205342368b54800f002c0018005032200045df81871eca129c25c804b00a202c401f80070c0615242af84f109e6215c34881ad07de10ac3278bc4800f00fc0008003000a06445df81871ed62ef47b28499094e12e40cd80510162001c26584f109e614b434887650c021ba486482d110d2193c3258ba714020f0c43d8149144e1f5a01fc003000a06740c88001177e061c7b284a700a202c400384f30d22007e1688ac0800f000c002800103223c2c0c3400580160004001800500a202c4717813905ca0ba4162813300d6007c056824b000d007e00080510162000c09c8e2f05d20b144df8005177e3af420d841122461592003c0010006001402880b1027238bc17482c5026601ac333862706b62b02002c16b1c5e061a001c03f0006001400386230d9a157400f805f06ba010200fc003000a014405880010076001c03786cd003e293c7c1901908222efa00fc0050d9a000c31180510162000401d800700de180c85e801f0cad01be7cf852d008342f45fa403f8006001400086230d9a00fc02f8bbe807f010401f80050d9a000c75e80070002188c03786030cae1c04747813503ae128c5da406f8082001436680030c460262020c00500022f143808ac0807f001436686230006000400fc01f177d001e0288001010a188c36680b1154623840c781e90df61d9c1cf904501521b12002c00b000a00fc001808b00be1894003862703a900fe037808b000600fc2088041203241da020c00700de022c001803f083610842088603000a000402880b106a6068487b8a851f06020c31289f308b243fc02082191d2e3a747c686830d1e1ecc0d6406f8116000c01f800702ee0004560819f06a6189c212828b134501066738cb8807f00fc294808a807f022c00380050006000401f86031de2106c38a86570782189c2a08f4a807f022c0038177000a000c000805101620b247cf81a1007e123429686010dd20d4c02086270cce45347d3806f03ce441471b8bc71f2216843b286e6807f000c01f855f0c4a02667478666807f022c003800500063e7c0d08f5d0002014401f83530c4e199c00f914d00de2f1438a85870c7e02ac40b855f07e2391201fcf5d0002014461e82e90c020b0c16283530abe207c31391011f4d001e003803f0d9614ac537405f81ca02cc333403f80063af4002800106aa04d40904007800e002e365871514ed001e003808b000a000c000805101623af402f82ad0c0a0d5c01f81350c761ba4005405f81ca412470084ba800f022c00386cb0e2a099a003c0050006000475e8355026a1a940038ef10c16)))) (q (q (ReplayFast.packedGroup 6 0x76c4f9423380e2157410bcc89042d076e0ef8d3b05f904561c9832505cd01c6038811503b501c6038855d03b607d43898c89139a22d449589b1066a251a038c07103ea08cc35d8e2d085908ce2ae8f1503b5080e13a88da83b707d40ed832d00e238b4496893d06c6349c73041db939e1b0c03881f5125626c44e285fb07ca076c2298fa51eae0cac4a38d0d08c620844e6877d1a2a0ea472a81d90c9209cc05788be83b726f43c080f280e3076c038893d00e2080c0ed89cf1f4a07d46c387991a1e285c4ee80f31b7a2882038c1f5046612dc11982a304060a842ae8fa5128e0314364807111e908ce49682031f4a24cc07987811269080e121892b0486080c1a781f5124e08cc6c9424384060d3c0fa82a3096e251a119cd57104a3432101c34f03b6080c1518960840724f40edc55d054207d431787130c021734644870f08a63a4c32b90cb065611a4079820303b627541198951128a24940b0817484670a8c49941db84660a8c49a85330a8e076c4e6423392ae121c29982330a8e250a119c03d0802248a101c89d0546225a0fac55d03ea08cc74941158aba1bc2074c1e9035a03a408a839283eb07d42ae82430406085c38989ac842f36641f5862f0d9a33ec3878d4908a6085c73e81451941080e2ae824b0d7a080c389862f0e1e0cac079898b128226844c989a5115a0894400424b8aba07d478a89ac848b091470542438aba3224119c713040726b40fac1f51282080c69989a1132603cc3c089a4840707d47ab894083eb262c4d28863062d01a619682bf0eda0584034416387d6058a0f4c0b1035a01820bcc611045601ba0b1c61100dd04d66a886d4822b1844037822d062101e603c889f002e23b4079805117ee14e44bd407980f225aa07dc797105e058a03cc0f300f226144bd8713130e07cc44f407992f603cc03c88ed01df059429c8cc1002a343c411881280f3005c44f40699be61984034401f803e001477e401f922603cc0028a2306aa007a02ace2f022e13ea01cc0390b3900160fa85250d46182c002856503f200ec3898fd704961fec43c83f50e6e0d42002c1f50d461b2c2ab805500f213c41258051000a223202ac5570c0207d4292848d0d461b2c02a80610d7e13cc1aa8003111a04d460180fb089a1e845b08ab5043a2b6c0f4823307fa0fe46438203119901562ab868304960144121848d0932132c601817909fa38bc1aa8b1300aa2d845e680ef022905e60fa855704961384002c6010d960d54184813508aa05e43a280048497000c14f4245870a0772121c051111907d663e8001111a07d41aa824309c22aa2121c6a31c2a38bc63e8001111a07d41aa8aa8847f1f7c417880e815702ac2738e1a847b0f1475941f783ee0bd42374233917222cc0b28888845f038c43384490c0615e210dc2d500c1081626785670a1502ee10280ba817b02f44704219834a068c542828f0526022a109c605037d0846182843a841f44d401d420d9176264c107820d10561e4c3b689d6841f14dc4eb420d86c2264a101c9cd02c2059444541fb812205a20edc1db184d02ae0558d6e827702ac09d41f9891a1a8c07641f58d463b4a0f9c5370a3907c631085b91a0107be1988b60822714cc24385150a0a044c24f41ed81ae0d4a0f4c88f116d079e45286b91191054630181510f69077e85a8fa5075d07761168ca883032bac5f8818116cd075e0d181a5069e032a020c88f116e01044e341d5916e0cb445841d38162409201cc03906920d3447c41d18aa2456a0e7c15d03e9072e191804d064907066d3829302190016002849a82bf00140af41bf800a0b1a02fc00500bd06d6002828c820b001408241b3800a12920d7c00508d906560028afe832300143364003800a000a0c7c0050fa106360028994831700141444189800a26620c2c00519ed05ee0028b3e82f3001422e4159800a1d920aac00515b10546002871a828f00146524145800a094a0a1c00518d504f60028c94827300140ef4133800a2ff2096c005209904a60028ebe8247001412c4121800a090a08ec00520dd045e0028a8c821f001450d410d800a19ba081c005205d03f6002825681f7001434940c9800a0322076c005080503ae002866681d3001426b40e5800a451a070c00521050246002809081b3001475d40d7800a406206ac0051fed033e00282e0818300147ee40bf800a3dfa05ec0050e7502de0028f94816b001431e40b3800a13b2056c0050cb502ae0028102815300143b740a5800a3af204fc0051d1902760028424813300146bb408b800a102a03fc005103901f600280fc80f30014274406f800a17c2030c0050d21016e1a288ae80b31acc4564053830e3e7c571404f8aa20574708404d8c0a08a415688ff07c1011e3fa8fee80830574478403f831205ea01cc8f9068a23ca01ac0350072060c0c58ade807300d45b4817f15d900d65e8890516c100ce30e83468043418443a401f8a8a304a009c2b516350046044840e801f2e940d340098d360de2003c67d14d100165368005000e0184027804d009619fc34585770cd21adc266888510d5001e00388410009001e0008a5c800b003c20a8009000e001433f868b01a62f4c1e78f6b0a01003e52e8f2b14ba001c010800f0bb217ac1308324801f001c5038053001300140044007800e1054796805b14ba) (q (ReplayFast.packedGroup 6 0x73c0ad89c4800f00840038a6f0149001e53780bf004202ec0cd8bbf002e02c405b802901e6001c7c1841d1f3e2d945a88101035e05e40a78036800f3e0c1238f9f029a061400385e51d2e145c01bcf83048e32d40a18bf4800f058c0038510805300847c18bbf002e02ec05f80b7083a020c7cf812f0262031406480370d1e00a40c940c9883a1a0c35e8bdf0052189c122403780422efc00b80371f06093c0588061059a3232062c0b1087e3854246838109ce07a205bcf83002e02c404180df1f3e03dc0a58f6505aa3c2c05b827101da077c12a8bdf03c6408205fc037179d02ee5df8001009500a60149021023e081c1868b64809700dc0d24043835a07a40568147032500de0108f9f0106037c01b819f033200c41a98bbf004200dc7cf819f033229bc0628219173e0a141488f83046a27bc5c88b3d002e0b245d18bdb17d22e041df80dd093a050409f8bad05b62c6201bcd71014900c605481d680432d9c2d28bbf10ee2efc000804b175a00dc5f681490b4a03943ed8b3d01e22efc5f88b830086133c0958be90ea602ec01883cd004102ee3ed84f9079a11242658bed029229bc0648177002e06641718b3d09f243445c080f1025616543aa8771017e07841178b90809700dc5f68bbf01ca16943ed80010086012c5f480bb09f21afc2248cef088210ba05dc5a501ca1f6c01b8bed177e00045f8804b00862fa45fa86fd08e6149a025c5a501ca1f6c59e80f1175a00dc5f6814917e22e0c02184cf02562fa43a9886700632f8c0a48bf5157a193c324803117e630fc05d4043967a2fc45c18204806f2eb45378bbf01ca16940a981390b221f6c59e80f102822f6c01b83d90a3212640218be306ce0edc02584cb09be2e0c095874f0ea61e9c3d7827307320fdc2198c98809716945df859114de012c09c404387b2138c010c02110cd00de2d28a6f177e04e40a9803717c6138c13a40378b4a03945378bbf02721f6c59e8bad006e132c2698bf1033e1c142b1403797d22efc2c88bdb077e10a401b814101e2010c5378139157a0fec06d89d50246137c5c88bf103fa10d205fc269052206ac5c8407f889e043403f80be81cb16945df80e51e1e0b6c1198bf5191a38bc787827d083a0c2a072cbbf046616940728bed024a08f455e412584163a8a072c233177e169407282db0416366a072c233177e29bc59e8c8d05060c2c128812501c908f62d28233177e2fd45d681fd167a03c45548bcf071e1d340a08043047a2fa43278c8c83fb07f41008b810ed62e8a119c27b0b4a097c5df82db175a29bc5fa8125167a066c5f8878b1eca066c07b82d505c609f4325864f0df203cc1198271196909f60a580f703361c5471586bd026d08ce0798527196a08cc1da8d1c824b049400081a484f7169412f8bbf05b62eb41718b8103fa0b247178aa9167a0d64078878e84bf169478783091552005c12f40b78d02123405b4275879e145a139c367076e0dea138c4e7015909be35e8e2a84db14b4260426b87020772133c4730c4a180c27f8d4884c70ab411490e484bf0bc45d6425d848622b211fcbf11a5a2f02112c55b02d60012111c6bd00063c52045c247011508260798aad118906de03c845b1169059e2c181dd036d02064778cc50452097c670820903a501ee6a6848b09120f9428f86c70c3608fc2ea87b70f760204653807b0879020604082250446059a12cc6010e2636e203fc5e70bbe038c03f4033857a00ca122c179013d04b61848e8f083a0c74292812d04c5006e00d824483d3006c0f441dd8036077212bc01b12e9095600d8ab684a7006c604424b80360aa2119c01b17fd085e00d8aba83ef006c30f41e5803607920efc01b10a1071e00d81c683b7006c42541ad803606b20dfc01b108d06de00d88428327006c41b418b8036207a0bcc01b100d05be00d87fe805f006c0174077803601da0b1c17b011632d20a2c01b097204644bb404b94221cca024c6cd0d7a02b4295401d800234a200dc1450092012c00d81a300c6211200dc01d003605ba0a2c003108104d6311806e824705040fb405f8452097c132828700bd04562fd85731139042629a8cdc81d301c41a78d22818718bc0fa80710aba030c7498453015203cc07489611296254c3c0895681d303a44ed8a31139a17e409a40e981d226c44de89cf0f022712074c2751b260a843cb8cdf21f9030e2ae807103ea1c4c48a8c891d26005c44e824311b60c5445a40a98aba02a438982168153157426a86d11b321b3431783eb00e205e40b18605037e030c05490c120c20f2c1b481dd03be06b40cc81930c2614ac3ff81088153030c2ae84d50da201c41f5862f0d9a05e40b180d90c0a06fc0918247028a27cc1e880a9022a322c1b486bd193a03a208ac6cd00e218140df80d90c5e0fac0bc855d09aa030c0918163048e02a40a289f307a211cc4bf8e0b1f1a0b9c53882c51cfe011407940a98d9a1aec1d280a91099030e038862f0d9a058c08a818b048e030a0c5c55d061213543688d9900e21814860906107960da40ef81990646184c2558157181209744f94115848607d2061c309174d01c60fa855d0c5e1b3403884751a66366430180c109aa030c1198713031606dc0ed811506422e9c121c2ff00f1076e0388d330aba366406186cd0c5e11d426a86030466062c016905b1d2e) (ReplayFast.packedGroup 6 0x6fa009c0131de203cc0028511178202ec00c84730199006629d81528027000c0064011802e05ac010800f92b62d9a006c00d11be2454467800f11820f9c00688df000a231c079853300f2004446282090a221a7c8568b93182e1f741ba810b0f96026c46d86bb0e2634e460d8013003215840ce80df0612055a008c6a3001a007c46f400f801a237c36580d9116a2274197800f0d52004200fc5251da5004603c82bd000a231c07988cf0a662314104851101720374446400f801a245446f400d800a231c07988cf0a661b2c00688c101b22274113833d10561e4c0db841d0a4a08242b6400d800a233c6c788c6800b08d4365800f001a19ec341868f000a05dc00b807901e6007c01288bd11be233c45a88c1066600cc3bb85d11a562274856882b118a1e4c3dc85c70072010429284c3097e01f406b82ad02f200440d88a548083233c41f883b00f622ea01cc00f000a005c46780f3003e237c45a833306361c8401288c10a0600e42b488ba8073003c002801700f2007c46f80f3004a22f445a8033113a23044678777215a2314286850f04960034341867b0d96045c1998d2b10561e4c3dc85c701f61fcc347852517f2131c46c83750d3a035c2c084070b621772012c005001e003433d868f0d96148c00f801700a5007e8ab8005800a007c44688cf116a05ac0b2835503dd007e007800502d6223407988cf116a14e40b28b690aae0504460400582d60014012800d0cf600143898e5a800b0034007867b0d061a3c002801f044600e4127804700721e841aa8e47067500e61aa8039110100163658055000a038200fc6e10e2600e41aa8bce801b0034111800f00f200340fc80f3119e231400f888d0a7222d40b68c06803f455c006c04111be233c00f86a3116a405c006888c803f007c24a8041001e1b2c03086bf00a50106007801700a2010479382f1009e411a020c30906aa00e45d4401f801e1b2c02186a3091a018418486bf00a6005c028801f208e2ebc108821302d201045ae401f80861b2c351800f091a018435f8053002e01441848081175e084404b821302d2007a040c01700a2183c3658f2705e2025c0e8833f17a2333c0fd4053861203cc03c825d11be236c46788ad0a6e351c19c82bb105a1e1c17c837d03b2227411480f3119e237c29b9113055a189c14c8355033e2eba021c00f0086005c467800d801e005c46f800f00f2005c05188c5090a03cc29b831b0b960034687882b0a361e4c2e987b91141010e02183550a5200e45e740438d960d5401c80430182003c0ee8b630612000c12e8ba8808f15941088bf6808715941088bd0801f392c389800f063a00961aa80391769003e0128e4b001e3914389835317be0c745da40299d1e243a007c5e7004a392c18e80b10d96003c38980d7027a050c072863b06a62ccc7f38a85034e068400184f309d606ec030400f8a9e0c7409c85e7004a392c05886cb0e26035c09e814301ca18ec5ef8353166602f40428a85001e000c2778d971181009618e80250d7a00a463d8bdf06a62ed2014c31d004a04e430786bf01021af42f28e4b083a14a41268353005212e408c811b095e062c0498043153e3e7c0d084652235010e35e864b04a6193c06283df09de446a014c41d063a1a0c2948ce50bca17bc30786cb05d204b474b821519c63e442c440258bca17bc725831d083a02c430786cb023a009404483ef04ca14a424680ad02b2302c0dd40258c1e02c42f286cb023a0c7401285ef1c961074021819306d60fb41b680611c1614a47b882cf03760b5c4a481c90052143c03b80d100a6302c2f2831d01ce011a029c60f01621794365811d02ee392c18e82350c9619242df800308be09a45dd8ba717320804153877f0e722f045af843900a5009601680250085051e3508607028d05c61968175136208344ef416d866222d20a7ce25036904a60a7812882bb09bc38a40df8c4201dc2de80de82b71e4c38f8c050cc61b4a0a9c5351419052e1a2901319221f1a0a3c1f1207616320a0c0790662059473287991a1e08e2092ce051cca049449f413f8346327c06a4139858640840e282e70416074a09bc011031104d6058821a826302c41668060825f14b400a852a8257056c2fe41259c9601e2004c1bd0011048e079848102d9047e29b88ce822b04544e1815b122104560ae816111ed039631a863f00dd02ce6ba80e4806f27a4079402f805e04dc0598036821b0c945e240a381460752080c48d01d903de001888c81e31b3409a40e592b214cc4aa40df84a643f200ac015119d016e038888c802b149446e805b11be22d406f80f3112e17ec00a88c701e605c44604015802a22347ab889d043e230206fc8b50a4a016c06f80f3002a223403888de802b088429c81651982005418c8d0f0cc6208c6e440df9136224c038888d02d605941928b5e80b722d4079852501be234444c805b001a20ac3c99013115d016e292805b01bf1e2406f80f3114e14dc3bc888d1146224408a87f101ca20644638c7f03ca351c45540e58d620b0206fc789161a229a06ec1f50aba090c1848c408187257435d80c281b714cc2a340c58d96031205fc4e5017d02de36680b6801317d400440c987da3b32062c60f02e502fe5428968817715bc4f440b78aae07fa041c18914e100de0c98372805319ec38c4021864e))) (q (q (ReplayFast.packedGroup 6 0x1ce248808480e3123c0644069826a274a013c6030265004e0618b78800b00140d2862311a61c4478586830026053474783091d2e27ac03b40138c461c443418005034a234c78582e9005500160798d290026001470d8ef51582193c0224013804e004c0d280f31f4a242c479891311f214cc1968c4c804f004c0d2802680cf061c012402d83123e0a00ec02d0039016612482ea805f00cc5df402d81e6238c49a80ef1255009e31180268057005c012c02501e600ac45a88df00ce233a015c8b5005a00ac01782ad045222d4074834f1eae34dc46381d9118222b44be88cf227a20a43c08695118a22ec46c91370682236a017c8b5113a0cbc01588ad203a23643ce802f138201e2017c32f0f3a01e40ad87f7203a236c2cd88d8805b223407788ce805700b4015806900e500b6019802b01460162015c03300aa22d4034889d06a222b40388d93005e355c4128e4d112e2314151802b005901ce45a889d065e00cc02cc059189501a601988b500d201644bc8c4a80d3002401980f3069e1c044468bc10a72233a017c025203a2362016c2031159008e4638a0d1342008c03489bc804f03dc013402b8b720202013c09701121c4400286730d06242c4818eab0d9a23e4479891d065a0e5c62d83b31bee0ec463c8027005600b403980751d2e00bc0f58a42812f02240798531000a242c29d890281270b1416181ad06d207da044c70f01ea1c2a042c2c519d1020631085ff0d4e3ec48aa805720be16a203fc01f002a1244247861103ba01ba03ec01f1cb2005203dca95024e2afa02fc0330089016e0be8bc0800b00140ae4059800a04ba02ac0051879014e002826c809300140244051800a072a027c0050c25011e0028a06808700145a84041800a12aa01dc00516c900e60028714806700141924025800a2372011c005142d0086002891e803f0014295401d800a239200cc00506450056002852c80272f045da818316bd003e0028d66801b001c6ca4009821a00160048003001e03cc0048015000a1c4c511800d13a205843ea801312c61c5c4ef891913f6340c6da4013800a1c4c00a80f30246003c004800d0faa258c48c801e801f03cc00480050e26004a002c0f3002a003c058860100121ba4000800513a2288c0b0801902d628544904019801200540028a23001e27440b0860101621ba400080f3001a006400e801f82e226ba00cc015000a27440048a2302c203cc4fd8db50fc6355c2ce8124800b0024300800f01621ba4000822301e6001400f807117ee00644f6853313cd007e004816b00422daa00ec625000a246423a8266802b00744e2801d0dde03cc00680150046255c012861b13da007c4d28a0d0a7a052a012c01d001a43d44d240238666088430e86f30e49007e0f289a521ea185450f401d8012000c0798537047d005607980090027170c001823e801f003c004400d801a002400b800500a203cc49a88e30a720c7c5e0400d801200140068013127e03cc0f9892a8027001449a400d81620024389803b003a0cac00680f30012001449989351256036c494400d844600260048005112d002600488c5001a004c46382251df9004e46f80f3115a22d408f814a8013233c079800d118e002485687e31aae00543898803111a004c45a401581e6237c02c80c68013003446388cf090a002436588c1018208742c288df002a0a8c44e88b5214240ac446401581e614dc46080150ab224646cc889d015e0cf41138cf304ed0056242888d214222d2004c8cf117603cc004801511be126412c40158dde028c289400981e622ec2428499000a005429b8d4d1a1e20c403c8009165e26a46a381471355005603c88bb01e6002434f84850d8e126400a88d90e2612646f04015800a28bc4d78147146639a43ca8d8713a1004e1108c82801b25f446788b5090e03cc29986c70996001444b8221001a079c46f85d101f6052c80b831b0dea08ec3f987c50f9a20ac45d87930626004c13c8663022623146b08015038e23642fb801f11820f9c17d401f800a1b2c830862508e60fac0a8400d800a225c11080f3115a00341a1805a80270014430401180fe0702006c8b5115a225c46082211a9e35740844005802203cc00680050026231c46788bb116a27fc46f4013922a001400888c701e6003403c88cf117622d41f28dbd070e1f8c4468d5708b6227438982ad069e344a008c0f3000a003c20e831d1c96004c06980111816153c00f80230602085a00fc54f1c960c7430786cb003d0046007800d0026001414e80110d963e7c0e180a70046000c05881a3055604a2009c011001a004c0128f9f0006069c43681a8804b004c007831d000a2ed40018bc1004a24541f0832f0165004e007841d063a003429480330d1e339425380111c9600e46058197002500e6006800f063a00e47254033801a003c725831d00660b1402180391c96302c049804080871a0c18e841d0c1e1b2c0ac805f122a0d4a020c6cb0e2607b2019c00d001e02c43658061063a392c37e80330073000c0af804480670c741f08352802710742948e4b063a183c365854f0026040c470863b1531004e4988f2f0add0046007831d000a00442b1853f1781004648a800f802e05ac019800f16bd00360068013063a0042019c01700410096107888280270014778851100262ef200fc1030c76) (ReplayFast.packedGroup 6 0x2007c019001a188c00280150c061b3408180ff016204740b580a9000600d40c78e8f121e1bf45e2400d800a153c00180f30c461b3400c80b1001a32d4008802f0c0a040c048810501fe041c076800e8023001407c81030c0a00ba006c6230d9a001400680f9020618143218008801b00142a786230d9a0064058802f0c0a040c0488105023a03fc35e800d001f0c040058216801b188c00c80b10d9a00140178605023a1af408180ff00062fb45f880231679002e002816b00060c0401d801a800f005400f8413126100160028007001500160068011000a00542d24005805600443028005002601bc003800f036a0072009c0070c4e00540184011800e000c00880050182005c313881b0025005e003800f000a003400b85a50072009a00bc005000e003c01c81b2800f003c01580030022005c3028005001a1b3431180f101e600b400383ef07da06b4010817b003e10340248195010201ec4e48fa909222b12010c011002e0fbc1f681ad005600140068bbf0b4a00840b1803b15aa1772003c02b0006004400b80f3000a181407886230d9a003c058800d002a2efc2d28021000e03ac2ee8cb500d63e4c14e8fb7016e04dc263400f8056000c00682b5055a003c3668623007a005407585a4807b001401586050022005c156800f01e2188c36682b3001a02a41f783ed027e06b474a8059164900c65ef8353179d003e0158a9b00262f7c0078bb4805b00ac002800d0c46321401081b3002900ae0198005001a2efc0c380551152188c04e8014802700341a98bdf1101000600c85ef0bce17b4090800121b20baa002c02b001a0014009818700063e0c0d38010802700cc002c02b002617bc2f385ed001a08b406b801917be00c400181a71c56001401686830242169417580151d1e02a4065402b8bde179c2f6800d005600c400b80b1007a08ac001803f177e061c12080770106015c56a8fee807f08b400b85ef0bce17b4006824719ea169437e8015003e01fc09880a900b607a400d858b00e100f60158031069e005c0068033030e00cc70080871d1e32ea015c039001217bc2f681ec802700345da8033048e2202006c031002e00ac168800d0162004c01e88a900c100f634384a7019d00ae0068003008e005c00f84a7002600f436680f3026a01140068017002a007c00984a7007a1b340ac8135000642ac69c80a9008e12e424c864f00ee19240158069177a2e9c434857f0346278c0a48f0b0792132c11b88490fad00f600b800d003e129c0098039001604d45e24013802600340018039007e01dc01e80f2807f004c01c800d003e0054001804f178a0144596911b002e19f43418efb00a20b8c08c8603001a25c405f804300e21024032804b0065004e341867d002e003400f8119002a000c311804901523c2c2a581a30dfa0d3c0098bc5007e0022032c1dd0065007601c8a7c801b0194717800d003901965df8007002e0b54058800103463d947858bf5020200e2011c4cf0045018e5ef835317a901763668631013d016e058813500c2024c262403f80e6184409f80811fca00fc090835e80af005400f807d014205ba025c605016a0982021c4b900ca06e40a2403d93d2011c5fa40358032041408180f905d100c60018010803700d431186cd003202c400d86bb215600c401980430c0a404408e81a300960bac162805b02ce00ac12b803c809702c41698057024203f40c685aa8063006431182e905ca015c833863f0061006e00c80b10c461b3400d82e90d0600945df8187002a180c08e4031820a019a00dc019006a188c36680330c0a012c13182eb058a04140d1805b21ca00c4046805d019601b4703801b1e850176054803c80b718140c881db01a900c60d1862321ca3fbc04680e3006200f2025c0330c0a006405886230d9a07240908249039a3d0c7f7804b0dfa0d3c08e803f0345012e0d48a7f007d00d631186cd1a6a34e4644868300320ba41758033024209240e69103185200d2015c03f00563f9201acea10b7d00ae0468142802300444548e2f003202c4015804b004a016c00a801f006a029409d80f31b3a104c03d403580b6007c00a804b005600640588011115238bc00e803500ba12346ce80ad00fa0d44118809280bb055400c405b804a22a40088e2f003a169405281808097007402d8181004a012c340802b003202c40088e2f00fa0e8437e835480b70044025802b115238bc052802500ea16942c48015081a107c087404b804a22a400e8035014a00ac0088e2f00ea16942c48015082601ec079402b803202c400888a901550046025801900e60074015806300ba01e436680a50c46180c04c8011010200cc02d4081810205e40e28a54810310ac135806e80f30d54015405d802a2e0a025c01d003e2e0a01fc08f088a3f9201ec025002a012a015c03f034a007200cc02b02d6006452f803d00b901de20d801480bb2f14012802b003a01dc02e8f0f030e2ed45af8a5f02fe02945714077805633345e04075814a007c2d2403d804a00ac00e817d171e3c3c052818680432efc2d2808b04b6053a00ec8f911e6008400e832d057e37cc095888c803b008434b890700421a54330801d1352244444681150c31007603a866100ee007464b888d11e6244c01e88fc80eb01d4010407780421fc440c8cad1b0e23ca03ac69900f1)) (q (ReplayFast.packedGroup 3 0x24003800317ea29dc7f580630c4e0ab4026822904c63c7c06b81b3039a0f6c7c880530129000e000803917ea000401c8007000600243028019016200140318feb0c4e098c78f81c9039a3d0c35f8a770239001e0048c2300c5000e0008301007228445e28005000623ac01d400397ea01046174001803200143668623000605ac00680150c06040c08280ff01f201240008feb08f6001c6ea801a800300640068623000a005430181050092000c07986cd000200cc02f83010069000600c800d0c46001400a8603020a0124366810301f2041c07f80b1023a05ac054801f0006003c005803702221bf4078805d0052) (ReplayFast.packedGroup 0 0x4a006400280010072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26251 : (runProg 6 (evenMask 217) (s26251,get4 s26251 0) p26251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h80 h91 h93 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),Z7510,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨(R u1 Z192 1),(R (R Z4721 u60 60) u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1160,Z6402,Z1160,Z1160⟩,Z2083,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),(R Z5005 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1405 32),Z7009,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2241,Z3247⟩,⟨⟨Z720,(R Z5402 u112 112),Z720,Z720⟩,⟨Z1743,(R (R (R Z7407 u16 16) u46 46) u80 80),Z1743,Z1743⟩,Z2581,Z3547⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5835 u60 60) u109 109) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R Z7591 u30 30),Z1968,Z1968⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z264,(R (R (R Z4799 u78 78) u91 91) u93 93),Z264,Z264⟩,⟨Z1182,(R Z6686 u64 64),Z1182,Z1182⟩,(R Z2161 u46 46),(R u121 Z2977 121)⟩,⟨⟨(R Z491 u78 78),(R (R Z5055 u60 60) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z7091 u46 46),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,(R Z2320 u46 46),Z3337⟩,⟨⟨(R Z752 u80 80),(R (R (R Z5478 u60 60) u91 91) u124 124),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1799,(R (R Z7429 u16 16) u80 80),Z1799,Z1799⟩,Z2648,Z3615⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z6138,Z1105,Z1105⟩,⟨Z2004,Z7724,Z2004,Z2004⟩,(R u120 Z2897 120)⟩,⟨⟨Z321,(R (R (R Z4856 u60 60) u78 78) u124 124),Z321,Z321⟩,⟨(R u57 Z1250 57),(R (R Z6791 u16 16) u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2184,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1564,Z1564⟩,Z2409,Z3390⟩,⟨⟨Z887,(R (R (R Z5559 u93 93) u109 109) u112 112),Z887,Z887⟩,⟨(R u4 Z1833 4),(R (R (R Z7450 u16 16) u30 30) u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2721 53),Z3708⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1125,(R (R Z6314 u16 16) u80 80),Z1125,Z1125⟩,⟨Z2026,(R Z7802 u64 64),Z2026,Z2026⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z366 68),Z4905,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1330,(R (R Z6934 u16 16) u80 80),Z1330,Z1330⟩,Z2222,Z3200⟩,⟨⟨Z609,(R (R Z5310 u60 60) u124 124),Z609,Z609⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R (R Z2449 u109 109) u112 112),Z3489⟩,⟨⟨Z941,(R (R Z5714 u60 60) u124 124),Z941,Z941⟩,⟨Z1871,(R (R Z7469 u16 16) u80 80),Z1871,Z1871⟩,(R u117 Z2742 117),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z5787 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1952,Z7520,Z1952,Z1952⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z208 65),(R Z4739 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,Z6458,Z1165,Z1165⟩,(R u57 Z2100 57),(R u121 Z2941 121)⟩,⟨⟨Z436,(R Z5021 u109 109),Z436,Z436⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z7030 u64 64),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R Z2266 u60 60),Z3258⟩,⟨⟨Z724,(R (R Z5421 u91 91) u93 93),Z724,Z724⟩,⟨Z1755,(R (R Z7412 u16 16) u80 80),Z1755,Z1755⟩,Z2602,Z3577⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5850 u60 60) u112 112) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,Z7641,Z1972,Z1972⟩,(R u117 Z2843 117)⟩,⟨⟨Z277,(R (R (R Z4806 u78 78) u91 91) u112 112),Z277,Z277⟩,⟨Z1209,Z6734,Z1209,Z1209⟩,Z2171,(R u121 Z2981 121)⟩,⟨⟨Z514,(R (R (R Z5099 u60 60) u91 91) u124 124),Z514,Z514⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z7133 u30 30) u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R (R (R Z2396 u78 78) u109 109) u112 112),Z3352⟩,⟨⟨(R Z756 u80 80),(R (R (R Z5496 u60 60) u91 91) u124 124),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1808,(R (R Z7435 u16 16) u80 80),Z1808,Z1808⟩,Z2660,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4179 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,(R (R Z6174 u16 16) u80 80),Z1113,Z1113⟩,⟨Z2010,(R Z7733 u30 30),Z2010,Z2010⟩,(R u120 Z2902 120)⟩,⟨⟨Z329,(R Z4875 u78 78),Z329,Z329⟩,⟨Z1288,(R Z6814 u46 46),Z1288,Z1288⟩,Z2188,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R Z5234 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1569,(R Z7238 u30 30),Z1569,Z1569⟩,Z2413,Z3417⟩,⟨⟨Z901,(R (R (R (R Z5569 u60 60) u93 93) u112 112) u124 124),Z901,Z901⟩,⟨(R u4 Z1838 4),(R (R Z7454 u16 16) u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2726 53),Z3718⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4578 u60 60) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1129,(R (R Z6326 u16 16) u80 80),Z1129,Z1129⟩,⟨Z2030,(R Z7811 u64 64),Z2030,Z2030⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z384 u80 80),(R Z4923 u93 93),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1337,(R (R Z6941 u16 16) u80 80),Z1337,Z1337⟩,Z2226,Z3206⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5331 u93 93),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z7304 u16 16) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2475 u46 46) u64 64),Z3498⟩,⟨⟨Z966,Z5724,Z966,Z966⟩,⟨(R u53 Z1888 53),(R (R (R Z7475 u16 16) u46 46) u80 80),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2747 117),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5799 u60 60) u112 112) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1959,(R Z7566 u64 64),Z1959,Z1959⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z218 65),(R (R Z4753 u78 78) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1172,Z6506,Z1172,Z1172⟩,(R u121 Z2119 121),(R u121 Z2945 121)⟩,⟨⟨Z459,(R Z5030 u109 109),Z459,Z459⟩,⟨Z1459,(R (R (R Z7072 u16 16) u30 30) u80 80),Z1459,Z1459⟩,(R (R Z2289 u112 112) u124 124),Z3263⟩,⟨⟨Z744,(R Z5448 u91 91),Z744,Z744⟩,⟨Z1763,(R (R (R Z7419 u16 16) u46 46) u80 80),Z1763,Z1763⟩,Z2609,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3885,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5866 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,(R Z7682 u46 46),Z1976,Z1976⟩,(R u117 Z2847 117)⟩,⟨⟨Z289,(R (R Z4812 u78 78) u91 91),Z289,Z289⟩,⟨(R u120 Z1218 120),(R (R Z6782 u16 16) u80 80),(R u120 Z1218 120),(R u120 Z1218 120)⟩,Z2176,(R u57 Z3011 57)⟩,⟨⟨Z532,Z5159,Z532,Z532⟩,⟨(R u32 Z1556 32),(R (R Z7190 u16 16) u80 80),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2401,Z3359⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5529 u60 60) u93 93) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z7442 u16 16) u80 80),Z1816,Z1816⟩,Z2666,Z3647⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4230,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1117,Z6222,Z1117,Z1117⟩,⟨Z2014,(R (R Z7740 u30 30) u64 64),Z2014,Z2014⟩,(R u120 Z2906 120)⟩,⟨⟨Z334,(R (R Z4881 u78 78) u109 109),Z334,Z334⟩,⟨Z1317,(R Z6859 u46 46),Z1317,Z1317⟩,Z2198,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z5277 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z7264 u64 64),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2417,Z3425⟩,⟨⟨Z913,(R (R (R Z5585 u60 60) u93 93) u124 124),Z913,Z913⟩,⟨(R u68 Z1854 68),(R (R Z7458 u16 16) u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2732 53),Z3725⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4638 u60 60) u109 109) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1146,(R (R Z6338 u16 16) u80 80),Z1146,Z1146⟩,⟨(R Z2053 u56 56),Z7835,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z398 1),(R Z4960 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1346,Z6952,Z1346,Z1346⟩,Z2233,(R Z3232 u64 64)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5382 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R Z7356 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3505⟩,⟨⟨Z970,(R (R (R Z5735 u60 60) u112 112) u124 124),Z970,Z970⟩,⟨(R u117 Z1909 117),(R (R (R Z7483 u16 16) u46 46) u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2752 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R Z5815 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1964,(R Z7578 u30 30),Z1964,Z1964⟩,(R u53 Z2819 53)⟩,⟨⟨Z248,(R Z4766 u78 78),Z248,Z248⟩,⟨Z1178,Z6634,Z1178,Z1178⟩,Z2136,(R u57 Z2953 57)⟩,⟨⟨Z476,(R Z5041 u112 112),Z476,Z476⟩,⟨(R Z1472 u30 30),(R (R (R Z7078 u16 16) u46 46) u80 80),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R Z2294 u112 112) u124 124),Z3319⟩,⟨⟨Z748,(R (R (R Z5470 u60 60) u91 91) u124 124),Z748,Z748⟩,⟨Z1787,(R (R (R Z7424 u16 16) u30 30) u80 80),Z1787,Z1787⟩,Z2634,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4027 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1098 u30 30),(R Z6026 u64 64),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1986,(R (R Z7696 u30 30) u64 64),Z1986,Z1986⟩,(R u120 Z2893 120)⟩,⟨⟨Z303,(R (R Z4841 u78 78) u109 109),Z303,Z303⟩,⟨Z1235,(R (R Z6787 u16 16) u80 80),Z1235,Z1235⟩,Z2180,(R u57 Z3015 57)⟩,⟨⟨(R Z544 u91 91),(R (R Z5180 u60 60) u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1560 32),(R (R Z7196 u16 16) u80 80),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2405,Z3382⟩,⟨⟨Z859,(R (R Z5551 u93 93) u109 109),Z859,Z859⟩,⟨(R u4 Z1825 4),(R (R (R Z7446 u16 16) u30 30) u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 Z2693 120),Z3677⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4282 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1121,(R (R Z6302 u16 16) u80 80),Z1121,Z1121⟩,⟨Z2021,(R (R Z7767 u30 30) u64 64),Z2021,Z2021⟩,(R u120 Z2910 120)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4891 u60 60) u78 78) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1325,Z6904,Z1325,Z1325⟩,Z2216,Z3196⟩,⟨⟨Z599,(R Z5291 u109 109),Z599,Z599⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7282 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2445,Z3446⟩,⟨⟨Z917,(R (R (R Z5690 u60 60) u112 112) u124 124),Z917,Z917⟩,⟨(R u68 Z1862 68),(R (R Z7463 u16 16) u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2738 117),Z3733⟩⟩,⟨⟨⟨Z175,(R (R Z4682 u60 60) u124 124),Z175,Z175⟩,⟨Z1154,Z6354,Z1154,Z1154⟩,(R u120 Z2066 120),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4976 u60 60) u93 93) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,Z6976,Z1363,Z1363⟩,Z2237,Z3237⟩,⟨⟨Z716,(R (R Z5390 u109 109) u112 112),Z716,Z716⟩,⟨Z1729,(R (R Z7400 u16 16) u80 80),Z1729,Z1729⟩,(R u121 (R u117 Z2550 117) 121),Z3536⟩,⟨⟨(R u4 Z980 4),(R (R Z5750 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1928,Z7490,Z1928,Z1928⟩,(R u53 Z2761 53),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5771 u60 60) u112 112) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R Z7511 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨(R u65 Z202 65),(R (R Z4722 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,Z6414,Z1161,Z1161⟩,(R u57 Z2086 57),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5009 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1406 32),(R Z7015 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2242,Z3254⟩,⟨⟨Z721,(R (R Z5409 u60 60) u124 124),Z721,Z721⟩,⟨Z1744,(R (R Z7409 u16 16) u80 80),Z1744,Z1744⟩,Z2582,Z3550⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1036 53),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1969,Z7602,Z1969,Z1969⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z270,(R (R Z4802 u78 78) u91 91),Z270,Z270⟩,⟨(R u32 Z1184 32),(R (R Z6698 u46 46) u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2166,(R u121 Z2978 121)⟩,⟨⟨(R Z492 u78 78),(R Z5059 u93 93),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z7118 u30 30),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,Z2321,Z3339⟩,⟨⟨(R Z753 u80 80),(R Z5479 u91 91),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1802,(R (R (R Z7430 u16 16) u46 46) u80 80),Z1802,Z1802⟩,Z2649,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4110 u60 60) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,Z6140,Z1107,Z1107⟩,⟨Z2005,(R Z7727 u46 46),Z2005,Z2005⟩,(R u120 Z2899 120)⟩,⟨⟨Z322,(R Z4858 u78 78),Z322,Z322⟩,⟨(R u121 Z1270 121),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2185,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z555 4),(R Z5223 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1565,(R Z7214 u64 64),Z1565,Z1565⟩,Z2410,Z3412⟩,⟨⟨Z888,(R (R Z5560 u93 93) u109 109),Z888,Z888⟩,⟨(R u4 Z1834 4),(R (R (R Z7451 u16 16) u30 30) u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2722 53),Z3710⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4410 u60 60) u93 93) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1126,(R (R Z6316 u16 16) u80 80),Z1126,Z1126⟩,⟨Z2027,Z7803,Z2027,Z2027⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z367 68),(R (R Z4918 u60 60) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,(R (R (R Z6936 u16 16) u30 30) u80 80),Z1331,Z1331⟩,Z2223,Z3203⟩,⟨⟨Z614,(R (R Z5311 u60 60) u124 124),Z614,Z614⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R (R Z2450 u109 109) u112 112),Z3491⟩,⟨⟨Z944,(R Z5717 u109 109),Z944,Z944⟩,⟨(R u53 Z1874 53),(R (R (R Z7470 u16 16) u46 46) u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2743 117),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z5789 u109 109) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1954,(R Z7522 u30 30),Z1954,Z1954⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z212 65),(R Z4746 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1166,Z6486,Z1166,Z1166⟩,(R u57 Z2102 57),(R u121 Z2942 121)⟩,⟨⟨Z440,(R (R Z5026 u60 60) u124 124),Z440,Z440⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z7038 u16 16) u80 80),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,(R Z2267 u60 60),Z3259⟩,⟨⟨Z725,(R (R (R (R Z5428 u60 60) u91 91) u93 93) u124 124),Z725,Z725⟩,⟨Z1760,(R (R (R Z7413 u16 16) u30 30) u80 80),Z1760,Z1760⟩,Z2606,Z3579⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5851 u60 60) u112 112) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1973,(R Z7643 u30 30),Z1973,Z1973⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z4808 u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1211,(R (R Z6764 u16 16) u80 80),Z1211,Z1211⟩,Z2173,(R u121 Z2982 121)⟩,⟨⟨Z515,(R (R (R Z5112 u60 60) u93 93) u124 124),Z515,Z515⟩,⟨Z1553,(R (R Z7136 u30 30) u64 64),Z1553,Z1553⟩,(R (R (R Z2397 u78 78) u109 109) u112 112),Z3353⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5500 u60 60) u91 91) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R (R Z7439 u16 16) u80 80),Z1813,Z1813⟩,Z2661,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4194 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z6198,Z1114,Z1114⟩,⟨Z2011,(R (R Z7737 u30 30) u46 46),Z2011,Z2011⟩,(R u120 Z2903 120)⟩,⟨⟨Z330,(R (R (R Z4876 u78 78) u109 109) u112 112),Z330,Z330⟩,⟨Z1302,(R Z6829 u30 30),Z1302,Z1302⟩,Z2189,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z5255 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1571,(R Z7248 u30 30),Z1571,Z1571⟩,Z2414,Z3418⟩,⟨⟨Z905,(R (R (R Z5574 u60 60) u93 93) u124 124),Z905,Z905⟩,⟨(R u68 Z1848 68),(R (R Z7455 u16 16) u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2728 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4604,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1134,(R (R Z6330 u16 16) u80 80),Z1134,Z1134⟩,⟨Z2032,(R Z7812 u46 46),Z2032,Z2032⟩,(R u57 Z2926 57)⟩,⟨⟨Z387,(R Z4937 u91 91),Z387,Z387⟩,⟨Z1338,(R (R (R Z6942 u16 16) u46 46) u80 80),Z1338,Z1338⟩,Z2228,Z3208⟩,⟨⟨(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z5337 u60 60) u93 93) u124 124),(R (R (R Z648 u78 78) u93 93) u109 109),(R (R (R Z648 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2476 u16 16) u46 46),Z3500⟩,⟨⟨(R Z967 u91 91),(R (R Z5725 u109 109) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1900 117),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2748 117),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5801 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1961,Z7567,Z1961,Z1961⟩,Z2806⟩,⟨⟨(R u65 Z219 65),(R (R Z4754 u78 78) u93 93),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R (R Z6568 u30 30) u64 64),Z1175,Z1175⟩,(R u121 Z2123 121),Z2946⟩,⟨⟨Z461,(R (R (R Z5033 u60 60) u109 109) u124 124),Z461,Z461⟩,⟨(R Z1469 u30 30),(R (R Z7073 u16 16) u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2290 u112 112),(R u120 Z3292 120)⟩,⟨⟨Z745,(R (R (R Z5451 u60 60) u91 91) u124 124),Z745,Z745⟩,⟨Z1764,(R (R Z7421 u16 16) u80 80),Z1764,Z1764⟩,Z2611,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3886,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u93 93),(R (R Z5867 u60 60) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z7688 u30 30),Z1977,Z1977⟩,(R u117 Z2848 117)⟩,⟨⟨Z291,(R (R Z4814 u78 78) u93 93),Z291,Z291⟩,⟨(R u120 Z1221 120),(R (R (R Z6783 u16 16) u30 30) u80 80),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2177,(R u57 Z3012 57)⟩,⟨⟨(R Z540 u91 91),(R (R Z5162 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1557 32),(R (R Z7191 u16 16) u80 80),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2402,Z3372⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5539 u60 60) u93 93) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1817,Z1817⟩,Z2670,Z3651⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4242 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,(R (R Z6234 u16 16) u80 80),Z1118,Z1118⟩,⟨Z2016,(R Z7743 u30 30),Z2016,Z2016⟩,(R u120 Z2907 120)⟩,⟨⟨(R u4 Z335 4),(R (R Z4882 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,(R Z6865 u46 46),Z1319,Z1319⟩,Z2207,(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z587 68),(R (R Z5282 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z7271 u64 64),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,Z2418,Z3427⟩,⟨⟨Z914,(R (R Z5669 u60 60) u124 124),Z914,Z914⟩,⟨(R u68 Z1857 68),(R (R Z7459 u16 16) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2735 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4639 u60 60) u109 109) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1150,(R (R Z6342 u16 16) u80 80),Z1150,Z1150⟩,⟨(R u120 Z2059 120),(R Z7836 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4963 u60 60) u91 91) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1347,(R Z6955 u46 46),Z1347,Z1347⟩,Z2234,(R Z3233 u64 64)⟩,⟨⟨Z657,(R Z5383 u112 112),Z657,Z657⟩,⟨Z1706,(R (R Z7358 u30 30) u46 46),Z1706,Z1706⟩,(R u57 (R u53 Z2518 53) 57),Z3527⟩,⟨⟨(R u4 Z973 4),(R Z5737 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),(R (R (R Z7484 u16 16) u46 46) u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2758 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R (R (R Z5820 u60 60) u109 109) u112 112) u124 124),Z1018,Z1018⟩,⟨Z1965,Z7580,Z1965,Z1965⟩,(R u53 Z2820 53)⟩,⟨⟨Z249,(R Z4767 u78 78),Z249,Z249⟩,⟨Z1179,Z6642,Z1179,Z1179⟩,Z2151,(R u57 Z2954 57)⟩,⟨⟨Z482,(R (R Z5044 u60 60) u124 124),Z482,Z482⟩,⟨Z1473,(R (R Z7079 u16 16) u80 80),Z1473,Z1473⟩,(R Z2316 u46 46),Z3323⟩,⟨⟨Z749,(R Z5472 u91 91),Z749,Z749⟩,⟨Z1788,(R (R Z7425 u16 16) u80 80),Z1788,Z1788⟩,Z2635,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z6042 u16 16) u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1995,Z7702,Z1995,Z1995⟩,(R u120 Z2894 120)⟩,⟨⟨Z304,(R (R (R Z4846 u60 60) u78 78) u124 124),Z304,Z304⟩,⟨(R u57 Z1239 57),(R (R Z6788 u16 16) u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2181,(R u121 Z3036 121)⟩,⟨⟨(R Z545 u91 91),(R (R Z5184 u60 60) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1561 32),(R (R Z7197 u16 16) u80 80),(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2406,Z3384⟩,⟨⟨Z864,(R (R Z5552 u93 93) u112 112),Z864,Z864⟩,⟨(R u4 Z1827 4),(R (R (R Z7447 u16 16) u30 30) u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u120 Z2698 120),Z3684⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4302 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1122,(R (R Z6306 u16 16) u80 80),Z1122,Z1122⟩,⟨Z2022,Z7779,Z2022,Z2022⟩,(R u120 Z2911 120)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1326,Z6910,Z1326,Z1326⟩,Z2217,Z3197⟩,⟨⟨Z602,(R (R (R Z5295 u60 60) u112 112) u124 124),Z602,Z602⟩,⟨(R (R Z1605 u91 91) u93 93),(R (R Z7295 u16 16) u80 80),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,Z2446,Z3456⟩,⟨⟨Z935,(R (R Z5699 u60 60) u124 124),Z935,Z935⟩,⟨(R u68 Z1863 68),(R (R (R Z7464 u16 16) u46 46) u80 80),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2739 117),Z3735⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4683 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,Z6358,Z1156,Z1156⟩,(R u120 Z2068 120),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z421 65),(R Z4978 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z6992 u30 30),Z1367,Z1367⟩,Z2238,Z3243⟩,⟨⟨Z717,(R (R (R Z5394 u60 60) u109 109) u124 124),Z717,Z717⟩,⟨Z1734,(R (R (R Z7401 u16 16) u30 30) u80 80),Z1734,Z1734⟩,(R u121 (R u117 Z2551 117) 121),Z3538⟩,⟨⟨(R u4 Z982 4),(R (R Z5751 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z7499,Z1937,Z1937⟩,(R u53 Z2762 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R Z5776 u60 60) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),Z7514,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R u65 Z206 65),(R (R Z4723 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1163,Z6442,Z1163,Z1163⟩,(R u57 Z2089 57),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z430 65),Z5011,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u60 60),(R Z7018 u46 46),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2243,Z3256⟩,⟨⟨Z722,(R (R Z5415 u60 60) u124 124),Z722,Z722⟩,⟨Z1746,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1746,Z1746⟩,Z2585,Z3574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5840 u60 60) u112 112) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1970,(R Z7604 u64 64),Z1970,Z1970⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R Z275 u78 78),(R (R Z4804 u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 Z1193 32),(R (R Z6716 u16 16) u80 80),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2167,(R u121 Z2979 121)⟩,⟨⟨Z493,Z5064,Z493,Z493⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z7128 u30 30),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,Z2391,Z3341⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1803,(R (R (R Z7433 u16 16) u64 64) u80 80),Z1803,Z1803⟩,Z2658,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4112 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,Z6142,Z1108,Z1108⟩,⟨Z2007,(R Z7728 u46 46),Z2007,Z2007⟩,(R u120 Z2900 120)⟩,⟨⟨Z327,(R (R (R Z4865 u60 60) u78 78) u124 124),Z327,Z327⟩,⟨(R u121 Z1271 121),Z6798,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2186,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z560 4),(R Z5226 u93 93),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1566,(R Z7217 u30 30),Z1566,Z1566⟩,Z2411,Z3413⟩,⟨⟨Z895,(R (R (R (R Z5563 u60 60) u93 93) u109 109) u124 124),Z895,Z895⟩,⟨(R u4 Z1836 4),(R (R (R (R Z7452 u16 16) u30 30) u64 64) u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2724 53),Z3713⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4502 u60 60) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1127,(R (R Z6318 u16 16) u80 80),Z1127,Z1127⟩,⟨Z2028,Z7806,Z2028,Z2028⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z372 68),Z4919,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z6937 u16 16) u80 80),Z1335,Z1335⟩,Z2224,Z3204⟩,⟨⟨Z615,(R (R Z5313 u91 91) u93 93),Z615,Z615⟩,⟨Z1659,(R (R Z7302 u16 16) u80 80),Z1659,Z1659⟩,(R (R Z2451 u109 109) u112 112),Z3495⟩,⟨⟨Z956,(R Z5718 u112 112),Z956,Z956⟩,⟨(R u53 Z1879 53),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2744 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1955,(R (R Z7530 u30 30) u64 64),Z1955,Z1955⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4748 u60 60) u78 78) u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1167,(R Z6490 u64 64),Z1167,Z1167⟩,(R u121 Z2112 121),(R u121 Z2943 121)⟩,⟨⟨Z447,Z5028,Z447,Z447⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z7053 u16 16) u80 80),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2270,Z3260⟩,⟨⟨(R Z730 u16 16),(R (R Z5430 u91 91) u93 93),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1761,(R (R Z7414 u16 16) u80 80),Z1761,Z1761⟩,Z2607,Z3585⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),(R (R Z5860 u60 60) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,(R Z7646 u30 30),Z1974,Z1974⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z280 u78 78),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u120 Z1212 120),(R (R Z6780 u16 16) u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2174,Z2999⟩,⟨⟨Z517,(R (R Z5135 u60 60) u124 124),Z517,Z517⟩,⟨(R u32 Z1554 32),(R (R Z7173 u16 16) u80 80),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R (R Z2398 u78 78) u109 109) u112 112),Z3355⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5506 u60 60) u91 91) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R (R (R Z7440 u16 16) u46 46) u80 80),Z1814,Z1814⟩,Z2662,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4198 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z6206,Z1115,Z1115⟩,⟨Z2012,(R Z7738 u30 30),Z2012,Z2012⟩,(R u120 Z2904 120)⟩,⟨⟨Z332,(R (R Z4878 u78 78) u109 109),Z332,Z332⟩,⟨Z1315,(R Z6839 u30 30),Z1315,Z1315⟩,Z2194,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z5265 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1572,(R Z7251 u30 30),Z1572,Z1572⟩,Z2415,Z3422⟩,⟨⟨Z908,(R (R (R Z5578 u60 60) u93 93) u124 124),Z908,Z908⟩,⟨(R u68 Z1851 68),(R (R Z7456 u16 16) u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2729 53),Z3722⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4610 u60 60) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1135,(R (R (R Z6334 u16 16) u46 46) u80 80),Z1135,Z1135⟩,⟨Z2035,(R Z7823 u46 46),Z2035,Z2035⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4949 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,(R (R Z6943 u16 16) u80 80),Z1339,Z1339⟩,Z2230,Z3209⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R (R Z5370 u60 60) u124 124),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1698 65),(R Z7343 u30 30),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3501⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5729 u60 60) u109 109) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1903 117),(R (R (R Z7479 u16 16) u46 46) u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2750 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z5804 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,(R Z7568 u30 30),Z1962,Z1962⟩,(R u53 Z2817 53)⟩,⟨⟨Z225,(R Z4758 u78 78),Z225,Z225⟩,⟨Z1176,Z6602,Z1176,Z1176⟩,(R u121 Z2125 121),(R u57 Z2951 57)⟩,⟨⟨Z462,(R Z5035 u109 109),Z462,Z462⟩,⟨(R Z1470 u30 30),(R (R Z7076 u16 16) u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2291 u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z746,(R Z5455 u91 91),Z746,Z746⟩,⟨Z1765,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1765,Z1765⟩,Z2613,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3982 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R Z5872 u60 60) u124 124),Z1076,Z1076⟩,⟨Z1982,(R Z7691 u30 30),Z1982,Z1982⟩,(R u120 Z2890 120)⟩,⟨⟨Z301,(R (R (R (R Z4823 u60 60) u78 78) u93 93) u124 124),Z301,Z301⟩,⟨(R u120 Z1224 120),(R (R Z6784 u16 16) u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2178,(R u57 Z3013 57)⟩,⟨⟨Z541,(R (R (R Z5169 u60 60) u109 109) u124 124),Z541,Z541⟩,⟨(R u32 Z1558 32),(R (R (R Z7192 u16 16) u30 30) u80 80),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2403,Z3373⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5548 u60 60) u93 93) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R (R Z7444 u16 16) u30 30) u80 80),Z1818,Z1818⟩,(R Z2690 u60 60),Z3671⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4254 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,(R (R Z6294 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2018,(R Z7746 u30 30),Z2018,Z2018⟩,(R u120 Z2908 120)⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4886 u60 60) u78 78) u112 112) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,(R Z6879 u46 46),Z1320,Z1320⟩,Z2210,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨(R u68 Z592 68),Z5284,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R Z7274 u46 46),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,Z2421,Z3428⟩,⟨⟨Z915,(R (R Z5677 u60 60) u124 124),Z915,Z915⟩,⟨(R u68 Z1859 68),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2736 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4662 u60 60) u112 112) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1151,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1151,Z1151⟩,⟨Z2060,(R Z7838 u46 46),Z2060,Z2060⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z405 1),(R Z4965 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1349,(R Z6961 u30 30),Z1349,Z1349⟩,Z2235,(R Z3234 u64 64)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z5387 u60 60) u124 124),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R (R Z7398 u16 16) u80 80),Z1712,Z1712⟩,(R u121 (R u117 Z2538 117) 121),Z3528⟩,⟨⟨(R u4 Z976 4),(R (R Z5740 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1919 u109 109),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u80 80),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u53 Z2759 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5822 u109 109) u112 112),Z1023,Z1023⟩,⟨Z1966,Z7586,Z1966,Z1966⟩,(R u53 Z2821 53)⟩,⟨⟨Z250,(R (R (R Z4781 u60 60) u78 78) u124 124),Z250,Z250⟩,⟨Z1180,Z6646,Z1180,Z1180⟩,(R Z2157 u46 46),(R u57 Z2955 57)⟩,⟨⟨(R Z487 u78 78),(R (R Z5048 u60 60) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1544,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1544,Z1544⟩,(R Z2318 u46 46),Z3327⟩,⟨⟨Z750,(R (R Z5473 u91 91) u109 109),Z750,Z750⟩,⟨Z1790,(R (R Z7427 u16 16) u80 80),Z1790,Z1790⟩,Z2639,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,Z6066,Z1103,Z1103⟩,⟨Z2001,(R Z7704 u64 64),Z2001,Z2001⟩,(R u120 Z2895 120)⟩,⟨⟨Z306,(R (R Z4851 u78 78) u109 109),Z306,Z306⟩,⟨(R u57 Z1242 57),(R (R (R Z6789 u16 16) u46 46) u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2182,(R u121 Z3037 121)⟩,⟨⟨Z546,(R (R Z5190 u60 60) u124 124),Z546,Z546⟩,⟨(R u32 Z1562 32),(R (R (R Z7198 u16 16) u46 46) u80 80),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2407,Z3385⟩,⟨⟨Z882,(R (R (R Z5556 u60 60) u93 93) u124 124),Z882,Z882⟩,⟨(R u4 Z1828 4),(R (R (R Z7448 u16 16) u30 30) u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 Z2699 120),Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4314 u91 91) u93 93),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1123,(R (R (R Z6310 u16 16) u30 30) u80 80),Z1123,Z1123⟩,⟨Z2023,(R Z7787 u46 46),Z2023,Z2023⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,(R Z6916 u64 64),Z1328,Z1328⟩,Z2220,Z3198⟩,⟨⟨Z603,(R (R Z5300 u60 60) u124 124),Z603,Z603⟩,⟨(R u32 Z1611 32),(R (R Z7296 u16 16) u80 80),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2447,Z3458⟩,⟨⟨Z938,(R (R Z5705 u60 60) u124 124),Z938,Z938⟩,⟨(R u68 Z1864 68),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2740 117),Z3737⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4697 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1157,Z6374,Z1157,Z1157⟩,(R u120 Z2072 120),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4999 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z6995 u30 30),Z1394,Z1394⟩,Z2239,Z3244⟩,⟨⟨Z718,(R Z5396 u109 109),Z718,Z718⟩,⟨Z1735,(R (R Z7402 u16 16) u80 80),Z1735,Z1735⟩,Z2560,Z3540⟩,⟨⟨(R u4 Z984 4),(R (R Z5758 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1940,(R Z7500 u64 64),Z1940,Z1940⟩,(R u53 Z2763 53),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z5786 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1951,(R Z7518 u46 46),Z1951,Z1951⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z207 65),(R (R Z4726 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1164,Z6450,Z1164,Z1164⟩,(R u57 Z2095 57),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5018 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z7020,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2255,Z3257⟩,⟨⟨Z723,(R (R Z5416 u60 60) u124 124),Z723,Z723⟩,⟨Z1749,(R (R Z7411 u16 16) u80 80),Z1749,Z1749⟩,Z2600,Z3575⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1971,(R Z7631 u64 64),Z1971,Z1971⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1205 u56 56),Z6731,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2169,(R u121 Z2980 121)⟩,⟨⟨Z512,(R (R Z5070 u60 60) u124 124),Z512,Z512⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z7131 u30 30),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,(R (R Z2395 u109 109) u112 112),Z3351⟩,⟨⟨(R Z755 u80 80),(R (R (R (R Z5491 u60 60) u91 91) u112 112) u124 124),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1805,(R (R (R Z7434 u16 16) u30 30) u80 80),Z1805,Z1805⟩,Z2659,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4178 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z6166 u64 64),Z1110,Z1110⟩,⟨Z2008,(R (R Z7729 u46 46) u64 64),Z2008,Z2008⟩,(R u120 Z2901 120)⟩,⟨⟨Z328,(R (R (R Z4873 u60 60) u78 78) u124 124),Z328,Z328⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z6802 u46 46),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,Z2187,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5232 u60 60) u93 93) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1568,Z7227,Z1568,Z1568⟩,Z2412,Z3415⟩,⟨⟨Z899,(R (R Z5565 u93 93) u109 109),Z899,Z899⟩,⟨(R u4 Z1837 4),(R (R Z7453 u16 16) u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2725 53),Z3716⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4542 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1128,(R (R Z6322 u16 16) u80 80),Z1128,Z1128⟩,⟨Z2029,Z7810,Z2029,Z2029⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z373 68),(R Z4922 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R (R Z6940 u16 16) u80 80),Z1336,Z1336⟩,Z2225,Z3205⟩,⟨⟨Z620,(R (R (R Z5324 u60 60) u91 91) u124 124),Z620,Z620⟩,⟨(R u1 Z1663 1),(R (R (R Z7303 u16 16) u46 46) u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2459,Z3496⟩,⟨⟨(R Z964 u91 91),(R (R Z5722 u60 60) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1885 53),(R (R Z7474 u16 16) u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2745 117),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z5795 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1957,(R Z7562 u46 46),Z1957,Z1957⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z214 65),(R Z4750 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1169,Z6498,Z1169,Z1169⟩,(R u121 Z2117 121),(R u121 Z2944 121)⟩,⟨⟨Z453,(R (R Z5029 u109 109) u112 112),Z453,Z453⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z7071 u16 16) u80 80),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2272,Z3261⟩,⟨⟨Z743,(R Z5445 u91 91),Z743,Z743⟩,⟨Z1762,(R (R Z7418 u16 16) u80 80),Z1762,Z1762⟩,Z2608,Z3586⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1062 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,(R Z7659 u64 64),Z1975,Z1975⟩,(R u117 Z2846 117)⟩,⟨⟨Z281,(R (R Z4811 u78 78) u91 91),Z281,Z281⟩,⟨(R u120 Z1215 120),(R (R Z6781 u16 16) u80 80),(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2175,(R u57 Z3010 57)⟩,⟨⟨Z526,(R (R Z5154 u60 60) u124 124),Z526,Z526⟩,⟨(R u32 Z1555 32),(R (R Z7189 u16 16) u80 80),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R Z2400 u78 78) u112 112),Z3357⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5507 u60 60) u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R Z7441 u16 16) u80 80),Z1815,Z1815⟩,Z2665,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4222 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z6214,Z1116,Z1116⟩,⟨Z2013,(R Z7739 u30 30),Z2013,Z2013⟩,(R u120 Z2905 120)⟩,⟨⟨Z333,(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),Z333,Z333⟩,⟨Z1316,(R Z6842 u30 30),Z1316,Z1316⟩,Z2196,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z5274 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1599,Z7262,Z1599,Z1599⟩,Z2416,Z3424⟩,⟨⟨Z911,(R (R (R Z5584 u60 60) u93 93) u124 124),Z911,Z911⟩,⟨(R u68 Z1853 68),(R (R (R Z7457 u16 16) u46 46) u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2731 53),Z3724⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1137,(R (R (R Z6336 u16 16) u46 46) u80 80),Z1137,Z1137⟩,⟨Z2039,(R Z7826 u64 64),Z2039,Z2039⟩,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4952 u91 91) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1340,Z1340⟩,Z2232,Z3211⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z5379 u60 60) u124 124),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1700 65),(R Z7353 u30 30),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3503⟩,⟨⟨(R Z969 u91 91),(R Z5731 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2751 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z5814 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1963,Z7576,Z1963,Z1963⟩,(R u53 Z2818 53)⟩,⟨⟨Z228,(R (R (R Z4765 u60 60) u78 78) u124 124),Z228,Z228⟩,⟨Z1177,(R Z6626 u64 64),Z1177,Z1177⟩,(R Z2131 u109 109),(R u57 Z2952 57)⟩,⟨⟨Z464,(R (R (R Z5039 u60 60) u112 112) u124 124),Z464,Z464⟩,⟨(R Z1471 u30 30),(R (R Z7077 u16 16) u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2293 u112 112) u124 124),Z3317⟩,⟨⟨Z747,(R (R (R Z5461 u60 60) u91 91) u124 124),Z747,Z747⟩,⟨Z1782,(R (R Z7423 u16 16) u80 80),Z1782,Z1782⟩,Z2623,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4014 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z5970 u16 16) u80 80),Z1088,Z1088⟩,⟨Z1984,(R (R Z7693 u30 30) u46 46),Z1984,Z1984⟩,(R u120 Z2891 120)⟩,⟨⟨Z302,(R (R Z4825 u78 78) u93 93),Z302,Z302⟩,⟨(R Z1229 u96 96),(R (R Z6786 u16 16) u80 80),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2179,(R u57 Z3014 57)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5175 u60 60) u112 112) u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1559 32),(R (R Z7193 u16 16) u80 80),(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2404,Z3375⟩,⟨⟨(R u65 Z854 65),(R Z5550 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R (R (R Z7445 u16 16) u30 30) u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R Z2691 u56 56) u60 60),Z3675⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4258 u93 93),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1120,(R (R Z6298 u16 16) u80 80),Z1120,Z1120⟩,⟨Z2020,(R (R Z7763 u30 30) u46 46),Z2020,Z2020⟩,(R u120 Z2909 120)⟩,⟨⟨(R u4 Z341 4),(R (R Z4888 u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,(R (R Z6902 u16 16) u80 80),Z1322,Z1322⟩,Z2212,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5289 u60 60) u109 109) u124 124),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z7277 u64 64),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,Z2444,Z3430⟩,⟨⟨Z916,(R (R (R Z5684 u60 60) u109 109) u124 124),Z916,Z916⟩,⟨(R u68 Z1860 68),(R (R Z7462 u16 16) u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2737 117),Z3729⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4664 u60 60) u112 112) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1153,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1153,Z1153⟩,⟨(R u120 Z2062 120),(R Z7844 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z415 65),(R Z4973 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z6972 u30 30),Z1358,Z1358⟩,Z2236,(R Z3235 u64 64)⟩,⟨⟨Z705,Z5389,Z705,Z705⟩,⟨Z1726,(R (R Z7399 u16 16) u80 80),Z1726,Z1726⟩,(R u121 (R u117 Z2544 117) 121),Z3531⟩,⟨⟨(R u4 Z978 4),(R (R Z5744 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1924,Z1924⟩,(R u53 Z2760 53),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5829 u60 60) u109 109) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1967,(R Z7588 u30 30),Z1967,Z1967⟩,(R u53 Z2822 53)⟩,⟨⟨Z251,(R (R (R Z4796 u60 60) u78 78) u124 124),Z251,Z251⟩,⟨Z1181,Z6678,Z1181,Z1181⟩,(R Z2159 u46 46),(R u57 Z2956 57)⟩,⟨⟨(R Z488 u78 78),(R (R Z5054 u60 60) u124 124),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),Z7087,(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,(R Z2319 u46 46),Z3331⟩,⟨⟨Z751,(R Z5476 u91 91),Z751,Z751⟩,⟨Z1796,(R (R Z7428 u16 16) u80 80),Z1796,Z1796⟩,Z2647,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R (R Z6110 u16 16) u80 80),Z1104,Z1104⟩,⟨Z2003,(R Z7723 u46 46),Z2003,Z2003⟩,(R u120 Z2896 120)⟩,⟨⟨Z316,(R (R Z4852 u78 78) u112 112),Z316,Z316⟩,⟨(R u57 Z1248 57),(R (R Z6790 u16 16) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2183,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z5191 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1563 32),(R (R Z7199 u16 16) u80 80),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2408,Z3386⟩,⟨⟨Z885,(R Z5558 u93 93),Z885,Z885⟩,⟨(R u4 Z1831 4),(R (R (R (R Z7449 u16 16) u30 30) u46 46) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2716 u124 124),Z3691⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4338 u91 91) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1124,(R (R (R Z6312 u16 16) u30 30) u80 80),Z1124,Z1124⟩,⟨Z2024,Z7797,Z2024,Z2024⟩,(R u57 Z2916 57)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,(R (R Z6917 u16 16) u80 80),Z1329,Z1329⟩,Z2221,Z3199⟩,⟨⟨Z606,(R (R Z5304 u60 60) u124 124),Z606,Z606⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z7297 u16 16) u30 30) u80 80),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R (R Z2448 u109 109) u112 112),Z3467⟩,⟨⟨Z940,(R (R Z5706 u60 60) u124 124),Z940,Z940⟩,⟨Z1865,(R (R Z7468 u16 16) u80 80),Z1865,Z1865⟩,(R u117 Z2741 117),Z3738⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4698 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,(R Z6398 u64 64),Z1158,Z1158⟩,(R Z2078 u112 112),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),(R Z5004 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R Z7008 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2240,Z3245⟩,⟨⟨Z719,(R (R (R Z5400 u60 60) u112 112) u124 124),Z719,Z719⟩,⟨Z1738,(R (R Z7403 u16 16) u80 80),Z1738,Z1738⟩,Z2576,Z3545⟩,⟨⟨(R u4 Z986 4),Z5760,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),Z7501,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 (R u117 Z2780 117) 120),Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26251 ok26251)
