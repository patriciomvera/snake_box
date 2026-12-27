import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s37919 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 6862963493724590800912) (lf 319523) (lf 319523)) (node (lf 105015844192414) (lf 1004396184519131144) (lf 105015844192414) (lf 105015844192414)) (node (lf 16980353237) (lf 134149814779916) (lf 16980353237) (lf 16980353237))) (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 7822284265248361283614) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455614661) (lf 122606956314666) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 104464611803172) (lf 16040911047) (lf 16040911047))) (node (node (lf 711647915559436422) (lf 878294296917508126) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11215908654132547092496) (lf 8264952087519248678956) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967695) (lf 1044957721445335096) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958121) (lf 101166076067876) (lf 1958121) (lf 1958121))) (node (node (lf 3691241495) (lf 954870335600754742) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 9297996782744185028662) (lf 135802505322675) (lf 135802505322675)) (node (lf 9002984002601856041108) (lf 855785093397413896) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 1044949469739221040) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 7822257235954015617040) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 950350790235832332) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1062937482520002574) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 129204227498123) (lf 6862963506918730334248) (lf 129204227498123) (lf 129204227498123)) (node (lf 1663051) (lf 129756533358700) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 1098971778305130538) (lf 15638012073) (lf 15638012073))) (node (node (lf 44533509398537) (lf 864783498371137576) (lf 44533509398537) (lf 44533509398537)) (node (lf 6863008549520194945170) (lf 7822284272944942678060) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 130856045232238) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 11140464678) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 4362543159) (lf 9298167919530025418806) (lf 4362543159) (lf 4362543159)) (node (lf 1826967) (lf 9003074032256896827400) (lf 1826967) (lf 1826967)) (node (lf 25636585582) (lf 8781587028970692018232) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 127004935774343) (lf 9298167898639304491024) (lf 127004935774343) (lf 127004935774343)) (node (lf 7822338331541218279556) (lf 116009215311886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 129751902421006) (lf 7852597349) (lf 7852597349))) (node (node (lf 5167521805) (lf 3539321) (lf 5167521805) (lf 5167521805)) (node (lf 59926672416781) (lf 7084369471799921393704) (lf 59926672416781) (lf 59926672416781)) (node (lf 59929625501773) (lf 1071972720797663268) (lf 59929625501773) (lf 59929625501773)) (node (lf 68726792478797) (lf 1556640) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7674566190327676371080) (lf 864785690951942188) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973740197) (lf 7600878312461798129716) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 8559919828922833928200) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 11408900138) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072873453092876) (lf 1135014321366990912) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115288703145) (lf 7527172407557188288576) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007643) (lf 104464343203852) (lf 1007643) (lf 1007643)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3457359) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 6715425577628246376478) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 1044957718626762766) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 801722100888240148) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485351) (lf 8265006128515753967656) (lf 7449485351) (lf 7449485351)) (node (lf 121509793800333) (lf 116010825220144) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 1062977066146562152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 434197) (lf 927848737702264884) (lf 434197) (lf 434197)) (node (lf 1499191) (lf 7822320306140008218676) (lf 1499191) (lf 1499191)) (node (lf 1990867) (lf 90169080578056) (lf 1990867) (lf 1990867)) (node (lf 7852597305) (lf 12348489776) (lf 7852597305) (lf 7852597305))) (node (node (lf 8191075032088930599054) (lf 1135030262339436640) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 138001528610987) (lf 9298167929425630068808) (lf 138001528610987) (lf 138001528610987)) (node (lf 9224371956932425629850) (lf 1044912086343614476) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 6715425569931664982032) (lf 1400995) (lf 1400995)) (node (lf 21475369008) (lf 14161084424) (lf 21475369008) (lf 21475369008)) (node (lf 1826975) (lf 6789068429939049660430) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499205) (lf 3473761) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447385737) (lf 8265042151815214858270) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 101165807853624) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 1098968479770247204) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394321764486) (lf 878307491057238046) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 92487031301390908245950482) (lf 7822239236948668891180) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 14161576004) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906709713) (lf 12752027684) (lf 15906709713) (lf 15906709713))) (node (node (lf 12282224791) (lf 864793393975787578) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 107761266884616) (lf 581655) (lf 581655)) (node (lf 1711436586065756268) (lf 114361155321906) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565637) (lf 7527136352371890192400) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 9395920908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 93468018163726) (lf 1876163) (lf 1876163))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 1053936882281627786) (lf 7600833269868454576168) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772262603) (lf 1004393987374891044) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 107762877497392) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605734408) (lf 927848736896958504) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061901273685835922) (lf 9298059827641410191404) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750363153) (lf 1062965524495695952) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679253) (lf 855785095410679846) (lf 7852679253) (lf 7852679253))) (node (node (lf 483355) (lf 918841539252813888) (lf 483355) (lf 483355)) (node (lf 4362543157) (lf 7822284280641524072506) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002143725928598) (lf 78074720927756) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 25636585582) (lf 16376119412) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (node (lf 1035920284480454790) (lf 7084306415907579953182) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 1004393985898496014) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 87970862727188) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 8264961092519480180776) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1004403883113906214) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 15839002732) (lf 16980484331) (lf 16980484331))) (node (node (lf 936836693155217544) (lf 1135001672419213347) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134702322573477) (lf 7084387492795500675124) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556881) (lf 78074452492296) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461493) (lf 9002839863767970807850) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 157232243359766) (lf 1008918479804039244) (lf 157232243359766) (lf 157232243359766)) (node (lf 101717040857256) (lf 9298059838636526469184) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810635) (lf 1098966279404814348) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 1099009163713740910) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 7822230222052832739358) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874311) (lf 950349691261059092) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1098959680723877908) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 878294295977984016) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449436175) (lf 8265042157312772997160) (lf 7449436175) (lf 7449436175)) (node (lf 8117504253868195217548) (lf 1826864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 6789149506826970382372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283283) (lf 1008905279020490804) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437233557518980268054) (lf 8265060178308352278580) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 64327135043605) (lf 6789149491433807593480) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502136) (lf 1098979471933243440) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8191210140077751713934) (lf 7084261372214724771856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078634) (lf 8265096221399022469198) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389402717) (lf 9002812825677532119052) (lf 8389402717) (lf 8389402717)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 9297969740255699828752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575609) (lf 122608298295304) (lf 12953575609) (lf 12953575609)) (node (lf 23623114844) (lf 765699907113009166) (lf 23623114844) (lf 23623114844))) (node (node (lf 900799099506311300) (lf 3162467) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1044928033423917192) (lf 9298077834343338311710) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 1826976) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047028777) (lf 104464746020902) (lf 7047028777) (lf 7047028777))) (node (node (lf 26939175854093) (lf 954870333990141982) (lf 26939175854093) (lf 26939175854093)) (node (lf 133602945179827) (lf 7379535393577343860780) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125265038) (lf 15839420524) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1990771) (lf 129753378816036) (lf 1990771) (lf 1990771))) (node (node (lf 3825393685) (lf 927848738104918074) (lf 3825393685) (lf 3825393685)) (node (lf 9076626847213796245654) (lf 9298059833138968330294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777863) (lf 130851011411976) (lf 1777863) (lf 1777863)) (node (lf 1711436585663037532) (lf 107764488110136) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 9298023783451228373008) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 950367282910494732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 936826793187737614) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131685) (lf 6715425583125804515368) (lf 26941055131685) (lf 26941055131685)) (node (lf 8634004080183119200394) (lf 14161313828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 130852622024752) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 1008898681950724136) (lf 88520417992841) (lf 88520417992841)) (node (lf 64325255864371) (lf 9298086849239174463532) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027448525) (lf 5239505895649074839560) (lf 14027448525) (lf 14027448525)) (node (lf 8389566549) (lf 107763280150566) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550660251) (lf 954868685058244672) (lf 12550660251) (lf 12550660251)) (node (lf 466997) (lf 9298059835337991585850) (lf 466997) (lf 466997)) (node (lf 123159866671304) (lf 6789068428839538032652) (lf 123159866671304) (lf 123159866671304)) (node (lf 1843393) (lf 130855037943876) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 7822176178857304195102) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217785703672605851654) (lf 122605076348942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 1071944682177413140) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 3506557) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 7600896320263237877800) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 122608298541094) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639725) (lf 114361961283664) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403094675) (lf 819754091852234787) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 8264979113515059462196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027399313) (lf 10738532360) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980596) (lf 127554758180906) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88521357615247) (lf 1135020364117164099) (lf 88521357615247) (lf 88521357615247)) (node (lf 1414197357163462682) (lf 9298077853035035983936) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 2056415) (lf 91268860657676) (lf 2056415) (lf 2056415)) (node (lf 3293453) (lf 8781695121958818873412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4899020807) (lf 3539285) (lf 4899020807) (lf 4899020807)) (node (lf 31339370061833) (lf 8264961087021922041886) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120437257) (lf 950367283447365652) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927751) (lf 9002839851673342902292) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301854223) (lf 878307490117713936) (lf 5301854223) (lf 5301854223)) (node (lf 4362477613) (lf 8265096200508301541416) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898083468) (lf 114354779979824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909415) (lf 8560036937906308562980) (lf 909415) (lf 909415))) (node (node (lf 116560313360530) (lf 1135006070465912884) (lf 116560313360530) (lf 116560313360530)) (node (lf 101717107957911) (lf 9298086853637220974644) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 93467615510536) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389615675) (lf 15570108464) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454609) (lf 6715371526736136437776) (lf 123708011454609) (lf 123708011454609)) (node (lf 9224227823600260169882) (lf 122605076635662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761941) (lf 8707691942095406694412) (lf 761941) (lf 761941)) (lf 3359007)))) (node (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 8264961079325340647440) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 950337596096102412) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 104464343220238) (lf 15101304993) (lf 15101304993))) (node (node (lf 900812294115631236) (lf 3342691) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3959791659) (lf 9298113863140357341214) (lf 3959791659) (lf 3959791659)) (node (lf 8560226109437932765320) (lf 116011631378500) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 11409817642) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398543) (lf 1134996726899245086) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816619585683) (lf 9297996777246626889772) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412365) (lf 16376291444) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 8560172045895129923620) (lf 16846332147) (lf 16846332147))) (node (node (lf 153935386165268) (lf 1008908577555300387) (lf 153935386165268) (lf 153935386165268)) (node (lf 35737953558581) (lf 8265069186607118663734) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023635) (lf 7674728314962298044424) (lf 2023635) (lf 2023635)) (node (lf 16980549869) (lf 134152767569976) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 6912663591) (lf 8265069165716397735952) (lf 6912663591) (lf 6912663591)) (node (lf 117111478853765) (lf 1044957718492545036) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 7674674275065304383502) (lf 1990851) (lf 1990851))) (node (node (lf 3020005387) (lf 3424633) (lf 3020005387) (lf 3020005387)) (node (lf 59926403964965) (lf 7527082322370501181480) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 1004417077119418404) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250155) (lf 104465953980472) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697043081) (lf 810742501865848876) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 6863008549512073887796) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858284177) (lf 6789032397843495747592) (lf 114912858284177) (lf 114912858284177)) (node (lf 7852433461) (lf 130853024677926) (lf 7852433461) (lf 7852433461))) (node (node (lf 156132396138508) (lf 1008911880586788928) (lf 156132396138508) (lf 156132396138508)) (node (lf 466985) (lf 9298086856935755857978) (lf 466985) (lf 466985)) (node (lf 1007699) (lf 765699906978791436) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 134154378182736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 7379472335485979164702) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503843527) (lf 14161133582) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 6567806583544469602324) (lf 15638241445) (lf 15638241445))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686631) (lf 7379562412976084877352) (lf 3288686631) (lf 3288686631)) (node (lf 130306155323589) (lf 14966669354) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 1071964474192019524) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 864790088797028387) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 7600923348458071916596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942163) (lf 1044923083607834632) (lf 942163) (lf 942163)) (node (lf 1135041811574325428) (lf 1098982774092496938) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 105014166282383) (lf 1135023662652096547) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276715) (lf 8265096213702441074752) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 9395634188) (lf 1728667) (lf 1728667)) (lf 3375385))) (node (node (node (lf 4899086345) (lf 3490135) (lf 4899086345) (lf 4899086345)) (node (lf 101716168335525) (lf 9297996769550045495326) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101424440460528091144) (lf 1071972719723921428) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577798375) (lf 765702107344224292) (lf 16577798375) (lf 16577798375))) (node (node (lf 113809185431687) (lf 1134996725959720976) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 7084360466799689891884) (lf 4362477585) (lf 4362477585)) (node (lf 12322785372643846045710) (lf 14161477688) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 131407344877774) (lf 104464610885668) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 188435) (lf 864791194952532022) (lf 188435) (lf 188435)) (node (lf 101717107859607) (lf 7084387493895012302902) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 104462731837448) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980599027) (lf 114361960628272) (lf 16980599027) (lf 16980599027))) (node (node (lf 1008911880453079184) (lf 7600815242275805528080) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015911309471) (lf 87970057707528) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 114358605185036) (lf 15101305045) (lf 15101305045)) (lf 3490079))))) (node (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 122604673695752) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 7674728317161321299980) (lf 16980353229) (lf 16980353229))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 8265006123018195828766) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 10738098224) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 882795697656070180) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 864777994168983582) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 131405532717255) (lf 1071979319209607224) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040927441) (lf 855785095276462116) (lf 16040927441) (lf 16040927441))) (node (node (lf 10671546515) (lf 1008913531129298998) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 7674674271766769500168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135045111048913082) (lf 101167015591986) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 8264979093723850162192) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 1004393985764278284) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1071944681774759950) (lf 1892581) (lf 1892581))) (node (node (lf 10403029131) (lf 3178861) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 7084324435803647606824) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231115) (lf 129757338665068) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 101165807632432) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035244958226898321416) (lf 878307491728326696) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929061901273753084066) (lf 8265006130714777223212) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395977) (lf 130856850538606) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 104464745103398) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 253979) (lf 1135009369000796218) (lf 253979) (lf 253979)) (node (lf 3825655849) (lf 7379562422871689527354) (lf 3825655849) (lf 3825655849)) (node (lf 2023623) (lf 720654015100207116) (lf 2023623) (lf 2023623)) (node (lf 3129466) (lf 15570813032) (lf 3129466) (lf 3129466)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 6346436652957855711262) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 122606285078542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 130851414065166) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020005381) (lf 3187075) (lf 3020005381) (lf 3020005381)) (node (lf 59926403915789) (lf 7527091329569755938856) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 1071979317867429924) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 13154648132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 936828446616682632) (lf 878307491996762156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 7822239241346715402292) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 720654014831771656) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576181) (lf 6789203553321033809962) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 156136825323532) (lf 927851487487967304) (lf 156136825323532) (lf 156136825323532)) (node (lf 864792845495992488) (lf 7600959383852160712768) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12765696388744587329562) (lf 936836692819181580) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 3547567) (lf 936856487383924804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3211601) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7084360459103108497438) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 1062972117136277518) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 828743699055116308) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401540) (lf 107215269134371) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485327) (lf 9298023796645367906344) (lf 7449485327) (lf 7449485327)) (node (lf 130305886822541) (lf 122607894986800) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1071984265401319528) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 696341) (lf 954870335466537012) (lf 696341) (lf 696341)) (node (lf 31339772796967) (lf 8265042163909842763828) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728659) (lf 7231862342004387381256) (lf 1728659) (lf 1728659)) (node (lf 25233883240) (lf 104465953128496) (lf 25233883240) (lf 25233883240))) (node (node (lf 8191210140627843104918) (lf 1135030259721961539) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 8265096220299510841420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1098955282677366796) (lf 1810525) (lf 1810525)) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 7084360451406527102992) (lf 1466531) (lf 1466531)) (node (lf 175926222979120) (lf 14966390792) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843297) (lf 81373390077966) (lf 1843297) (lf 1843297))) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 128105521160329) (lf 9298059819944828796958) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455598217) (lf 122607895838776) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 91270202916902) (lf 1908841) (lf 1908841))) (node (node (lf 927828394254614662) (lf 900827138461597726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319405306755432466) (lf 8264961094718503436332) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8781650092566125297862) (lf 14161674320) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941713) (lf 107763145932836) (lf 1941713) (lf 1941713))) (node (node (lf 12282159239) (lf 864793387533336634) (lf 12282159239) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 188021991850006) (lf 114358336749576) (lf 188021991850006) (lf 188021991850006)) (node (lf 1711436586065756252) (lf 129754318340146) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 7600923328666862616592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 14161117196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 828740400520232974) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 7822194198753371848744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 1004396186398179364) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 114359947362352) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724190736521) (lf 954855485616971816) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 8265060173910305767468) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 1098992666072997968) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679221) (lf 7674674288259443916838) (lf 7852679221) (lf 7852679221))) (node (node (lf 3959676955) (lf 927847087293972544) (lf 3959676955) (lf 3959676955)) (node (lf 4362543157) (lf 8265006138411358617658) (lf 4362543157) (lf 4362543157)) (node (lf 15101272277) (lf 7674485122781442850828) (lf 15101272277) (lf 15101272277)) (node (lf 2072801) (lf 114362363281476) (lf 2072801) (lf 2072801)))) (node (node (node (lf 7231862348606289805445) (lf 3375433) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322021408760414342) (lf 7379454321087469649950) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 765690007548936206) (lf 5302198343) (lf 5302198343)) (node (lf 7315693605) (lf 828750302298963988) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743115) (lf 3416479) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 9297978760649094119464) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 14161330214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 15973220462) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 7379535397975390371892) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027432081) (lf 738678308946083848) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 12752076842) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 157232243359758) (lf 954876383787122766) (lf 157232243359758) (lf 157232243359758)) (node (lf 105565532897448) (lf 7600977398250670227520) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 8560226106682844512324) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3424597) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 8264952079822667284510) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 950350790772703252) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 97866467393556) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301739535) (lf 837748699420712976) (lf 5301739535) (lf 5301739535)) (node (lf 7449403407) (lf 9298059825442386935848) (lf 7449403407) (lf 7449403407)) (node (lf 8707800064226900869260) (lf 12751364144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396146674501730326) (lf 9298077846437966217268) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 12544308438262509879364) (lf 91268592222216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 25233784888) (lf 1556528) (lf 25233784888) (lf 25233784888))) (node (node (lf 106113677910161) (lf 7822131135164449013776) (lf 106113677910161) (lf 106113677910161)) (node (lf 1126004372998078618) (lf 9298113889528636407886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 794717) (lf 101164465455116) (lf 794717) (lf 794717)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 6863008529720864587792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575585) (lf 936823494854443016) (lf 12953575585) (lf 12953575585)) (node (lf 193520556802128) (lf 87970460073998) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7379454313395251101828) (lf 3195235) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962468488) (lf 7822347315643144585246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 12751994963) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 936839992696242214) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361898509) (lf 1008893184392323102) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816485367955) (lf 7527109346167288709164) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 15839518828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 130852890460196) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825393673) (lf 954865381221548067) (lf 3825393673) (lf 3825393673)) (node (lf 9076653869361651826838) (lf 7822338321638029361206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023641) (lf 882809989696618504) (lf 2023641) (lf 2023641)) (node (lf 16980599029) (lf 114361557975096) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 9298059812248247402512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 936825693877698572) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 97866064740366) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 6862999535715749363752) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 14966620196) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 134151156957232) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 1008913530189774888) (lf 114908697059465) (lf 114908697059465)) (node (lf 29140480991253) (lf 8265096202707324796972) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858316945) (lf 720652915320127496) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 114360350015526) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 954868679756505152) (lf 12550627475) (lf 12550627475)) (node (lf 4362543145) (lf 7822338323837052616762) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 81373255860236) (lf 1007709) (lf 1007709)) (node (lf 16913268928) (lf 127557308317776) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 8264898036627138740254) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893181639) (lf 950360685974847502) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 90169885884436) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303820) (lf 7822257249148155150376) (lf 129753983303820) (lf 129753983303820)) (node (lf 112713566560397) (lf 1044957720237375526) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 127556100817000) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 819754099167117364) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 9297996781644673400884) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206673) (lf 104464343171080) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513849524) (lf 129753781469226) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 105014166282395) (lf 1135020368882270286) (lf 105014166282395) (lf 105014166282395)) (node (lf 1414197357163397146) (lf 7822347334334842257472) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1826971) (lf 8560036924712169029644) (lf 1826971) (lf 1826971)) (lf 3326221))) (node (node (node (lf 1140924421) (lf 3359063) (lf 1140924421) (lf 1140924421)) (node (lf 57728186064937) (lf 9297978755151535980574) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259970569) (lf 936830091924209684) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 114359142055956) (lf 7449927719) (lf 7449927719))) (node (node (lf 87420906365067) (lf 954842291477176336) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288702993) (lf 9298113868637915480104) (lf 3288702993) (lf 3288702993)) (node (lf 1695823) (lf 127558314950704) (lf 1695823) (lf 1695823)) (node (lf 909391) (lf 93469494558756) (lf 909391) (lf 909391))) (node (node (lf 954862087049461892) (lf 1135014320561684532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 8265096207105371308084) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007239381) (lf 855777396815904776) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007731) (lf 15838576688) (lf 1007731) (lf 1007731))) (node (node (lf 105563922088080) (lf 6862945479326081286160) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115691405495) (lf 1004379691844468744) (lf 106115691405495) (lf 106115691405495)) (node (lf 8389369933) (lf 9002839847275296391180) (lf 8389369933) (lf 8389369933)) (lf 3408159)))) (node (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 9297978747454954586128) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1004380791624548364) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 882793497424855054) (lf 15101272225) (lf 15101272225))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 7181131819) (lf 9298167906335885885470) (lf 7181131819) (lf 7181131819)) (node (lf 8560262138234951729288) (lf 114359947386960) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 104465014456362) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175837705) (lf 1135014319085289502) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 7379562415175108132908) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523155985) (lf 122609506697296) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 8560226089090658467876) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261038683465875464) (lf 1008908582051905594) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 3825655861) (lf 9298086854736732602422) (lf 3825655861) (lf 3825655861)) (node (lf 1728663) (lf 8560172030501967134728) (lf 1728663) (lf 1728663)) (node (lf 16980549853) (lf 7674728341350577111096) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 9298086833846011674640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1062965519932293132) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8560117990604973473806) (lf 1990819) (lf 1990819))) (node (node (lf 5167489035) (lf 3449251) (lf 5167489035) (lf 5167489035)) (node (lf 59926403964941) (lf 8264952085320225423400) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1044951123033391140) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 882806692772347960) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817677) (lf 837764099630121004) (lf 114909770817677) (lf 114909770817677)) (node (lf 64325255864357) (lf 7084369478396991160372) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206735) (lf 76974940848136) (lf 15101206735) (lf 15101206735)) (node (lf 68727329300533) (lf 7674728331454972461094) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1279072873453092876) (lf 1008911876090257472) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115288719541) (lf 8265096210403906191418) (lf 106115288719541) (lf 106115288719541)) (node (lf 679963) (lf 87970325856268) (lf 679963) (lf 679963)) (node (lf 3285391) (lf 129757942218856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663433) (lf 7822194193255813709854) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893165191) (lf 14966439950) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 6789167512429386874900) (lf 16443613413) (lf 16443613413))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288686607) (lf 7527136365566029725736) (lf 3288686607) (lf 3288686607)) (node (lf 114912724033677) (lf 122608298573866) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 1044949473497514064) (lf 16980484301) (lf 16980484301))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 7822284277342989189172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 679955) (lf 1098966279136378888) (lf 679955) (lf 679955)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421577519247) (lf 1135023662652096579) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015911276699) (lf 9298113881832055013440) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 104463000272908) (lf 2056395) (lf 2056395)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 7379562407478526738462) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532526851584983048) (lf 122606553661476) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638257863) (lf 90170691289124) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 7379508371979579588652) (lf 26941055115281) (lf 26941055115281)) (node (lf 12322920481182758551566) (lf 14966784056) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040960233) (lf 1044925280483147812) (lf 16040960233) (lf 16040960233))) (node (node (lf 253975) (lf 864791188510081078) (lf 253975) (lf 253975)) (node (lf 135802102669479) (lf 7600896327959819272246) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 882780298319101960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980599019) (lf 134153170223152) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079184) (lf 8264898028930557345808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105565935583414) (lf 122606285029384) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101305037) (lf 127552744914956) (lf 15101305037) (lf 15101305037)) (lf 3522847))))) (node (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 8264916043329066860560) (lf 1351843) (lf 1351843)) (node (lf 175926222979120) (lf 828737103797354504) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 8560172032700990390284) (lf 1843423) (lf 1843423))) (node (node (lf 110512261111943) (lf 3408225) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716168319113) (lf 9298023791147809767454) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 14161281072) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 936838893184614436) (lf 16577781927) (lf 16577781927))) (node (node (lf 927820697673220230) (lf 864780749256523806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 32439284441139) (lf 7084369473998944649260) (lf 32439284441139) (lf 32439284441139)) (node (lf 113813078204559) (lf 1728702) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958097) (lf 7674674287159932289060) (lf 1958097) (lf 1958097))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 7527136373262611120182) (lf 135801968418983) (lf 135801968418983)) (node (lf 680007) (lf 8560117987306438590472) (lf 680007) (lf 680007)) (node (lf 2072701) (lf 7674674294856513683506) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 9297996761853464100880) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 116007872364556) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 90169483231246) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 837764100167843978) (lf 7379472340983537303592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5167996939) (lf 130856850292846) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 1310768) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 900812295390167080) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929043885775664726162) (lf 9298023798844391161900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 950373883738456132) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 1044926379994775590) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1135014320964337722) (lf 221203) (lf 221203)) (node (lf 3825655849) (lf 7527136375461634375738) (lf 3825655849) (lf 3825655849)) (node (lf 1630359) (lf 639588116121894924) (lf 1630359) (lf 1630359)) (node (lf 25636585582) (lf 15839248492) (lf 25636585582) (lf 25636585582)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 819747502366670982) (lf 6715371534432717832222) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8412670170696942895236) (lf 950349690858405902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 134149948997646) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167489029) (lf 3219847) (lf 5167489029) (lf 5167489029)) (node (lf 95119232770189) (lf 7600878305864728363048) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1004396186532397094) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944845590572) (lf 13959954512) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 936836693155233932) (lf 1008900885470511148) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702591025331) (lf 8264961099116549947444) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912724066449) (lf 639585917098639368) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706483601589) (lf 9002812842170206535722) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 864792845495992488) (lf 7822320312737077985344) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827037) (lf 1044923083876270092) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 1044942878441013316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3244369) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 7379508364282998194206) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 1071979316391034894) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 9932505108) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 878288798419763216) (lf 1171471) (lf 1171471)) (node (lf 2886000655) (lf 7527172394363048755240) (lf 2886000655) (lf 2886000655)) (node (lf 130306960629901) (lf 679984) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 1099009161700474990) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 1008905279020367907) (lf 5704687637) (lf 5704687637)) (node (lf 1396146674501828646) (lf 9298059832039456702516) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (node (lf 206715971502136) (lf 936849882931986480) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001260109995) (lf 9298113888429124780108) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 6789203536828359393292) (lf 6510321749) (lf 6510321749)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 7822230214356251344912) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 104462732124168) (lf 175926222979120) (lf 175926222979120)) (node (lf 193520556802128) (lf 738678309348737038) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 828755251310133384) (lf 7822338308443889827870) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906181) (lf 1310803) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047274569) (lf 828753601639153702) (lf 7047274569) (lf 7047274569))) (node (node (lf 1187857) (lf 918841536971112478) (lf 1187857) (lf 1187857)) (node (lf 102816619602099) (lf 9297978762848117375020) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 15570985064) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1908945) (lf 114360215797796) (lf 1908945) (lf 1908945))) (node (node (lf 819742003734659206) (lf 878307492936286266) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 9298023804341949300790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777875) (lf 127552476479496) (lf 1777875) (lf 1777875)) (node (lf 1711436586065690716) (lf 134152364916786) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 7822284257551779889168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 14966423564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9529851918) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 8264916056523206393896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772278987) (lf 122606552743972) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 127554087092272) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417992845) (lf 1008898681950502947) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339638579237) (lf 9298077842039919706156) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858317001) (lf 1071984269629177960) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329415221) (lf 8560118003799113007142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671579283) (lf 927848738507571264) (lf 10671579283) (lf 10671579283)) (node (lf 3825639465) (lf 9298023806540972556346) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 666609713886167052) (lf 14564368585) (lf 14564368585)) (node (lf 2072769) (lf 127556503011396) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 7527028273677414498334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6912811079) (lf 1004396184921784334) (lf 6912811079) (lf 6912811079)) (node (lf 7852564549) (lf 10738630676) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3441021) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 7084387486198430908456) (lf 95119165653132) (lf 95119165653132)) (node (lf 100344827939107644646129676) (lf 14966636582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 16375873652) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 1135001672419401772) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 7600896326860307644468) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 87970057420808) (lf 15101206729) (lf 15101206729)) (node (lf 134705544077493) (lf 107763548586026) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 157232243326990) (lf 1008919579315667022) (lf 157232243326990) (lf 157232243326990)) (node (lf 105565532881064) (lf 7822338327135587500096) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810587) (lf 7231862344203410636812) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 8781587035567761784900) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 9297969747952281223198) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 950360686377500692) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 101165002326036) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080497675) (lf 837748700024881168) (lf 2080497675) (lf 2080497675)) (node (lf 1360147563424301070) (lf 8265060171711282511912) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 8707854109071898132620) (lf 14161526832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960527) (lf 855775199671664676) (lf 7449960527) (lf 7449960527))) (node (node (lf 98966046916740) (lf 1135006070465789987) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091763) (lf 7822347327737772490804) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544200348022960848916) (lf 855775197792616456) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056315) (lf 13153894448) (lf 2056315) (lf 2056315))) (node (node (lf 123705863954577) (lf 9297870661063897497616) (lf 123705863954577) (lf 123705863954577)) (node (lf 1126004372998013082) (lf 9298167932724164952142) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820749) (lf 7231952416195958210572) (lf 6241820749) (lf 6241820749)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3326257) (lf 1204363) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 7084369458605781860368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526433) (lf 1044957718224109576) (lf 12953526433) (lf 12953526433)) (node (lf 23623114832) (lf 828750301896310798) (lf 23623114832) (lf 23623114832))) (node (node (lf 900812293645844612) (lf 3260771) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1044936279962452104) (lf 9298086841542593069086) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 14966833312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1071947981517602854) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175854089) (lf 1008893184392585246) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 7822257251347178405932) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 15973638254) (lf 1712209) (lf 1712209)) (node (lf 8255332403) (lf 134151425392676) (lf 8255332403) (lf 8255332403))) (node (node (lf 3825377289) (lf 954865381221621818) (lf 3825377289) (lf 3825377289)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777815) (lf 936853185225162760) (lf 1777815) (lf 1777815)) (node (lf 16980599021) (lf 127555697705016) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 8265060158517142978576) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 950373879980359692) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 101164599672846) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 7084360464600666636328) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 116011228758052) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 11946688562) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817679) (lf 1134999473395925027) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412517) (lf 9298113870836938735660) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573321) (lf 6124949611188743929864) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852564565) (lf 127554489745446) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 954870336271843392) (lf 12550627467) (lf 12550627467)) (node (lf 4362543145) (lf 9298077849736501100602) (lf 4362543145) (lf 4362543145)) (node (lf 761883) (lf 9002677717688710758412) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3440973) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 9297915704756752678942) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503794375) (lf 1004403881503293454) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 7674584206371291693076) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 8264979106917989695528) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871693) (lf 1004403883382341674) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484325) (lf 130854635700334) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013723795) (lf 819754092724666420) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 7379562419573154644020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265082710607389065360) (lf 882793497022201864) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1103514964915290292) (lf 130853293113386) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88521357582479) (lf 1008922875703066708) (lf 88521357582479) (lf 88521357582479)) (node (lf 11585104749883086422042) (lf 8265069192104676802624) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1728715) (lf 93467883945996) (lf 1728715) (lf 1728715)) (lf 3457297))) (node (node (node (lf 4899020805) (lf 3424599) (lf 4899020805) (lf 4899020805)) (node (lf 57727649128457) (lf 7084387480700872769566) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 1044951121959649300) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 129752305074196) (lf 6912794663) (lf 6912794663))) (node (node (lf 113809185431691) (lf 954842291477438480) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477609) (lf 9298167911833444024360) (lf 4362477609) (lf 4362477609)) (node (lf 61028331806735) (lf 14161428530) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 828752495148138532) (lf 16040943823) (lf 16040943823))) (node (node (lf 116560313360516) (lf 878304194132918326) (lf 116560313360516) (lf 116560313360516)) (node (lf 105015777091751) (lf 9298113875234985246772) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307415701) (lf 828737101985349640) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 15972810800) (lf 1007723) (lf 1007723))) (node (node (lf 123156108132496) (lf 7084306408210998558736) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115691405471) (lf 1004380791356112904) (lf 106115691405471) (lf 106115691405471)) (node (lf 761933) (lf 12751831052) (lf 761933) (lf 761933)) (lf 3440927)))) (node (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 7084387473004291375120) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 122606285062156) (lf 581699) (lf 581699)) (node (lf 15101206689) (lf 936836692953399310) (lf 15101206689) (lf 15101206689))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 102815948431499) (lf 6641602578033813061672) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 116012436684880) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 936842191719497770) (lf 15638241449) (lf 15638241449))) (node (node (lf 44531361882121) (lf 774711505823563816) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 7527136367765052981292) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 127558315655272) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846348531) (lf 93469628776486) (lf 16846348531) (lf 16846348531))) (node (node (lf 153935386165256) (lf 1008908577555374138) (lf 153935386165256) (lf 153935386165256)) (node (lf 3825655861) (lf 8265096208204882935862) (lf 3825655861) (lf 3825655861)) (node (lf 1827015) (lf 8560226073697495678984) (lf 1827015) (lf 1827015)) (node (lf 16980484317) (lf 8707746009480191049784) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 8265096187314162008080) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 1071979316256817164) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 12751847438) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1140957189) (lf 3473785) (lf 1140957189) (lf 1140957189)) (node (lf 26941055082509) (lf 9297969753449839362088) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1044957720103157796) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 936849888300892216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817673) (lf 864785690750451747) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864341) (lf 7379517383576880857140) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573265) (lf 7231754255613330292744) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329169461) (lf 8560172046994641551398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825372692) (lf 1008913531800387648) (lf 156136825372692) (lf 156136825372692)) (node (lf 101717107974313) (lf 9298113878533520130106) (lf 101717107974313) (lf 101717107974313)) (node (lf 1007691) (lf 828750301762093068) (lf 1007691) (lf 1007691)) (node (lf 3293443) (lf 130857453863016) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 8264916051025648255006) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503777927) (lf 1004410478573158414) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 93468420816916) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449485355) (lf 7600923341861002149928) (lf 7449485355) (lf 7449485355)) (node (lf 130306155323533) (lf 1071979318270083114) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 1062963872007028816) (lf 16980484269) (lf 16980484269))) (node (node (lf 172051) (lf 864790088998453300) (lf 172051) (lf 172051)) (node (lf 1098977826827436180) (lf 8265006135112823734324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1745107) (lf 6125057697579801018376) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 11945787440) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031887) (lf 1135023667417153620) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610995) (lf 9298167925027583557696) (lf 138001528610995) (lf 138001528610995)) (node (lf 1663131) (lf 882782497342357516) (lf 1663131) (lf 1663131)) (lf 3424537))) (node (node (node (lf 4899282953) (lf 3359067) (lf 4899282953) (lf 4899282953)) (node (lf 128104447402149) (lf 7527136360068471586846) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532530700077023240) (lf 116009618112550) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257831) (lf 828752502127525924) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 756691601501478942) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416605713) (lf 7527082324569524437036) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920481182758518798) (lf 936849883133509688) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1958125) (lf 6789203550022498926628) (lf 1958125) (lf 1958125))) (node (node (lf 188423) (lf 878307492667850806) (lf 188423) (lf 188423)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 8117540287063797563540) (lf 1044909887320358920) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980598971) (lf 936856480001851440) (lf 16980598971) (lf 16980598971))) (node (node (lf 123158188531856) (lf 9297915697060171284496) (lf 123158188531856) (lf 123158188531856)) (node (lf 105565935583390) (lf 1004392885984198664) (lf 105565935583390) (lf 105565935583390)) (node (lf 16980386013) (lf 129751768203276) (lf 16980386013) (lf 16980386013)) (lf 3178789))))) (node (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 9297933711458680799248) (lf 1368227) (lf 1368227)) (node (lf 21475369016) (lf 1004403881100640264) (lf 21475369016) (lf 21475369016)) (node (lf 1827023) (lf 8560226075896518934540) (lf 1827023) (lf 1827023))) (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 128105521160357) (lf 7600959365160463040542) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 14966587440) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 1044925284241702948) (lf 15503777959) (lf 15503777959))) (node (node (lf 927828394321764490) (lf 864777994370547742) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 32439284424723) (lf 7379517379178834346028) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 1827006) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941737) (lf 8560118002699601379364) (lf 1941737) (lf 1941737))) (node (node (lf 10671546503) (lf 864793387331960867) (lf 10671546503) (lf 10671546503)) (node (lf 105015642742935) (lf 7600923349557583544374) (lf 105015642742935) (lf 105015642742935)) (node (lf 679959) (lf 12751798280) (lf 679959) (lf 679959)) (node (lf 14020088513050675347548) (lf 8707691962986127622194) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 7379562399781945344016) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 828739302820610060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 91268994875406) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578930204834) (lf 7527046293573482151976) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13893214411) (lf 134154579869812) (lf 13893214411) (lf 13893214411)) (node (lf 7449976939) (lf 12751994928) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605750796) (lf 900827139132686376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061900174174208146) (lf 8265042159511796252716) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395921) (lf 1062965523690389572) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566579) (lf 101166210285606) (lf 8389566579) (lf 8389566579))) (node (node (lf 221195) (lf 900827140743299136) (lf 221195) (lf 221195)) (node (lf 466999) (lf 7600923351756606799930) (lf 466999) (lf 466999)) (node (lf 2023575) (lf 6789041407241773760524) (lf 2023575) (lf 2023575)) (node (lf 3129454) (lf 15973466222) (lf 3129454) (lf 3129454)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999074) (lf 6862945487022662680606) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8412670172895966150788) (lf 1004392886386851854) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 738678309751390228) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167751181) (lf 3375485) (lf 5167751181) (lf 5167751181)) (node (lf 130303739125925) (lf 7822239234749645635624) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 122606686961702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429720636300764741676) (lf 15570567272) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936836693155233928) (lf 1008913530458210348) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206733) (lf 6789041405042750504968) (lf 15101206733) (lf 15101206733)) (node (lf 139104664461525) (lf 101166478721066) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288046537603203086) (lf 1135017070347386952) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 105565532897460) (lf 8265042170506912530496) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 1071944681640542220) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 1044949475510779984) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3375445) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 7527082316872943042590) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 116009215361044) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 936830091722620948) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2080514063) (lf 756694357259911184) (lf 2080514063) (lf 2080514063)) (node (lf 7449436199) (lf 7600959370658021179432) (lf 7449436199) (lf 7449436199)) (node (lf 8707854109071898132676) (lf 1728560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 747687701318516772) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 1396146674501828630) (lf 7822338320538517733428) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 51132995510293) (lf 747672308155727880) (lf 51132995510293) (lf 51132995510293)) (node (lf 25233883192) (lf 1044936275599491120) (lf 25233883192) (lf 25233883192))) (node (node (lf 8191210140627843072142) (lf 6198817656675055681552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 855786745484361882) (lf 9298167931624653324364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321741) (lf 97865930522636) (lf 6510321741) (lf 6510321741)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 8264952072126085890064) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691389089) (lf 116011228528648) (lf 106115691389089) (lf 106115691389089)) (node (lf 193520556802128) (lf 747685508603494414) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 756683911430455428) (lf 3539297) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044936279962468516) (lf 8265060166213724373022) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502109321) (lf 1728672) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047258185) (lf 11141382182) (lf 7047258185) (lf 7047258185))) (node (node (lf 9346855575561) (lf 927848736225869854) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617462112403) (lf 7084387488397454164012) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297806) (lf 15571083368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130857723298000) (lf 127554355527716) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1543675913) (lf 900822184887795747) (lf 1543675913) (lf 1543675913)) (node (lf 9076653869361651925142) (lf 8265042165009354391606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827033) (lf 129751499767816) (lf 1827033) (lf 1827033)) (node (lf 14020088513050675347548) (lf 12752191544) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 4630618117) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 8265006115321614434320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 122608298328076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 104463134490638) (lf 1990887) (lf 1990887))) (node (node (lf 11476885643) (lf 3178869) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 9297933724652820332584) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1004403882979688484) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 129753110380592) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 8265069181109560524844) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573325) (lf 1099005866588143720) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 12752044070) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671579275) (lf 954868679756480547) (lf 10671579275) (lf 10671579275)) (node (lf 3825639465) (lf 8265042167208377647162) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 6567707499954620760076) (lf 15101272265) (lf 15101272265)) (node (lf 16980385985) (lf 129755526299716) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1006706695) (lf 3424585) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 7600815249972386922526) (lf 1384489) (lf 1384489)) (node (lf 4899528711) (lf 78070896001038) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 936836693356052500) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552835723) (lf 3473789) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303844) (lf 7527109343968265453608) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724082885) (lf 116011228774438) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 107764891516996) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10134659219) (lf 1135014320024813612) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 7822257255745224917044) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085524113) (lf 828750301493657608) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135041812513980628) (lf 114360618450986) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1288046537603203086) (lf 1135020364117164067) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1531963) (lf 8265060184905422045248) (lf 1531963) (lf 1531963)) (node (lf 1827019) (lf 747674507178983436) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 9002947964452679057476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1140924423) (lf 3490133) (lf 1140924423) (lf 1140924423)) (node (lf 57727112224777) (lf 7084369466302363254814) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 14161182740) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535))) (node (node (lf 2080497671) (lf 864780748316999696) (lf 2080497671) (lf 2080497671)) (node (lf 3288703017) (lf 9298086847040151207976) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 14966833200) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909419) (lf 7674593222366639472676) (lf 909419) (lf 909419))) (node (node (lf 116558232961156) (lf 1135006073083625524) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107957927) (lf 8265069185507607035956) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879316) (lf 8560036922513145774088) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1024123) (lf 13959299120) (lf 1024123) (lf 1024123))) (node (node (lf 123708011454623) (lf 6346436645261274316816) (lf 123708011454623) (lf 123708011454623)) (node (lf 1126002723126591642) (lf 9298167936022699835476) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369941) (lf 7674674273965792755724) (lf 8389369941) (lf 8389369941)) (lf 3522845)))) (node (node (node (node (lf 1335435) (lf 3162419) (lf 1335435) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 7822239221555506102288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624272032) (lf 1071979315988381704) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305049) (lf 10738581518) (lf 15101305049) (lf 15101305049))) (node (node (lf 900812294115631238) (lf 3309923) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1400875) (lf 8265096195010743402526) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 107762877620292) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 93469226172458) (lf 15638257833) (lf 15638257833))) (node (node (lf 44531361898505) (lf 1008913529518686238) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602810945683) (lf 8264979109117012951084) (lf 133602810945683) (lf 133602810945683)) (node (lf 44535523156041) (lf 15973736558) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577896691) (lf 7674728330355460833316) (lf 16577896691) (lf 16577896691))) (node (node (lf 153933104447496) (lf 954870335869190202) (lf 153933104447496) (lf 153933104447496)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (node (lf 1728711) (lf 1044939576282251272) (lf 1728711) (lf 1728711)) (node (lf 139105067245805) (lf 129754720993336) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 3691323431) (lf 9298077826646756917264) (lf 3691323431) (lf 3691323431)) (node (lf 125908377215173) (lf 1004417075508805644) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 855785093800067086) (lf 1925283) (lf 1925283))) (node (node (lf 1140957195) (lf 3408249) (lf 1140957195) (lf 1140957195)) (node (lf 24741897609229) (lf 7379508369780556333096) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710789) (lf 122608298524708) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 12349341752) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 1134999473396146216) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 9298167914032467279916) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448521) (lf 630578717843881992) (lf 14027448521) (lf 14027448521)) (node (lf 7852564533) (lf 129753513033766) (lf 7852564533) (lf 7852564533))) (node (node (lf 837756402512576650) (lf 1008911876090232867) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532537) (lf 8265069188806141919290) (lf 532537) (lf 532537)) (node (lf 680011) (lf 738678309214519308) (lf 680011) (lf 680011)) (node (lf 3227907) (lf 130855843250256) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 7084324430306089467934) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512007) (lf 9530138638) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 6789149498030877360148) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983254668) (lf 9297996775047603634216) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510062301381) (lf 14161362986) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 936856485370658884) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 878304193998700596) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 7527136372163099492404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 696403) (lf 936836692550746120) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 134151828045866) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014166282391) (lf 1008922877850550356) (lf 105014166282391) (lf 105014166282391)) (node (lf 11585104749883086422042) (lf 9298086860234290741312) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056403) (lf 828739301008605196) (lf 2056403) (lf 2056403)) (lf 3522833))) (node (node (node (lf 2751602697) (lf 3473751) (lf 2751602697) (lf 2751602697)) (node (lf 57728185999369) (lf 8264979101420431556638) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023300) (lf 1062965520469164052) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040927463) (lf 134150351650836) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288670225) (lf 6862999537914772619308) (lf 3288670225) (lf 3288670225)) (node (lf 12322920481182758551622) (lf 12348710968) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 11006246948) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 864791188308672547) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 9298167918430513791028) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007206549) (lf 9127198728) (lf 134705007206549) (lf 134705007206549)) (node (lf 1007675) (lf 16375513136) (lf 1007675) (lf 1007675))) (node (node (lf 123158188531870) (lf 7379454313390888255504) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691372703) (lf 950340894362599432) (lf 106115691372703) (lf 106115691372703)) (node (lf 1024093) (lf 107761535320076) (lf 1024093) (lf 1024093)) (lf 3473695)))) (node (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 7527109330774125920272) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1004392886252634124) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 1044923084010487822) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 6715389554328785485864) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 127558315409512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1071950180540858410) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398541) (lf 878304193193394216) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213598867) (lf 7600923344060025405484) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523123217) (lf 129757338910828) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 828753594659766310) (lf 16577880243) (lf 16577880243))) (node (node (lf 153935386148872) (lf 1008913531397734458) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362543159) (lf 9298113876334496874550) (lf 4362543159) (lf 4362543159)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647)) (node (lf 1139548161054703836) (lf 8707800052675719594040) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 950340894765252622) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 114358739402766) (lf 7315726437) (lf 7315726437))) (node (node (lf 3020038157) (lf 3506553) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 6863008542915004121128) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 1062965521542905892) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1044936279357980728) (lf 1941613) (lf 1941613))) (node (node (lf 720655664502898824) (lf 864785697394393132) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987297813) (lf 7527091336166825705524) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 7674476113383164837896) (lf 14027448465) (lf 14027448465)) (node (lf 112434676543674628493180980) (lf 8560226090190170095654) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 156136825372684) (lf 1135012670153392192) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115288719529) (lf 9298167921729048674362) (lf 106115288719529) (lf 106115288719529)) (node (lf 614427) (lf 10738565132) (lf 614427) (lf 614427)) (node (lf 3326211) (lf 130857722298476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174537) (lf 9297933719155262193694) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 1004417075643023374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 9002776801278559600660) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288653839) (lf 7822284270745919422504) (lf 3288653839) (lf 3288653839)) (node (lf 130306960629957) (lf 101160640249904) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906480301) (lf 1098992669026058320) (lf 15906480301) (lf 15906480301))) (node (node (lf 172037) (lf 878307492533633076) (lf 172037) (lf 172037)) (node (lf 1098979476296204436) (lf 9298023803242437673012) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728707) (lf 738665108900970504) (lf 1728707) (lf 1728707)) (node (lf 135805928259766) (lf 1098976173398310960) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 105014031999119) (lf 1135030259721961507) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 9298113886230101524552) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 936825693676109836) (lf 2056347) (lf 2056347)) (lf 3473689))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 7600923336363444011038) (lf 101716168335497) (lf 101716168335497)) (node (lf 12101532530700077006856) (lf 122606687879206) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577847527) (lf 11007164452) (lf 16577847527) (lf 16577847527))) (node (node (lf 113810124955783) (lf 756691603313459230) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416572945) (lf 7822230229749414133804) (lf 35737416572945) (lf 35737416572945)) (node (lf 12322920480632667160590) (lf 950373882933149752) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040960209) (lf 97867541135396) (lf 16040960209) (lf 16040960209))) (node (node (lf 450583) (lf 927848737836482614) (lf 450583) (lf 450583)) (node (lf 105015642841239) (lf 8264979114614571089974) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 1044942872669356080) (lf 16846315707) (lf 16846315707))) (node (node (lf 303139) (lf 6641602564839673528336) (lf 303139) (lf 303139)) (node (lf 105565935550622) (lf 1004393985495842824) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832804045) (lf 130851279847436) (lf 14832804045) (lf 14832804045)) (lf 3195173))))))
set_option maxRecDepth 524288 in
private def p37919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1618283d0955318240d881e101ca03ec55486f30f4e235446e88d7115a231c430912d0bc617e42fe8aab155e460639890c4a25b187c8188515225a2a928bfc30d06b145f619e8196a2f715842f051798a7e14428bbc76f0f4542960ad8163214a2aaa8bac161037945ce2c48196a2e3109c76b516f8cb208b28b3c60922cd45b60d6801ea2d71dbc8b4cfed1fbd459e1fa8fe4a2cb17ac30851638aba42928b0c61102f6223c0e487fb90721fea8afc8831116235c446882911aa20d41e987a505ba10228aec5fb0a92187a8adc3f91fc9456645d8822a2af17ac8aac61122a706648a8c887229f22ec3ee50cba19607228a6c76f21fd452e3bb90fea293162c3ec88d710e545068a08aa6a18f431c46a510d8bd6443288fd11f0fe1451e89781c8a28b00fc0b6801501c1450e1748f74a28344f4555513f81f6143289ec55d0bfe15fa89dc55d0afd44e6218857aa26f15742bd5135911a222a190c153064144368868610a26706a40de5131a1a61f6a861c1a302f6430c0e4512f9fe20662896c44b09f944ae0c3809988ae16a204bc09700060262894c0e70399449e0b190db8aae436a892c30d07cd448e3b8878aa2430c341f5511f91ae220a88ec60907ee446e0c481e2a233184488bc883222b235c46a87a2a22717dc8705111835e03cc0f050e58aae4392413c839104d443e7f0910d880e442e445888d106944268738868a20f235c46a5105861a0e3a881c16721d544061fc81891fc943ce87987eca1ff1e8c46a88d721fb20bc20350fb88a6127287cc8cb119143de466886b0add43d64428fe0a1e72234468878aa1e3030403c8d32a1df21a4876c8cb109921ae45d886aa1d717c42ab856f202e3f82874c8c921cf232c46c50e58ade0664871c86911961f6a870c76f21bf431486ec8c9119623643d150db8ade21ac45d87e9037943663c586112013402446450d78e4a1e2a3fcc88d0ff1435680581bca1a7232c3f350d18ece433e445888d117d43367f390cb880e43263f890c791ae20ba862c76f0f15430e0de87f111ae1f92824c6052091085601a8214a18317fc218857ca17f0edc0ce4ffd895e3ff285ec0a52095201e03f880711861f1285dc6870d0a16a280cc2070d0e406285cc6330c6e055c19350b7807e038285ac8bf216722343f050b1814a0362241c65709061a8a857c6b1014a0b24155506ba0d61ffa83fc67d20fd038e05785e081bf037c00280e289e31a0c35b84f1049942b635882a6a15719e438f83810ebd42a63308750a14f040403085a8a14b17e42bf50a381560aa2850c41b098a10ba84fc5e11fb2134c070509d8006040284dc20b068a1c6c19248419102210284cc0e1212f135427285e0a12b115424e509382a6424601f816ca11f19e431e508d88ae007a845c41b0ad210b2844c20b0c5a18cc126800f0651421e105800d002a093431783288d8b1a9c36250858b5a16a2841c6cd0c794066034824a9163011c80c47c18f8222c244ec8b3113942060da81b3003d41fe031824c8f6b1ed4000507d8d6e1c3a83dc063055218b4126507983660faa83bc6b90bc1111e20f84e3088d41d62d6857ea0e7137c26885e0902f230c40b47e3833a1f0e3e187e2a0e3176c27648a38d4e19ac36286211146230c448506f883e111a836c063049141ae462880e91571f0445550699186201a404c2050092199411847b98f722022833c6210f822262832c42100ca1424340845ea0c71ab435785e0848718f400f82430c7a007c3ae906183160e4a82fc015053a0c9a82ec2050cc61c6c11980070649416e0018005049218b4154481b8d620aa23ddc7bb1035416620f80490cca110a82bc41f0092199422244f1801a0aa2275c4f10b9213aa82ac4ab09d91f4644087d0907f22cc41f50538e360c9a828c20500921994117504f914e20064598800a09b1aec05882aaa0971adc15450498bf216ac30f504791ae1fc2084c1cd0b161fd445d8874820f041c0068108a08b1c6c1a48754a0870d146b9c36d078d35b66b98d6d05b235e2820c0b10bc140fe38d86550e9d40f62c7858d015202b42f0503b81561ac415650398d061aac37c50378ed640d620588b9117620ca819c8ad10a140c630285af0a9e187a817c6050aba16ac2d4502d84ba09446b2502b8c0a14bc253850ca053181c7ff4483891a120c2d450278d720aa2812c5a90bc2408e38e875ea0430fbc80fc7810efe18f280ecfe903d2406e0d7801e893f115422b824c8933127c2c88498a033107c2bc8661088d1ad635a86b30bc1405e4429015919621a2809c1af016540462f8856d0376403e43588bb0fd140362f581bb0c1e402e3f3900991962212803c4a3099140162578512a0071a8424e50018c0e114c253852d0a193ffe22985109ffb114c30285350a193fee3be879e9ff3129c2734ff79ace35d41308d7c9feb1adc1564ff3833a3fc63f888d70fb13fbe0d5877703963fb63d18feb8ff2223446f43d183520f42431c6bb0bc10fa641e88c510c50f9e1f485df07cd3fa60c181ad03d11b861d584068d9f1b3c370863c9fcf068c7ef46d18da21b8c31e4fe58362078a7f1c3a70ecd3f862f286109fbf06040e44fdd8bce149c2644fdb8bce149c3064fd98146029c2f04fd782a60c927eac1ff042937366e6802d004e34f26e6cdcd0046358a7e9c03f01b5) (ReplayFast.packedGroup 6 0x1fc446a88bb03961e9c45c80e501e2039c375876b165e2814348853f20522c9a3dec00111021ef28fec5eb03464582825c209209547ee329863ca3f305ec0cc51f78fba27fc0ef51f5816a050a8f9c077033947c61868356a3df155c0ad856ea3db280c38586db1ddb2c7406f80c10a4e370a3eecb230bd60bfc0ef8611110e22ec3ee8eeca3d701141174eed82f60ee477642ff8f560bfa437c88d10dd1f5e41c87d690b7235c42d51e98efa44828f3c03701b1206e104881aa3cb464c41751e38b8216cc0de51dd8a8613aa8c6d14f106544e62ab81670e7217c42b7510b8aba44e2860c55d218141d68b2910b0dc13fde0b08f0382fe455a2bdc4370af53bb60cc819d02b605840b1807d15f22c8458d88998aba18043a5907486cb3c9413b8ff685ff077c1b2889905fe29744ffd1651116223441a8821876a429217fc77d03620fac1f6820b060620848ea9101061a02ac0ef83b505fe04c41e682a91b023d8c312862d04ce096c116906d1dd90bfe0ef89ff106a22344459165140a0bfc7b549ff876a1b8420582ff13fd20860ef83b507963c0c585817f06ce208446b882f116a1f64205876b04ea0672781c3b522ca222c4468835117e102c3b5827504ba09a46c08f291e060174125803b0c4608ba44cc1df076a47741fc8a5d22ca0bd48c6414d8c42053444c882d103d47760ef83b52262235c41082f5081620d4446888b22ca2c2c0bf91d3846e0daa8e8c5372051456e8c69164a2630ed441790a585ea102a406c8dd115a20321b2c77d12862c8c49f8a5703620ee48b288831116221c1b288d7111a22ec1f58821117e1f74181876b0d161a4458d8fff160a44048ea8319061a07f4098813501e62be407b849921a2007c21c8b209fff05fc1b4826303392abe36d86030f3d0d96445888d117e220c46b88d5104206c4304893f07f21e9c58286eb0de60e9411b8b1f0ed60d94348830316360fbc29b8fff08a602ac28584ad05512ab60b181bc95570edc8a6438d871a2322521c5f702c245d4898819883bf2ab48ad81df03de290c0d1817b23a22abc551c76f1fd92a861d881610e66468a0efcaa303be2a8454ec777123b0edc87f41df95462ab40ef891d23ba2a7418691d1155e42941f38aab23a547862fb855702c61cc42b791dfa3321d9a852d1d1155e2ab40ef83f9214947768e88aaf21c317dc87051d18f562ab28d7c76f23a12ab655691af23862aba8dcc55702c646e28edd1d706b247663a2874d0c79475e0b58169003d47563048189036207a28e9ca430c1206240d883eb03d202ac81351d18e6643628e7c1a922e947362d285a3071d472e300879ea39303040dd51af8f5a46ba8e3c4a70bc147163a387410c7943467f0873921a1470e2f4876f2231468e0cc90b50ecd0e3646588b687170e2c2d3838ca2b7456c3d891a2a3831fb444688d09fdb3fb40e451a3955a17ac308888311ae47048d18aa0a383456c55685eb0c22221446587e703be0fcc8808a43034645d454e91bf8776105a8dec5cb0b9a0faa8ddc55723731cc42b751b38aba1d2c2bf51018c1244028adcaa3235e46cc557915b214b290c555c1a3236e2aac2d5817b076e1dbc3d190a51176236a8dbc5f70e62449a8adcaa323662abc1db91af0c0a077c0c4915b15421dc487f51b583924326864840aa1c31ccc87051b38f5646ba8d8d0c7081146be5518aad23374594445888d106a466a8d6c1a3235705ec0e451a982b606f28d3d1651106469646b91a391aa467a8d0c6db09dd467e3bb87a2a33b03040df519b876e101a88dc5cd0b8a446a8ccd015116d465e39c8766a1b317a486c5195919620aa8c9c8d71041464688388b4a31f112c439c8d710e6162a8c6d10b0815460e2e087a29c2b1c943b34aa79176221c3084837907220da54fc8dd10c322b443049ef8db6152c27641df953e077c70a89ef1486068c8c14aa582c61cc487249ef83d607bc4f78aad0bd618440bf83a7110a222c44391571196223445d815b02c61f9c42988bf0fba2aac3b3819d0aba1c9403c8aa50b5a43042c08aa7084a03048c5cfdd0b7e06fa746c079033938560ef8a9f1d1a385430d8aac9d1b2a7c55183a11d1a2ab40bf87ab155e429445d8833080d429645c87dd0ece06643928731214a15745554869818201e469c41df953e077c4348a42a313058c0cc4869834621a45519183a2822ab43d7916b155d45060d185eb219b184444188d70fe23f7a434c3a12199077e54f81df22822ab42d785ab154a2aac0bf83a70aae17c40b181990fb6232c434856d153e05fc1d381990fc2223445f87d911ae21cc2c584650ed545062ca85eb1d1a459c5508eb98eee4462746ca9f1c2b461c55141df953e077c70a8aad0f5e460c55789ef0ede44543d78aaf0bee1f944638e8d154206a40df81bd0f1603040ad87250e624502746c7d9116a459c0bb859b074e3f8c0cc8725214938562f586111106235c41088d50f461db43bb8aa10362459c1fa817707d60c0c554c3a706cd077e54f8aa30742452c5509187155a077c55489ef05f2102c41788d711aa1e8c3b787ab155d077e54f8aa3074224740c383cb1d72077c1228e151d1a0b7c7515187874244328c2c6410c422264416881f05c205361b2836b029a0c2a8c1c7af155e17dc3b787a311aa235c463878b0e622aac896c5532091)) (q (ReplayFast.packedGroup 6 0x1daa914cb2524521eca931c5f7224549860b191b921c6065a0e4c7d9208e0722830c23d20c1497e05280e0a4bb068c2fb90d4a4b7068c0bd8aa2a3eb2214416888310b616b4350923b2182127424c8b1f163a112421284a309f2132407291f4a257154429f8b1b22562c7a92cc0490cca08ca92bd14f110e185292ad04711061852929c4a309ed49462f5860ca49f0c341c5524da26e44ec0b58442a497011c22147b78f6e032291fc44908962c7c07d9179894e14323e7c223044241ba3dbc7b70f9d44ae22580f1247d449e2298494a15b45448b250a1812a41ee01c803d0af9417e02f85a8a0b701142c0502d961e4754582501d8e4a1afc3c35011893a126491d844908622c7c58e84a30a321bcc27b4fff830a007a46bc3a31ffd1fc62f887f0919717c489348c58c124072461c557202122ee1d08406917317dc8ba48b38c0e45e210ac651042922b62fb90c4914b182489548a1841241ea362c63f0d89225e10490ac912b192485044f1841213c2449c25b2059224600b905e911b082482d430984060c22185c203061510ae20d842a885b106c2164429883610a2217c41b085d15c62ab8570842707fc109421983fe08622b7c5570add15ae2ab856a842f07fc10b421183fe0842422c88d10891fb644687ec8f6f22cc3db47c991661f2243cc8c510f120f6462883c8fff23143ff4881918a229242bc8ad10ad1f5645687d4909322ec4244877917622e2429c8cb10ed20b646588528b87235c2e1482991ae20a23dfc82d0f7d21fe41688a0908720b442148479102211a3e5c8810f9521f6461887c88a3230c22847b591861ed2310c8950c4121f6448862090f7225c3104879912618822e1c87d0b8521de43f85c28b1721dc2c5487590f6162a424c8750b15211643c858a88a321142284847908e11423dfc84908a100063df80008f6f1edc00052498eee06ac7f652478cde08ee100823aa21716b42ff910a8af718042bd515d8c0a4572190c20b064141fe103907ea1470824851506d840e41b285ec209217940ee104903aa08b198c82250538416414a82ec34920b9127e103849ea04f082481350058c0e40127fac2091fe908ce102823284630814118443f883e10fa222c41f08891c8e2b0872282b3158c0ac422d840a08b2117c205045d08ae102822a8497081c125424d840e0932152c2090549187e302861e8493081c1244247840e091a122c2070489160e2ae85828afb15742be45818aba1602258c4230961110620f84408887107c221450d8c0e143222fc42108bd0ab610482ac854f082415342ab84120aaa154c2090551143e303850e8a17181c28545118c0e1442289c6070a250c9e10583268653082c194432584160c92191c20b06453f5e1058fd683cf18240f341e18c1207827f2c6091fc9078e30481e283cb18240f245418b5e15028eac3f923a942be10490aea09b08248264fe98c123fa2922c03d011d07a630481e8a4871afc21280b5098a477458e524188aa16a291fc1c7247b16fc27c523b88a614e424e5239833a45443065237894e13b23f1c7e3111d48d68c88766a46700dc04747e18a2a150c29b87e1163948c6036819aa45f05fc1b5457b8aba1d1c2bd522d8cf21a8a915c60708a616a2911c33d067e3c02888c609222148862128496a1ef0fe40c4838e8e7b1cf487b45418c0a17ec2a0861ea43f17dc89947e78e7a1f9a8b5c1a322d52166468888d10b143de2ab85f721ed21be43788d0a1db112c803847921da214a87bc78b02ce43da445c6111116223445f88c890a301f442852118e6246e48cc8768a41f03cc07b801ea37317dc8dc48c9877248423f3c5f70fe11f868038b1e8aff1dc486c42ff85fe2c940ef83b923c22c842bf85ab0b5a2c8c58d920f22c915fe91082ff164a077c1dc91e1164217e42ae85f72446280c03b885116361f843b387250afe442c0ad8b1d033e03043ed88cb0fce070a3f0c55d0ede17dc45b88bf1196223446487e1033e056c90f48518aba0ee434892250ed6162445e88bf115a223442887e108f6067c212815b0af9488e0ef82ff164a0ee48f08b21244648a63b781ed14ae489e0d1817b1fd948961dc807d0d22067485a876aa44741242a985470a9a1c345018b1d01be2c6c06086911b89488617f87b2a43f435c2bf50df8ede17dc39890dea43b17ec29784e6a437177435e52198c161eca90bc5f102c644ca898c51d226145be102916ea42b056c89d5213a18e1012908c6910ed548063bd87790c7927fe29984e6909f17342ef879e907322ec42747efa2a2067a364c6d50d910ed641c87ee85ff480417f83b48d931b2431e43b583be0ed43d589ff22962c5a907c6912419457e0d485eb0eee457c308481991662062906d0cf0ed5439e8a7819e860b0c14415d19f21ce20aa182c77706093bb67768a02a41706b480d52098eee481e3b591151169481609d84e6a27f18242298539227d480e42d884aa4030bfc58787ab234e2c8a8ffc5150c1224fc4a185230a3a2c7458f86db01f6129c0f0850d09da06b40d7845b23ef034c00f456d8aae15b2553caa7117147ae0608b1ca1cb058c87251c9a1a620c2411c7f51176208c8e95131889611f286dc5f523910bfe3d582fe91ab08141ab47f182ce436a3eec35723d60d6217fc1df05fe1f748fb83b5034644c485288d71066) (q (ReplayFast.packedGroup 6 0x478c3c54559919a1e2a227c075089e412459081630eb20e5c08682ff1c9e0e9c1d88b050ab2355c043808d02de2c6c0c281531d7a0e442c9915d1b3d3af6127828304f63aac76d8e850d1e33c4109455985fe01d422790491642058c727806d0ab217f42fd8b25163a1cc476f88b11dae109c78245598eb2064c03a844f20922c840b183a7160a17c42ab90311636156452b9101161e467c46c88db202a34ae42484670ad9113e2278b230eb201d41d38b0524a2220c4439047220e453c7338a5702f634ac03681969ccf440464dd19f161d113e591875900ea0bfc0ca81911aae023458d83a7076249440af8883089e2044086824f06023aaa227cc9b049e20043dc82111d0a0a2413d8edb1d26491c22788729cab0c3c0ac4da18cc2110a695c1a3201a071c05a80e502812056253850a8eb334ac03a881520923af472787ab16422c943988edf06a21d4e3ac86270ea5367e58e844122e1360e39885ef1a8f477c2b74d2b80ea20548248163164120565918d2b102a495c0cf4d2b902a01d417f810d049e3af46ab828b050a023476d8e851d562c6c347803119ef3f54678d06b0601205603a8b23102a33c452b806d24a2220c443885b229e06640a481470b1202d407280fb201a48f458f4cf182f6495c0cc481599e22c840368b2300ea043417f824f02b6063c75e8cf714ae34ac3c2860124a205843268883110e2be42d68877077a2c6c40a8b049a57326c5918b250bd2183c44191f5028e2c6c07d918f163d33de03a818f00da2c8c92881a31106411c0a380e5038d33c6591807502c6179417f8ebd0c1e22144439015229e15bc0cc873902fe2be4639c3bd160925062f287310c1e405c2b748138306056225dc683049901d603a861d10260ec457c83a7160a12ec03a813d026a2c8c0fb85eb24a247544428887161e434c80a8839229e06a4454893d032e06ec2c4894116421d2c2a88b1b08fa11e42a58761163a1c2c2628da0928316242f5856f0ec211f42a88b1a927b056c0b18b210c021d2c32685830b5a109458d8479089614fc58f48a9961e2c8c592857f0ec21c346c64813897601d409d813d026a04342a982ff049e250449e8b230bd6494491c888702fe05e40be914f160a067c0b0815f15f20ef46ba8d391a8e02743de8813060112ee03a861d09760e9c582819500ea04d459181f70bd649448ea8885161e434c89948198b0641641af44bb80ea187425d464d82b6058489d874b15f112ee03a8135164607dc2f59251110612ec2ba858702fe2c148ea8b0f035214fc2a58b1f163a128c3bb85c28aeb1e149288887229e20e4442882d1106216c2f58941127a46240cc8b2102b605840af815d0c022be43a585510a7e152c2c18b1b163e2c7421280710896401c25180bb08ee131c27b87bd11521b1225dcb2324a2221486981f700ea04d459284bb031e05fc90f902c89772c945919251110e453c43b888521f220b486988830bd607dc03a813505fe06640b0815f02ba2be41ad8b05077a475458781a90ee233dc0df878d0b86152c25d8b1c86b7216c4a0893d1fc61dac39787270aa22c6c038846d08e61a34439853f0a9616dc58f8b1d0992131c27b80bb0d4e07263de887a80eb48a403a835b03da17f452b81a302f607241d88af923561fd48a7819702b6058c59085ab236507261ad807503da295c0bd81c903390d6e03a922905fe2c8c0fb85eb24a2220c442888710b6434c80a8839229e15d41d38b0506b6065c2c4864d16421574300926b0f8344cc587464d8ade1d8423e8b1b011a362a1adcb230aea0ec457c83a7160a0e5c9288887107207dc03a922905fe24fc4a1815b02c62c84300874b2276160c2c885ad084a2c6c23c847f089648fc3b08b1f20b2367c07d850d06b6020404384af061e007a2bad251110e453c41c85eb00ea48a417f9239033e16240bf815b02c2058c5828af916420ef43a586010b06360c212808d08f22c6a03ad2290f5601d22acc17b034601b42ab85f102c6156458d91ab0fe61fec80a856d08ce21d22acc55702f616bc8d587f30fea4054424856d089248820e4c1a3039101d603692290f0a043417f824f164607dc2f592511106221c42d883910322c843008f8503260ec457c874b00ea31cc58d8e670b2215d42ac846d08ce112c7e58b1f0e0203ec288455990e639542ac8cf11a5619343e04e6796360e5c89b84251caa48fc82c924d0d3a0a5272ac87308ee1d846954c738b5a1a8480840758762064c0ca82ff110601b4086824f18e647d4733858316360c0403a881110e6200491f821120b239527c2c2ff2452206459086010aba2c8c928888521a6220c42d85eb03ee01b449f894324d216240c7817f160a49ac58781a9239e403457c80b5077a050c73780f71f0949ae30481b10efa47542f080e501f6128427c8b1ea4d30bfc914881916422c8c9288887229e21dc44185eb00da1e14086824f0332056c0b091f515f22c6c40a8b05077a33f43b5926788da21ca40acfe30ed6190423688730ab233c43e0c73f06021f0440a4f8581e6475a40ccb2324a2221c8a78885202a220c2f5806d021a0bfc2ab81630ada15bc89c842500521ca440c819310e6119c782cb1b0d42126240ccaf902c60bfc127918902fe05e458283bd1cde3d9418088111002206410883091e0a0d1c7c2526590ee) (ReplayFast.packedGroup 6 0x11f42b49172984f05fc1d39229184e452292bc7250b06109423f925708f14a6e2ed84eea53308fc3ae8688a52f00f4048525d80da126a23dc47b0c3a4972945c425226e1c943a5928aa52b132c42b87eaa5270164048529181224a3e007816c8133018404c50d98ede4362946d2010bc14a2e9438af8a513137406e51ef8e4a47ba943c3b10ecd11ee92e87ab08f54a1601e803709d54a062738043088949fe2fa90d3105a06ec2df84c8a4e7139c27584ab23b300fc06c50e3a1c6067a8b6c4a90c792a8642d910715411b3e36784a909cd30ce3ad83110e452a8627b89438b7a1e8249fd047220e162e8c18fde88f7497430c8b2524ba01d40f9847b163a037c50180c10b162c6c2928df88b172c7403a8a0305fe24fc4a185af0d42212c590855d0b162c140c48aa10a362c7c229922b092a1d6c3ae84371827213431e4aa1963a01d450180c11bf1213625686f50a15162e03a8a03018217dc0bf858b00da49a491487250fb644ec869815b0385162e24e84990892114c2128b1f0a3630cc80388570b15212e17f86a10ede17dc39891b910ce21ac88388cd0f421e1c375916c88f717ec302927f21be2c842d590e115f22c6c03a8a0300f2437c590876f1096147c58f884d160a11ec550843d02d615f2550c4a70ede17dc3d188d921f2498c3c38b0f0d7e475427680fd01b111ee3b78725227644dc0ad84251542065c0cf85890ec24a1c23d4aa18ede49ca426d2732451212e8708af9163601d4501807921be2c843b782ff127e250c9448aa124d205dc2c48b05109611e4212857d226e21341fc87a3161e22f646c90f924c521361de834b071e0e2c3ae823d2501212e3b785f710962134819910721f222f48ec4aa180ea280c58d807921be2c849449269160a1dbc5508af9182615f40ad9273032d304e0c4855d0ede01d45018b1b00f224fc4a18425087610f4942819702b644ec3a28c130892112c2d48b1f0eba129c28586f50c79304e03a8a03163601e423c884b109a21cc87c8c1324c60244587805923a94a263b78075140601e4392913b226e056c2129285033e065c3b0858908fa4a1e88a884aa50b1f643ef910720661e8423c86eb0892112c40a8b1ea50706c418691d507d60f9c3c090a2a4ff17ec25982ff049e24fc4a184610b5e1a8493f8b212182442c218849508ae115494090e115f14a063a6874523ae18f425586cb09cd49fe3b785f70e6246e4433901510d6441c45b88cd0f421d8c3c3866b0d4e18fc349927d8d8e2206440889aa4f71a2c38752798ede1e8285ad229216a48f293bc1b103d149d601c8090a4e744543ec5271802a05b2937c03709d149b6317874ea1df43bc2b54e55830a3952935c0ab209549a691490b51fc5436686c87a2a4bb01d40fe52578b121d840ce52478b1211e291fc6f30f4d485639292148a0f1ad428384b0a47b0e9c3b5523b88a61432914c17f074e067243cc8791135488601e8440a3ff16540f451f58952178280bc08d0d4205240a3849900863ffe05080e09d77062c7ff40759d7601d428a901720922c843d58b250bde1cc48dc876f10ce40544359107116e23348ecc7a10ec61e1c375868b22db1afc38750d991be1fe40e650179d7607b452b925b1f0b1eac5924ebb80ea145417f8b231d762c74291851916362c7c04686a1247612642d68b211f0a05240a3804301f241bc311866505220a541268397077a434457c4f8580ea2c8c75d8b1d0a462c6c28a82ff011a1a8424c8519163e07dc89f80fb095e050c02180e09d772c8c03a8515202e2c6c28e8b1f094e43647c2806d1d762c9436d860309da04ac28685a523fe47f452b4ebb8bd6129c49f89431d7618440ad816302c2220c5908af9208e45b4286850f0b22116437a91d9227945b607280fb14ae44ae0bd81a3038d3e162f5814701ca03ec52b817b1f09436603a8b23202e2c6c28e8b1f094e14540fb85eb01f6143c375861120d7220c816d1070f4d405e17f8b2300ea145404686a1093210942188b210bca3f8444290152023058c2b64fcb8bd63e163088ebd8346220c82381c69d7717a475d80e501f6295c0bd81a3032e3fc40e34ebb8a1e399e375876f0c22220c727d1070f4131ce80a88850c2124f642b886c8f8308d4148444f953e1e920c7c56d202a22143074075889e154c03a8b2324a2220c4439107229e063c49e819700da1f0249ec17f115305ec5828e6714ad1f060c78b2324a2221c8a7888521a6220c823807503320e9c58285eb1152295c88087c09153068c80681c70aeb02d4072813e86b7221c8a78199074e2c1444290d30323487c587910124ba295a0c7c44f00ea0bfc49f8943031e01b40408087011a04cc7278b2324a2221c41c8b1b229e220c0ce83b115f224f4592853f163e112c23e876110e616e486c418f80ea0bfc0b08af906b606440c7817f18e6353a1adc16115f205740af8b23089e01d41ad85751d7a295c75d8d4f074e22a48808b049d77113c0af815d02c22be41ad854b1d7515d60b08af924a2221c41c893d032a15d21adcb230bd6113c9288887229e21dc442882d11060bfc1cb83bd033a2c142ba835b16493c160c1801e9d7b2c8c22792511106216c823912a9d77113c03a82ff032a15443868b1b1d7e0a5423990591d75393e0bb817b14ae44448b681e09b3f07840d883fa8eb3)))) (q (q (ReplayFast.packedGroup 6 0x4d4615882bd1ba94d3e15b8dd8a6933bdc9a48ef2a69b0ac415f8f52a6970ae47b953498566372a9a3c14f03194d1602287698cc608ca2b8c5570ae2219c438901510e61f0c45b819b08da1da29a1c6dd059d451e0bd9146a683011c83752cf8f4e46443b545718aae15c49a0819b0fb21f0c43988c1259d4d06233847310e622d43b4533f8cf619e42d44eb59d6a3b3288bd1170c1d4cf632f82cb0465454e8a98fdaa67705fc0cc533988223b0299bc739266b17b46a35333884e15b2998c86f21894cbe39c8a10a65b1dbc91a87a2a6571d9c867860ea6530fac81383e6a64f0014154493d884e24f275aceb5066a39fa992c2c910354c8e2d98feca6430a7c31e4827904e238298fc17f23451ef68c8919e817702ec3de531d83524c6e2fb81bea633368c6a1811b1c254c4e2298537093944ce03a91330f624c4a96bd2d709294c4e9898b32a62f05848ab5315903e22ac36353138f5a470c59a52df82c24b7a988c6db14054c3e3b790dd24c54c361f9830d237944ce03a87b122654c2e1dc930980ee067a87ad0d321e905d630186db09cd05c60ba800702e14c1e0368294a60b149c060900ca5eb058c8ab52e98e621d9a972c67d049944ce03a87ad00ea44cc97251398e621e2a899c5f102c64c1498392e9166e3f8444290d3202a44e458192ed22662c62974c163237243849748871110a0ed47f0921f25e94c1e52e92eb14bd4c1692d9303a3fa2cda980c54b02854bfe93190f90fe54bf61dc81dea5f7001404852f98b861f9297bc1610762455a97acb0125da2c5a979c84300014bc602080d8a5df02ac00f48a181562282976c3f725054b9e0b192e6a5d73f8444292e9a02a46e2972c16325ca2cdc58592e7874e360a972d165110a221c80a914f23724ad458652e3a0164592868c3b121a14b8638d8754a5bf0e6c0cc51f3877247ca96ec72510ee3f8a96dd1930fb14b66298850ea5af00f483752d588461782969c6630e9d4b4607881c6a59f11943b452cd884a13a2965c5e50c1d4b2633b86550c794b1e35d92c581620aa2882c5950b260fcc88252c3904a45643fc858b91b6162a8f4c1b123d14b0632f92bf808208ca34fc6990d3e18f295ec7bf00014aee32d92b98d5618f295bd0cf1fc54ace2df84caa563221c8a78883232605fc0cc819d02b601b41ac8293060608d41b452a39086201294fc65d08851cf63b7873c927b17b4803893d0ad54a6e2b59199a3321d8a945c5fb0a8e187a45fc845117d49ce07381caa4a718bc3a852438d42153424e50cd834643328f6d1e30f4547ae8058610a1db1c643a84ff9a4021e7a7c2c6db0daa110a776c0a101b13b861ce87669ccf21dc3b34dc7a20e45da64dc5a309392c96229850a8eb3221486990f90eb12c8e0d181bc9643128c2e14b1f8086110258ec5dd09d92c6e021866108892c3e2259252831f17942918427031d2c16222865d09d92be6031824c94af4a6c3cf4a038a623fe2454c8770ec5212e18d87228fc31994837447f86aa40fc1af447b90c2222217fc1ab1fbd0646345876280eb06447c2819100ea280c23d82ff0bee11fc59090490b5617e428a854d0a8e14ec58d8b1d01be2c7c3868079018243b469990e1084a41ec57c91370afa02441a883530c9b0174147447f80ea280c23d816308fe2c6c03c91b924c221c40bf817b076a2c1452b921f254511fe0c8854d10950d6e86981ba832301d45018b2308fe2c840c88529256216b458d4191964601d4501847b24a2220c4439107229e0d6c0c88b1b00f248a4454819683230d6c03a8a03164649444438877110a11fc59081910c0216b43268b1d25162502326c5ad0c021b6c2a190c1086249ca1adc07514062c8c9288887229e220c883904708fe2c840c886010c9a16b458d807924522c143f08c9a83232c8c03a8a0308f62c947339251110a221c869914f06b62c6c03c9229160a06445928b2300ea280c7339251110e453c1ad8b1b00f248a45828839110a434c441904708fe2c842f5815b0fc22c3c2bf81a924ae06fc2ff91ea8fc301d4501847b22024ada1adcb23164a01d45018e6724a2223c3eb8885105a11fc2f5847b05fe093c23086a106b62c7477680df018214dc3f08dc5163e190c3828dc70cd61a4c44d883d085a03ac03981249283030493f435b964649444438877110a43e423f8b2108f616b488587252182498c0ad8b0f06b63f8c0bd929f160911fe591847b00ea280c4a0847f0a2a14a42908eed16362c7c36d86032002129c27684e7014210d406c447f82c6155c2f58075140649444428887202a20e48a7856f0ada4ad45828ee1163601e423f819e9dc3109403a9251110e453c23d82ff0d424acc0cf87611db647b42a18ee101be490c6e252b385fe1a8403a8a0324a222142f5847b00da4acc24c8a570a6e150c8808b1f163a2c3c25181a90eee214a95bca5702f644a295ac17f074e4622959d2511106411c0bd81a3038e043c806494182c62c8c5928e6712814ac603a8a0305fe145429485270a422c6c58e8b1f0d424abe218912688ff1d8423f52ad8db6150c27392ab8bb61e7a954c04308854a9e4378786a54b05fc42288df0f41399e28a8075140617a429485270a422c6c58e8b1f08a6129c733850aa547440458752a1889e13da94fd10114ad4a7605080dca2e714dc91d447f88fe) (q (ReplayFast.packedGroup 6 0x7ac8b3919f16713b3e3d88021072e093c7818ecf215a48a2767c10d004b00940bf8397271e45944418887220e21dc3b586411d3a2124336805308da4df274fc87f0d253a762dc87a2990721dc8a78c829d3716b488590c10e4a056c98f4e918402080c1b44e818f6247f40104e2fa3862d1a706c2c11d4935e62d693129aab17a43074ceb8d4216b49574c938b6e13e21adc35b0fe5320e7f192150331315e38d8c0d8cb61d424b4c5ab0bf2140689b8501227525960d881f48f7f44ec89b81530a03011c0b644518b9617341f644298aa2400a05bc55120b1026e3b7808b8ece46443d04057a40243b2010c4110782008450783bf168a05fc20a8c9300ae2d8c03c92291aa61f6413f828b10e63a9c7488ed308960b8416f846916de3b5470c85011da1015e20a83c10042283c1df8b4512d6259c263839700ae026c80d8e190116354c08a8ea6813710541cb83c1098e0efc5a2802100ae4e244b589670136354c13f808b010a3a9c748801f05b202ac74d409b88c2105464983c10042283c1df8b4502fe0e5c127807301360dac748882504f20a044228e811da619b4322939881370f040108a0f00de01cc20a8397098e0efc5a28057271216b42308c9302fe25a42b28239013612cc860843102b605b476781990006001421487d9020a20ec43984f308a1026e11a806d141e2da40608dc10142036c753804102420b841488ed10e063b5202bc5ad08c2324c507817f12d2259453580e7225238643fa8107229e456442484f3033206741b5836700ae056c0a58073047243043df8001013602dc0808dc117f3000c06d4817a17609323e2c0c10a4a0492388c17f089601e49af8c0d229111ae7f4846303d223142ee845b0a19118e2d281870a1a0426257801e81db144428785a50bba07a202ac5ad2181008620880ed00420f041df8b4502fe25a44b58967072e093c0848ce51d4e324c535846306d63a444128279050209fc3fc88451d023b4c6a981cd00aa009c32282170cda11b407887bf1009118e17082df1daa38640e685010fee2dbc430935b0946483a084c17f072e07ac09a8a6b03463f7c7b587f522b20dac16f8e3c81db104420a8021078225ac4b38ce514d603b41e083bf168a05fc1cb810903321f648239193039a0b7c1b54109872e0f041df8b4501da10542638c931da204340bf896b12ce093c0d1815d02be3f7c3fa914f22b221240ce836b06ce1124029846b00da0b8416c8b6300fe051c0a48ed51d3616b424e87c501423fd435b869f102e0f3c388830a81df16b424e40ed87820efc5a280ed01de103c7b540ef829203bc75540ed87820efc5a28397049e104407640ef990605fc036828b011a48a47568b630fb211a443940ed821a05fc4b4896519d63de475381eb026e04b45358d791c5e068c07780ed225e3f7c0af815d0fea1ed442487c508d601fa010c415010e008400283c1077e2d140bf84c70aca093c62b80d3008203440218b69160238340a380e51d3e4d545b18e9d0a2e2dbc07d846314d6355464b846b0211118e0bf847108c648a45fc91489d3b3a1415f82b11dba4c9474e4e9f9a9a3aac73d8ea908e2194421692a3042d383606880430082021c0028003025e15445808b631c1a0a4412686831dc618b415493a71d3e35342398ea8a74f350c2398e1a9d3f0b6c1718e9e9dc7387c75682e31dc5383614087090e064e9c9d48e0d057e38829d4c2e31d2b0b7c74a53a79c263a2c1758eb098af0014001813f0292315c29f810a98af04fc072814902fe0e5c07d8b6f26b6128c907885f10ee453c0cc815b18ae16b421c93a59c2a160262bc39718ad4d6e2a58b6898af2d8c0bf85150a7e2dbc22584a318ae04fc07284f910be21242dc93a098af17d401f80d1008604bc580935b0bea16548b381e116a2068462b53a3807e010c2be53a18de6112c25192a0a41f145427c844b0aa22d8a672d389241d315e3bb86f309461ea446c919510a60f4c62b82db19c94e063298290a41f483c80d535b8b0215f4392860127022dda80dd38903ce07940c3901aa67b021c040801ea1cb010499e44c7a6b61ec41e084c7072e2dcc1df8b450f5a2ddc2f7873121c94e7e05081048ab74d545b244c787824d6c9cf87ad0177470c5ba40718a4617a491c8199004a11b4038847310e616dc2ad84c9098e1b0405d887aa73f0e5c7f0888710ee4ba43d6935b07820efc1cb8b47273b05fc97a539b811a051a9ccc217272f1a4c43f8804a72b176c273539387ea06c41f55391836207929c7cfe3219f433c8b2538d82f64bd29c5c45b01f214323e0c36b0d161f029aac08d26a94af633692bca71306b40c181e2a7031b0c9c05387a54610aa409c1ad10254e161fa81e4a707060c8b353818ece0e343c8537f82f64c5a9add35b082a0584726537d8d2601fc9bdc7cb113d4de60d685e0a6ef02949bac03701b54dce28c9371894613ea9b7c2f31bb14db639291a2a48716bc921536b83660c92782c1871e094da60b181a3225d4d9e3798e22917f22fc3b55365872e06628efc73123bd153e2a7808d0b5e12729b1c5f121cb05fc87253618ee21e329afc0792451477e8ef856aa6bb112c422535b878205c29acc7330afd44be0c0912f1fbd4d5e361878ca6ab1a849a9c55109314d46399873116e54d3e36e82d6a6934d249a8934f1e81) (ReplayFast.packedGroup 6 0xffa623c12b020d307e11e91d695d3104c6434ad181d22b445748cab195a1c0416e8cc2958b2b141fe4ae981d2307c3028609188e31ec302860915d207d41e0813705291b4e369863c95d332f4303859d0c0a18242c78c7b03ea035409d8137197212745fe847515d22b9c28c8ae4820702840814c4783ee31ea568c0e9183e32b456893d1188e2fc41718cc297e3181c5674ad18c0e18245688c47020e04b463d4ad199520b7c6564acf8d6e4f6a526c6070d6e19dc37c49f187760e4a260c0ab1fe903a607482c5185912d630287b281d330b467493d70436181c9ee80e9096a130452689f11fde2b144f9813b01aa04b45678c5f0a322b42562c5d30ba2393a528c10718bd29368a084c18c0e182452789e70276035409684c1149927c630389f1158a04ec06a812d1586130628c8c5e896b03a49ee82cb27ae086c11382250c0a18242e2858f14a627ec09d80d5025a2bb46318bf118be12f425a84c1034631748378a5115923f7c3f990d310a606ec3b7815b23662bd2528c6090c0a294c2e985d11fde393c56a40e9a7ba29447f782cb0436174c2e886050b8a03a456a83ef061a0d24564879f0302436457a40e98596086c0744e4f861a0fba074c6071c9e2b4429080e915ae17a43b7911681d3181c56885210ba217143cf874b15a6179407485c1222d393e30385d30ba217142c783ef061a0d1c1a4879f2276470c5778acb15e614840c08ebd2595294666c82cb0436174c2e886050c1217142c78a531c9e291c1f7834706921e7c89d8a509c9f182410d87770c0a294c3038a4f0a4217ac309888305ba393a9eec2db19b1294652892eb14a94f6e34186f8a7b30b7c66253d7843630741628c81190e0b746528c8705b60b646218c7f27ab1a0c83653d3805a08429e8c6070c124f3e05593cd80c6042a7bdcf7b1a02338c1348cae9f930ce478a4f7b9ef633cc1368cac9ef709941398cbc9eb33dec7e482dd1eb14f2e1ab857906a94f2603480630a194f1e3d686e8a09f192c9e3904f0d8d4f1e0168fd4a78b4164221803d05294f0e2459058a4ab05841d6915681d303a4290925503954f0637987a4a77f1c6c19253bd806e04ac59f53bb8dee116428553b98bfe129c29886d7276f10ec27353b581fa404a946c60325194ece2488657007a11129d8c51d0c1d4ebe0a880a9003d228e31f88a2a75b14fc3874aa18896147437986151542220a9d5c18907ee07ac0f353a991be44d430753a79bb23bdc1618f72a74b0a9c15680a505ad4e6601e86570922110a9b1c2c5008203829adc137027a13a26b2d35b1e0e3bc412f8d64a6b74d6c129826b1add4d6e6c282551e594c7e4c1936313ad359e300860320dd3576004801701b12cf659e826904ba09d46ae4b3d967a09bc12b8d66967b2cf46af509da13a036a98dc00701b54b8e7a88f0f05623dc2957cf0f1bf60af47b852a386be42b60a9832885734a8c8568dd50572372a856c2bb21594a8e6fe8f11056e3d4a923c005002a05ba90ac003001e05ba907d1910bc1483612b825d1ded46460e880a902012c4e00c800b01c1280650080c116253c267b58f09057e3e928c5c65f045d45463eb888ea25f030409450c18cc608b250fc0c7017e287a856c2c31de53e1e020822a9ef3131c1e44efd80420f226f2c2b1056a0acc77e8f8721ca3792740cfd923b1385686981b899d71adc1534b41a746052259ec2631dcd2ce697191ce94cf3f649d180d894cb197c11645b58d062be20e1cb17017e288a0dcc1b90b6a070a530c6790ebd2826350931292a3179c30740258b6e2122010c7b100422ce41e083bf12a228241279165110e453c914839702fe00948ab495581fe03f400f49518f6200841cb9165110e453c4a8817f033a01e48ab815b110a434c20a8e81098e0f049c7872514ca255453085810b2a2cf2532d38f22ca221c8a7817f033a01e48ab815b110a20b48698a650b5a3a6c8608a6694c31ec40108951072e05fc8b28887229e067420a8a610f6200844a8938f0e4a131c1cb817f22ae056c5a085952276173489e8415167210440f28dc11697010c59f4b41872e0f0426387b1004210544a89165110e453c0bf819d00f225549c7872522ae056c44290d3167a44ec2e6841103c52cfe05080da967b459c2d68b65169606a498d8a6182363a924aac17f22ca221c2f58601190616542d691671d722d2a4a8c7b100424594442882d21a617ac20a8e81098e0f041df839714c22d046758b3f018242b42b285eb22ca2214443895112aa33ac59f8f7902b6223c3eb88771c2a17348978b3d00f21f1491c80e502ee0782897d165110e21dc2d693a49ef303048698f79128133ae8b28887229e20e443b85eb225d2d0628a85270a52148459f8b3d19d62d02897c5ff225e38540ad819f00f21d9c59e91498e4a442a897c42508622cf403c92472471385670a85829ef3453c0cc81bb24ca067c0bc817d034e190c03980791ef144a605280daa18303042f587250b0242b6212918aa00714a403c861522a248a244fc89f0d253de6979842c90f321e43494ee3840e08141484edd808a160a76ac045009215f2768d20d0c1d3b3e31580090c7605b43a8913a9c5f1c949c74b398f62008474084c707820efc1cb8ecf14c245944418887220e21dc3b38725167216540bb915702b644ec3008e2e9673))) (q (ReplayFast.packedGroup 6 0x3ac54a4cfb841608241f74cf3814a4c92671c6bd0c7932066438c4305b6320266dc05d011d2fc61338bfa949b293464345c597e2171266ac40b218e1e9a659c2b11965334e00480e099a3344c67482bf1965330e020918a997b02941524caf8cb232b6020822e992b0dd41ff4c618cfa091a62ac713061531361ff83ea989330b4623ccb3057a33a261bc67d06ea091a60bc6550d4530560d591aa980f19646034c0b9922100c6874c078512300e01d822e881f0a0c2074c018e020a3a5ffc30d07fd2ff603f87cb10052fd6605826719652fc65f88c1504ce32f25f8c26919f52b163028609026e07d2526c24f18f609441348c7f081e327a4f8c9f1149a32b41358c02949b09c41328bfc93e3338c6578267180d17166568c0304de33ca25aca81084e29ea207c67d03f7017412540e981d2093c3048ce903f6103c2e28247048a19f402e84b51a01171620781fb19d203a430484b519a2097417082d91a3a348c5268cda896b10441ff41fb99d203a40fd83bb0b8a2fd412782e305b612d45f8868319aa0924138805d180112d61278d03096a09c460b45c581d233a40fd83bb18c227c225acd2d04e6340a0fdc1fb081f315407441fb83f60dd46878c9483f707ec2cf85a107260e446268ac483f707ec2e8859f0c0a16842e28341069e0e5461b8ac483f733a407484b5198607ec1288c4883f703a46748cc7081e0eec6618bff0c0a182463f81fb026e311a207c0e919d2330c3048cd304a2103c1ff8cd0881f33a40748cc319a609442078cd099a703a46748cc3096a3122207c40f198d330e1278cc3048e091433e805d19a632f467dc27517f9334e127826904ce334a661ccc7049e0dd465b826904ce34746328c1099731bcc5eb4ca98d06091a60bcc65182d31862098c7f04b2322a4f8c59f0b4227c262acce91972330c67d4c5180c609125fac24f0c0e18245fa8c51020e018c83682450cfa0eec6798ce304ee300c0988c8697eb093c6548d1718c219f412382490776017462a827117e9345e127827304ea31545fa83bb199932a612786070c12041c031906d048a19f41dd8ca90262327c1398c8a995332a468b8c149a03304413a8d1c995309d41388d0097ff2ffc128825b17f92ffe5ff82671951345e1398275180d343e302860903ed341e2e985d12241332633e8c38998f3dec6838cc919c6094c1358cc69a0f3dec1278cad195e09641388ca918ca2ff2664c24f04a209941338cc918ca301a663c24f1ef6331c6328c0299bb0174124440f881e321c63d824f04a209a41338c7f19a7091c122867d00ba3052666c05d0489330e12c8ccc9973093c6748cfb04e209cc6058d0f18cb0174574c67d049112d657482cf149a2fc425a4ae98c0e1bec81c84b5896a2ba4654826919a52ba612e8251197912d66568cf304ae331a074c0e9096a341c5748c651972330c66e8413016a1c140a24cdd896a341c6618cdd1a2e32941718c869a2f12d42098d06998703a405a8d07096a104c5748c651972181c3048c871986042c7278063029231fc38282e11949330e64380ab05a6320437e82dd194932e63038609020e279c4fc80f119b931963038609021a31940838cdc989332a41708cc295d3341c25a80e9016a086c16b83c1059a312465c8ae919bb104c6214ae995d20b8c75e4cb9a7a202ac727828c98cb181c30480eb01ce293a62ec5c50b1e0d1c1a4913a98b71814304810d03e912d625a80e9016a311a626c60907b20ff2624c6fb17e20a3a623c605269e1eca61ec107188530de16386698f3e1eca25ac6690ba6174425a8ac507d912d62e885c5186e0b1c25a4c398492004c31e44b58f3e12d261bc6690ba617442cf85a10c120d3c1a483ef07d60ffc1c893d117e2345c67482e318b519a63348d0697e70ff41c74ad18bee1dc488c4a5180ba1ff634182488cd318241fe40e995a203a4157832b0c0e33a462e8bf3004e0844402887f188e1ff416b8c3d0d621bec61c86450df21bfc3348c5f186d1ff66748c5d17e6181c30487fd021a045452881070e0a31923fec2af19d231745f9832b15a2009c10887ff101e03a4623806d18922fc452682910602100c35b86070df219a43188a4d014a3fd45f882c906560abc0138211100a21fc3fe906900da17442ce86050b8a163c382849d0f661e7c6268d1f1a3a346c3258c5f88ea1a4a626c0a50412181c2e9859f0c0a168430483ff07b20d841c883511caa31344fd89f9154227da626c6050c12034400f81f7009a08ec63f4c4998ba345a623c2cf059a181c3048c470142042c0838063025a31fc16c8c8097e7317467480e90c0e18245f982cf059a311c0508c1b0216300403182d917fd311e3038c472072317c62682d91891317e16d93d8988f337416d8c649837181c3048c4697e731746748cb9059230f460d8bf2984702ac0854c1b8c0e182481c8c2305be306c0558c5e9973317467480e905ae029465c4ebd88263292727c6070c12317a65cc6070c12345c6058bf1199a0b7c62d8c5f80b2042a62ecce918ba317c17082e31971331608683009973316c3038609020e04b49e88c7e94a3181c304810d0242294262fcce918be3172655c6450cd64e5c1094c638cd61a4a62fc6070c120b7417082e3198a313403180a10215317667480e9059a0b841718c2327a2306a562c609158a) (q (ReplayFast.packedGroup 6 0x52ce419840aa96314f49c554af8e4a3af2a56c6a10e1d52ae9248b48a8b30ef410d9458a953128c3dd54a784364d3aa52c5510285528e9aa8b8ea92f525c00f4bff87de2ffc1f654a18ff246b2864c2f921911b8e3a386e30f3d527e3a386d50f3d527642d84fea93720bc419919310ee453c1b38fe3066e0662a4cc5392051525e75d823d010203e4a4ac45b00d5524e046849ca92318ac31d8750a91f0104a1252538c46494aa46cf011f060ccc736548b8c5218e43a854898d060a4a9f4c6310c721d7c9f44c878c7218d42118c86a0ff0a3483f8294a90f18c412454858a261c142865483814251faa40c2c507dd51fe02c8100a8fb0e4c1c5875b064d1f8602487e0a8f70ec41d38b46a8f30d34a3bc045046151d60468292a8e70114a15547184360d7a951d2a306ad51be0508100a8db18943138782a8d7054c19354698c9a021414a54678e3e1d7aa32c245048e019c85d54638b56458c6d089f0a8c30924033838ea8bf02c4156545d88ae4212a2dc6b105555166040823d0519515e10282090599515610583190485514e3a58786a8a30f64167544f86060f52a26c21b05ad512e0a983eaa893197c11854478b2616541c754458e321e0aa21c457010a126aa20c6250c661d42a1fc059011d50e63b79438a87b1894319874ea8770a3ca048294a87341a48bb54378b1e1782a1ac71b266d50ce32d865d0b054ea628c86f327521e9aa18c457093950be2d68a08a85b14644a8535380da4d4aa15c65f0465037605280dca8530a741f654278d7e0b4aa12c6630461508e3858144a8430ec41dc8aba9513489454446758a7e143a310c65b0e9d0c2e1b3836b061619d4310458b8fea162aa0fc3a710ee45647f18367283b1c941818358913f181c2299084908f211c44f541ba3a62952326c64d052950665c880791435505e46c9176a82b089416b541398f6086c326c64d0121504610d828ea81f0f0420b515382fe454aa06c611110e21dc943540b88a6307225bd0f9202a17cc398856b096e1eea99bc6630ea120661d893368f0f206489d44b7896e1e1a40cc5ad1031502602e824ca80f06743b5806d0d160a4aa02c29907a52b1656287a2a807198c3cf540182f649229ffc003000a04029fec5af0a6a43ea864c0e7219207328f2c40b23ca0d9a9f8d3f11d6d43f687e93f9a08e441c9fc50cba196170487f50fd876e43f29fdc5c122294fe63d185c123554fde752861d1edd4fd682391072306072a9f9c3b70ed54fc630e8f92a7df1d8c1c6c38d0f0d4fb69f687330e622d6a9f6cb5f0e722f6a9f5c2ab0c4a08ca9f4c4210abe16a26f1c0cb01a2007a3e7c7cf052936b66f185691b594f9e312862d0d454f9638390e505294f8e105820707214f867b68f770ad239929efc45700d543be24e84970cae41ba3ddc5570bda214a23bd0ef08ed18863dd8620a7bb1e9c9b8ca9f26e14f6e1af83550e360ca29ecc9191236007a91dc53924754f5e2d785350c3d477e2f9842723bd4cde0b29336a7a721bc2b553d18b22187a9e6c55127354ed688393979d3a21ca9b1c53d0c3e16442ca850d269717740f053338bda4cca61cc207187133261038cc8995709a4655504f8586413a500ca1f140146762fa919ca5bf05fc96f45078b92141a956c603255931ee1e08c7a9f930cf47e4534585624d2a591c5eb1645211e20e8846a64b12bc9da51e9814a4d8a882c0ab054922561dd9104842b0fe48f441ff83fe0852017c02f112927c62d589f0a5970d4c9a2457b8b5a15ea552c5f715490426288850f08b6042261ec30d0446088461e50858aba421227bc51d089613da90ec5e10a0f02b428351b380be121422f4d1f9a3e0d7a8d0c1b10c121df430185e0a31706c40f051619f2e3f0419d8f1092c745844b1873112e5458639c873313b9449e1248390a1b3152c274506991b243e43c34f7b883e108c90e4ebd8b5617e489b4cf1883e108c2fd854909cd321e3c185e0967b1cc460d4893967a321c4498ef104ce35ba0bac54b02e90f7e1ef85e099df4e941674cc58efa178265bc53102eb107c21181749967107c21186032341321e59e8d7d1df609547924c81a4a2402c8e74c7b84360a5262dc9a9084e26d2621c3b7033130f61c5823d047e420480f83ea985f086c1ab4c1d81ea12bc286478fa1a643e48f1878e983717bc953856e949b14dc89349f18bf215f23c8c00302d91e263c485b30f21203e3bb93c081d3293468780e913e2105a074c80f01d2343c209810d0c0e182460e8c87022230f24f8cc5b101f03a465989f1101e302c1958cef196e306c617480f901e03a465989f118160cac60e8c7b190e306e67893d298231fec470923e958b16cc2e091608fff220c883923e8f7b1ef491e40e981d227c465981df149a181c30487ff183602849e6828c8fff1ffc0748ac5217a321c62182e319492b1664087ff8ffe203e2098d0e8fff27c46598a4d1a1e105c5628c0b065618143048cef182232dc01382110ffe203c66281f49a5b181430481f49a470d7c32d8d1f86aa1c6c3a74cb397e23124052932519a12fc66748cb319b129366878415192127c65268d0f13e2105463d8bf1190d29366878cc70776105452645c598c21712223c0430cba111a68ec6350551346e26c90589a1f343c6484d1795be1cc45714d03800600140854d0181ce) (ReplayFast.packedGroup 6 0x55f631486390ea9477636d91dcaaf71b6c2a184e6aaf3129c287557781ca050aabac6e70f3d3b8639c8ee0a55713ac27685792555310e0bd8c42a0131dc42f494db20121e32ab9c5e50ad555c62b18561065155be253853109d955b62a1870eaad314c4a5584211029559e3508494a5b3129c96c54ab8aba181c2538531277652aa8e3c607238d558e21e857caac3181c25385312776280c36b86cb22f5555602a910b2a7f056c9b6489b8d2610ac41e889aa9f712a4154452d894e14b459254c98c0e4eec8bd54aba7725322a4fc531094e4eec3038453109a45ec36b8433140545ee31e901f22f54f362988814a75311644594f3f8d2a1262561c3b9074e2b0a4f7c60313dd385670a88b69b3b367478d82551e7d46668cc856ea49b11642d452498f562d728d1c691075e1daa8aec5e72751405e37881c89a571c3c2bac6eb0f4d071e8ae87ab202e068c87e81c723fa2f642f881630aae05ec69541c7a1fa47f40bd92491756405c5ec81630be22f1c8ae85750c06068c36d8ffb0e4a40f48d188670772411c57093cd038d40f60b1856ea02f05ec2ba81a321fa405c8fe8b5d076205848fc87d90fb6411c869854b038e03940a280b50371405e0bd857521fa457480b91fd2955405e3a595449f0b1b9c06a944c8fbb002400d816c8aeb45743d590fd0fba3e142ba91fd179e2f642fa842702c615b49fc88668aeb1f747c2817b21fa47f45e78bc717b202340b188190aea47e45ae83970f9d3e160bd81a321fa457480b846123fa2f3c9248bab1f0a2d741d8953e9f0b1df4300817b0e963feca4f870b0dba40f403680871f0a160c0ad94fb032d40f69268147029240f495480e102d6160a80bc17b21fa45748fe8bcf178e49240468bab2aaa18043a58ffb0e16405aaabcfd901c155565ae83b102c247e42bac5f503461f643ed904721a6071c2ba81ba8fbb05ec87e87dd23fa489457054aba4922eaa3eed0fd2ace457487e94ab0fba47f45e78bc70aa255540ad816111322d72aaac17b29f647e23eec6010efa0e5caaa955b07720c343a58921293e1e7c36e87dca95705ecaab95692ac252ac8a3815b02c62264ab151478346451aab5c163031d12e625c87baaad305ec1d88161262e47e45e78bab0fb617d486991ceaacf05ec0d191ab23fa1fd45708bd9229e0ee48c446cf8c061514046910b08621d0424c86990d9e1a7aab2d13b0b0616b482c5563a4922ea2ab0d2491745557e21e8582aabb1974837555b87620ee455a5559a20e2b12aabc17b0772492456655558772554e1d38ac0aa8743fcaa18406aaa3054caa7c04502e555363258212aa8b180caa2554b87fa3b02aa4c57d1b4244ea553d2070ed616cc55355038c0603543739502885f21ec420842eaa8f0bd481b55458db63feaaa1c83121a6478aaa0c72522c554fe0b09146aa7b1d0442553cd81ca4f32a9dc20b04120f9a80bc6dd202d472e3a591caa8a71804a2953f5a20e4fd43d382e3081122268198888aa731b7c16b55378c0e129c9dc93bb203e17849c59080aa6b112c28b8478aa27197432d9136904706044118fdea2bb496c87e921917ba544c8ae85ab17b6155c2a08bc902f6068c2f881631a574fe48d587d910ce1fd46958196aa6700fc0b75513a4b643f490c8bdd17a2068c0bd855320922f6c0b1881916be53ec8c48197072e0ee40368ae30f9e05245e480b52a2553ee2fa81a30fb21f6c82390d3038e53ec0dd553181aa01d29f7c76f27dd54be1d388beaa5717dca9554938b46164c3509492aa5b17fc2f0552b8d86543ca94d1c10f1945e62999178aa4f1c942c048a99152236aa92d177221246eaa91c6eb24f1548621e84e89fe705ec7f981c6aa3f1cc42bf551d8a8a10c427447cf811a1a843e79354aa371d14619551980b2007aa8bc54b0291472620491c9037d54560609513884e230a865c17b2195544617187a6960b2c1427448af8a92412243ec87d115d543e2fa80c7037d54362a584eaaa1718a400f41298a5204a2a84c43b0b05541e3a28722aa0b152c0a25503894e14cc27655018c8a0862a7fc29d07dd53f617e8408a9f702d40728144a9f323443f6931ca9ef02fc0df54f5811a0522a79c063020153c61de8248a9df4e8c06d404b887241ec9d18ed500952c3e28b8b0ea9db0edca75c17b27f21f648c451bb8bde46eaa74c5970bc1539e21885ad211a020c24b53d18bf614bc9e88814a9cb087c33354e3a1021782a70c43b1d79537e0508148a9bb1d4c2ed85cb21da10ec32d84e6a9b717a4308476590ee1d92854c57d215244eaa6cd1c1037d52762c4949ca99f1c04287529581824a548ce47f18e721fc2a61c4030f651fc60d187f099c3109c6704cff8946530a670c5ed0ad5314e67f8ce10232314a9a8d4cf26a22ddaa6bc75d2481037616280dca9ab039c9fa54d38cba10fa733ce67080d4d5e2f99356a9a31a4494d54cf86564d4439c8beea99b1d243a1863c9ccf399c41954bba0b252ec2215035a06a1d9a258c6bb0961532e28d9006a993407c2f054c7861a30ba9e9d3d30f115316398943890b3216426654c38a3613e21b8c3710b51458e2d591628a6b16bc2298535092d53060bd90c8a97f086c1e5508d88424232a5ec2f1081552ee32e82cea9730ec41d38b3aa96f128c5e954b58b564e8ca3152d78a6a114c2d792d727f9))))) (q (q (q (ReplayFast.packedGroup 6 0x58c6433885b161d58be0f58416ac5b543c2e09356a07b17c481e455990d617042ac562b82c20ea4b1581b90fd2434c8a78831033e0484206562b823e0474206918d033d012e0b5804aac5300dc04894cb801a036a979c5f102c606ea806c82d21a617ac806894121b6191c21681a5034e4bca92bc5f50182532a0c9d25702b6067c0cb87610325589e3b795c2ac4b18042f05623a38222b2ab9cdc70fc924f6398893caa3b1ddc8cf88d9232a23d2093c1270c25539e39295728f6f0bc43db412980f204a2a59d14f29650546b1185dd0b9a151402a951d02a256ec06694e723ad588e2ee85cd0a8a10d406984e8ac431ddc3d44a578c061b9c52b547789b62d2a777c66328ed36761058207071508361068eef04c63672106c20d04de3672967c6f3259d587e0148dcca56717fc21884e6a01b0304959900cac3b0ecc871c16300fa438a3f7c7ef0c21586eae891f0ac2b1ce41d88d46a09b0fcc20b42aba09a1ac407182aaa80b043c0cb53f58e664a1a9c2c011002e0412997d345265d0c9e2b08326a65f4cbc536534d815a04129a2c7330e722a626ddcdbb021e3532997c73114d10ade73d8e97056e36ea911c3990e624cba779cef3269a4d147a04ef39dee3c4415a8ef2a30b03ec9d5486f8e62498c43791ba9f3306bc0f04f8387ea0fdc1944a3f9cda488c7cc4a3d947a0cc419d8efe947b3c0419a8f82945b007c840942894431bd45924a1783de4e12506c7c31d1927ae1d2882287330e6451687b1073228b43d68a3d238628fa415c82b11e523d60d4940491e71dc4a0243d18ee20f421ccd615147a23cc47a89eb142e587c4418887111e464c8838877106e467c3d187a70ee61dd41cc86f107421d9c553918522b50e661cc840693d727ac506961520ea28f24f5d61f111e20dc441961b2c3a288410a93f513d55876b0e96151d7228f2b0fd61d2c2a184451e561dac2a17ac51e561b947e58548e18a3cac33214c430858509fd585e3b790fea3eb47d431e55798a5e55e2b0ac3b70f56453451f561380d20922918c15b246158460bf83a7033143fe1cf90feac1f1ddc9d0560d814a4bc2b05c6d70c7958262fc907b28c556f606780d7003d254628c89512b7a220aa19d4330b0644ec27185ad2551581e33e906c99c7157c2b085d50bae338ab02ce4d1d9a0cf475b56038cae1112b00c4bd08e210aaaffc4f50a553a562ca83791d2957f636f84ea9d2b406412580670b51367e6cf83fe9c4757f47588e951c4557f6afe82e305d63a2aafece1305c2383aafdc0d901460782afcc00d000a024aafbc2c7180d57d673f8ea504a23a3a7c6cf8d1ca63c5419b8efe9f1b3e3473583351ced3e3619f83331f1957ce0898dba8927124c04b43098e260c22af8cb4b277a125a99dc39f267557be32b86a2abdb01649cf55eb835a07829b1c3bb061a493c1c7868520d9438e87193328a7b14f49b155e98cc24aa2af3c4ad0a25579600780150209578e3d68b76abc305440db55df859e1e7c7fd877b055917162e29464a6cb07ac1fa9167082e05dc9b255dd83da40c2aedcfdb024f45440934e83a1ae458a73ece831cf9542e102950b0461576601d95d78cb208c2a3bc35328ed317e31f866f18bd575605582acaba7475c8b14e8980b2024423ec00502090b0e1618e88832716240c9847c809716b402542a387e6574418683e707160d541ab823f047a475c3a68745054618f2ae8c3f31879573e35c82aaab9b3e3478a832d1f310d8e7cb83631f15568e3b795a30811572e42d910709f557261db8766ab8f1f94463921f24c655060ad9540ab8b49ac35b868320961be42579484ab87441c9e055c18d621ab41f653a78a16143c22d81009e0f0d3ca124ef580ba09ec04a4ebf9dea3c1c12e8ee89cfb39ec73e82731d0d0b0e16193a7057a37f2161c2c3057e3762744cf112b3e4e9a741ce8304d2099475f4e839d5a09b47514e479d12391c2b48e82ab7f1ae415355bd8bce2c82addc15102d93bf677e83c6ab73150c21a84e709d21c1c01b849889f7250c27d536381f64d8c0f685c90b9a1434adbc5a503c133563d38a9f09fd113e37982f919a907360e681cb0b1216fc2e0844f09fd56d61ec8ff4ab670b1ca1555b182ce36caa49c6b1214551860bd92f6a23f0bfc88f94daa5a74b4c1ac545f871618bc3ad94609ef33de41e3536383da4d8a283c5dd0a0d42262a8949290971d6c42550878d76517a767c37d07b2421c84482ac99070e9c6414c3d840a30f2533c55d14cd006e00d8ece8f1f17dc3c74e9b874e3a6a9d0c5172741118e0c184628eaf0d2438d8756ab5f5354441558d894e1df467d86db0a625634ab0879f0cc25322a79c0ab29e556b62948614ab571c3438384eaab531b7cad3c54309d9569622a8494ab47445441755a18cc61d5aacfc2c11b9556764418612ab3701141195599a59651cc3cf5597882a3bd2a84c7692a1208caacac423083e13baa2ac31b28a945f63b7878c9c6345f40ce4dab9b56046c71855938746474aac8c07707460672ac7c66109cd56363c086f529d3181c253853129d220523e7c3bd0f9d502e33f875e8a7314e4a0555858d36561206ec04101b9562e2ca8394ab13086c1aa5587877a0a52ac2c6950c79560e36f84ed0952517c16952d58abe4b52ac0c6df09d94b4e9698354aaff3f047ab82b51eed) (ReplayFast.packedGroup 6 0x5fc1d38aa51395059e4c88167234e27320b3c99102ce272c43787af13a521be596886e82cf059c4b08991083e3af4392874b261e274a0b3c9910c7218a4195816713962cd43a88bf90f5e27325fccb350e4a0ec48678766966b0cac20f800b003a2cd43008b3782da160a59ac41f1d7a27349ac89d282cf0cac2b2957d0e72002c00e817302ce39da598c2892bb12cb620f815b02c627c44e54b298bae17442d44b198c0244da586c6d921052c1e32d863c8067190423980328eb345940b087588eaf198c3ab4b0383b251fa52fc2851e0d28360888d32940f02845fc939e88fb000c23e494f8896109c2519535240613e2264c8570991230e0b188c2929b05fc1d39154917b45dc39888bc9297358412d8eea929300ec04a487d851a4b9414a48758f5a01d20cec17f00f20e7ca59819c8e87127424c8435211919b60b085f12c29113e0b0844e84a7094c7b344698e8630ca227c3ab2a8507c60f8807508d219b20f8c3b703e2432c52f41f188d22cdc0f88b0d153a2c6488081ed140e06c48ea83f9076e113c59880fd26520c3458187c182c2550a252c5dd09cd11a6234860b229511a6234919b00e911a60f88b0d234e2c648809165110e21dc44285eb129a252420192ed03d644cc5818a070aca4bdc0b083b102fa1d9c3f7872500f201cc594910b165a149c806444d879a4f541c941f1894a07c42268a5f08d21ec40e341f1889a297c0bf836108d212940f8807526d23f9c2d585f919061fd2252c44d229511a6583844d86c21134581839b094a2cdc3e08075078e11a40f68a072c564fc2234c44d094a2cdc1b087c1078e2c0c1cd817f0ce211a46448ee10a7a22d48c78b308f831294336c7b1166d12962268b0308cb0e6c7fb444d889a11940f681eb166e461c03a4465889a05fc3368465166e4594441888f2326441c41b84a500ea0e7c205906b05c20daa336c66d166e119664684648cdb19b403a839f02fe45944418887111e464c43b914f106e0674036840b05ea077c91e82210f8119b633687b1166e4594441816b0bd645944438877229e21d459485ad087238bc2c0487586560e9c445885503be0084644485582fe48f493392288cdb05fc59a855708ca2cdc1d392f4894b253c4a58ce507ea4c0a232c44d0a7a19c4598844b08c911362268b37140e05fc4a68949074e400c594866d166a3a6c2d68b2d0bce3f6c29391531106221476892392656056c416807300de1c942c084250182495c0ae84c90b6e129495e88728cdb113459b83a7273911961d3817f10ea21cc3e188b5231206647f195411669113650383a708ca236c0bf844d1d3a19b443a8a0d165119b6232885511b605fc2d7854d0cda4e5c3ec466d874e05fc8f99189033a077c59a806d14121a8474d9335093111961d3817f229e3a348c48b29166a16bc2fc8c82889b281c1d3817f0892113446d914f1d1a47cc0ce8b2903be01b4921444d88920cac503844d1652119403680772486077a232c32b140e1ec403a844d165215342d7844902fe25344a490bf216a49a43ed868b0c8219b480a8495084a21f2226c3a702fe25344a48e8d00f211343ed90b524d24054347846510fb1e8c2d987730eea404439fc87d0e7d11a61d38a0702fe19c474680790fb21f0c85a91071d3a21d42258b310a764124230844908d211946ab8ed7244200f4949902a9dc33b848968b34a9d71d6c18d838e90c7218c7ed500b81823f6c80581b8a66b2cc4212925716594c0e8cf8b18a2974c0c52f4b0794be452c03a817b160e281a8a5ca0714be1ec459b90c982f6039c7e54b118f6201d2583c3b721912966171902c8ce319c43d88075076e452c58887ab165243f4b0b8a5922022c1a52dc3b723c119c63d8854100ea1eac2a690490ce20edc52d8a5f29d62cd252dc3b721fa478452d4671876e452cb348949129a2cd458c816322022c340bf92b50fb2453c3e19193220e4ed441988c106d61e8c3d3867108164fcc12e877510f24cd459648798e6a1ca443c5669876e452c8f09617162a440458456678042077ab32c3bb209916ee2dd88488ed33b543b45663840e081414756618be22ab2b2fc1d9020d11de2138517089611da9bcc56326f1580e069960290c7402c8ce43f190c60fc2988c6032621564e0bf9592a58b18241fa81b10bc24b141f6529180724a42b2ec0a11fa5596e79682691e3d59667908e2d05ca3d02b2bc375195159560238440ab2305fcac854ab8bfe52aa122c24718a2091431880032035594e29b8b24aca318bc351564f83de4402860d0c11dba08aa521c1a302f6290a9b4cb0d14be4da459a56318de658c2b26d3a7020d592e28686f8a13f010c84f56498cae4aa2b23ce99056a3a92845c7611d6d00ce019908a847701443378263047559162ff8edcac870244b20c00d01b131560a58c54ac7f0d841e54e79807a4a7a6dcd63f1d4936de73c8db9056236da73cc2bd056639e2b1fcdbf05663a62b1ec6330dd158ee15780dea93705fca4d50d784360c341de83eb06ae1db486b5639842a1ecab1bc1ed220147068e0921eaaf305fc64145758aea55e2b1ac5ad012d58c6b1893329dbb012476e5369873e4da29d8c0790a3e049295bcf050b5113f6225851f09f930ce3bc8c3292874adc30844f7a7621bcc441885b220e250c27b563383ee071a835d06b22c9)) (q (ReplayFast.packedGroup 6 0x30a430493e90b5e16ac6198c4322ce27044be92e71369310e0f681ef11e227044be89b5134e01e40bf92609867183c30493e90b5616bc0d88c2902ce2cb4b0b8a5b13012cb64ee8985138e155c0bf86f30896212446d87a692a305fc4394927a26e0d4c2be4917868e0d242c14911a2ce165488083f5083e00740c8890d1222245c2be91bd2136105a48bc351082d244620f8581226e46f41a18416921b107c005801d02da522c2c0490b965a45923ffc16321d51e3e3c78166832318040c8478f8ffe4592307c927122e059c4a8891b0bd21e3c596860e92031bcc93c48e5861a0eec969478f883e108c28a85210a321474472890d12164d548b28901110a0ee48f0891122160154959872502b61afc3c749518f5a245c005801d03ee2a844858951122205bc0b18e4c924f249c3d5891a924f1ec4484841f124e3af439283b72659249e86f891091d3249c4744c298c0a108c2af85fd19892fe6ae5959c966b09cc1368d5e965b589c4414aad81e2072a4e5c163267525860bd81a325a11fde2b48e748fd70064009810523a91eee2f58aac8b870fdca0741cf82b61c944b041758e62275a038c7f7139601c40b3800b003205d40e789c90b8603643dd87ad13c91eee2e180b511ee06a421191b7263a275c3f586150faa271407593b08b8706a420f8423196627948db89d70bfe13a43859594839f272c3fb817511ee06a40b3800b003212cc25185f50182146c06d85c3039e27944a889d70eee155c97c92f2839f030425181ce8b8723dc0058013012215544e280791a7d073e3bb85f503524c743f28c290b8505d63fb89cb035201c41e7816702ea27943b885f7236e275c3dd891702f630543f990d3263a02d459689c90946073a596c41f08462cd23ddc1a913ca17dc3b8841f03d645dc46c90d321f22cb498e878d139213142518c9710a505d63fb89cb02ce05d44e48777094606a45fc89d70f7623644074bf992a24e844e24b358bfe4362596d0d30352107c211854b037e02d4a8684e90d7e17fc87c90d3035206f40b1936113b9272e0b385eb139618424e9c0c125e525462d68601083e002c00e89510af925fe2f38eb88fef1ec403841cf838a059c31a801900260ab408580f1039e1fcc3fb885310c216146258c4f05ba13fa038ca9d00e111de20f800b0842004c2d7897f0a9a11da4e1c21b052125868e0926292a3254489b495f82fe54ba4a8c74b02d924a64169006924743a48be48e38a960354afe45e585d20b8c74b4477811e125a038c07102ce11dc2f289bc8c2b150c36f92b28bcb23c4290861488ef25843d589c080e311dc4de89c300e2248c1dc858783da154c3d59049138247844da447782ce11dc2f5841888ef147428c89a7135205d44e0857f2a3e1c9488589b488331ddc88b4071925223c40b3841f08464d544d3847700e226f42a98419135205d42fd8cf1138213a435f85f70ee202d4a7c878c8833154c20f86390c5212cc28b940112121eac0f689c1209226d462d874f0e623f3a038c41f26aa269c28e89d31352107c9aa89a70a3a17942f3841f26aa269c28e80710c0206a49288c81110a257c869874b2352160a038c8e30832270428e8d55110a221c8a7882d11061dc4347868d035215fc4a887610e4e161c03849d3883e108c0ba854b138249442f288850bfe434c27480b5263911de49488f102ce11dc4e149cd8aa607b48244477883e4d544d38477137a147430ac6151397220c883880e88ef0f3c20f84230c6a18e400c86290aa61eac0f6904913821d3c15689b50e6217bc23b8ea113520a642fd953109d1270ea008908935b27c49658ebc9323182c0fb49618ee2107c0d485f7236e26d44f88ebd02b61c94879921e9253059c3bb8929137a14842f591169253043420f800b084600644bf89610bf6151c273892909d125fe20f84210b5e1534ab3496193520304086800b0032036c00989a7012201e469d49298dbe0362493c07900ee249a487c079138d17964da85e50352058c86a925090df28f4ae647af86ba251c10d89328dc322ec8c6933a82cf1b840b389ad0f5e1f64437890f165a310a437c92913a61b842fe819113221ebc3f288b502ce26b420f83b70ece1c9475e886e8f5f1b8449489d30bfa441c9fc890f0f5e06463be81909253059c4d68961139625fc4668877125125fe4b089cb0bde46024b0c41f0dc23af4392932d02ce0edc4d64929876e4ba2370c6e113a6470c4e646e182ce26b44e6916523fa220c443888f121e441c8a78837233e26443be81910c02272c0b1933b12fe0854370896090df485c4e547afa33e26420c8c60903624b520b3c1670f5a274a0b3c86f110a40540b391b91395059e437888521f21ebc4e685e902ce258439990c482cf270c0b383a7032222544bf419193862cd4392816710de221c8a78877083e18d400c83a7077225fc49483f3261a0c342be83e70552056c5fc819700da064463d4bf982ce270c1d3897f07e621bc443914f0032004c0bb817b121e49dc9b28104966b059c20f83a712fe4c3444a9136938721bc443914f10ee059c8f089cb0ece1c943998961166a16b444a89c312fe232491e89290d1600849584b35883e059c2c0913702b64c340cc817f12fd21be3d7916513991ebe0b387af12fe593c92d890e8f5f2cb420f83a702fe1ebc9b68ebc8f5f) (q (ReplayFast.packedGroup 6 0x89414e801f1dce01640ca4ee58fa63b9466b4ee785be3162697cd2f072e0d543e98cd707b23412697c3970fa6335c104835f1a5e02d416b8ee10d063b962608e9d98b20b7c6654c7798ee13146384d2f872e1f4c66b86b704120d541af8ceb061a13c474e8d2f057a32c274ec5610abe4b223e9ce9d0e0a1f4a697c28f04a6077a327d5010432193c697402d805a00ac63447d398de3a74159809f00563b946858d11023e1aa426180c90fa61c044558d0d0c7e1b1a678c4bf19e13b9637e8e9c9dc315842af92ba9db309ec66e4ed783b207da65dc25d19753afe0ec83fe9d430b646654e9d85ba345274ac03b050a023a746c7e12b4e415a728c543093937c6380867d19c537b6098943e9bbb0a1caeb4db78aba165c2c6849b093a136c3f04db58aba158caa74db188c2415a6d7c03d2ab91a4e32282570d2536b633b8dac8d2719bc3494dad8ac2157c32992b89b0b013c08a807e9adf00e46444d698aba158c01c816e9abf1e643104d55806e157c2b180a12a3114ae2ae85632a6506566378195181110ae2c6943687d310ac1f4852a90cb045c25e88649a7f3dcc6ec82bb1e8132fe15e82c1197d34ce82c8eef226d349e2628d2499e3130c69347898f121e3439885f317c5331630385970a0a1782661c0ab020132de43b88c8992f14946cc4a3f9bde325c6f843c586563e3419d836d07890cee51f8fc91ca60cec73b4cb39792109c5ed4c97897a37b2627c00f002a04021efc3e107bd21966278471107e2194aff4c8d8eb6423a644c15302dd321e6d68ddc856f36dc15b4c83a20e49e2640c73119c1220631f866b0d8a22043494c5b8b4e3a524eec60313b909b601a826c960702ac5814991838a264262ac5ab2c11313e324960098970afcacf4c43866e315261ec06d2c3d30de0979476986704aca414a21895a2882249c28b092530a601d8ef498230a0461b49338efe24ca283c5d50a0d297e01d8a5e965b0b2c66144b1816212c2556cf7b00e12a9617c82f300e92a7e836862d21450c2e2c4830a94b705fca0f42439b3a090a50bc6012555277665b958c938f17fcab4439d873a526a4e2c00328d1265e1de8c3c930317fca8449758abe321a4b0c0d52a71255e301957a8853023421449338eb654f248fc3b72ab524462fc94b491ef2a7c27e48cfa5fe0bfa42bc5272bb516f62fa88570b7e16f4a94919c90af17d406084cb252a215c2e088cf0f1923a606085f321a643e48ce81b90b82056c7414871834653da425c0371dd90d963bf884a84db19449c381fe81df010c22384e301de4a7a130c5ff2ac5097e12f826106ca09cc1388d6e84c3097c6b48f1f04ea3cb212fc25f04c2096c12e8d8484c3097c6ba82631ecd097e12c826104be35f2129c26d04a63afc12c82611df509b6438965b04ca09b479248719dd23b9c1398ef084a7094412b825290bf18242f0859b03c521761048005003202ac80d47eba20a1faa40ccdb11b6a0cc46d747eb83ca06bc15247af950a1cc4540478f87ea03ec9c8460f81aa1b7c2a588e30e1e4ecc0a145c392c2161e3fd88e122ed15c61868c2f055113e63b7952a82eb05d44f2447f8bd61d620b3c21b08fd01c603881a302ce064403841d7834606466088aac80e301c40c8878f133e1eac0c880710f1e267c4d284f9132e296c0eb44f980e206443c7899f21c2255c20f8ebd0e4a4cb4038878f0322267c30783b7074e0ee44c68975123e07bc2e141d78f6226320c8c78f03ae183c211855f09f246840c889c913ae15c44de8587042a20644b54587876e06444eb8163001600740b78983263e05fcb0887250e721f648a7896b232620cc1b58367297a08dc18187ae8ae31e3c0eb860f09f2002c00e819102de275c0b1857113060e9c0bf81b10efa0fd41f583032c221f648c983668ae306444eb84230abe46844e4800b0c7200643149101042a07ac4b5875511ee036c39c80c11b6913e60eb878f0c1e279427c89d70e6246e443890150f8622dcae489bd0ae207ac95a87eb130515c60b18731237221c43e19015116e57244de841f084244048b389830b2a05dc1d392110ae2066c345925d138913e60eb878f09f2260c2c3885d1222183a42ec60f0f1e075c27c89830b0e07ac1d388f702ce0064009810501d6105471a458793ca585c4de44f983ae1e3c4f2860f0362059c88083f923aa03942c381eb137a0edc31884f90e4a4cb2318c3b702b6550a27cc5f7083e16042c185ad0bfe27144e4844b0a2e128c27c885d10be434c87c88772c5a23244a3893321ae4fd44b545878fd6183a0ebc60f0032004c0eb91011886475223bc7310135075e318860f03ae1ec44be83a70b0d075e0b3860f036230cc2ca81d70c624a2c00c801308ee23a40828a1691d3002c00980910032036c4d488f121e2269a318c1670c1e30cc2ca81d7036230a40b3841f001618d431c801d0c6218a437c88e90aa641243a7816f0de63b647728e510ad22774b0b898091d318c41db8167083e002c00984770122271c4f88ebd0bf24124486892706a21c3473e943b11d2353a4e3c9c716591c464f883511d79075e0bb81b1185207b40eb8aa50e22271e1db841f2c2e296c99694af13011c46005801311f6261423b80910e22271a552c1ef036230a420f89c112fa0e9c55289b513e254fc75e4c4383da0412619c60f0362) (ReplayFast.packedGroup 6 0x25a0d5c5450dce13aa04fc1ab14a6291c522817f035217a43b888fd11fe536c2bf83a71106221444387270e5e455c8c9882921a643e443b914f02ba057c98e878d247a48a41e9836b013e1aa40e441ab8356470c56a41ab957e2b442fb90c3126224b42fb81ab0ee2060446787270e5e305445a87d90fca231c3c682ff0fe61fd48ca915907a20f4c18386a9074e48a491e815f263a0dac04f81c980a219bc0e44c15a08e3052568d11f157f2b245688abe828317742e680d30a6603ec274803d02812d062d680890aa22d024ffc4a713fd32ae17c91e494b7453c52d815b2c2131e617c95a298ef05c4644835698eb0aa496382a7036a1782638cfd9216d31b68eb805498d73af4925916298d30d24a124c458156041261fcc0f1b16387408a8eaa981f303c08c81211a85303e6a681171c252fde7558d570236370a59cc3b72aa52c1e0ec810a95cb19141378fd49257180c27648a7862e1c8a446c5ff238d22063a6913a90f7176c2e593b6908322f45b9483f835217dca6c9262903b3bb4001939e9007000c94747d38dbe035427647d1847e0e4a3ddd0f50f751ed600292708e2b42ec1ca41658762059439c8e708caf195c32a913683330ec40cc46c5a7da39da353c5eb167119ce00380928acf1a0422f455f8b5642a2277c0a5058510fe0318816864f0b349a481f08433197c9c042118cbe196c19d4203878e3ada04ec563064d00ce29784a7250248da017ccf11a4e34a2016c1d9026a07e2015c02f00661f4c66b82090ac2157c2cb859900561ac40168d0504063b3c04e8689160e0d7a101c5610aba357c1ae42018ac2157440e419586be1e64691414b823e33da064cd2105c2333a04ec5610ac60f641b68328805b1c1c015c02b005e02740a58033016a0b5c0168d11032a032426184c50ce506560ef855d0cae032425986a1087d032682786a71a2900b6688802b013a00bc05a82d7065600b40a58211100a22ac01987d319ae0654195864b0aba34546868c590d4e0324655904f1a121184259843f0c4a428a0a5c02f1961027615e802f0fa6335c65f82af00663304a49809c805f080401987d319ae165c2cc8219005e0abc3da883a805f086401587d319ae077c1638d110fa6335c015821903be0b1c2e3820100660cac2eb802f06820d3c3cf8c6f1a32345467a8d0d0e26052c10186a70c8e157433584ef0e6224ac833881f191e0c2420a963e89df24dc451402f805608640ef8227040200bc2ae85610fa100be2e385d70fa6335c015821903be0b1c3cf83490f0a00cc10080b50baa157468a8c6f1a1a33d444086c5040611844539057107e13bc684802f083613142b3846f11461c543d5911715d91f463a787d08433200c01980b50baa15742e38e8d043120ee1608d109007088c10080330fa6335c2b0855d0b2e16643e5868904f2200c40ec7990e9d200e10087d19a1a33e43b08d188f6b197c3e5822f111a1a22100c0b504021f4401982188ce71c3469242199a2231bc68a8d090582192406488a7107e058c017420180561f4c66b8209016a17542b0855f0b8e1ac43e582c72bee1a5cac2870920a213a46048d091a1611c425f8ae4805700cc3e98cd70b2e166401582010f6a080410c87071975080610c82511962086412e8259040200cc05a8c6f19f2344468a8d0d06820d3c35386730fa233d468c8d090e26191c2b4841b10f6210401747b58f961c1c34442198056332a064c6a7098a1b1a04ec2e3188900ae015809d0cfa32c41348d0c813b00ac12787d319ae3374123809d06ea3b3c1aa409d996a099c607402b84323b6460488030fa6335c10c87cb0192093c1388275005602d46888d1919f234341a096070fa233d462c8d090406052c04e804f083615a43da883b005d200e1a78c0904e233e23e8c5d50aba171c3f09057091213b23e5c2090ac2157c358865f0c79086633e821904ea343210ccc090fa6335c01d855f0ac6082402e801f01563164019819585c63452064c0330fa6335c104832b0abe158c63c80c9043219f463a827517ee00ec02e801f0156065210cc32b0fa6335c064803318f2093c76c8bf704ea31d4b03819585c630fa064c24f041215842af855d005a31a415e826904ce31d45fb96070cfa4ecc61f8c71013a0444328821910061f440648c770d6247ea019c7d319ae1f2c019819518da36c461f8209016a15842af82df18d61a0c40e8d2f961a0b5a019c7d319ae1f2c69780329977094465d4db18f961f4c66b8d2fa4d602d4327c6fd05ad00ce7738d2f0f9600b40ca87d319ae02d415786b704120cac2b0855f19f232c466582d70d0636b431e8ee11a1a193c32e835d1a32200c684836f108200cc123827f181134be0ca87d319ae3b9c67c8ccb103b1a0c82584f1001a53c23e5c7d319ae1adc1048d2f1dca0d041a78e9d1dd233d468c8c6f1a1a332c12e8ee70056082435b8d2f1a1a157c2ae8563015649ac2608225079e007c621804d00b2207460488410f96046c019807f1b623422774c2792cad3a7677283410fa6335c2ec85d707d6130474e86b7041215842af86830c7a089c6754ee5832a33e2697c5610abe19dc32c863c832b34bc1cb87d319ae1adc10485610abe0654341863d0446089c3318ca922fe33aa0cacccb1dca34bc3e98cd7032a49ac77341958fa6335c104855f0ac6)))) (q (q (ReplayFast.packedGroup 6 0xf1436e8a6487471d4400881eb01f614f438386fd1166116c22c83a323aa09241d483cd05150ea655a8ae10d4e2b321d1c3c304960a2c5608ab515c242647fb436fa3aa414c893428b84a6097c01d944880231d441b7828b002207ac07d8e5b0a7e14f40a183a30e024b6428791d1116617242c8845b08b2305c1e6850102e20cec1f083a90412378c96343a99de60b3c57f81df15f6587457e43a38082575a008c1eb026e2b4459882c305ae1c0407d801103be01d41d98b311cb614fc29e92d90a1e474445981090b92164422c8c1720f60f3419d8835160100460088009012a1c04a4c428b86de1d440f580fb1cb60e8c09b8ad1267a2cc414582c305ae082c3918075075252321d1c75103d614f41d18207040a08241468ef3059e0e5c4a2910d00e90e8e07d853f02860dbc34e8e5b074609f423192be874703ec29f814307460abc77992c7217a143a1d1c36f01f6396c29f81430d161d440f5853d074603443808108874701d42278b01076e2a9a1b7c75103d603ec72d853f0a7a0e8c38786f70dea24ec1b78e570e463b8c0a1829518023bf406891d505523bcc03a8b0122be2bda1b7c93b0a7e0e8c3a881eb01f6396c5b0836f0e4704dc99e82c305ae24e21b7c53f01f6396c3a881eb07461c3c5b086f50dee14f47718143052a0a44600800300860934333836f06f618f43d987790e4530063a881eb01f6396ca4b83c696c303ec29e8205267a050c67d87b2927714fc1d1870f0dea1bdc3a881eb01f6396c5b08f271c12081449d933d0362050ca55804102da007c60095649c1314fc07d8e5b0ea20e8c38786f70dea2d8479381eb0a7a3ba409b90911c113c9e0f580fb0a7a395c77481371dc647143d94ee982860b0c16b933d00ea41d44a24b61874603ec72d8b611dd24cf4315863b0ea93ba629f80fb1cb61d440f583a30e1e1bdc5b08e57052a0a441e391d506ea3fd47b58e599e960b6c71e4e5781f6081449d8663267a47540d8901f02864efca408abe96c314fc07d8e5b0ea207ac1d181711b3e4cf40a18e0919f62d82704cf8d06760a441b783c69b3f082c1028f8c99f724ec0208ffb003e30062e4938a96c31d440f59082927703ec102933d02860104235949707f50e8e3a881eb01f6396c29f853d12764eb437a8c01040a202447183a31fea0b4c09b80d1291e378c231849908d605b49c58ee9211e17241be956516c23964667816105b6382a5b0cab307c20ecc5b043e196ae2d745aa956b16b50e8e3a8893b275a1bd4600820503d603ec72d853f0a7a47548478463026e2b4401d82d308d6542ca1295b507c24e2c2e4879f19f60e8c693cb5f23862d721d1c3c31cb2058469383a32131349e72b82df1c1133ee1e18cfb0766426480d4cfb9ec23c9c16f8e34980303ec72d853f05ae0b3c6778137041247548478462927707ac29f893b026e291438782c30dee077c66e83cd04a524ee29f893b209e1c3c37b90bd04923e1c4498ef303bd24ee07d853f02851d4607d853f218a03ec72d853f0a7a401c49d85a50312349c2ed85dd03ca33ec1fd87ad02da18ac31d8751040a082c7c68967238625ba49dc53f01f6396c803900d0a7a07842ee816d227e349c2c881e10b9a079c8c5863b040a081c867893b1b3e1eb485484c7180124ee104820527561ecc37e93431de624e449d86a71289433e0088095028d43160a38037028942fe72d933d028d42661d4839b1581118e07d814301a2378c231949496c320d45b98b6321c62da241ac407106a44d42f5910f0c262d842918b6687470eb41d18b3aa11f32a480c88b2a10714f43d95079898628fa827d38b094e3dea80dcab1156a461c55d4ab395662ad48af8abaa01b03ec29f850f11661774adb500781f6007c231934b27153f5678a8f77057a380255cc55d2746555a55bcabb156e148c55c4f439e863c323afc7170ebd3f3e31396509f932cb41e090e49ef7000c00680e09ecf0144337937c9e933d541718e289e8b1df41f74e5b8846396a7a1cf4f05623dba796ce7f1e4b3a641588ea49e3f1084211850b00e13bee1438cae9deb3d846f582c11f2d3bc618a8f789ddf0c4c83c4ee78842108c038853f1d393b9635b86f89dc31df4adf4d5f814a357a74ec50b1d1b49ac963850c9cd34c9c1174e619e023d1c1588f609cbf3c741588f209cb7108469380709ba74514a194a69a3fa29a2669c01719a535067bb8e0105663d5a69acd3504ba096c6a04d359a6a09d46e94dcf9a6e373c1318de09cb33d84732832f1eb933662ed93bb240130b66748cd9056630b269fcd3f1cb2396c1598dfc9cb73d4c72cc2c1056a37526d8c015000e03826afc03701c1355e16f8f1c9a531574b12431d8c761d6c00f831d0e45349e29f850c9a4b511c89e4d219dba260233ac0fb0ce9345601b884b2bf5341605781e099eb18042c14cf18566398473483311cc5333e6678e5b1e920cdc7a14ccf999e397c1978f44999f0cf41988e588ed31da489b4c158bd63052660c00702ae426265fd33f0d4532ee00a800701b132d60bd9254982b47ac0df4ad1807205b255fc663257d291e2cd8599071d291601d822a9263008414a492d824204546d548ff8c4649b247ec15b2839233e52d88da8fdb005498d45e981fa40122bfc77d0a8b180caba430791a21fb40dc42ff8c023fea0e4c32b0042) (q (ReplayFast.packedGroup 6 0x1e243a8897f07c12b460f58b148f130f0c3d68bee8787470c3a883e1177606a43b890e116e62b445ce83c3233e2ccc46c88db232a43e48ac83d30f120a5c35f8ad3059d2b4656883f71d8206a43a883e103d60e645a7d19d161346943f248f7901e1bcc07588f68ea31ec43a84afb8346161e2c392728ea312cc05d8afb17761d443d68bef169e2c225b6d0e116e52d3e3d68bef0ede44045ce83f50f46236c8ac959315e2131c20b4751896602ec4eb89d515f62eec3d68bef169e07ac20a8af30ea22e745b3c8cf22ed2d867cb82bf1e011d461fa81b10f5a06248ea830d261a4bb43a8924f071e4d8c0318c2f0eb64e7c3a786612ac12d3e25980bb0f5a2d0e5f78b09a4b62a5a57dc7b1161212cc05d8ad10f5a2bcc58a8b9d074e2bea58ac3f7237d2c2625980bb0f5a10545f785f715e6547459983d5a33e0f5446c4aff8d160ee43b54afd88263daa57dd3391d6d2bde2638af095e705c43a9935116e6058473b4ad38436564c5784ad1a8022a5a17ec0bf05fa472247ec5cb0bb613a21ead19507a90b4682b82d091e7046c75143d5a1f2434c3b8921f0f1623f40d4899307a9191e0d494f68177469c05d43098c8e1dc40d488f307a20f4c184829b26292b1e20a8ec093270a5c4c9439f873e52f2562c6cb2c152ade06b94149563470c5ed4a698db6180c2a589ef2c06139a340c6b70d021be24cac8e3101225824c9d0d321f206fc3c680b5284d24962a194ac8f6f0bec1d28f608e47415c4b040bb87c21edc05d8ba90e462d3c4928aab177924965d483b722ca223c41b882122b652f456982f9124a2c52391c7b701762ea48b2888f106e221486983b7132a264c2f5872281771edc30580bb0f6524ee5ed890117a502ee3db80bb0c160f8449d910123aa08540fe80e501f604b44f784a1132245944419107089e48fc5b649918bd62d6c5e983b10de6184498b949d110524ee3db83e10c061b6c7fd872522ca221c43b95c922ca220c8838ac515011ede3d687b723862ef23dbc7ad01760f841f987b7031244048ea81eb12760c3498683bb25da43dc1f3838b053e4d8c3ad80ab00c615c4082874f0cc2196c501493b82e244040f58399082a470c2f58b7502c20ec43f7807917be398c2a181211cdd1ede05d87ad07c21edc1dd83f3061a47348b28883220e47f454c92790dd61bcc9e68a928f6f1eb43acc5eb14d247f454c93450eb102ee3db80bb13220f845589165111e20dc5c483b7081a0bc417a82f9161224ec5634ab3819a47da558d1c3230e2f6a4c8c99123862e7a546c17f074e501a4c8d165110e220c8c991c3078b564c1e28af292a73f9c54c493b8732086c4b0493983d6503a3c7c1eb0f1d24be20a8ea481771edc05d8b9f235e2d0a05dd165110e453c96f80ba8f6f0f843d687b6924b3e141cc47b78f6e2df45c49165110e21dc30186db1ff61c94ae447b78f6e461c5d447b78c061b6c7178ffa8e47058498b840d0fde06e40de817902fa008c08d81a70f6d14a605f81b887c314a45d983e1234e2f8a294c925179a14a44978b668a531c8c546852907c22f8c10a91c317c924be4928bcd07c241d45f149258f5a2f943b783e117c6239e2f59118906b4bb41f99125053a3f4c3a8c3f3061a291c6838895249e06c40c491d507d642ec836901f2c36196ca26452987c22f8c5c99187179a14a454681b107ea470c5f2877d07d60c0c0bf83e117c645944419193155114a61f0914117c50f863a8852907c22a322dbc5b719a91d463d88bcc8e470edc201852917c6264431bc1c729820e62294c7ab24b62f921f0c3e10f562f92231c7a3073e484a1f0cc7907c20e62091c0bf02450f863b791c317c607b487f8b9322022a745d943c5898e296a1e1c1a90ee254aa192c36f06490ea625883de874732f4161437587ee33921b7d059124d0c9676a8d33284a55920b2cf790ea60592145c5fb238d086603285970bc233149a640ed840a081c77184991126239c4928529125d004629f80fb1cb61d440f5801105160f141d1836f07524cf437e80ec8423389419f8e0a81db03ec29f81431cb64b64076850f021212b406882110dd21e6419d8d731f19084631382190422196c1ba83251f190ea631582090c6e367c1d48137059a1bf43cc92d90dd10ea6004853f1dc6050c37d92d929221b74070436f8a7e03ec72d801105160e8c3a8853d06de0e5c1d48967078604dc771868b154d0f0e1049349059a24e21d4c53f01f6396c008828b07460dbc3a881eb078e0a2c07d853f1cb64cf400883a306de0ea41ba86fd01d90ea6383829087470814872933d02850dbe145801101f6396c1b7818907460a3c14686fb267a22cc2d193e2874703ec14580111cb614fc103933d27ca050a1b7c28b01f60ecc0088e5b06de081c99e82950df622cc22d824c86df0a3c146868b00da4cf485a8952851703ec008875103d6396c29f853d07460dbc1e183c508c61bec654828b07520f8480d44638a7e03ec1e281eb0786396c29e92d923a222cc80c83a90e0e0a2c1f08ab1156e0e7c71c8f2b05d63e821f0c3c3067642649df948c878b05b4568803f02850dbe3a8801103d60dba1d4c205075251221d9c6f727510ea6532803b08c50dbe07d91d5031214fc29e87070dfa03b428788b30b9216442d1845b08b209241e6836f0516140455981710f66) (ReplayFast.packedGroup 6 0x2eee80f83f10c792ece038853f1e3d1f4e2a587d290b31b0c063952b26ae16fc42c4b9f87ce4dac1f64b9dabca3fa24d8c9b1177d218e7ed900b10c62e74442815b0b82109487c95270f152e760608fdb10c622142df882d1fb92e4e80f91f488f7146423d937296eb10e42c04011983a0042309c6eb0ce911ee23d861296db012424c4b438a1a01c2599d25920b5073e02a81cf22152bde0d48777135d0a6e14d861e929f145c4a7472391c615043914af382b606e22dbc5fb0b6d15c61de857095e30ef4a634ad3abd60042558c60329d12aae29b8a21277653324d9c9b306ad2a6618691250716511c523829f217630e254bd4590436378c9a74a9385e2277252bc0c7146927768d8923e880b1014863923e93b7232c1c849d981aa295a0f1c18903c51b4e36989d789d613b4219916c806717ec01949d5843630bc4d9d1ef06a914be2978814919716a485d96128ab317c44658559207926c61828b76935f4f04a5488d89323062c75d908129fd15be998856e8dcb08fc14746d38dca1b4a49dc6230d3a50ea464c52f246d215e0b186e0906b1c943ff481f9c9a3b0c2b48ecc8e7f38b48a18f408e5f061c9ef47279d163ab41318d4c8ce300dcafc80da8c6f3fd42608d04873f31f464282df188109ae1358ef685a317640f0429b8b9a078204fc09f15e9048e07d9178804b048c012806f053607dc168919b152d0b461db86368537048c01287ab076e2aac8658a9884731a2c9d641bfa9fa20bc418910721a61e8c2e085b3037d009611c8123053600941e782d1073206741cf42d185a20e7e1db844f221a2e7410a8b7285a305fc08683b70362113c8c38b7313ae275416883e10ce22fa429f80fb0e4e20bc45a87d9214a0e7c9f98767267648a45788b330d161c940ad806d0436050c1ae829126860344767846a8e4f441c9da87a708921bac459467182fe0edc39342d18c061b6c4ee8ffb17d21c9491a923e8473048c14d802500de1eca012c7ab004a0e6417c83b7081620bc419910710ee31e44ec89db089e40dc3d387a30ece190437786f10ee61cfa0cec2f9076e05fc0ce840b195640d44178833232621dc8a7836b27e64cecac882390c820b446214025821a14f4b1b802507c219c41db817f2c2e2fac393c6f3259e48fc46d88dd10ee453c8ac88610ece4cec914836b23a62c3c320815f1ecd0096b1b853d03da1504945859523160394012867195562e7a012c17f2c2e2fac5ef86f3247e112c66a802511b516de2a395808537048c1db829b221a20d214dc7ab1556215a091c12300de2a048fe91ad17b21fec47091770f562f6a109d35f0a3e112c3ec885b19262542091c06f136626bc0918bd90176469c5d4829b06122e2488091d5042a039410994b713210c268b28887229e21dc4419107232605fc1d3938f25be48f4b0887a306ce4ed4389864102ba1dd4185429b80de2ac45ec421381f607f2091c2130f5601bc14d806f079e2f6c1cc83091712475407290e116b60c341fc8189036218244da89b122ee23640918bc50b5e16dc1f0897f00ea0fac2eb87810efe535cac28b0d203e089c3378bd3149a2d2c16b466f8de6146c4a045b78a9a16bc1cc806f136a26c42fd949f2bca16dc03a83eb07ce1e0414e8c450efe561402c87428b6f0abc17980bf103a376a091c8dd0faa236c43b91d501ca0c341fc89b5136201e43e288c907c22b7c2fd8547077a43dc3ad875d158a048c6178b7d2b1e1d3a091c075154a048a184c76f02fe0e9c8bb8789240e236c43b914f22b21d9c9af961106d60d9c3978c4304720b4674f881e85372f6c8708b5b0ede06c40f6853d2c6e2f4c49d8b890de6236446d817f074e43e48ac91d3240e0dac56f868b046a0a6c1f093a126ae2f14338808d13850a6e2a0928b178a165422581e1254a03942db421380de1eac5d4877703522f6c2fb882b21c245dc03a88d911b6434c8ca90f922b20f4c891878d052e1c9c39786bf04260d840c4829b073246740de815d06110a6e29e8bd305362f149d083e111c60354168429b83da57742a085cd07c2078407283c284272ea414d8b5b00ea26cc4d783fb171205fc1d395930f7a0dac56f866f05b2086c8338ef9100a084a4a9c61d0e1d25069b8927890af2a745de484381d613f241aca9d17751d6625686bc871f1d6c1c7475184365134324d129059d132ea6f81468833148c20c406f8f6201ba232c4550df10f1600194ca8787128c37993c111b2586446e43ad875a4c22037c7ad00dd01ce060885680df01cc03783c317de2e7c2328b74878701cc8e18b6c80e701cc03791651106221c8c983c3078a2e7a1e1d1c300e701bc5ce8bef0ede1e8c46d915914b6564c57b406f8ea20f0c3ac883507c244040f583990182475407285f512a6149c7ed8885111e20b43eb812500e601e403791c313b2276c5ba8161260a25042df81a5034e132c0008649108610b24a9c75107861d645798835a20207ac0c491d507ea4bb418683bb26c654ec87b8c2f04361d6c3a783550c5220d23acc7591686470c4a9475996862b4c5a18759168645941e183f31106441c18683bb239a2df45c9890124f22a4c20b86eb0a1614fc0fa4b93a3fa2d0a5bec5db0bba0faa569d1fd153125fe87c90d32c59254e8b28883208e254c5cf4789ab224b6cac943c387861e243d68bbc8f13))) (q (ReplayFast.packedGroup 6 0x170436d8be517290e763be814d076e05fc4e5802506ce34a418192c707dd014e3188c0b029a0edc585961702fe215c0f880250efa34a49638f4506060d9c8c99159105e014a0afd19b02bd0bfe0a68631153a2c5a0afc6310836057c1d0814d0c62100c8ea910103fa03ec17f80251a8e1ce45808a9316dd0bfe0af83a11c5e1df41fc81b1029a182469482f9a58e0fb20afc3a1079e057a17ac57b0b5a535c15d414d85ea45944419047235a18c420182ff03ee552c2058e2f05ea0e748b28885202a220c88388870bd60bfc0a683b7033a2bc4012816324ca33548ad87ef0d1609d4212847300da292c17c923f0932279c29f8a4e85eb0bd4201863105fe07dc0e3817b0346102c717814d076e451ca7691b502b6009474583bd17790bd617f8631122a244c205840303ee38bc3c2814d055e0edc54e8a77033a1b740128d470e521c945788a5305ea429481b8eaf105e228c816444d9d76227a205d19b0c62100c17f81f70816071c20dc44f14d5102e31883b708161f0417c8a0e881738bc1d086dd0c62100c17f81f708161c947fd8601004a05c40b18e4888170edc81a42ff9c5e1b740a6844d042a0bfc2059165110e21dc9f9868b076e1d9c54e8885202a220c88385eb22b61e8c3d3876d0eea1bac33591cb0e1e00942a8816319aa0bd43f7841b08e6263c43c440b85fe4594443887727e62a74717844d0dba22148698883220e17ac0a68215076e456c3d185c10eda472c012816325e61fbc05a811b04ea529c4f942ff9c5e053422682150c621b741db8a9d1336267c205861315aa529c54b83bd28b2032c0d6830f1caa30bc8eb82fe8c270bd44108ddb206e20bc5d7868b220e1544695446d977624746218024881718c454e899d133238bc36e8785055e0edc20181fd14460be42059037105e441c3d187a70ee6118e4518eae889b466c2018631029a38bc11483a18c622a742278b5084531b740c4877d07f206c48ea91012a760fac1f681fd06360c64448829f1e4e04d409680f7269e007c10e8229079a18f43ae844d07263324387414d953a05321cec7250e961ffc01242ff8e4a351c012419d8e960bfa0a6ce2f033a0cac1db839d22ca220c4439193220e21dc51a83a120d62a9c91f87a30ece456c37586f105c21bbc3458b7b0ee6190417c86dd0e1e14fc0a643a18efa45944429015110e17ac1db86dd2396009497a81631a8e1cd49328cd502fa1fbc239802922ca223c41b83b722b6208417c807f0f9a21fc631906a873b38bc0ce83b70c620e745bf877d0dba472c012816329da351c53887250afe0bf45ca85c9074242942058ac905f2286423188d9202a335499984252945118e91f87a70c262e621d0c82f1062441c80a923f0f4e4ccc5cc86eb2ca62e3a1cec631073a215c01286dd23961db43bd846319de0bd410d8ad4873b1df436e91cb10ae00920cec3b7221a057e1ce824f0c622ac41db817f117620bc4198e670dc2464c43b914f02be0dac1d09229276a0674320846d1ecd0e761db910d0c620e74558c44f16890e761db817f117620bc1ce919323a62aea51cc21f127528d68b28887229e48a4036887707421a2c0bf888323260edc201836b14b608d44e183ca87430e843b54a13861a27524eec21f05ad23b66bb8f6f08e23db2475c27d0e1d053647688eb029a284a204c235051d0bf636e8ffa837f0abc31882fd2a3a288c0e181be85fb06c431895a3081227744178831220e434c3d387a30dd617042d9876d2a1e0bf451a8a41156228e2202c2f108093c9e03880fb1cb53c8e6bb810f1c593be636f956c9dd30abc15882b31cfe4b046df4ee38ec23dc2767c84b01424bc41464a57817e295a760d29f05ad3a8e47f943a9d3f44f482c4e8b85f20bd44fd4e6f8a961b6c38742ff8dba0bfa731c7050285395e0b585ff2abd38be31894c29c1317c42fa83e09bb71a44aa34d478be2351a2b7c7310add08de11b8f228c6318c40128bbb82c62eea6a3c163076e351a6ddcac509cd0aee90082ba9ae74c841f64c55a5223152699cafd1d4d34161de95d082133c7c0844bef819a2fba0d5c0d503552196014886498b7166c62d4c5f84c6317a572c02715c9212e095884a8403196c1004cfb869250d2581c131160533562f89010944314dc51045078b9e141a151c3bd054533161e0941299570fcc9b14c93874e4842122c20704890836036820c927b145c49e48718bee21c2506d3191b7604545064c85814a53ba423c75d17392116846849c904b3f64a77405391b61e8c2dc87a7076e102c0bf8821247e1bc4170836b104a464c8598845116a48a402993f32b9211b432088468e2b06c42fc85ab0c0a1574186818907f254ec38a8c138efe546a5cec5a30eb6304a318c63117392eee1db9542973b0edc8b187251ccd0a2ea5585df03620a2c0f947918f6a2e743c881048e2b2eec3ae8714987330e48cf4c7da4b226b263cc74d086e3af2621c76d239531063a694e09873441cae34c178626204a600c16b04c1152610c902e851715242fc855d094e0a2ca5881b3156654848404af38bee434c87c8af31d05210e379884297df152c82a4beb81ca3fba3acc6f5053e1d625f4c6070eba49325f2c5f5018e0bc48e44be38a421bcc5fc447b8de611ea5efc2d91d1d2f3621e88e2977b1d2ca3842bb8da2472a0e0c2bb0381) (q (ReplayFast.packedGroup 6 0x2fc15783751b7e354468a803708090dd65bb876f0b7a014c5ae841508260dd22deca0f017e17dc1578b6901be1b0c2de88591bfa149428d84250e0e2d8c5b785ad14990dd65bb879100aa17fc1578375157e34821baca0f16c601e415787b7168a0bcc1ba8d7716a2212c8ea47b7941e2d8c03c83a70f6e42d46bf8abb0d16193601b864c8f23283c05f936e8e6f47a472e46138c260ec40d546c5807e00e4a8b461380360a2c3d9433590364d22183c2af00a628bc0fe80bf1c9a1cdc6df428b8f620cd4029830705160cd43094631818e37f2309c05316be1dbc4e6922714c50a2e029833505160c1e0b88b5b02c61b12145c053066a2d7c3b78a0b017e0abc63e828b02b61ed48ec8dcb060e3762145c05316be1dbc05f8af3116e16ac2fc916321521c947f18631107e1d9c59d828b16920e5c20643358f621e443d88161066a184c145433582c20abc4e687c10f6a47644e682af18fa16ac2fc816100a6438451883b1017e372c0dc87e910ee1d9c39283350f7e379a3e0c2af18fa16ac2fc860522c6394c2af871914ce36cc15e8e648f2305c40b080530d8b1d4c362478f94d605ec0d18aa316ed0c1e2fb82bf057a0c1c3c647378f6a476239ac3f72c5d1ca666388ca8ddb07ac88046e18c4e58f2367d51d177d1a36a8e8b508c9f3c441968f8a8c63588c438456f80a602fc0638a28803718c42b787b12bc6496c00d4631885e006a2b7c01b0ade014c2178b5c8c2705ec0d19323218515be029925b085e1eac5af442f82c20ec48a343cf8f5a07c20d5c1ab07871044563439b95fa3a92114d3750529080e840801f203e50a20d5ceb708263e3a0ccc0d52a09048e2ae88248037006c3d6801b00a64924029807500361eac5418199040605840d583c7072e014c1e683c300a626f44dc80d52a061b3c5ea8bc7024608a45d541ab80a6080c1d8839b00a605840d583c3979e0f0c5d585f51612473a1e1c6090efa06c41fc91d51a520fb407d84b08357014c06a950317aa0f0c5d58123178e10c40d5412380a6048c4f7877709421bcc90483cf2542453c23a819e87870354373910123aa39b409a8a168737014c0b08b8b060a2eac5c5817f0c024db417e419980a6006c3d58199040719b45ec419980361eac0298a8300ea066410183970736014c0fe9101175606a451783c3169e2f3a1e1c053178e0584217439b80a60664101839703fa44045d58a2f02c201e40cf91a50fb1080e1d881fd1d6d06660fe805317160e6c101407d817a27d403e8a26817b01e403b8ad88037006c3d880bd16ee29ac58085f70ede066401086130c622d440d4856f275646140728b6f132a0f0a2b7c61307ee15ba318c4152201184e0108abb07922d122b7c0211576283c17b8d32879345dc413959283332c040cc83f72c5e2ddc1e4837516a10f261fb962f031218244b3896b036244048ea840d0792057c58684790d3a087c49889c5059e0b5c14e803701b6007c0488319237a527c6224479a03e35ca1e4ca0f12ce25ac5bb8abb284201dc67c91e11afe01bc04b8ded0b5a535c01b803b1a5d0f0e1e18b6886eb283c42081a9233e444c46c872521a6465490f919d07a2056c5b483031a4906665bb8b01168a06641d38f8e83331dbc2fb83f522ee2d4446c81a9232a264c1e940bd80361ec405e90e1153502f605e90e103e22904336806f03d627844f28199177e26c43bb8ba107ee46141ba911b17da2d045f093a1179a2f9a0ccc1eb13c227941fa878f22ce44049c1962f19ca2fb40c38de307921bcc10e864f1f4d02f60b090e103e20ec4336806f017a2f842d6842f17ce03040dc87e50fd2216c8a792650332067c345858900da4c4c5f680eb19fd10be88584310dbe150c39284eb0ece02d470a40bd8cda0ec44f189df02c201e40cf87d90fb61f7c3e1910721a640cc46091e303721d9c3b587a1016a02f4060872b0e6e1a2c34686eb17ce17fc36f956f0e1e2fb428a844b0dda10bc23c454982c615ba236c3f52c5d05960b8816482471124225812317a9113e0a785008837453c96f4405830e024200dc0530516006c5ee90e116b90a2e0298a6321c22a1200dc053080a006c01293ed207a405445b8559250e2d7a00dc44f00a62d7c00d8c391691006e02989cd14162d7c2fc85ab003624340c481b123aa44041fc841b0abe1e441458b5711d2505a227d0e100a6273451883b102c2113c5d6919f079e23648a790d3033e06e408d811d27ed113e02989cd146217e42d5801b121a06240d891d522020fe420d855f0f220a2c29d8bd1018206e43f4914f24ca067c345806d00f243ec5e4441b8bf218143ad877f0a9110363ad831b21ed101602983c7080a00940b893ed0ea6058c81e8e7110d62334456947a880b16ac2fc8053080a2d7c59d840b8ede1e8c203d57911b51016029840521c22e32202c1612af20f3e3f488db23d90e8629b8b9d113d0e76379851b01d64f7217fc053162105362088f6080a743f48cd8631029a014c52e82f1080607dc75241bf9ec20af47804053a336014a0afc75d0fa1014e0af8053153a0bfc17883b70c62101c4198877105e441c8a68405037e1e9c5dd95430ece2efc5db86eb004a056c392853f01f6144430085912275014e3188403036258e41db805305e210340298631181620bc4199193229e38bc1ce891d08da) (ReplayFast.packedGroup 6 0x1ba43ec189195647520c3c3f5043621f483f818724ed050625385332716471c0d781ad0282007a439c883101f20a472b44678aae058c66a887308ce065a3d4c7770f52203c375900d17d9395e3bb88f49c9329dc57d8a229c673bb44624e2fa44e29da4dec053137938a60298b8a91131be4387460d8a3a44c4444860c9c2b014c5414ddba35a29c26e9c20925de23125bacae90e1d07160e2963290db1c943988e5700dd16fe0b585ad16e905962b28164899321b42df84c89b97014c5eb4dc180a62a126d4d29724dd369602f902a9a4317bc69043d38eee0f4a464c8c90dfa14ba6c6c163032d2a060298a809b13014c50e4d7380a629ea6adc053144d355e1d88b589aa7071c5244d4fa59a33526a6c1a314e9351e6a68ead04de39ea479cea71b82046c6a94305975a0c145c645399a9e23cc6de444d8a7211321d0c437074134ce25580cf0b6d2ab62a38aad1a631bf478f4d2f8c16006a695c52522e1349676f8eb30242356a690c5f307c1345608c811f1a61047608e8da49a1321445134cff87722ce2641c8c718de320a66dc5ef2271101e2038900999316ac2fc9578998f06445eb4c7d8a22143c2c885c90c3d31be3798a7e989711d45fe8ae4973b05ec7e54a6794ce2e72418c62318950de61bc883098bf197c16586e8989718b43744c438d620b1c32f8e68985f05a444c4c0b825657b25f2c3a717152f8665d81b697773d3472e85691ead2e767d98d8b08e63eaa5bdcb9d16f62eea5e6c05313712ef60c195ea968710842118b42973b2e746d44bbb9c5a044c7b74b6f8d622dbc44b4b9d9bb204646fc4b8f801a4bea5bdc11f022238fa5b9c3f3054d0af66588ce7057a30aa5b7c77d18e92d8e16580a12511244e4898ce691d336cc6fb85691c0109564748d771bb204747b7425184aa09447904b51825a2d4238bc717266d22b61628cbc8e7f22b439f4b5180c60764a3748b7916e3dc47b082771aed228e4518ef71aee09bc7b84b4f83b253ca50bc86b142e35da5a0c1f71d912c760019640946b0abc15448d391a628d258cc13726e91aa631f8c5f0d5249f2588c0a5058a4bc250bca171edd2c2604a8b0180b6417a4d8c9b12cb12bce09b8ec8958f0abc06c4ab1946201ec5e444a58b9a129212ac25104aa3bda48ec05112392a9e404874b0fc12a762e59070952f173458e46318d8618c20f2c1fd03c92a4e4f390a686474a8c1914a6794ce3eb423a8d8894d714645734a6788de11c46c6432d865a3bfc1978e52865b0cb419c8e6a85cb38f479782e51e950c962d58324949f50f447f86f8949717ec501425584aa35da51acf231bb1285e08b8e2c933b0034002809491d3267447449f38f065114a36872106b24afa4f7c2af054d279e30492b693c73c140f449cb8cfe1be24d8c9b11c520b6471349b185b6355a4cec121023637e24cdc6770cb21a8a4ccc71d1651265626086b7210e592a4c9ce251c660ccc705486b90d6362c08c8d48931f0a3c341943a8c9b193414a496b8076336a4a5cebb07212476011807e922b1cc40374913805630aa474cd3b023e362a469c8d31a7604446a448d3822a046c6d448cd82423b1245dcd191a1215a463748b7916e36341388f94916f09d41398d7e915b3d2416e82db1c85228e4518d6104ea3c3a451c26904ce3632128c94b04ce09446b5487b9cfe0afc764487996063b22136c46f04d920ce239883290d7048408a8e3e90b304ec7644857858a42f2420c1d9186512262449058906f018c62248338052190c6c2937b18c520c61bd85a884db12f4136482f86f65192412c27b14a1208632e92a88fb72f3c5ec8427178d1f463218c628f831ae4aea47bf8f7e039c0788a2a8f7f27a40758a7e8f6f1ac484380e305591e4685c85e08f1f421c83b4737817e031c51b468d8d721e0a25ac0530bea17dc5e84405838e2a121dac4b514f90cd65d487311759006e00d828b00a61eac3d68b5c860f0abc7fd879f2b9e3bca00dc01b05160c1c1da81710c020abc20287950f320cd46e9803f09c61354add842b16310cd61da801b055e0c1c20294730f6a0cd2309c16d2b76512a202c28b02e218043da801b055e1a348a2803f2b761014acc959b0efa21ec9f585bd82761526b238ec8880b0abc6688ef329f6184c69443b580360a2c0b084051cca058401285491cea0ed415f82c1056a180c72987372b61101615786011cca16f415782bf0582394c6d99259157e33d21dac2af1cea0afc16082b51ca656c472e8041157e02947fd93ea860f0584145801b0f560c1c1da8171080a01ba1dac01b05160abc30083b50f6a4764346947306691ce615e8e7e8d1b0abc69f82c32b32184e3be95ce876b18040b082af1cca0ed42dece750f3233d4a1992591b660af472943b5855e0afc16082b51ca60ed46d944059cca101473a85498f321ce473b4405855e0afc16082b51ca656c41dad60d1cb90dd601b96428517006c145861316ee17dc1ba854916e50dd600d828b0c262ddc3b78375080a1ed40ad85f700a62d741578a0f23b202fc0dc8dbf076a10542de88d31bd637643c5878d0ec2312c6fd92592b550dd600d828b0c260dd4202c78f00360a2c309805316ba07ac20284171dfa1bb4346440580a62d741fa868c86eb006c145861316ee283c1ba8afb14d50dd65078b770ede16f402a8b6300f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x459444388771106216c17c90d1004a34a425086f309fe162497b42f98efa014c6ab8767232e1c945e986011a520bf417c42f58bd6014c17a847b0de62fe428e91af17a22f24868940d2292009217ac053235e2f5a153d165110a4054441910710b6014c5ac86f309f611ec28e8b5716aa242c5af91dd084a10c466a8024831f459444290d31106441c0c7816123d9000600086ef0de2419a0c7c011024e060e8b28883220e014c8cf8b488023049c0f580110306459c0bb92f68307060c3d6818e8023049c0c181eb00221eb48b28883220e0a9c93c8b4712e225b418442a78de6470c5b84183a2ca221486981eb0bd644740d0917503d61bb400887ad22ca220c88381831202467c5a941838bd63ae45a640118a7e0a9c2d2818300210a9e07d911115a506ee8f187a4831f4594443914f25be1a9c8d78b80824f0bd40dd86d7042a4594443914f024e067401287ff0e4a15fc153818f256a058c029900b1429063e0dd86d7024e0bd40ce802502c608548b28887229e1ffc392857f054e063c17e85c900a64ad45c1913f22ba2e1a17ac1bb024e014c17a91a716f245940bf83a7271e220c4438f030e4a464c43b914f02b648f4914868b00da1334181836911ae08d44e18acc899b0d74a5f835885eb049c36b91a700a615148b2888521a6220c88381890376182436e82f5099a28722a2c0530e4a1d2c3ff8ba8899b014c3d185c10eda15148e58ba513a62ea217ac6dd00a6459444382f5175220d436442f5931226348e582f50ef62e8c6778cb709991b268b28885202a221c2f580531752058c66a842513b224dc5d187cf159a0ee4439868b24c9133610d8acc8877416476041bb887606c4029812700ea18242f5864722ca220c4429193220e434c41692190efa1b24012855d0e9618048e58d292a8a1afc5b784a11e8a0c0c3a581bb02fe2aa20ddc053170a1e8c06384cd0b8210940dd815b19e91b268b28887229e2214869888300a601d43ff87252a8a0a9c06393fb25e5191e1fc928288771b5c093860900a645944418885220e191c49a8987131626344c4830916f2062423483bd127600942ae843b0d922e8a21dc74b077a049c0298989131a434c03a85eb09ee2e9c21d8ba528a6031c0ad9183037524ee8b28885202a17ac30580530ffe058c66a8725084a24dc5d186a126aa4ab40fe8a0101be36f43b08dc4926f13dc0c78ba726222e9221dc6010db64c4421d853119b21e7a49ac8831052014c72b80748c8f459444388770dae014c09380750c1217ac3238987131626344c48acd06120ee4445876b16f22e8c345818908d221cc012855d0d9315ec2d694d724021b248e548738772221c8a78885202a014c0b18cd52616067c212935314391b5e09392188c8f21cc8b242a780a64ad45c241278f5a0a9c49a83c12386049c1fa8646824f24d4093821b07820a9c49d91c30bd624e48b28dcf110622144479107202a1f5c323818700da27546608985019e2e5c29380c11cce54440924647a2ca220c8838cc1233e2e02153c93507821cd41fb8189024e470c30485eb22ca220c4428887220e434c43b82a703620c341f5876d0f450a9e1e0838f02be367410d89cf233e26945868e6b0c7a513416787250d6e1d8c736868b0c99049e3d691c303e224d4153812707ea17ac75c8646824f470c49a82a703e20f0449c91a71b9e0bcc0938647036254ec66081f1017e39ec4c28b9b17221a8429b86d71bae377c6f085270ec22e5c3ff8e768daf037c800852d0b6a3b3a323c937074e2e02153c1f1078217ac1fb818925da367439a815f071e459444188851052434c32389a5144a02fc17981271cf62ee45d88a21054e18f41118ef326921b5c06f438f86220e3a4e7c625044e268e36c8cee926b1eb44e791c30bd62b5c43e86111106464c6b789350bd61844443914f0f12222c985807705ee268a56bc9cf238627462f59165110e21dc8a791a715ae289417b83b911164c2c03b8e670ece2ec40b18cab1769273e8e18ad103d61eb48b28883220e1e9c37586f3201a273c4e883091735268e5c88e6702b6058c5cb805500dd24de49b951d170124de2f586111106464c0bf8eb91d22268c1844935926e24d41848aca9adf27f4ac98a1a8c8f1ddc3238d6e9d171eb45124e679fb645447334e7bab5a45440944d6f91ea2892605d051122d271e1fa953b0362271c03880cf87ea54ec0d886df2956513406780d71816278a4eac21b078201bc68f8d6f13a939dea55806e824f03ac29085eb017e0bcc0934e71a1f2336a736c21b059e513405289250d424dd463d4e6b84360d7c1ab815b02a60c44586944d059e02d405295330a5600fc34690870376036c0d0952c9ccf149c8974dcf943633068b2938f0e4a2f964438877074e48f434592b0919317ec46443b7876e2f925f0c0a317c12d0e25594fa88d72d0c2354c63874e48ba62ec3b729710c962fc832496c704bc5b14aa5855e2a92419c275106518fe31f8c628eb31e043ac4a8180de2a024b5c27b12d5316e2d08c5a9043138c410441d98ba03a2185c41d06150c268d3830893af56544eb48af802a330223dc5e708f51c8e1318f6681db145407643f18f020fc2337c8af0e4518e6075866e863b18e418e42198b3a086269acd351b9d397e72f8eea8abf17e42af42f58aba11a417a4caba292) (ReplayFast.packedGroup 6 0x22a6a008a9a911f453c6c6488da0f650fa439c8730dcb29c43728ba090e717ac8e1819714e5218e20d8e49177d027e20d809e87ab17dc1ea485b81721b5a41acffd26e920b639888a922ed1ffe25394848fdf51441ab47e38c4a087c4d147d7a922367a3e7c3c916fd1e9646d93c08f43106c00d475985ee35f239dc01700120814104945701b61b7c16746c99a8e1b246a582751d0d1cb62f587ee8e570d34ab246f1a3f23fc489546ef848e388a1c6c76f0e620e3497446e5834645ac2c38a188daf294c564916b15e9171666685c4832f065c8668a1a8d93351c13482671ab113ee03b84fa8d832aec8708af48d4f1bcc4a04673800217ac308888710ee058478193f514e5192638386e516191626a9d870d0e021c1c34b8f1f0c7a11e480f829f243515fe18d945e8ab71c1456793c90ff91516a9d82d305ae0a7414f821d0c7a3aec0af4527aa7628b227dc17b0fc61842250c3471d3e1602121c3f3077654ec12182a31cb62ecc09686fd2899090e186838b0486004ca434243a24a0a7c14e830d182611fc1aa835702d605a43a6824288ff449414e8d072a7608941138ebb153111ee1dd83f3061a2df4892953b261a152c3e98ee708ce0a8c82893ca88cf139c67984e8883700048d391651106470caac8a78875b0eec1ac42f585823dba0d2c7ad0171067e0078672832f56bc308418f86be407416740b980de02e40c78fe1110e453c44290d31106411c0d1816302f644aca0292f2831f063c000806f034a0bd20c7c06f000217ac3088885202a058c8dd818f14f102e63d680b9032e01bc911910300de065c05c92eb142102e605c87ad00de0eb40cb8fe1110e453c442901511064e348dc8cd50772067c212855b15790eb60cb806f00021eb417ad32f0ffd065e0cb91fd0f5a069603782f507e6069217ac06f0bd60bd40d2d1c303490bd6037830d112a0eec9278d07148e1844442901505ea26cca2f88e5242a0114124816f030a42ea17cc60b000207d4b3242f587760c344d983f3224a284c68280191a3908a601d803906bd069600081a4837732241af4197a34e01bc0dd8fe1110a065c74590f90bd646020cbcfe10f5a4bac443914f110a40548698883208e068c0b1817b22564bcc0cb819f01ca02d403694a5176106ee00087ad25d629e20d3c8ff049106960b18a73074e3c0a0cfc17b08cd063e0d487ba81872c343ac80c28307031422d920a82fb14b43019311094e1b6c37b843315563fe20bcc5eb10c5049e10588d480e7192416b4001824e01cc0be8c5d02f20584305800100a607f41e38e4b0f6a200c0b885eb22ca1a9c78193170fde221c50a8b7902ee01b403c88770ed6462c5c1868b1af204120bec0730c1600040fe805302f244040b085eb22ca1a9c4438a1d10ee0ec486892870fde1dac012872500da01e43458ba3221635e45d2915d174d05e60398053024e25644ae818300e6014c09380010c1607f42f591011d722d220b2c04101b501ce3d680728253105414a4125951a08d463140c3843e18f2039c17d238605e41fa9165110e453c43b8001024e17ac039816125be030ca3d816525ee1dac0cf806f02ee1a2c036941924ee35e40728be31735030e8b2888521a6058429481f107ea06c4443914f10ee000409385eb031247540728be302520efc0af840d0186049407e818f121a16b41d8890f033d063ea9d8479161a52ac34e821f04520b5a092d53b00e20492061d53b00de05c43a987ff0676258c0614129875a2bbc86883b100de1dac0cf868b00da01e46bc8aea824b0ec423c819f0d3a087c983407387ea06c48b2888f0fae221c8a78885202a000409385eb12da25cc4b8896f06122d1c0c491d501ca2f8c5b880fd00e601bc0b8875302c633541b2930b084a2af4010815f024a11e4586869d29c904960f880bf05e6321c09491e725e22d94350893080e725bc4b99165111e1f5ca558b6b0182149c039812505ee01b403c8abd285e2d920bed1c302f20fd40d89165110e453c43b88850002049c2f588f911f628440b092df143606248ea80e521a20ec4943806f0ed6067c392868b00da0d940be8a3708f628ec6bc8a331116148c23989fd24fe0efc0af82950e6e030c0f8417d91f623e488594ab146613dc51d4179a386049c000817922ca221c8a78877110a434c0be81610d4e4b7c29489a513422e040f883f70312274486883b1250e0efc0379265033e1c94345806d00f20a4c14a8bb1047a08742d6910b141223145da8bb901ca11ea0bec5eb1d722d4a0bcca250d4e2842062c55d1119030e10f8478817343440374011827a1252000c0c5031e0044093805322ca220c4428887220e434c43b914f034a1a9c0b092df12ee25ec5bc8c5d262e4344932876702f205f45c486410e4a1cac30082fd00ea478c0dc87a10172030c00041a5824e00440c7805312ba25640c1c309167503160c78011024e17ac029818305ea45944418885110e441c8a792df171a11fc3b780c52b862e1a062c16121a6014c96f8b8d037202d445c81a5034e1cec396873d171243e43b7878d12f225ec4bb897d036203ec29f94ab170a0314360814300da38c40be901703750bd609380110c16014c693418380a6060c8b286a7110e106c5bc42a7a34e2d220c7c011024e18240c781b123aa0fe488080e501f604b415382f50efa)) (q (ReplayFast.packedGroup 6 0x11b217cc2f92386033c1e787ad0002182c0fa83f3238617ac0008417072e0efc23c84fb1d4a0bec32444fb942213ec5364649996a27b223cc00108f22af2137c26f1816511a236cf6108da3c0438382691f2913be3248781204e1ba42774649aaae31d435882c28b0302ac96390270bc1069e92c81970b96069a069c55d0bfe034ca71457f90f624ba250c2c11b7d11b65b08f6087ab0b0c8588ef28023004424d43a386921282151c3a31de509be828892684874abc65e92e284073b7459b41a7a37a33ec2c08b330c25065e92c8768819f065c13787b1019e1eb415181a7177e080c56888a8834f033c3d6826f0f62065c151820315a22a6c0d183c3209a069c12193f902f63fb401288670b66284a151c1970f6209bc06787ad07aa2efc5d0820307860a8c54d81eb0f52236c8ac87bd18c6564c345823528222bd21eac26f0f62065c3d6846d15360a8e0cb87ad0f6209bc0d18ba104060f0c23f426f819e1ec4101819704de0a8c56883c30c910a8e067820304de0f0c1f9904d1b3a493c8928243053a00940b1876f034e5164578823f0e4a306c35f944d01a204dc0968c7b1cb61a740c741a784060fcc1868b7d019e0f0c8268243224a493c3d6857f0ab623945d981a684df0f0c10187b10546065c3b783d50f462dfc3e788db15aa21dc8ac826e8547065c10187b1078611b43b787a311b6237c43b91590ff2376c8d6867304df086c151923c832f00043d6841b04060f0c06791c30f5a065c05c85eb048618443788883219a0e9c45c817f2326506a0cbc2030786470c3d6904d0bd6065c378420390e61eb410191c3111d080e3d6841b04de46bc3d6846d0786518448d891902c245941d892f708121cb4443926502ee0fcc101806d0d1653ac0af8a8b052a030c5508a9484070f0c1f98d9d019e4d5484486a1011a51d420f9061052a087410f823f031e0054101426f84de21ce3d6828a84df1eb41e1841b10e60fcc82691c304de223e000818684df459444388771106033c3d683c3000211e41d791a30ed61a2c4478a8b02c21544396806d04de09d424c88092b2d223e0d188d490e71eb48e180010812061a431cad52802294a236c0cf078611b23d0c3a716891e3e5ca83c915d912e680a90d325e612e466a435b83460d6c8d646f1a3fa29ca360c007003a054c4a5430f8ac6061418789da8ce729c41e48a528cdb223c8d64649a2ee0f5446f94a114ed11fe23f8fde8a8b4a9c6704479a8c22952204c3b126fe19ca00bc0170012036ca2b43d7843e0874a2a438b9daa4e8c16b42a398c61a2c20440cf8f5a033a0cbc3c30c22296c4434187a3fa29b2067c7b1019e061c20d8bbf035227944f084790d82065c10d83c30eee50048cf8a9b11b206241fb90d3232a0e3c324944d059e02d414b80a525e60f5c037830306aa307c1c5418788f2065c06786c1078641340fa82a313ca061a23cc0cf08f200045d083a7035511e60cb80cf078611e45d08a9b14b6162a23cc1970d820f0c6608872881b05841d886f0832f1ec43d08197019e1e3c5bb86c1078641344b281f5081a0fcc6ce818902be033c4f28479043e4754586869d0a8a0b3c14a89c50cda31149de93b900dd1e3e0cb83c3209a00040fa41978036033c00085eb28f6065c3398a6c8ea31e3c15646e59ca63c2c2b48f14864321bc190833a8b13415c27382cb16090a860429430831f407c840801f07d60c7c23c40cf8f621b041e189350436033c20d818f0b1206241fb838f1b3a0a8437286498c921c2c69846e58ee206a410d83c3289a0b3c05a8297107e4c7439287e506ae20a4a2742a187860fdc4e78d9d0312057c1c7821b1446267c324863d289a0b3c15086b71cda2ebc326868b0e1a45dc41688db11ba01bc43b88610ec6210c3928bb706be213422d91d68b1324d41e183d5019e106c36083c3024a2dfa0c7c0cf126a0f0c1ea8862819f24d436083c30dca0fd4067924f112a449420691d5047a0a7408281870c52002c20f890e830f0fd4892829d0786493c11e91d5020a08fc1869589081a2bc4986953b0362086c32488fb289a1984ab08fd2819f24d436086e50786061c51c8001043617dc49b818f024a033a0c7d17711b243e43b783c3030e28e41fa821b06aa0d7c0c783150e4a0a742c49439131e1afc4e393752899033e0b583c3030e28e41fa953b0362086c4c18a19019e23ec3a88b950d2e1bf431c828f138a33145cc849f0bd2475a49bc06f1a3e1cc40ad8039233231dc3458ea28dcb0f0c37281f520991b9636083c323860494372454593ba151249ad1c3003504968bb88db10ee453c8ac812485471cec10d83c307e60c3457888952b121c940ad90eb00de0a8c60993cb0e9a05ac038890f8b122934662490b9c26384416c8e0e91f30d7c0a983569173221c96e8be4840754ec10f821d040521f643e85a508b6231243ed0050a2617744f146c18f6223e436089fd15ea00048648a548d831ec448588f9121e00041e186c110fa22e2487c8f9238627ec57d8a52921723e44858acb121e1ec457a490f8002450452a490b8f6223e448591c31591242e47c83c3121600045b386c0919f233c3d1490b91f2470c36b447f94b61fd20d3c47f242a069c1ab48fb87ea54ec80f8479062a4e4a47cc3b9035523567b1904714b2072a45cc3d515a9223e0bd888f0fe9) (q (ReplayFast.packedGroup 6 0x10041fb83f50ede05360678075029a06a4415414d8bee033c03a8b7f074e45dc889814d240e2364392868b21f21e3435f8727197a3bd2200c7b1082e10041f9876f081e44543f28421263a38ba207c5f721ba1e32200c5f7082e10043b78dc7118e1e3406780750bee1dbc20b8dc7118e1e2c39287e50d7e10840dc815b081d10860678e0d00e9107e3d681a70515103e1ac83d90a910f3e3fe870e83f7051c0fd840f10621c3a151c0cf054601d21c7c53f10290cde195801a85ff033c9e342ed80a629f216acfe923aa4efa15bc0cf056d08a6667822905710b3e2ff8c0d0b050ade15b807483b74e4442f81db1fc908a619e833704510ae66788818813b02743c842a9819e32f2114cde51eb5072e36e8074803b007402981cb12b60ec4000937f1209072e00e8bcd0f561f7400e87d709f505d6104820528ae4d2403a4071859e3bcc03a401d8412081406780751de61eb400e863b181a1f746cf401d8f5a25bc3d891c312cd00662e593948027002c10492ee8017072c00987b304520074009817500e2181c20f800b0846108400c85ab13e23af42fc853b209224341a58353290a3c7c0f981d103b21bf44ba8073265108a60298e5b01ca2ecc3758f2700262704484927911be1fe4895401d955a1ecc009c01d0026033c03a86350c521ba4589822913ca18c44e4422982ea107c4d68228803b033c0ba8071083e002c00c85ff05520ae406c40138016007400c8013034e470c4c2800122824f62154c17500e2107c21182a8857314cc69889fe855317fc154417580a605d40e582b90f62270215cc17505722ab40ba87b113510ae60ba80710a763c7c37582b90f6226d44d382d3a4f2442464042b980e205d429d8f1f096618a438092d682eb0ae40ba81cb00a60b4a15cc9bd02eb072c05c89e500de05d42ac41cb80a61eac16a87ad137a24248b281a31106411ca6a81cb0572039472d42d58f5a00043d589bc85a7470c4e042c988de365a15cc05311e10aa629884e8845318d400c82a90385084e69f81f185a601d20f3cee31ec1077e164925e839f591c7648e991dd23a920e1c2d5057201d20d5c4a920c6139a06fc3c7052501d60e18075039e0a2a03ac2ff01be06ac06f82ff039e2c2c029807514ba068c1d3832b08fe208cb3341cf8386470c0f840df85fe077c0298075034e073c52e81892756037c0f341cf80a601d40d381cf28022c5a0f3c3f703cd077e0298075034e073c58b8beb14ba0eec1fb81df01be2c520efc1eb12724bf475b40df80a6037a0e7c05300ea0eec0d383f325da4494186924f052e2df48e682352b8a0bfc52e81cd165e03c437982ed101a1e9a0e6c5131d3a14fca7940df81be44ca0c9cfeb0399037e000801b000228140298075032606ac97683bb162e073c59580df03bd073e0e7910b0e9607c20efc05300ea0f3c060883f1bd61d841dc81df1bf506ae0008b0b074e014c0d5807483bf1a840ef419380a601d43d681928387014c43a419380022c9c0298075128a251c0f88229032602d458e837503862c2c1fb818925da2c5c41f886d1c65070e0298075140a01e40e1817f26be0e9c93487d9180a21b48c789511dda2cbc22487fe83870eec1e08b0b03be1a4485a4193845200040298075164e064c10981c3082a07c43b885ff0bee00040298075140a2c9c03c8945128e1554597956f0a62129c9dd86bf112e13a4562878d264a10f44688f05216648a458583f7071d15560008b2711ee2812109c32b0002014c03a8a05128a251c9768965161605fc9af83a7244a1f640ef94ab00422cbc8c782130222337a0c9c22903e200040298075140a2c9c03c832b128a251c0c98b1725da2594585817f244a077ca558021165e112c61341938bfe01e441f931d1a7621b43f492931072453c5bd8515032508a60f8800100a601d45028b2700f225144a38b2b01be03042928df90aaa1cb458b883f1a761c9420984150e0a08a4949887c8e5b000450280c100a601d45938079065625144a392ed07ea2594585817f26be0e9c93492250fbe1c940ef87d500421f1469c80e5171e08a44f14727856a3d447ab87611e8d1bb6242848f0b511b8e10c80a900ca0402339c053179d192630086e28aff00044dc44fb80a6256a277c37706e60f9a23cc06906f111b60298920877f082499043af87da0db47a24327819a12ac49542f9989233445f883d9215d09be1378111023237ba137ce39023e369a106c20d1b15083e000801a8407578484b41a78f5a069c20d41bd882a15fa0d3c7ad05f20fcc067820f034e44940de8ee71a0906f610781a7077e11b20d3c0cf037a496410783bf23860be437681f107e602e40d39447063233ec2f5888f040618442ff888521a6058459181b9018e2a420ded1c3041e0efc05c855d05f21bb406781f10bd6223c8b28161110a434c0de8b230372068405a8c47018e50341618327152228f438592c707ca17fc83984e8841f470c17c80cf03e209bc1dd8479041e29141158a6522de010420a8d3f027e2a7c3938d3505823b22107d1c304de0eec23c80cf03e21054447820f1cfd09be1f980cf075e4c34236826f017111b61f9830d148e4c346839125019e470c0f882f906aa0d5c0ad872521d601bc23d816b0e9a13ba1d7d1c3019e11e41d78a4522de22da1d7d1c308f2033c0f8888f075e) (ReplayFast.packedGroup 6 0x1b144c340d9855e03620cbc2af032d26d61578ee083f70abc0fd46e1855e1b824d9c2af1f0d160615785808c930abc86040758c9201d21c5c38b00e9073615781cc87af0f5c03a43bf877e01d2369c6d300e9090e157824287ab0abc1ea4017802e01d23f7c7ef00e926b6ad48074831f063c03a47e38fc601d22c4c58900e91cee39d80748187030c03a4847908e01d24d4cab700e91f4e3e9807480e701cc03a49a7855e302a293c52700e9033e0678074899b133403a443b887601d2323c2af0c8d20c61578830934b0abc94e49a3939e01d24d0d44d00e90dd61578374933f0abc8f349979a6601d24c8c2af1abd263e1578d5c931b0abc58e498b855e2dba4c4c2af16e5261e1578c02930b0abc6564983855e2f824c0c2af168525f6157959a92f70abc8ec4979855e27ca4bbc2af157106660cc807492eb270c03a49739df201d217ec2fd00e925c65098074833b067403a42bb857601d23f4c7e900e919be337807490370abc40d496f855e39a22dbc5b700e925b61578ffe92cf0abc6d84963855e334a4b0c2af1ef525761578efa92b70abc7464959855e3a724aac2af18e1252e1578e80928f0abc4d64945855e2afa4a0c2af25e124fe1578c7490970abc425493b855e32ea457c2af115d1fae15787ea85570abc1554939855e32f240ec2af103924de157945a82cf059c03a460f8c1e01d23e2c7c500e9185630a8074926b0abca4948e391c601d2497c2af213d2486157925892370abc9624919855e573a487c2af2b7d2436aef807492130abc96348fb92c201d247bc2af130123c6157932891d3560c03a48e5a97601d246ac2af285523461579472912f0abc44b46d18da201d2462c2af180d22e61578cae91530abc67548a1855e49aa44ac2af209522461578eec911f0abc532488b855e441243ec2af259521ee157914490eb0abc4504873855e428a436c2af216d13c615784f090ab0abc85e4849855e41423fbc89100e91f3e157905c8eeb0abc813447f88fe01d2165c2cb00e9087610e8074844b089403a4233855e08ca162c2c500e9035e06b8074858f0b1c03a429f853e01d210dc21b00e908b6157822c845f0abc117422b855e08aa152c2af05491b3636680748dbf1b7c03a46e9855e1ba2070c2af01c10b5e16b8074843f087c03a46d98db201d2113c22700e90b3616680748197032c03a40d181a201d214ec29d00e91b9e37380748ee70624a6b40d581aa01d23b5c3f32249162e25980b881b32c7406c863b014a0fb223dcf99003d103e66b8ce7056232c21e8c5fd0f3d0eb69f08bbb056a1fdc7d74197924e065a1c7c3a715910c2e7cb87611f750bbe6a093e111d20acc72e85691e99079e0f3957e84c300044fd4245a7c223a41608e751f5e15a47e04237819e053403a42179f6a3c3415f8f6e83831c048e8415d97fa085a0a6cec91cfe0afc75241258d6e108a05cc337017205743b79227003604940ae814d0f6207040ad876f0f46444c46c8725232a0eb4181830d07a229da0e0c15d019e01d40a687b121be01bc09285f70ede006c3d188d921a6465487c878d08f629dc0d481c107a504963d8815d029a08dc53883a723c201bc0928a5302fe3a6c5444125829a1ec411b815d14e2006c1e08124846f496c0ae414d803607ac0ae8b150ede1ec411b83c112720fd40a64237819e01d40ae801b03d62c543d88237082e0e5c8f0806f04c254741224261aa760982122c7cf15a908de3b783f5082205320aec01b0f62033c03a815d03d6103ca07841715ea0eec1778ba1048a08da0aec01b0f622a6ca008bbf0656277c0698ba1061a0fcc1dd91cd224a033c92795c5153650045df832b13be034c5d0830d07e60eec8e681a3071e06445f640d3a802068c0bd83a722d224fc2c592c3228e16e43ba8773116a057442487670ed61904185400b8016034a1ebc00b07ad0efe00583be8da7002c369418f8016063a061c00b0185060e0058182908f002cade483f801625520bec00b02f9149e00585269073002c6e9414180160502226c00b08990e8600583a09057002c54948278016252a411c00b13cd205600589e2901b002c5c947ff8016211a3fcc00b1b750aee00582ba8e2b002c38a47e9801626423efc00b15651f760058ac48faf002c63647d5801632323e2c00b16191ef6005933c82a3002c0a847a9801653323c8c00b1e091e3e0058d048f17002cae94771801656123b4c00b2ac11cb6005949e8de3002c8bd46dd80165322368c00b1bc51b3e0058eba8d8b002c4cb469f80164a3231ec00b275d18ee005908080af002c02b463580163392318c00b0d3d18a600592008ab3002c8eb45558016476a299c00b203d144e00588c489f7002c810447f80161b42211c00b0c79007e005801e84c3002c0f583f522ce33942ca82608173000405c4409a2ee209c63144018016152c2ff855d2a6d02e619b91c3034e10040c380b9074e1bc205cd165110e453c43b88830bd602e43b3876b0e4a442c8fe8a8b14e6222c42a92290a96295423a83c119f910060d3840884c31b1413043378f620cdc5f3800108450cde8e187b10ede0cdc9138a8e866f1ec419b8b6903d62c543c780210801108e5f391fd152110862f794c488031ec43d684170802103c54d94011d6e2efc1d383f31741103e067807507ea1b3a200c7b1082e)))) (q (q (ReplayFast.packedGroup 6 0x1d4c449834f04bd1bee33c80ab29e651fc4ba875327da349233ccc3f26ee044608886791b46047c7094679823257ca0cfd0df1461003629d87b103e61eac02989092c76067c4ac800d000a02ac229809118fa1bf40928a2914621b0c764419f921222549d341018f621eac080819f0cf24ffc38380728cf31c0429d81f318f912de7be8fcd05c23cea0e0cbc917a232cc5188ae31562325a0cfca09142504063d580530a7603740808909118a256422d845320b2251c661850f024a1bec5148a310ee61b0c7d7410182021eac29d860b041219e40e0803b0e0240a40cf8108838303743d580530a7604945148a3113d21dbc0d187e722ee236425b83990bf216ac0e0836e8fcf28c44048a0b0a6a0c943f383988cf3086c1454125821e362c49689da82031eac029853b041202ac0808065109a575409286970436030c33c8561020201949ff86590c0a20ac3ea871f07fe46f40f9861e8cf316ac3a993ed03e63b32092c53b01560404032884d2baa4ffc627947f0cb203743d58605041228dc21d83251f9e04941df964d0cf223fc2ea882b0c3600940b7881e946f16bc8778a3383e64122516c7010a5916ee0bd85bb2355276e4ed8d44944b087416b4a239d563abc25e8ea8823b1e2c3a68714821f043c08e4a1b9b1e35dc15f8d6094332b642928ada8e733a9439c8dbe94270b0c1ea963b0086292a504c6b10ca61ba2502c15706b124de49b82c69383197c4e04a01815623c444549ff8142018c00f466b805219aa4f9c63b07dd24b64f9892d1b1527f648485e093f7164cac549f3925a3452092c677024927b60008b8a93cf000451749e5914205124f1c935028527864f08da90121278602c8da493bb1c843c147738732289c2138a288e5318243b945c584a617140c4872893b704640898d36821f045c087411d9b56048408e49d98a46146454341119d56370c0888e1c93ab014c57049d1a0c6197437449c78aa253d24dec163207a14a680785289373014c5a4410f925a36ac0878dde91bf014c5d5489b9f4a3d2c15a8f6a8fa703544d046698f220782307cc171caa0fea193c62d09521a7a0cccf291c6e0b7c7b140f381e61f4c193819903da19a2193c54b0fa61b7c06a8a9d01e6050c4e488e3040a1824301832712561e442ea84a9113620248e5879f0c1e415c3d4867f0dd9226e3e987df8436083a3e9c0f30a961f7c36d889b0286543454e89211092472c3e9489b8fbe08142a586db064e03cc4e4879111361eb409b89b9138e248433289bd0bbe18a43be88150d2e39bc46f83bd07f526f63ef89c71242152c36d80f3139226e42698425040a0c9c3c8889b026e02d430189bd2396003c82b86a1108a10ac0d088c30049271e2a587df0db603cc4e489b9040a0c9c3c8889b026e180c273801909521e7c1028945069e1ea434b88df1cdd26e63018849045e0064a0147df81e6152c10289b903d62ef40a281470fbe226e2a580f31392081444d81e1109225e425249b98a9603cc4dc89c70d063b644e88146938f03cc4dc89c7115226c24e3c2050a9603cc4e88bbd028a051c8c587df80b61f7a4dcc0f3040a152c4e489c71372226a4e8c1ed0f65226e2a58145019a226a4e4c0410076050a4e3c979045e270632c870e91372ef485f47d3811a415a337c689084503ce07986030bf612cc4e44669819e1eca079c89b01e6001c4bc89c1019e1f4c47180d50bb612a440482132baa3bbc60b81d906a619bc33449c1913603cc0038979035a158c07d854b0c12212411781ab0c46196444449798cbe08bc36f40f38a96081407b87df01e6007c024803b138e13aa44dc20f01ee03cc44d821b0442081400f81ad0c12158c2c0821b042604b42a448df8d2e522244dc6df0db6152c44d90e511aa00ec4ea489b8e0e1b6c07980f7040a088400f8999035a226c2c686cb0dbe18244e084e3025a425c9aa876d11be305c4bc48df8dbe1b6c35f80fb02b605a42d887b113a2440402980250aae2cf46e58b8d0f4605fc46f935d179127460298025167a273ea8e8bac93831b6c44d854b139e16bc04689c0939f226c10286db01e603dc110801f13a2152c4e7827b13ab05244dcc1ed1371274e7b58df505663d2a4e8c35319f6204a4e7c0f301ee007c0d6858d0d961b6c30489cf0ab2204c60b8583062e1e0c83949cf8b2616442a58b050bb61bf434488a70fb9226e36d84b3113604c494589c981721eca44dc0f7113603cc2a589c9137a13544e3c14903da271a4e4c54b0bf613940a489c783d6270e36d87b2937b18249bc8205003e1f7c4de489b8a961b6c2e5889b2bba02349aa84e3138305244dcc1eb0f65226e2a589c10bb61b7c10289b90df6231434b867511361e4406680f3028526e62a589c10bb6081430489b90b4a169c3c880cd01e6050c8098c291386271637e868893871b7c32f85df0bb6172c36582050de227ba4dcc6df0cbe176c36d82051372226c37e86749373152c4e085df0bb6175c2e586090c5e42ec4dc80cd01e602cc0f483df0d1927062ed85cb008226f602484e89373177c2ed85cb040a08cc00f8999052626e482b8b0526b6212c0f049b9840a15641d1881293330d341a0881291371f7422f89988cd7190c237866b11351b1632184730e451006a8986e8801717fc9dc853f094e4e2c9dd86070a6610040059520855f) (q (ReplayFast.packedGroup 6 0x3c2b1808f0d6a119424e4033932e1b7c00490010b5e059c08685fb0a8e181435082a10e760414492801f0f22158c0d686b50df2272c920400982ce04342fd854703aa074400486df132e01dc39d8105006616bc35082a1124a007c2b195e50dee280c91591c708661ffc811403380121b7c03b810502ce07640e881d5021a4a4c0198d2f077a186c03287010b6a25d2019c0c9043600ca064c10d0dbe0414949899705ae0a3407e864c80671ec408686df020a4a4c39d85fb0a8e087c06488e903e231740af8219006657942ba947c8433043439d85fb0a8e18142ae85ab00ca1ad483286f90ffe40ba0f8c1f11b01032610f86df020a265c3d5810d0a8e086406482c52bca16dc2758b7d088a33ec4b442198bf60fb41f385db0efe1e041eb8fd70abe16220f8cf6102423e4a082c0d7144901962a386df0e1e1a7434b810d0e76265c0b380650fbe01c2032c167021a17ec2a3860501920414001806503e2139c222855d205e40942f086b90fa907c62ea84a9210e208c211871f16f903f634e827d00c601c408280c9823a00ca03bc1670f6201dc03e80090a8e1b7c14c81d91b0d01de30d810d02ce002439d85470dbe0a640f880d703b207442fd860500ee086424b849d09a628b438085e10aea032467640778f56151c0b387b103b2002436f8299021a0744697873b01fa176c95981f10746035c4ff87c1132e186c3a187010bae211c452871d28da1d3c6b68f5900a601dc68b43a3821a0e8c51095e48747002436f85470f5604340b381d103b234bc14c873b01fa175c30d81d50f061c7491595e481fb265c2fd872d07461dfc3c095e501f90e8e4cb83ed07d63bbc14f843485334a146f641f1801216dc25485470dbe2a740b38d2f132e076414c8205074607c45be8eef086b0c5407e41f180121b7c2db84a9132e0ab40f843a38012059c69781d90532089c2db85d50dbe151c27581d50c0a415c2d583a3197e2df40f884c112a50a6636f82d681fb151c2d787710e8502fe104862d0c661ac44eb407d821a014c03e400980121ec40868891017e2a946ec400982ce07440ec8009021a11f2062c213128201c2004c7ab02ce04342fd8547094e03fc00480c501fa22442748431252e095207ec5ab000e3004a6e89688013059c07e8547094e4eec3d8810d0bf6124c0048435128225ec02184670ff21da42b091c70e421c641ae8f8d13720a647a54435894e17ec2a3923709d2206c21a90572691124e25385fb0a8e224458284531191059e0b3810d0a8e17ec3d884930ee648da249c7b1092640ac2c881f32515124e05087b10a8e1e2425385fb2c9a4ffc37e800d03e6224424980708f13151c2d7900108a628b424e8c3311911dce37e81f327a1124e82485888807129c2fd89e084db0cac14541938a8e00943d88a328307014c5e441678f56059c68081830326059c3d587b11509060e3d581830f62372a0c9c7ab02ce34042018dcb1b82060e3798193247d059e08687b10a8e1eac0f99049251615040c18167004a1cc44de418383e615040298097020e1efc03e8d4282cf1b7c08681f3020e093c0888c3f01ae024490a805d02ce0a1424980710e1e1adc37c862311fe111402980250f7e391c70f8e211c3a09b470d41678306086c0b3828e830707cc3a9960500a600949f681828df701ac00f46e3868e234233cc8e320ae23ea32bc0f311f517a619d886f02e2054c4b44575abca27fa2b5c3e50d1914be6588d11057e339a21ec3e10a4a2f1221ccbd10a4a2f22137cdc91dbe047c759418396be058c2f8919923721a2c43391072a461c3a08ec60b0f560474145416b8a1614440ec8b7c823b14ec21e884d0b5617e40068183190a41243d887ab0aba014c302820902d614bc05580ff232257542c081d503b215643c586dd023a16a45be8c1713e21d1440b8349213620fc5308439007a25d4137856b1aca1a443c48b828ad72b6456d8b3910d114be29d85110dee26548ea856a82d714ec2d585f9041222043a6816902d63af441f86650a5e14422b5c1830a7617e43d887ab0aba014c30282090ad6256c4ca852f0362086c11383cb0a6648741378cff022509be5188a15079227d2089c26f1bae38ac0898f648ad741242d5855d0c0a14442f481d50b521d7c07f878a8a5f256c37e82d6887b16ac2fc800d0f5608242d285a308b6116421e85db0d761414257908724ee0f6429785592a0e2204211452f8c160a2a21ec45908b616942d585f9001a14ec824855d0c0a082421e852f03620f7c2f081e90a661424a89865712a514be1568ff50d72483c287443d88a6116c2d2800d030614ec2fc85ab0aba18141048005002a02acaa4883902121ed41ef86fd11520dbc03941838a7641242fc8209094e119c9dc93bb087a14bc0c186b90a6627bc4cb82ac8a5f14ec25393bb041240ac4268959015603fcaea81d9031d003629d87b1146600342fd87ab00a615ac6e08a31034649cc3fd88e10f461e9c3b686eb0aea1b8c297456b8a7600342fd84a708ce10943d580530bee19e43d78a81266215aa33cc00d0a7617ec2538467084a068c2fb91770b0e23641cc90150e6215aa0e0ce7111b1040602c8012801b003402987b103e614ec82480250f5604040cf86fb0cf207cc8248025033e02ac9ff94f3213a51fc9fe844103821cc45fb8d251432) (ReplayFast.packedGroup 6 0x27441c78ac30932148c53543d78f5a162a101c9dd04050f4e1d18186875f0194a1982b180ca033c037844727c22eec15886e487470194067832b074210540e743a1865621bc849833a83b724243f5885d0eea076a183cfa9060e3e3a1c6cc9918ce15a4653438b9602023a1c2c59b0b2e158c37d406b8b221654035436d8cbe0114117428d819e0a340c392a30c661b844f78070854f1b8431042a58d62197c37440e39212243c07182a4830f0a9c3d8818682df1ac40b743398e72033a199c4dd2c750c9e4be86271fad0c8640d80052b65061e1078187021a07d415380cf030e0bcc75242a78036014c1934187854e061c190805306662d7419c8b5f06da298c4e6853d2c6e2d6c5ac86f318ba11da1b6c053030e0ce492d8b5e8673014c0c392490667014c0c38327800247f453142a78036014c153818786421eb400d80cf000245940c3888512fe02e2190c05314160c843d68a108643470c50780530f62282a18cc72505f90c3e004963a860f1d847d142f7944215742d6889f17d21d6c1d0877114990b5e218910b12ae15ec3a084a908450b560c483f923aa0fb41f58059063220e2161c625064d0a6600a86c0852f1df41d7428d86560c82123d3a500e1086601486c48423269c32441f18bde0e320e9c981019d015e00e805683731c842b5419b825a59720c9c20713fd06464c480ce830701045b1416f946a033a093c1270039059e105871b0845057e02082cb09c603820a8c5f91501045e1de8970820b0c1c48640fd8ac622ba064d4d30fc22c7c03b40c587f2449203bc2c305ad01969a482cc801717e44f8891128c64164161838a801301dc3b7800b00a600242fd87ab0c16437c1cc81930f620a2c6208065094e28ac0628c39143903162d58715142a55e43d240658012002c3d585fb00a601dc86f83990c161ec41458c410b56064c032951d1b121c542058a1480cb002400587ab0bf6014c03b90df0732182c3d8828b188216ac60088ef0aba064c36f8615144e21444fa821b00e20a5c0328a1d2b8e06a441483d280cb1b7c03889970f2217ec2a3860503620a7c1ef86f1102a1a5c85d8065052101de005805300121eac3d88a308017014c2fd85470f561ec403b80c5001600940b185f106b602d40d1819127f22f5c43384a71a9d002e3d887ab00a6031403b81a3137e50045d6800b198d031692d80778bf61ec402985470f56181430580c9004a15742d589cd1b8224141458c4100ee29241dc88511ae6555474d8431221605440bb8a6f03561d14a6b842280ef182c3d587b10a8e27341458053120a031403b800b2a3a29d203bca7f0ede17dc03b815b19063a0a03bc76f0bee17ec48088d921a643e40dc878d016a1afc03b40c98bf61ec402987ab0aae159486f8a8502c6577429e86790306372c22580c9171a0e9c0bf895112be1f64433819b08e63352064d637139d031636f87d280fb1bf438387dd253216940af407789da24241094009801215042a390490f561ec4012807721be060a03bd049004a150408680791d8a354428f840321be372a032c4031d1100ce0298bc2801303140328077006600240b387b1021a151c5bd82c5142e0244007807d06564a4407e810502323bdc732833f06720ccc7bb8f6101923d72082c32b1e1a39cc19f833906663ee47c980c91f1103f61958e251326084470583391c8a38d4064d05320860b5203ec7b1006601dc08685470012285c048805d080601f41278065018a2dec162860501fa04147138c5905c2390c35b80c8820b046416f8f3281fb017436f84b30c0a38b477b8ce71ee63c84325954d100a22ac17586c71eea1a94064c61b13962c0203ec10d00f9031603286df006600243d8810d0a8e01c4697821b00fb025c03e886b1aed01962a380090066019203bc547006601dc004806480ef1b7c4d48d2e80cb04345bd8375142d00ce004854716f600cc37e800919e61cfa019c0770066002480081670f561ec408685fb0a8e1814032895309da139cadc92b310aa2b1c1ea81af1092293c05f86b50df2031422a82852485031655281e6817f335c67382b51a2101de019810d0bf6151c38386a100ca13b4adc88b907a901962558909018900ce3d581670f6200cc69789970dbe16bc004810d0bf6151c302873b135201944b9868b0d2a1a6c06481d3017e47541e58cff00ee044c406831509f60b143f783550e8a485404780fd00a6009417b8ac119262b8a07ece2b1aea045c7b240bf8c0a1eac2a385fb02ce1ec400485af0dbe265c0198d2f021a1cec4d4806512e61a54064869b0f220fec05f86150fae517425487d4817f18142fd85af135203241fd81d301fa0ddc1b68105055a1ae435d943d017e1784162852b06b904160388ce31332229400f40fd8c0a17ec2d789a901920fec3c880fd020a42ac3ad86d30e9e4b4c63b82c5136104163c8830f0722007c0b78311114a347c36982c519c503f6124838906fa115c90a85a90ac24b4a064c791102a3fa428985d90bba229427392b3092205bc397824708f20e143ad92d280cb04340b3873b132e1ec40198d2f0dbe26a43c880090b5e151c380806524ee3fa42898ff50e8601744d840658f2240042d7810d0bf618140e98065003e42343a1805d01921be435b89b08193181433f85a900ee47547fa89b080ef0f2c67f8c5280cb))) (q (ReplayFast.packedGroup 6 0xae417f89c50f950ebe2ae802b0fc2165c2c6827d04f639420c1c55d03050e166db89ac86a70c3444b42ff8056212415c86990f950ae62ae8cd7017e111c17f4273801207f212cc1f30a9e07da0c1c7e10baa171c4d6402b99ce0f74015834d19f2060c139827104b23434665867d1db230220c1c38507ba060c10d80cf00560d4c2ae805305710e162eb83dd0056060c1a985c706db072c3cf42b99a2e34620c1c18300560ae41b682cb870a30aa15cc5990b1a00ac15c8597092a126c0c182ff19ae01142b1944304f6004c1d7838505961f2a1c2c83b19cd0ae601580450cb21a8411741838056011415c82050b2e16340c180bf01ba0294201812f02720e1424d83d384fa22e20c1c02b0b2e16340c18d690935060e01586a106d900ae673802b0306335c1f982051aaa0f4a0c1c18307b90b2e37f868880570f7401581838836244a015c3dd086616342cb8497093600ac1028c2b059602fc6d681830e7d0b2e0158c2b0cc6081416583da8867339c1f988bb0866100c09d8c8e880708142b185970b1a125c24a88c5080510ce102855d0b2e16341cc8433092e342c6aa811918b110ce2ae839908360bcc66b83dd040a165c2c682cb044e0b6c1ed8c591aaa126a20dc2b923d1100e04186d087e7244c1eec5610aba0f74331875487bb36d42ae88bb00490f6e381869519c50f4e16d8c5887770bfc66b43af984a308416f8c1885ff30ac1598ce68573150c2ea85970b8e163427384e9092e125446282ca84ef225c067424b9ea20acc7b84229867a36ca0d3c229199e0ae40d382b31ebe0cbc7b441a784520f4c6f9410384961afc08182ff07761eb406786e100ca197c37486ad04ee104c067873700ca1ec452b81a7082a0ebc8048a1e87771bf41dd43d3845220641978de88777040c17f8dff1baa0b746ec43af819e0f9c2288b9f19f60d1c3c3806f0fc20bba17fc6b10496040c17f865f0ca6196c1d1c0cf1faa4abc3b08415037f06fc6f5439b83f623e40a9886f030d092e08180cf04961ac43d686e90cbe0ce215bc0cf07ea225a158c7971a51092e1258ecb07360b7474c428d819e295c13bc0c7066d095e0678233078208ba125c6ab0206033c15b865f0f5a1ba20e7c2ef00dd072631d80a90c7a28140db4103819e040cb1d813710961bf40e48b2d04f6388a0e4c0cf2c76040c09b8963006e26440e484170e0e1eb4370883101c204e44b3896100420fdc1fa91111f0650ec14685950b4a02543108c0d279612520e4cfc9082218d4010410382061eb462f86ab019e01044b691e90e7d040e067896302061eb441886e1039e58ec0e487350041073e35881df084600fc32d81fa8393033c3d6963b0206259c5f8840f00421c2c0f584cb082e051c43683f503ba07ec9ed81c8820733cc0678fc9082a3cb2076c34328d5034e1ae8f8d030d0086067807100421e6407680d3106212cc05c80ed01a601c4385806500421e64067883109aa4eec27192530e0e3d0c3d8840f17e2073c3b581f50205092613b8b348207033c4c6893b031a080c91986c90205080e1e0828f0c9a16b485d410382061b5c9198499181e27e428e89f6839f0194418862f0c5a103c5f887831306425a076c0710042196c3cc80cf081e01945f887530e9e0a9c38c871b09ca425c2c5894b1a4610441f3898281a7033c03880210f32103c0328bf101da07240e7858b00e2033c5f88065081e00843cc87b101da072432d87250d7e1ba483185e304060caca1c89df153650040698bbf0ed62e82101c07100421e640678bf100ca103c076865b0dd2259c4b090630ae6178c39286bf034e1d7c0c685a9089250e40d385e30c22220c4438943208e16ec53941cf819e58ec3a280cf131e1f720e4c65b181a43b484b86e081db033c038870b1e861c1c3d88021081e01945f885cd0bbe080c4a5824909c603b40fa81ce81db196c365816700aa1d141aa87dd039203b2124c0652c76033a101c0cf00e21c2c7a187070042196c37e879900ca2fc410186e928820cdc12485230a320cac05185df0bba173406780e112c225dc0d3803700961644498850b0496224c573424980e200843cc80cf0cb61ba4a20832b00ca028c38387b101c225844b38037036e24c43b5824b11261b5a101c07100421e642c5409f80ca54cc1584021819e080c20a81cf04061054208807100ca0084067963b09ca263438387ad0f620f041dd92330d92027c36b83e7034a0d0ca19420380e2008403280cf2c761b2c27287ad0f62103c5f8820306be0d5c4a589dd07ba07d420b42038742061a0fdc35f0676061a066c0830b622c02010c0cd00ca01c401084e5075d008606780710e0e4b8c3d683d3019a0d7c1dd83a300421054208835d0f62019441886e112c2259c194824b08a2397ca19844710b601bc12b8e46819b0f4c3d880cf081e01945f88071007e07ec209841106ae1bf43d68707019a20c4370896d04064a8c1be81a7051e094c431420387e650ec37740cd819a1b2c10183dd07b6425a0fdc065007e0f4c124841706860f9c20b83bb281e1ec403880cf0dfa1c2c3d68707013e4b8c2c5806512da07ec9068e5e8493019401f83d307461ec4067840f17e201c409d8137082a04b47a18e61024e23e437e87ad0e0e042449883d71062258407082490146224c201841b10c5100e06784510ed6) (q (ReplayFast.packedGroup 6 0x55c64882aa82af104c0ab4153819e011c081805501fa0d041a381290092212403e87070dfa054c0c88413008e0d040ab419187b206aa0abc0cf1a82422c763415382061b2c26c84d109be082c067831103220df41bf83810fba30b41dd82930d121bb42c8913d160901f606780470252212407e83410206082c0a9831100f9054e02380fd0682105c06781290206137c25987070f621bf4365815302ae2774ab88277185a129c0d780b903e9055e02380fd02521c1c3d886fd02a6033c0818347068201540ab858b0205055e08186cb09be105c06784d113a606d406781b9085644f482b802b123607d20a9c1030d960d0420b80cf109201241058153062a0c4c3ee801f08ba090434482930b4e1ef402c927703e9054e08180cf13ba24dcab88c2d20e6055c0db81d10e7d04a6023810301fa054c1a380cf00aa01bc177812906a6033a094c04701fa0d1c067810300aa054c03782ef025206ac1ec80fd008e033c0818055068206f20dfc1a5148106f6383830683570ca400a893682a717fc48b412981fa0c5413b40fd8206011c067805511aa59144688921039e027e19080ce80ab21f438d83490f32568449082ce808f033c023805500ca01dc15e8c490d621e64081865b02ce23fc0dc85ff127d0156023871b019e015404f87990252105c17c8cf300420fd47c1841b01f904a63cc834518ad027e11b8055882601540818f09019d0156023871b0416033c02a807119a214bc052812907ca0f8c51a84a9013d04a602a82a900e1027e31285e1058617fc3a74055808e033c3cc84e509c6137402a90af17e2103c04f90970356511204fd0af004207ac06784151cc2028c0e8899f0e0e07bc0f580cf048604a41248a1704c10156067805503f606c4010405589c61394023865b0f32105420980cf2b82059c38387b111fe494c10080e906960c3404f80550afa008473092e30b2a07ac1ba8203049200041c7414199e6053204fd0af07ca425a023c1bd0206033c023855d0bfe027c20981410c1207ac0a9806509c650cc01f894b226e22442ef91fe82a7027c0a08413037a040c02385ff019e07ec0a991370b2a151a0a0c047037a00840a08153819e07ec08185ff0aba138c2688c490bc20f9413b41418042033c1518047037a040c2ff91370b1e033c01086b10aba24fa04fc1bd0206011c2ff855d019e027c01086b102a644dc0a0858f082e14ac1ec87210555054e2718738828317fc2c181530686424439c409f820617fc067809f056e076a04fc609020617fc2ae820b019e019426a84e309ba50cc89b90930b2a2c541a19167215a105c31786330e4210ac1d281dd0282051c37c94091c45011e3d881bd019e011c0df809f082e0e8467980211cc20fdc191854f062e54cc1af409f837a040c0df84e309aa1394023806f019e027c01090af07ca07ec64880fd0bc254cc1c6409f882206f408181bf09aa139402380cf2712027c0fd90af07ca217a0dfc339008f1ec40de8103082a147c67981bf06be31dc02395ab074506fe06781bf02e20cec20f854f834a1e822a3c93503d1147e20a80cf004201940f583a1127654cc28f432387ea0fdc191452b882e0f640c8832285470f9448741fb8bbe174c2ec85cd07c60aaa0dec0cf037a01c415183e307ca01dc05280cf0a5e33440fd803f10da31dc2ff89fc8a3f0d7c0c3451d93ca1c3a27dc03b11a913ae51f84bf20f23e72265c5970ac219ba264c76f0eee2eb2253d07313a1126e7958e3905be3d92249c45b0c751246028880704750b5e2a182d688631b6c08142d78b5a0b5c21886952b49122e0d48d4c88fb099c67b439980a60e6223cc0d11449119e26085b5220253ca232c2e31c8111461b0823a886f02bc82044359d863b2c6a88ec71d4a20cc70b43958d9e0e52219c0c10bea545499984270991106e3568782859b0b343db807688173d841988f5c88070814104807087e3112445f43998036100a0cfc55d0a62129c9dc93bb0d3d006e00d87ab13cd006e00d819f0731006e00089e70816106c50e801b07f247540d885ab0bf215743049125061a1c5405583f10e9a15c475e89f5086e3422205ca1513ce1eac205441b93ce1eac20d440b93ce28c42d585f90815106e8cf88d921a6441c0d48a312b8e59841cc440393d2100c8fe8a2e8807068c0bd87ab154628c21f9c03b16d90f7602089a487b7064c1aa8186875f1df448c43a5807e252c2ff8c88873f28644fa4385874a27b2196c357030d0bfe0008ae0857302940704273a48e4b4a0c9c32d2919060e35b86ab00e100be0178c31187612f461a417380de2ea2015c02b030605cc139819310920a141438db71225064e01580490aba1f842ea85630b8e26b467382c519ae0b6c62c81931d4109ce0158049030615743f085d50b8e24844048ddd050a0e120b9c02b0092060c2ae8563069a05ca0c1c02b009215743f082b912f200ac13982b91092060c1628cd7040a19946738df11d4109ce01582b91092060c2ae87e1040a158c42380d5019e36dc6aa805d04e60e7a0c1c02b057221240c142b9875e00ac024855d0fc208142ea85630b8e0bfc1ed82b90d420a4c245808509da029400f43db85fe0ebc015855d0fc208141ed86a105250f6e2ea85630b8e122c042884709d90bfe1d7802b0aba1f842ea85c7088e26b401585970b32) (ReplayFast.packedGroup 6 0x50a027c2cf0aa2416403b40358d16008c01880351c824f543874035aaee009e013813d1d91009e013802300ba00c45ba40278046017401887fc80473cdc0118d8f05b63dca011c02304b63dca011c2cf004600d423080271f5e41640278fbb08ea3ed442c8076809f0b3c82c964900ed009e086821908e23eec3868fb48047009c0118f111bfa47a47a982d91ee500d60288031021a01fc3e6887f006a3eec10c86930e4612447d78f110c8201244048fc1069e31a41b1403585523dca018c2cf021a093c7b980311e2201dc0998fbb0d3a1a8438692a91f6a3ebc328803503fe363c2388ec9025a39040278d8502ba1f1c41e842d0aca0adc1408338856f0cac7cb916125c2193a0ffc03105f104ce018807715e61a2c0998e41006201dc03880a51ee60b3c6c781ff048621542a88fbf10663ebc9548625146907fe0998e41009e00c47888f73049e04340fd8fb5037b0b8c3828fbe826700c4190807680633dcc018821303fe0adc7dd813304f23cdc16f82e11c8222847df41338266363c0ff803104263dcc167868b05260bc472081430aa241640de832885e3228443a888b06161c3c880853f279d04ce0ff803104263dcc13d82891e6e0b7c72088a102661c3a0ffcf7303fe363c13d8f3705b70b7c72081311d9107fe10d8187043e11e40188dfd1ee6093c167810d03fe0c0440887c905b60ec47cb42db849e0a1c13c8fbb1e6e0c1c48e41ff806237f4011821f08f2033c7b9824f059e04340ff8f97050e09e47dd8f37060e0b7c10c84911c823ebc1b090591f4a3afc4e341ff84360eac0c340319ee607fc10d82c50062061c7a982db07563e5a16dc279064507fe0ff8af31b1d07fe0ff82db1f5d07fe17882b7059e41642a881fe85b70adc7dd8f7305b604bc7208705062d0b6e15b82f103ff3dcc38788551ea60b6c0ff8e4085e30bc47b942b7856e3dca19ccf3705531c041708fbe80630b3c01891e91ea63dcc154827d06470b6479b42a99ee60434127830110221ee4018821b030e032c15282cf1f760aa46c783b106450c1e230847308863eba154cb191d9100c67b98403049e0b3c0868f1100e201dc05283071f76191419c8cf7006a009c0188faf1b1e39d409c808d0f7a04ac58c9655177a41241544339860e3eec0388077014a3dcc167899101c207fc6c780431c822154194cfaf062f20cc7df43079ee607fc1838e4083ff3dcc12782cf021a0c5c180881110020ca4788807703fe4ef47d78d8f15ca3eec350964886530c5c7b9810d049e0c0440887c906520a9416791e9043637f40c38339026204d46c78fb5056e3eec23a891d07623cdc13c8f9686733dcc086824f0602204444e8479059e271c21d8faf06721c3438281331f763efc6c784730fa10ce66fe8fb5029212fc1448bc108de3eea194c32104250c8e7cb8279078e114479b4317859e0c5c1098071008225b218bcf7311423efc15588a1054a21d444588730616440415487ab0aa64124a1e870f1f820a0413e91f127d90c2e096813511d601da167c54b059e23ec1858f7300e2090c3808317064304b4764431788ca3efa188c05315b90c2e1678076860f1c041718fbe85f32bcc03b42cf81e6002415442c984b609d479b96071f750ade380827d1f7e0aae1708f3685532d04152c02908263e920d5c1ab1f810a8e00482a483d717c4294856c83a71c2c0e984e88223014c56c4021822221f401080650d621e64385865b0dd20af462485790aee23f449f411190fa008403286b1248e28d2010c79910fa33cc5f8840f05520a8c32d86e90012494c1a581eb0f665114088802083d71e6432d82a90dd2139443e894b03d600243cc87b285531e6432d86330d5a1b2c4aa85770e9d0a8e679870710fa0aa400e898f06a207ac15142a98f32196c37484e510fa33cc2078bf108461c644a582a903d700840f5802885531e6432d82570dd10a8e103966304a611b213bcd0f1a5109862cc84ca81df1b6c0e5804101c2028c2188d0f2c762cb410286d500561a849aa808d0aa2359c077892f08aa18a212bc0090f65092e437832c84930c6c778424390aa1c3a11bc2090a16042422d801284171e448c542038cfe519a100c1f701e607f20fdc027189507be2c98c9a83cf370402987f117b5076e1b284228367005448480e30eea06cc2f0416f819e05bc12241cf8aa2125c0a18049002506f64508e62837306e46ca8fc308e63f1a0dcc1b91b2611d47e241b988e20b220dbc285130d06ae7bb82c11c0106463a087470845055e0388213130a22e4331815383ce55fc393830a8283092c6fd411187ea0f9a014c7ad0282033c0888029014a25042c591e8828304440148141019d00a608880cf0a92040c27184dd09663a947928e7f1d323b0c59680291aa209ec5ef40299d8a23345ef84710052093c13e8ec70c8619ac1f48ecb09e640e2088c0cf1b72033c6478c9102a604a439c865f02061afc0e9815703221ec438581ab0bfe05bc03780ab022206942108a4083570f7c27484170092095a0c8c0cf0f3a262a0abc0cf112e04a20a9c0cf02520f5c08141299d92128475240fd8fc2150482b407d80b20a4a02ac70700fa033c023810300aa1b8c272943309c63f2407e8413060d03f640f806e80fb1eb403e8413019e011c094810309be03f41a080550e0e054c2b083150e42))))) (q (q (q (ReplayFast.packedGroup 6 0x2f042398d77027a04a2014c0770966130c01480b700d5027e00d80010ce501f60a488c50a3901be28a80d70f560024109934913821ba45109059128e50f46a0805300c7006c21c87310879015600d8cb8808f180417e4045846a25d201fc205041204ca010cf9b1f3e131451f401b83ba006c0104029898a0b047b640218206018c010802923d2006e3d684b30172006a014c03f019e00a41e18156805300fc010801b005204b409d80450e1e09f44d84045819e00840ff81dd07ce1eb467d83c30e02054a01fc1ff00aa0112010c1dd0052006c01080770276033c2978071007e02940ff80e9019e0f0c02391bd16fa0d5443684e7279606cca994021819e0f0c02383db0042092a01fc1dd03fe061c014801b019e0f0c02391bd16fa090c437819300ee05c42bc920510f5006e067801b0786011c1ed824b004201dc01f83d4808b07741f3401b83fe033c00d87ad03ba01143318cfb045e001403781b111e101be3d881f50051011600d87b100fa07741e181ff040a033c022806f0b9646f406c816e80df1ec400d807d03ba07fc01480cf109201bc108913707ce25940fa8595140207a203ec0cf1366027a037c3c30f62006c0678045045e197c31386250f5a01bc0b7821304e628d2037c6590cbe033c5888152808b0104022816f06b1006e0ee81ff019e006c58883e700de1e3c3e780410446081406c8533019e0f9c02a83c30d2e054a037c01b0082033c49090e5128a2c444a0963b2afe1ed447b83ad00dd006e3d8801a80d70b6c7da401b80c61bf400d8fa680c70a04014401b83fe05bc1f3809f019e006c2ef8a010782105c71e82e315f9006e04f83c1082e05bc0ff83e70f1e08843d68205019e4e4c1f58eef034206d431d81a710363bd400d829300c601ac0fa8337018e30540df406ba60207d200dc27d019e027c1e081ff02de0fac0da83e710363bd48de85d90ba624fc10287ad0446105c9c98eef044218ec0d3889503422df43c7807d0e1a1a8400d84ed088606940cb896500d60cdc07281bf173a27620dfc4f9055106963d681a5051a37d20d3c7bd03e901f611b845b0e1a579c0e6807c82df1eb404f834103fe015410983e507c6033c77a82cb061a05bc20e81a7037e24242f085ff00020a9436183a7172906fe0b781a7013e10740ff805504260f941f1802903ea033c1658213121217842ff83370d860a920d3c09f068207fc02a80cf1dea0774014830d055200040fa80b9018e37d20b7c0cf013e0d0402a8213068e07fc1868315040a0bd42128849009219943f08445124a1adc27881fb034e05bc0df41a7813e0d24155416f80de033c0b181ea813f1eb40e9816f00de033c49087572aa20bbc04f824482df033c3d6818703a601bc490816f019e0a941e1875304c105be46888d5111e00142638753019e05bc0d341d3883e074c15282c9019e0f0c77a87cf064e061c0d5833d04520b0473242c983a6033c1e18ef5054a0b240c38261065e21f473282c11b65074e3d680cf124207fc08188d10bfe160c67d81dd03a60f9a17ac0cf00de411412242f18582008a114c2290355006e00d82db85ea37e2167c761056f37ec1608f7083ff033c0ff82b703ba226a15bc0cf12720ada164cde705823d7215bc02903fe077414042ab819e24540d542a9874e2e82140c0cf054a2bf41608df484c33bd40d5840b06620b046f341ff819e07fc19583c300aa090c87282608487064c010886e83ff10c40ff86fd04860986067889703ba274c0674243808242bc08184b3019e02e4448873e83ff01541e180cf065a00841ed41fb8c6251d20eec413005106f60008bc682bb014c0008bd482671b6c7798132826b11742d480670d1104ce37380708233081c11f87a8822309842f040d78f620e62026c6290f6500d601a83411dea089c1df403580a60e1417f4023806a008c152839880370a947648035004607e4029801a806b00d47df8705009901fe02080d7114201c2026cf731f6a047c6fe81191c8204846c78ec910823e9201acf73055601fc6c78f73006a04547208ec9004604d47d24035854a00d401181111ee60134099827d055504ce7b981331f4a3b2403f80230526119409acb51169e084a099cf73009a04cc13c82aa826700d401182a50223014c4fa407f9ee601fc16e8f5280ff044403f8f3682230134011896a80ff0bac7d288791c8100d601a824f00fe363c1648f7280ff0134011824f007650fa026c04d1ee501a605581dd07be1d42028c9091649013e0218890809b01dc01a82ab1f4a2d4476440359c820b8c7b9403191720b12013c7310bde4f4a011c027009a008c0188ae9079d009e01a8faf004e363c3868fbb0e0a3dcc7df88331c8204d4764404d806a3ebc0138d8f0046018c720804d0e1a3eec38283171ee50136013802300c6050c7b98fb51c8201a401a8d8f0062013406780510e023efc45984f5009e0c42028cd8f1f5e3ed42388fbb093209d4088404d804e008c0318143059e258201ac051004600c401a807f079d00d601380511ee600d401182cf021a0134031806900ce39040de8d8f1f763dcc13a8d131f6a04cc7888071048607ea099d0590fc207bc842407f90b200d2028c02300622ba47b987011f7e008c0318464809f09c41338f971e22257416282e91ea500d601380230062013c01a8fbb2c0e) (ReplayFast.packedGroup 6 0x47c9de87ed0e76042208fc53b061e01be095813718f900e607085911839009e0378039058e00ec37e86d9004e14ec004811f25ae0244949845b0a21047e00485f90b56047c1b78c54823f006c0ba853b209207cc992803b0f2216ac2fc80d723a20bdc02c888d1d2a086c62e93f11bd6047c7b04097843634ba049c01b007631f402c809304364fb43a9826e80731bf403786d90396009c06b853b0012014c01c904918fa4b5c02c8d2f006636bc35f9275004a06541cb8d2b039900e6032805302ea1bf403786d90d9a072c01380d700da1afc29d80090c3618640e48039007a41ec5268d2f006606541cb809704fe0ef40128063039a109c25b41cd803607c45e84063803600cc292806324d22e120e4c53b0392016458191912076004c36e85db1dde34ba0e4c53b23a21444043c45b012101be29d806f0dfa1eac30d861902ea021c1209348810f05d429d80090c0a197c01d84fb036e0a8c37483bb0d5e288442690630a1e0dbc22d81d1054e0722037c53b0dfa31f4037865f126a0192037c53b0dfa009c06b87ab00124124153826f0dd21ac40328141036e01bc3b08f92804f006c29d80090a7a1bf43d580270cbe021c3748987036e0a8c3578a21278a143c4a38131054e35040e380530f5d021e013865f02ea1bf43668053003600ec3d5853d0a76181404381c70262186ca4c83b30a22143c61484230b4a168c2cb84af05522c241fe821b050a0e4c0c390e104c1021e29e853b0012182c145821b017a021c824832502624742043c01b1b8229f42f992d715020ed43d794d10065009e00d81750f561bf429e86bf0a76002403280530d62090436c8087026241240e3840525ae2a041da8026810f006c03281750f5614f429d81cd29320ecc288850f0c3618640198423089202c484382a9010e41ec05e8cdd004a094c3488557072e07c412b88be8553006c29d850f0bba176c288845b0b2e11242d185a5001218140848b09031e0c7c1ff815902b60aa40c390e1085e3702154c01b2a0e009425a811710ce54949da825782f63702120c6b1146a24d400280150211080600482c70dd218140e585fd131507f600d80250cda370439885ef03631dbc834927881c705ec930407d80360e62026c01b009a1b6c12b404d803601342ef800900fa2a5c03b854312421994024844523961eca03ec04d0ba617642e68009019e01c4071801b00f9069642a807081c706c407140cf80362124490804d09b6010c2ef85dd0012033c0d28857040215220d2c01b00121c3c3d98925239629a2067c0a3158d01f60fb814c809b006c00489c30036013400482a9051a343c03e84d7099e1784109801b136a1eca03ec01b0552013400480cf01e607dc03e40cf8036013400480cf03f204a2067c01b009a2a7415489211a1e0a340248205019e00240fe8aaf12560b0c3d491cb069e21f41a484ab0d2e415c4098791003e021412081a503de0e420fec01b04ad069600d81fd034a3ada154c04d00ed033e0268849019e136403b40cf909201340678c4900ee0af483940cf909201340328a9d0012033c44b4281840e519436788ca809b013427084e317de0a04154877500e10aa600d84e3009a13845f78281001203cc3d9877d075e0a961fe889a809b0a9458882a510921994102828100120aa400d869700990aa600d82a51092248414084e300121ecc3be879302a60ef41fd889a854b138c02183d48503138c140852f051b157401590568503006c26984e11a1e1782139cecd1cfe0cfc726426180360c120aec01b02b9092e00d857e8167007c31d86d1053a02ca122c21b077a0d7a121c25f017908a65338211893200ca0ffc01b00a62e9a0fdc6cf07fd07d610d80bc83d7050c9e7806483d306a44d741e583620fe489041dd84a602f20e9c01b038d0736a118076837f1c2c53341a58036014c0d241bd80460b3c77a41a7a7ce3f3c33e8659084506961d389ec8343006c0f2415d80021f6a0abc01b02b9036682c8a66818b006c1fd403380a6006c0198d5b01b2055c53d80c5139a2f12062c01b0189055e00d815724b62f22019c01b00662f14062c0d90f56437c5e44033803600cc0ab8bc901b2182c1368b550ede068453d810d023a1e8c00d80d90b5617e446d91072af2571c5c180c5174500ce00d81571792036401980090c722f020d0c01b0346161c5e481578f56036600d815701b247f46b94193a71618ea0abc01b00a62f1a019c01b006504ce00d81fc817b014c00d80bd05fe29244ea81c5173a039c4fa40bd8036014c05e8adf02c61eaca928ae2817b006c029819315ba14ec30587ab15c609b455a876f026611b482481f30342055c00d813308da014c4fa87ab15c61dbc305826d156a064c56e853b209207cc0d08097017a362a0d0c1a103120bda0d0c01b15820f2c46741938036014c0048adb026627d43d5863915c505be0b1843282af006c004839e82671eac004801b00a62b6c0ab81330036014c56f8ae30ede345c6a9853d15ba05bc0d48acd2c6e33fc8f0416f8aae17dc59088672079055e2a990490267006c0298ae30ede07b49138a48820711cc6fd40e9806e00ec03b40d9803606f2067c01b0efa1eca063c01b0f6502e600d8a7121fa2e2a05bd3990912052203ec07700fa084a014c053003600a4160870d1ee201dc2a890591eda)) (q (ReplayFast.packedGroup 6 0xbfe00d833485fb006c20242f9803612d217bc01b0f7d0bd600d83b485df006c3d742e3803615ba16dc01b17e500b600d802c859f006c9f642c98036343a0fcc01b03f10b0e00d89068557006c48142a9803626aa153c01b13750a9600d89b68547006c48241f7803607da0f9c01b03e50a6600d83c6850f006c5c6427f80362f2a137c01b16ad098600d8b8484af006c5e7424180362f4a11bc01b14fd08ae00d8b868443006c5ea420d80362f620fdc01b17b9075600d8bda839f006c5e841c780362e920d9c01b0799069e00d8b5c832b006c1fe419380362a0a0b3c01b14dd059600d8a748297006c53140df80360f2a061c01b07fd018e00d8bac80b7001c013853b0e1e1bd400282050296087c10e805b0a1a124c36e405b803605940028007004e14ec38786f7040a052c0618561043e14cc10e821b0dea1eac00486050bba12bc281806300a6215c0b3875327da0d941ff83eb031e0c7c38f805b0b52186c85f826f01ad016e00d805b00ce037a0b3c01b040a31ac38b8167205e07ec5be41658036052c00393fd011a07cc9eb414b8036001c013853b0e1e1bdc37a8005040a00240a584530b5e45cc24a87e10cca20242118c13062a0ffc5be414b800e009c29d870f000a052c00d87ab02ca1bdc37a82050a7618140b08949044e52c429984230baa177418a806316fa215c1ff81450ffe186c5804165803614ec4e486f70dea08140a1885702c2089c299842317fe09fc2ee94b0829700cc003814b02ca1a4405e416581ae00cc03d80bc8297009c004803b2bf2036c048c00d042501ee03d87588017006c102822f0456189449f8bff0bba064a002c0070a76009c00486050e1e1eac37a86f70016084c4ca82ad210e22a42cb845b08a6001405785e1288a51b4635814b0a7614f406b80910249052e01382130a7600340a18095043605ba005c01b004e0024456800b2c7614f4152400b8036001c004800b012600cc82c80bd0d22052c338853d026e0ff4769414b8a76299a049c04127fa4f5c7fe813701b5002e00380090fc6002c2d793fd25ae02347fe94ee8017001c013853b0e1e22b437b8009006641645338ed91361001e29d8009000e002c04984af0296035c0ca828902ca04920cac6590d46266c33d85108297006c0058093095a17742ed8009000e416401986590a76081429e83b30d460a240a191e90846018c1fe8e5911d9024e29d94ce80171c0400d80070a76002c06b814b032a014c05581a70f56412430f8591109a28d4aea800d1a5e440410d809319fe0f2c29c41a7832a002c003853b0c0a003469781d101fe07640d385db1212421c1128eef0a4d069e32c93bb0a161a8c2cb8581043506560a580270425052e0058009021f010459f400b8036001c345853b001214f43d5800b025a41240e382ed00a61ebc54083b50bea4a6a02bc04101c1002e00d80270a761eac07c853d040a001c0a580090cb21814109810f1662052430d81610d2e0a1c0b78ed518d6002c00980570e2e51040b3863d05323134aea416f8036061c0f3873d0049058600d818700120c9448f81e7004a05846c1410f803603d407c8205029619640b7922d0d464f9c4b793bb2baa08942ed85dd0026043c1898827189905be4d08221059624240d98236800f196429d8205004e002451086950ee21a8422985af27ae1c0428585110bba12bc0b782131212421c0ca813101f2073c29a8007021e0c7c837855510110656380853b08a6142c0138009144208143b893d70a2212bc0b78213210e0034697831502d505be020812d01b5052e13e81a6804f1c1c013411d840e08140e440d98a4a05ba031c01b07de0fb418d83fe804f002429d802727fa00cc06c8062821f006ca3c800704623c1c1a08e550999018e69780270392095c2e486050baa065403285db0f6e12bc004853b27fa090451a80530f561bf401986bf00c61164288868503aa314414a8397021e16aca6980250296109c0e6410f8a761164288861f021e3bbc08e41d58a76116428885db0baa0794186800d16fa052430d810e8393224c14880bc823b14ec22c85110c0a16a409a81d50319043e00d845903b20ffc3ae8be9070e1a22031c2570b9218142ea819500ca176c3db84af001214ec01393fd048228d40ba87ab0dfa1f1418a8b7d0392187c106814301ae047408794d300c6052a106c01b0419072629d85910c3614440e482912b0e2be2031c01b0b9214ec302861f00c608360ec82610eb60ffa031c01b00ca014c9fe80330a7600240a1851101ae003422d91d5004a018c1268427041a0a4456d426180361754282826103b216a405e83ff070e0a4212bc53b004e4ff4019800901b2095a13fc31513e5095e37e853b0a1e142c2cb85a50b224eec3d580270c0a182c13080bd05220a5421f83bd0515052e02993fd006614ec12b814a84c3093c8368892829737346cd8d3d1af636646b186910d1e052a12bc05327fa00cc29d8c3d04ae0984348868f08ea3df47018f17023633da130c01b0a764ff40198053187a095c7028f191efe3f4408d826705c2035c05e8f3d0a7a0a5464a81b884af11c42398f811c0e3c6c08d865108f9090601986b101b201920e4c6c90179065629d802727fa00cc4108a66823f047c453831d1ef1047e3a9835102ce0562013c53b0012009c01b86fd00de) (q (ReplayFast.packedGroup 6 0x23439283270115016e0748077026227c40088a4f012a0c7c142831109d6126a017c28d005d015e002800900a609fc01cc1d705d9009e00686b70dd6154c10480050012181437e800701d2272c0a280f7002618d405584c10ac60ea430b8822801b1bac10480a5006e04ac09b8ff50416001e2a990490f56074c54083150ede070493c4005801214ec0138005000e003406b805300ee04ac03781370dd61eac01c850d0b92015a01cd0490a7a114c01982fd03a60bb454082ef00723382006c00d006604340038005004e14ec00480770b5e114caf88834801b001c002802700121184086962900ed001e048803300b6014c0028027001200943d58077016a001c345800d01ae14f404b8315039e0c4c0d188c2801b009404b8092800f01ec29d800700ce164437b89950f56165437580050012072430b861b00ae0034233918a812f3484398808680cf01ec033850908b6165c2d185a50dea1bac02d8053000a009c30282470f561c040e4881711964754ac38295030e0b3c1cb809b03cd019e013800500ee01ec29d800712b6036c068853d012e1bdc4ca87ab053a1bd402d82090c0a1c040e4806701ea1d4c33381da81eb1c04ac3830d0ab617545be83890501019e06185b5049a143403385d516fa080c2d440db804e001403b807b0dee002469783c50e02072412695870ff9025e048805b00120322048c05b000a009c29d800908a616bc29a90ef008601da03dc05b000e0824002853b001201ec697800d012e1eac04880331442114c2d7853521f647449eb869b0ee257549a08d1f049205aa048c7ab00b614ec029807b004a035c0138009012103663be87c0812f01ec06b805b00a6009c29d80090b9217f4b298033004a0246048809381b2073a048c02524f620b2043c163233101ee03d861900f61724b2985fd0bc614f402d8053004e00240e9815105ea0bbc11c929a80f7009c9d6868b0a7a016c02980090f5601ec9eb81d305fa009417a82ef1a424a6a03dc0270f5614ec003800500f6242403b80d1016a4eb434585dd0a7a016c1048009025a009428881090b4a1124043903f02b2056ca9283151c120d6a043c39b072e155c8f088bf02f60c5203dc50b0a1e164430f812d00ed016e00280270a76002482485ab00b614d487d870123a201dc0968b4a80b7001401380770a7617e43d585ab2092001c1048009014a4e8c488819b1fa614f402d8701021205a40c390e100f5016e29d85f90012001c05289111fa614f42d593a30f5615741048005004e181438781c90dd63fd402d83df2716156c2ac8295030e184c1cb876d01161ccc03dc42f0629016e0528ff5001214ec82489111fa614f40cd83b30b5617e49d180e10bb6140c02d8ebd00f61d143a683be80f716ac2fc93a32122184c0a780c3071240ba02dc5030bb602947fa800912223f4c29e85ab0bf24e8c1048005088636843138035030e184c18085e8806b16ac2ae86050f16019c817940b06f247c2003c005004e01c2002c05b000e001429d86190292001430c805b006a00cc003853b0b924eec01380d71a5e04a410d8227017a1a8c348807a80b7001c00285cd0b92009c29d805b0a1a169430c81e104260514006405b800e14ec013805900b60a24005809680b700ec04a8035801200142fc87e10b9214ec22985af2ca61c0424a4007801200142fc87e10b92001c8b993bd0a69001e004853b000a17242fe8033000e4ef428786eb006a14f409b81d305da0c541698150806b14ec00285c90012010400393bd010e1432003c033000a002402085fd0bc6182c003853d006a25b409681d305da0c540a884270e624a6c145869103e900d6003853b000a18640a340078012010406d80a10a76001406b8619187d0016004800500b6043c00380270a761c3c02d8005004e024407f82130012001428386f70dea00d430284c1012634ba048c0270121016e01a8005000e14ec10280270012181429e80f9275a1eac37586f50dee141c02b8131025a4ff410984c10126058410f821d00b5024e1028227044a016e31d86f080af14f482493d703a600cc176831505a62a0201cd10924f100d60028009006a03d402b8005000e009c29d800a806b001400380270a7600241ee800b8e1e22841094005806a002c187800b01ae00d400380270a761c3c00282050c0a084c09282cb12b624241ef803b0b4a116c289800c8017002c01a8007004e14ec38786f50f56001410280090a7a00e41098143028a28d4484808d0c3606d436e9059032e088c0b74039939200e49fe805a807304dc01c861e80b741645338032801700d400380270a761c3c00280090c0a212402d853d1392097c42b8093017e00cc00585db0a1a164430f813714cd097e37a80270a76084c0a1895b146a114c4ce405b806a001c013853b0e1e1bd406b805b042604944ad8a3508a657e202dc30f006b001c013853b0e1e0014004805b0a7a475406b8097017a037c1938ca90226097c04986708037006c01a4277803609da196c01b09910cae00d848a83cf006c0f3425980360962194c01b13d90c9e00d8cfe864b006c30743238036237a176c01b05d90c8600d8e14863f006c266431b803638a218bc01b1b95071600d81c4862b006c6e04313803632ca188c01b18b90c2e00d8c6e860f006c76b430580360eda180c01b1929) (ReplayFast.packedGroup 6 0xb400a80dd09b6150c0198087011335dc04d8f70810f0374016801509b6150c01980870e0a0b8404440dd805a005438280dd01fa3c8479c82dd1e3903f607e82d905c23d52016c0150e161c1428a8077023a01f446980f5023e04ac75293f7005a3daa095c11b05c237fa08fcd7705c2364208ec10d0a96154482c8033010e022408e82e11aed04761708f7104323db207ccd77058234ea07acd6b1e42046c6e84069826604a200ac01500d203d40a4814301f2043c18389d2821f050c49a800a81f308a400a806901ea03e40a1814902ea02f41488665009241643f08d790b5a4254150810f0e1e084c05584c1160e063a087c0150396031a07ecf4105ce3dd207cc04d11f603cc0fb814881eb08a407a804d01a903d6018829123d226c40188291025a47a47528e8f05b23a62034c22900fa285c12a804301420724102806920b21f846bc85ad2bca2112034c22904aa285c050815f004612cc02682c500d203d47b88f211ede1aa47a040f582423ccc16c8f4e80d335dc6b582d91ae100561148009002a41640e44015801208a407a81c900d2005409691e9136103de1a7872a802b08a407a81c900d218640f680090fc2199405e811d0b5e127422b8597212a1eac0028605028603dc109810b002a02a405689d10bc2418c10d8533288a140207bc005184503d6114807d142e09540048b4a81c735ac6c882eb1a91024e09f8a0d00f900c6049812d026e02f407180f5006222da07ac0e30082024c09b813b1e0e03dc1148849101203541a680f520b103de0718093025a00c601887010e7d03d63f091631132031a071c0bd012604dc07b8bf5025a03d412888a301c61c0433e8c5b1822008c09d8c6106f6361c1338f0d1c4a32c4789848310ca3c2a07bc093025a02f409b80f504a2228c07187010cfa316c011813b19d2339c7b78d771c5a3dd44328f6d2bde120c246882e81eb2cb438388a281c7038c07a826b1aed03d613882651ac1038e6bf8f0104ce3d82049c0bd1d4a038c59687070125038e75280bd01c6354409c80f50e1e3b1c12e8a511d1d03d60718d51017a1c0476580f500623194afa40f58256179470b40e39d4a02f4036827504b63b1c747867d0e1a41b40a340db83a62a0206bc2b900e102de0958bbd006e182406586d10f220b44580409b88e63db204bcbf1081e1e547ec40939cfe09a476340919f223e4c2378f9481171c1c0df40899b223ec42398fbc810f35ac79884731e6901be5de847a80d3412407e40678bae1d4202fc06518920af44c5405b81be086c14c40598aba00dcb1a838a805f014c11b40279e9a3d3c238846f1ae23d44462870700e10086a16851912522212008c29905250036006805f0b2e1644036800500121eac008813703da18640298681004e1afc358870700b2188c22a8687040239e4017828f072e008438892531d7900860028020805f00cc03680bd21421a4401740598022186409b87ab001a16440028681004e1c1c35f806d03da014c02f85970b46169430291b308be023405e88cb1886094c1cb81b30e22008601281fd03e20152008c553001a164430f85cd0b9641243d5805f0b4a01b4002802122220a6c07280110066117c2b3862d0cf61c3c15686bf2c6e01a2008c05f0b2e168c2d285910412121c046808908aa02f40098ee50e1e1ac440d8c430f8a1b6408f85c4801b08240048011132204ac09b800d01061b445de8020801b154c0088137001a33cc387812b006e0294104802104162ef415687bd27cd00860e9800500b500462a9806d000a002400887ab2092008435f87071b5e05140728059015640ec085963700ce00cc034c025000a00240298069129e09841d381cc80d309fc18b822b074e477a033c5af0929008600680110aa641243d58005001212c4302814500ee03a43878059015602dc1448b3100261a2c0858563035a4e244cc832500d2056c2e585e300420b54029802523321cc417f831715ee073a010c55300120c9c0298021004a360c0e7405b800e014c1854011801a00243d5861b0c32009c358870700b61004008402780da07b40298553000a002403b870f16621a2c9cc8927004e00942f6808705de1cc4048405b80da07b43d580530c32186c00280090c0a1afc38386d90022019c0468083017a016c392916302b601bc045831524f20ee487388da8117022c048c1d7062d022e17c892324f101be2ae82c704120c2c02a876f0e66061c2ac829d059a0cac7f6841b0e3a05dc594405b80b601ba033c7ab03da00140048c6b0e4a019c037c06f062e01ee0eb831480df0be40d84067800a002402dc05505f250e2008c6bf00da07b402980050012009c0128daf03fa17b400880550ede00cc3988544805f0014029802503fa00bc3988054805f00240028027004a07f42f693ef00a900862758020804f0f84176805301c6073a006c02703da003435b8553000a002425886050df218bc02d82ad015e1bf43d5861900ae01dc346802f0bc1016e00286b70df2188c4e5802703da00342a980090962181437e861b0c3201dc0748057005e16a4580805b07be005414e818d055e08ca02dc605004e18642a9800d0dfa01dc37581ed00ae00bc00280090962082407486b71396186c580863b0bc21db42d487ab0df219dc5678131146a1b3c9a380b302aa016c3f0905922c6)))) (q (q (ReplayFast.packedGroup 6 0x84a031c46f00c5013e01f804d2a1900fe0148037826e0052014c0290a9200a4043803723d2053201bc54b006e00a4043802d0046242406784e6806f1524014c6db010e00a401b80e103be025c32f8b2d011a231402793c50592028c053896112ce212c01f80230f2a1e647ec82770b3654cc03788bb01b5025e0118096807f00fc4b14029810e00a441087070e1608a2014c0870052021c0778f2c810f04a401182c91b72323c4c5407b811a261a014c0a51035009e01189b50f3d008e3ce86010c06009c3f0802300f6021c0148033011611bc04acdf705e23db2045cf7105e237ea014c023004e1e7403d80150052172404381290262145404689870c46189491d8888810f1e743018027002a00a48f481370a9101ee013806b918a0052014c79d0c0617f4b1d8068804f1e740164023804e1e74301806b016a0b8c014802280d71e7401380b500d5009e301807b004e58ea03dc6010c061e7403b87e11bee17f430080870f3a01ac2a880530c06057417a807b03a5021e03e879d00d61e743cd81ab0e1a01dc6ec82fb017a005414281bc804f1e7401389910029009e2de802680f71e74031c06b027a021a02ac053011607ec002831700f6014c04581fb0012073c04a89cd03aa001418b81632c6200cc02a87a711b2236c80a915919aa10949aa80bd2b260a1cb1b8063065a07a204ac07d00a6022c0fd8009039e00141ce83168117182c0634031a0b2110c94f80308113384c61f8e970e0a0ba4758404f850a2cb2021c05302cd003e0218701005a01dc06a804327324ef409c8071014a2c6420181c5001e4e6c3de828300662ef417683211446148c70e82df1d25003e03b8139038a00b406a804327321a2c03880a51632100c164800f0e4a19540278083245a031c3c991cb0b62033405b8c991942327425e82ec809f02f40e2807701aa4ef409c8071014a2c6406884030da202545de902905da0c840178a230a3250b4742888704ca1d92007c1c50d1603549de81391632034400786d1012a2ef41cd902905da0c8401783970bce1464768400f838a01b40078083021200cc063884f0cd20bb4190802f0bce1832021c077005a03549de813900e2029458c80d108061c3c027804280ff0a3c0ee404f8f22082c31b404380ee04e40e2870f030600b406a93bd00e2029458c80431d0a387476d8eab05be09a474980bd00ba3fd425d85710232031a021c321005a01dc06a82ed030601c405284030a461464019802f076645cc06385c90f520412018c625048d00b603b80710062286c052802d133d00c60368014805b04dc0a6401b8372084200ac01b002a00b402184e310421974223855d0b5a258c07080a3014e00c42ce845501ba24bc69480fc8063006c00a802d09c658ec41084470b5a10a4018404180a60882016c02d002a022c0198551008100b600a802d00831c1c114402d802a0ccc00d40158132005400d807f00820f4c044804f0065005601680150036136cb1d4099802a0bcc03e4041803601fc0208015162222444d8407f802a286c03e804f00f200ca027c01b005a00542a1963a805b005403e801b142e00b4b1d889100fe14b440e402d8036005403e8a17014200cc0168941042d00b600a802d00fa006c50b80a10242250450d402d80fa285c00d804f11d9009e0118f6f042e0ad48f48f4e802b0054026801b00624d540134015810e006c01680150e1e1a8401840158036069401680870036010401580990fc22124332942f0b5a093c35082c9002a1c3c84a827910aa026c16480e101461be40638d670d69026e20187ab0bf203847ec81530d6614cca22409984524d5445c40878a961544016c01b004e010c82c80d6804f00cc00d80310046009c2a5822911da1c0415f808700460afc01980e308e23edc10b827d05c23cca013c033003600c4011802d0e1a1c0447682bf056a009c04c809b01c73ec4785827d05c23cc204dc01b08e247a410b4099857e021e6b0827d01c604b46a8402d803608a4097813b0e0a10d200dc02d010e008c07c8099003600cc04d950d00521c340818df68137006c0198099010e008c07c806b11da11c41608df68037021c03b8099023608a432c802d0426050c02886a11e7e0524116822f042602ac03b8a351116340c31981ed03a20764323801b140101464508050813300b404c85510132021c03b8849005a050c350800a8133021c03b804d20b1021e04380650132047468d811d0066021c08781410112026c23980f4823b026408dc5510059043e384809881eb34ec1598d70813737dc1598f4c81331c1c0168143010e019432f83bb185a05d411480491242026c82c87e103de16b484a809901ba03d444c863d0ab202b413b40f5810e019432f809b04521f8482c85ad077630b4016814303de026487d81490dd203d483180fd8bf2031a07ac0a903a2042a06ec5cb0d5a18a4200409b809a08a2043c087005a1c2c0874087805a24d43848142805b01f404d8213010e01f446982550a6220dc016408781ba01dc109802300fa021c46982550e1a00b415b88370a6e03f2016c0f50046021c12a870d005a098c15b40fd806641640448473023637da06ec07d01371c2c12a408784aa03e43858022802b005401680870aa2152c018829120b204ec04d4087810e072204dc0331aa23b1c2398ec2810f) (q (ReplayFast.packedGroup 6 0x18242ce81f7093a31fc64f8bfb0476072c382880b1946329443f863e80271eac011800b00b61f8402486651ace03dc40482791bba41642d6828d040a003c01395650e8200a4314847f006e004c15093df28ba30dc1bb855100fa04cc4794013801e0814024828d0fc241643328d67004603dc6ee800b00b61eac0148629004e55940c8874108fe16b4212801708a6120400980b51fb2007400f81c500560c84176802f0bce0082015c1ad0d6a1c3a009c213005610dc35d8013013a204c08540178b5a127401f855100fa048c0998a0d002e204c62740378b4a062c01d40298fc201243328d67004e559401180f71012377482c85ad051a0814007845525321ca4a6b82590d9e062c0c280290126005c28380a9056100a602486651ace0a343c98fd8804f1f8402486651ace008c07b90590b5a0a34102800b11621ed4401802729ae18a418e847f0f3d008e82c802300521a845534029809219946b3802900160db2014d059004608143bd87790ee1008e10286650fc201246b390590b5a0a340078023154e1d2c3cc8793052600a484a849d03de0a840c8859d006e3f64422870f0b3a169435a863b217206b416d849e806f41f41094029801e008c55382930f261e643f0874b040a19940248d6720b216b4146800b090200a43828037062208fc11e8191007616a491585cf0d7a1544162883700fa34b4506403b8b421b3c0c281891fb2096400b40378f2616b43d585510266322c01b402985261a140148190806f01f409981230a7100a6149859f0f261e643d585ad144215440998123012620dc1094023840a19940248d67001e008c014879f0c521a14149824280471f8402486651ace4164146800f0016072c011402b824a050c03e4023aaca08142d6800b0f3e17443148455212a42140a78023058a1eac2a8807d2cba009c099821b017a02246a8811504ea09c471d402388aa42142d69095004618740498061002d008e2d690950aa21c1409a8133002f084c0098092801f4e6401e800b004600a4007801720de1104313866102e200ac0b880710fee034a015c02b006e2c6403b4037811a00ea015d375038600ac0998273030d00ae42786050bfa0f447fd8066802f003c0119399002e00ac01b8137007702f40d98e7c806f008c01480768057005c05e800f00464e64922805d0366094a00bc029004600f4005801700e5007609187ed0f26140200bc601001e00740148023007a002c04680810886368421d86d10c4e3fec09b818707363ad40768272801f00a4011803d00160b2400b84431b4248843158075109e1574300877d005600dc03889a1010202943c5800e806f58a45c78751038500ae01e84430c4a26741568070802f0b240148023007a002c2478485002e171c30085fd1ace1d2401b802b01be00fc1ae9215001e023a00bc029004600f4005801720de00ec027802b01bd013e01e80230052123c242801720de00ec3a4879f0bae0b241de803f06ba013c90a9244809f01dc09b9031001d00fe1b9837080771d2401bc1bb06ad005e24782c90052008c9cc855d0af6472c3a5877d0ef2005c09393cb254618a4a6b838300fd005e01491cb185e15ec2ae848f0592008c01e800b0056005c041807104121b4403b4017807a002c00b838b01be1d74314402b811a01ca014c00b0395008e00581cb0045009e2279564804741643f08665040a00f40058023004e02340418231185e1b42013c02320b200f43328d670fc2009c01487931a5a16b40914029a0b2009c3f080230b5a00f43328d670f263244091402780464164242803d0cca359c9e187e1040a4e64005879f2aca174431480270b5a421402c814f04361402011d0590fc216b401e86651ace4f0c14682052732084c011808d154e08c43cf8ffb01ee30bc3148101028a00a43d5870f03ee209439480c5033100a61dc80bc80474164242803d0cca359c9e187e1051a4e640118a5f154e0214014874b0762061a014c07d0426044c08080d9042602ac3878cc31c9e06b490e40238b5a0814005879f2aca1744314802302da053c59480278cfe1c3a011c07d01ee086ca1f838b02261d74193400b804e008c00587ab00d1008e01180a5002a002c4cf4023802a009c074800b004601c405f88c5059258ec56380cf0956255c7ec95f90f260a140a940278052009c44b4029806e002c0144027806e002c01380298f5600fa013c01500520b2432f803b045e09ec3be802b006e05d4011881b015e009a015c037002a008c015404d8f2a2a7201fc1331b7100a636d80230052017a01bc6db005358ec005c00b0e0e00a2015c8c500bd00a601480370056008c02f800a8057002c32f803f00f61eac01f802b001605d401480230f2a1b6c2a883f30932050c46a87e1059201bc61785ad0bc202b4422403f80161c2c019804f00161e6432f803f1a8200540db804d0ec20242026c00b009a39e201fc00b0f2a05d401480230f5600fc4f1404f8f56008c014800b02ea1e540a0803f0e16278a01fcc29059207dc40d81af004f197c35880b10dfa0442005c03f00ee009c3318063009e154400583f302860234117404f8f5600fc03b88c5004e008c0318793009e084c1658029059201ac0a1805109621784037c1d103ed01ae2a88063807e01dc02780290066416404a806300d6022a013c03f004e) (ReplayFast.packedGroup 6 0x465480a886111ea13f436f8033018e014c301879f05ae1c9481e820c8027004c0038019002201f4000800d07f20c8c3bb839d013e03ac379962111ba218427e803311b2465447a9015031204cc2a186df00a600040f085dd0029004e008807d01d6001c0fc80130e0a387429081d70641006600c801100fa03ac71e40198032001c029801109e6041c3798001001a01f407581e32202177419187772c420e7446c88dd013e465480a886111ea13f436f80330a86005630a80150949006600880070265005e008807d01d6001c279800d0bbe005c00c81070266078a00cc1a103f2386200bc01709e61acc37c86830bb617442eb85cb002201f40758007003207e4083819507be242a00cc01709e61acc37c862f0dd6176c3b6801100fa03ac003800d00a600041fc93c1073a1e0c46c88dd013e002c80a886109fa00cc30a801512ad005e00b86f31f4d005e00880170de601f407584f32cbe390a00bc5db0eda004403e80eb000e13cc00680530026041c00091010de64f041ce832311b2237404f9195202a218447a84fd0dbe00cc2a1861500320056106842519a9004e008807d01d64d9a008c0130bd6004427b80328027001c0298013000e014c006801504ae005c079805504da23ec3b78187003e191c463880f0645005600386f3002200cc006960f161e0c8c43088dd0042240402a4011800e0034029801100aa002c0e58403002a005c12b81d706420074010c215041d007600381d7064217d400581cb001a014c19181a90eee26bc88a820d0fca15742d6857b239e1ca431491cb030d005e00588fb01e6004a00ac01100aa17ac8ae8c73000200e400581cb0806154416b88e301aa180c05d8425009a539c3cf401383ae064a008c0070029003e04f82ec800f00443d58055000e18e403e40078022001c019851708961eac02a84a30aa6004c07280f1001e07b44e68145016a24f4012400f89e6014c185800f2541004e00885170f561a9c02a400780221eac02a860b04da061c009854d0b5e128c2fa800d00a61bcc007890111b2236c46e910721f239c443b886126ae007427f84490b0a10a442980bd034606a40108007002e04c457f849c804358dc4e68172803b00443d58055001e240446c90f926ae39c4883860b04da061c009854d0b5e003407280f1002e06240f6829a802f16bc302805302a22a04151804b18f2571c0b2830d002e062c0c287e90bb602ca00bcc13061a1574a6b8533077e27cc892808328ba0e249ef40138022153425984f300fa03ac060851b1c7e281c6fc40118012004403e87ab00aa240446c90f900260f844e680568027003c3d58cdb00a9004600d80110066210c43088dd1201004602b805300120034480801d11b2441c80a91b9004a571c63c8715038d003e3b7801a801b00340008053001e0044194824b02ae05fc009807d01f6008402a800b03960c1400b88db0f4e1e8c37585b9275a22cc34583f0802f002c0e5853f01f621dc8a791591fc6564c39280bd08f211ac0628ffb0c02005a010c00d00a60044009807d065205fc000878504da1dbc8bb83c9030e236446d80bd21f221dc8a79159003e0c142048fe3247a0d9c11a87250d160c0c4ba9231063d007e2fb93570f1a027c35f80f30059004e0088015002204340998053001a0ca40bf8001054e0a9402a800b03960c1400987d90f86464c88388c118c60d9c3d38767247a1c4c17084628023004400dc7ab00a90046029800f000a08ac8bb88db10ee453c00b8fe32a825842007c00d0002014c007831b001209843d580550ede18e403e89cd004a0704480400f8de6003400087a711b6237443b914f22b22184ac980bd0022015400587ab002648f4631807d0d1608d432b809f161e00cc9aa808d001e0722008c6f30f4e236c0088cc9002b1e1406340118de600941d38476801b00340088015038a01f4073801b173a0c6a00dc1c500fa039c0c08fe71f961fd48a7801380264d7c01940158022014c021832105560b0c18440118f56003600681f300a60044002810705ee030c70c4011801a01f400880e7002a2e7405c4015801a01f400880e7034601540c08fe713d63f2c3f987f5017a0c14869887722b2290c7f98871247a0dac0c3806d04361a2c11a81c8802301f402a805300860c849c790030e4a0bbc019910b0b5a05e4176400d80aa17dc00681c521c2010c190817f129a0e9c0c39165271e056c44188870e4a464c43b914f247a48a4345806d002a0c7c18188d706d2011405e400d80aa00140068043005e4b9c0a88a810b56101a006c00500aa014c0d1800d017a27ac2e1822a801b074c004860b00aa00441368187001a1a2c34e8dc7116a1d8c392873118d60092006c011018600142a9800d003e005410d801b03d600240648207000a154c0688821255257a406588e500621c3c31386810069007e614801e801b008400a8131001a0b92010c21b12ea007e09b800d00c90046350808d04b2005424f89750021007602990e104dd005e95a80248027014cb0892b525be056c1068899034d003e02480230fc219946b380f71bba202482c85ad040a003c005805b002624cc00b84ef052e174c0da863b0d9e517200bc00b077e115484a87052531004e3d580230016016c1b087e1009219946b380f7101209e41278ddd20b216b4230800f0026))) (q (ReplayFast.packedGroup 4 0x46000800500a6000c47381928013000c06340058006071403e90c900a6000c0bd81c500fa039c89587f5229e47cc05e87fb11c21fcc80a840d034e0034a0091770f460c8c02a85b30016067408b802480071eac00280550002001c92d802e8003001c00680530002083c00882a9001207fcb1b91d507f2191c186912503ca08543bf91bd188a02ac41b829f00aa000c927839513f60e5c1de875d23c202f4211824110a231e401940098002006c00380110002014c00489cd117a0902004c0070022014c0d4800904fe01f4ab9919c801300240004011800a000606380070002010400681890022083c10a832303521ddc8cf88d9002a002c0e581330026078404f85cd0bbe213c80093112ade472c58d401580a6031c000800d000e0104008820f042a0c8c8cf88d921a6236c3bb81a900fa002c1258133002a095c86d84b902b608343a58899048a00cc65b80bc802b03fc03e817d262200cc94b80791aa1004e0008053026612e40f0820d0e96213a008c053018e002c12580070002010400680fb23aa083c234801101f60ecc33a89a3095a108a008c00d018e0004003804101f6475410784690016014c12583b30dea268c2114007801a13cc003801100fa03ac00b80190026041c9c2800107f21bcc19187772c420e7446c88dd013e) (q (ReplayFast.packedGroup 3 0x4003814b0012015400191af032500260298005000200240018193234e0592004c0110c02002c02980050002001c0a5800303264594443887706324a1a003c053000600040028193002e0cac00a8053000a000400980090016001c017860705460034373884f033d00360008053002e0cac009800d001211a40058003000a064c8b2888521a60a8c003802f001e00642bd88990b7e0aec0ad875d21b6113403e40198006001400780530002005c0b281930bd6106401940178026002400580470023000c00280110b82014c0008193002b1eec54040138012000c0298001000a064c8b28885202a1c943a5903d1501) (ReplayFast.packedGroup 0 0x53000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37919 : (runProg 6 (evenMask 217) (s37919,get4 s37919 0) p37919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h31 h60 h63 h64 h76 h78 h87 h88 h94 h120 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s37919 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4802,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),Z5980,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2361 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z1024,Z5271,Z1024,Z1024⟩,⟨Z1864,(R Z6244 u16 16),Z1864,Z1864⟩,⟨(R u113 Z2613 113),(R (R Z7299 u16 16) u31 31),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u87 87),Z4192,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1227 u56 56),Z5438,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2032,Z6552,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7444 u30 30) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4492,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,Z5661,Z1399,Z1399⟩,⟨Z2205,(R Z6840 u31 31),Z2205,Z2205⟩,⟨(R u109 Z3151 109),(R Z7673 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨Z923,Z4853,Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6046,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),(R Z7064 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1078,Z5316,Z1078,Z1078⟩,⟨Z1890,(R Z6278 u16 16),Z1890,Z1890⟩,⟨(R u120 Z2673 120),(R Z7330 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z372,Z4274,Z372,Z372⟩,⟨Z1301,Z5467,Z1301,Z1301⟩,⟨Z2058,(R Z6618 u31 31),Z2058,Z2058⟩,⟨(R u113 Z2937 113),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨(R u60 Z1420 60),Z5700,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2237 107),Z6879,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z7756,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z972,Z4896,Z972,Z972⟩,⟨Z1779,(R Z6106 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2524 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3864,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1111,Z5353,Z1111,Z1111⟩,⟨Z1957,Z6338,Z1957,Z1957⟩,⟨Z2742,(R (R (R (R Z7362 u16 16) u30 30) u31 31) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z401,Z4331,Z401,Z401⟩,⟨Z1335,Z5591,Z1335,Z1335⟩,⟨Z2086,Z6726,Z2086,Z2086⟩,⟨Z2978,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4584,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1450,Z5753,Z1450,Z1450⟩,⟨(R u45 Z2311 45),(R (R Z6924 u16 16) u31 31),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3328,(R (R Z7792 u30 30) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3684,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z5235,Z998,Z998⟩,⟨Z1837,Z6152,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z7227 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1155 23),Z5377,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1987,(R Z6454 u88 88),Z1987,Z1987⟩,⟨Z2777,(R Z7388 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4444,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1360,Z5619,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6784 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z3067 60),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z772,Z4702,Z772,Z772⟩,⟨Z1507,Z5809,Z1507,Z1507⟩,⟨(R u109 Z2328 109),(R Z6977 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4826,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z5994 u30 30) u94 94),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7043,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z180,Z3761,Z180,Z180⟩,⟨Z1031,Z5280,Z1031,Z1031⟩,⟨Z1875,(R Z6253 u16 16),Z1875,Z1875⟩,⟨Z2626,(R Z7305 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z351 u87 87),Z4216,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1278,Z5448,Z1278,Z1278⟩,⟨Z2041,(R (R Z6574 u30 30) u94 94),Z2041,Z2041⟩,⟨(R u120 Z2878 120),(R (R (R Z7453 u30 30) u31 31) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4514,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1404,Z5666,Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R (R Z6849 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7699 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z928,Z4860,Z928,Z928⟩,⟨Z1753,(R (R Z6065 u30 30) u94 94),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1091 u87 87),Z5320,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1924 109),Z6296,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4288,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1306,Z5479,Z1306,Z1306⟩,⟨Z2067,Z6658,Z2067,Z2067⟩,⟨(R u60 Z2949 60),(R Z7523 u31 31),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4560,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u12 Z1425 12),Z5711,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2241 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),(R (R (R Z7774 u30 30) u31 31) u94 94),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u59 59) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z985 u87 87),Z5198,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1784,Z6116,Z1784,Z1784⟩,⟨(R u49 Z2528 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1131,Z5358,Z1131,Z1131⟩,⟨Z1965,Z6364,Z1965,Z1965⟩,⟨(R u120 Z2762 120),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z405 u88 88),Z4361,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1342,Z5598,Z1342,Z1342⟩,⟨Z2090,(R (R Z6739 u30 30) u94 94),Z2090,Z2090⟩,⟨Z2990,Z7595,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4632,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5759,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2315 109),(R Z6930 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z7815 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5241,Z1002,Z1002⟩,⟨Z1843,Z6174,Z1843,Z1843⟩,⟨Z2575,(R Z7236 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3988,Z309,Z309⟩,⟨(R u23 Z1164 23),Z5385,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1991,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1991,Z1991⟩,⟨Z2785,Z7401,Z2785,Z2785⟩⟩,⟨⟨Z495,Z4451,Z495,Z495⟩,⟨(R Z1384 u59 59),Z5627,(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨Z2175,Z6796,Z2175,Z2175⟩,⟨(R u60 (R (R Z3076 u44 44) u59 59) 60),(R Z7650 u88 88),(R u60 (R (R Z3076 u44 44) u59 59) 60),(R u60 (R (R Z3076 u44 44) u59 59) 60)⟩⟩,⟨⟨Z776,Z4774,Z776,Z776⟩,⟨(R Z1514 u94 94),Z5838,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2332 45),Z6990,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z4836,Z904,Z904⟩,⟨(R u128 Z1658 128),(R Z6000 u31 31),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z7055 u16 16),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z189 u76 76),Z3765,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1038 u88 88),Z5290,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1879,Z1879⟩,⟨(R u60 Z2648 60),(R (R Z7312 u16 16) u31 31),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z356,Z4232,Z356,Z356⟩,⟨Z1284,Z5455,Z1284,Z1284⟩,⟨Z2047,(R (R Z6586 u30 30) u94 94),Z2047,Z2047⟩,⟨Z2893,(R (R Z7457 u30 30) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z568 12),Z4528,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1410,Z5678,Z1410,Z1410⟩,⟨(R u107 Z2228 107),(R (R Z6853 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7734 u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z4866,Z933,Z933⟩,⟨Z1768,Z6074,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z7112 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1096,Z5340,Z1096,Z1096⟩,⟨Z1939,(R (R Z6314 u30 30) u94 94),Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,Z4295,Z384,Z384⟩,⟨Z1311,Z5492,Z1311,Z1311⟩,⟨(R u120 Z2078 120),Z6713,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 Z2958 60),(R (R Z7532 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4566,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5723,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6907,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R (R Z7779 u30 30) u94 94),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z990,Z5202,Z990,Z990⟩,⟨Z1807,(R Z6124 u88 88),Z1807,Z1807⟩,⟨(R u49 Z2532 49),(R Z7185 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3878,Z285,Z285⟩,⟨(R Z1144 u88 88),Z5366,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,(R Z6372 u31 31),Z1975,Z1975⟩,⟨Z2769,(R (R Z7371 u16 16) u31 31),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z437 65),Z4421,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨(R u120 Z2094 120),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z2994 u124 124),(R (R Z7600 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z752,Z4667,Z752,Z752⟩,⟨(R (R Z1489 u30 30) u31 31),Z5766,(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,⟨(R u109 Z2320 109),(R (R Z6950 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3378,Z7824,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3715,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1006,Z5253,Z1006,Z1006⟩,⟨Z1850,Z6206,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z7255,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u23 Z320 23),Z4012,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1203 23),Z5403,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1995,(R Z6469 u88 88),Z1995,Z1995⟩,⟨(R u63 (R u23 Z2805 23) 63),Z7406,(R u63 (R u23 Z2805 23) 63),(R u63 (R u23 Z2805 23) 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4463,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1389,Z5636,Z1389,Z1389⟩,⟨(R Z2179 u44 44),(R (R Z6809 u30 30) u94 94),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R u45 Z3115 45),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z823,Z4787,Z823,Z823⟩,⟨Z1518,Z5882,Z1518,Z1518⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6997,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,Z4844,Z908,Z908⟩,⟨Z1678,Z6030,Z1678,Z1678⟩,⟨(R u128 Z2477 128),(R (R Z7060 u16 16) u31 31),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z193 u76 76),Z3774,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1044 23),Z5301,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1886,(R Z6266 u16 16),Z1886,Z1886⟩,⟨Z2664,(R (R (R Z7323 u16 16) u30 30) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z363,Z4246,Z363,Z363⟩,⟨Z1292,Z5462,Z1292,Z1292⟩,⟨Z2051,(R (R Z6594 u30 30) u94 94),Z2051,Z2051⟩,⟨(R u113 Z2924 113),Z7469,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4533,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1414,Z5688,Z1414,Z1414⟩,⟨(R u107 Z2233 107),Z6863,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3195 128),(R (R Z7739 u30 30) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z954 23),Z4884,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1772,Z6084,Z1772,Z1772⟩,⟨(R u113 Z2518 113),Z7131,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3860,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1102,Z5344,Z1102,Z1102⟩,⟨Z1950,Z6328,Z1950,Z1950⟩,⟨(R u113 Z2725 113),(R (R Z7354 u16 16) u31 31),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z392,Z4318,Z392,Z392⟩,⟨Z1321,Z5587,Z1321,Z1321⟩,⟨Z2082,Z6721,Z2082,Z2082⟩,⟨(R u60 Z2962 60),(R (R Z7536 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4570,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5736,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2307 45),(R Z6919 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3322,(R (R Z7785 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z5213,Z994,Z994⟩,⟨(R u107 Z1827 107),(R (R Z6134 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),Z7216,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1149 23),Z5373,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1981,(R (R Z6416 u30 30) u94 94),Z1981,Z1981⟩,⟨(R u120 Z2773 120),(R Z7380 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,Z4429,Z455,Z455⟩,⟨(R Z1356 u94 94),Z5610,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2998 u124 124),(R Z7610 u31 31),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z758,Z4685,Z758,Z758⟩,⟨Z1503,Z5774,Z1503,Z1503⟩,⟨(R u109 Z2324 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3722,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1017,Z5266,Z1017,Z1017⟩,⟨(R Z1859 u44 44),Z6222,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2603 113),(R Z7294 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,⟨(R u23 Z1209 23),Z5433,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z2018 u47 47),(R (R Z6534 u30 30) u94 94),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7426 u31 31) u88 88),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4474,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨Z2201,(R (R Z6821 u31 31) u88 88),Z2201,Z2201⟩,⟨(R u109 Z3137 109),(R (R Z7661 u31 31) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z827 u78 78),Z4792,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1610,(R Z5965 u16 16),Z1610,Z1610⟩,⟨(R u109 Z2356 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4803,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R Z5984 u88 88),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z7016,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z1025,Z5272,Z1025,Z1025⟩,⟨Z1866,(R (R Z6245 u16 16) u88 88),Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R Z7300 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,Z4213,Z348,Z348⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2034,Z6560,Z2034,Z2034⟩,⟨(R u120 Z2872 120),(R Z7445 u31 31),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u107 Z551 107),Z4496,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1400,Z5663,Z1400,Z1400⟩,⟨Z2206,Z6842,Z2206,Z2206⟩,⟨(R Z3153 u127 127),(R (R Z7688 u30 30) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z4854,Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6048,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R Z7065 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1088,Z5317,Z1088,Z1088⟩,⟨(R u45 Z1892 45),(R Z6280 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R (R Z7333 u16 16) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4276,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1302,Z5468,Z1302,Z1302⟩,⟨Z2060,(R Z6620 u31 31),Z2060,Z2060⟩,⟨Z2942,(R (R Z7504 u31 31) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4547,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u12 Z1421 12),Z5708,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u107 Z2238 107),(R Z6885 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),(R (R (R Z7771 u30 30) u31 31) u94 94),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5193,Z982,Z982⟩,⟨Z1780,(R Z6108 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z264 14),Z3866,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1114,Z5355,Z1114,Z1114⟩,⟨Z1959,Z6340,Z1959,Z1959⟩,⟨Z2754,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z402 u88 88),Z4332,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1336,Z5592,Z1336,Z1336⟩,⟨(R u120 Z2087 120),(R Z6732 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2979,Z7578,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4596,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1460 u76 76),Z5754,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z6926 u16 16),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3339,(R Z7797 u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3690,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z5237,Z999,Z999⟩,⟨Z1838,Z6156,Z1838,Z1838⟩,⟨(R u113 Z2557 113),(R Z7228 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3934,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1158 23),Z5380,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1988,(R Z6456 u88 88),Z1988,Z1988⟩,⟨Z2778,(R Z7389 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4448,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1362,Z5620,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6786,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R Z7644 u31 31) u88 88),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z773,Z4703,Z773,Z773⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨Z2329,(R Z6980 u88 88),Z2329,Z2329⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4828,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z5996 u30 30) u94 94),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨Z2435,(R (R Z7044 u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨Z1035,Z5283,Z1035,Z1035⟩,⟨Z1876,(R Z6256 u16 16),Z1876,Z1876⟩,⟨Z2628,(R (R Z7308 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R Z352 u87 87),Z4220,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1279,Z5449,Z1279,Z1279⟩,⟨Z2043,(R (R Z6578 u30 30) u94 94),Z2043,Z2043⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7454 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4515,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1407,Z5667,Z1407,Z1407⟩,⟨(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59),(R (R Z6850 u30 30) u94 94),(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59),(R (R (R (R u43 Z2225 43) u44 44) u47 47) u59 59)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7701 u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z4861,Z930,Z930⟩,⟨Z1754,(R (R Z6066 u30 30) u94 94),Z1754,Z1754⟩,⟨(R u113 Z2510 113),(R Z7108 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1093,Z5321,Z1093,Z1093⟩,⟨(R u109 Z1925 109),Z6300,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z380,Z4291,Z380,Z380⟩,⟨Z1307,Z5483,Z1307,Z1307⟩,⟨(R Z2072 u56 56),Z6665,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u60 Z2950 60),Z7525,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4562,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u60 Z1426 60),Z5712,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2269 107),Z6895,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7776 u30 30) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3652,Z87,Z87⟩,⟨Z986,Z5199,Z986,Z986⟩,⟨(R u43 Z1789 43),Z6117,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2529 49),(R Z7178 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z276,Z3875,Z276,Z276⟩,⟨Z1140,Z5361,Z1140,Z1140⟩,⟨Z1967,(R (R Z6366 u30 30) u94 94),Z1967,Z1967⟩,⟨(R u120 Z2763 120),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5599,Z1343,Z1343⟩,⟨(R u120 Z2091 120),(R Z6764 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2991,(R (R (R Z7597 u30 30) u31 31) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4652,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5761,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),(R (R Z6937 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,Z7818,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3710,Z139,Z139⟩,⟨Z1003,Z5242,Z1003,Z1003⟩,⟨Z1844,Z6178,Z1844,Z1844⟩,⟨(R u49 Z2576 49),(R (R Z7239 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4005,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1167 23),Z5388,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1992,(R (R Z6461 u31 31) u88 88),Z1992,Z1992⟩,⟨Z2787,(R (R Z7402 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨(R (R Z1385 u31 31) u59 59),Z5630,(R (R Z1385 u31 31) u59 59),(R (R Z1385 u31 31) u59 59)⟩,⟨(R Z2176 u44 44),(R (R Z6797 u30 30) u94 94),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R (R (R Z7652 u30 30) u31 31) u88 88) u94 94),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z811,Z4778,Z811,Z811⟩,⟨(R Z1515 u94 94),Z5841,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6992 u30 30) u94 94),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z4838,Z905,Z905⟩,⟨(R u128 Z1661 128),Z6005,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7056 u16 16) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z190,Z3767,Z190,Z190⟩,⟨(R Z1040 u88 88),Z5292,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1883,(R (R Z6261 u16 16) u31 31),Z1883,Z1883⟩,⟨(R Z2651 u56 56),(R Z7314 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z357,Z4233,Z357,Z357⟩,⟨Z1286,Z5456,Z1286,Z1286⟩,⟨Z2048,(R (R Z6588 u30 30) u94 94),Z2048,Z2048⟩,⟨(R u49 Z2902 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z573 12),Z4529,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1411,Z5681,Z1411,Z1411⟩,⟨(R u107 Z2229 107),(R Z6856 u31 31),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3185 128),(R (R Z7735 u30 30) u94 94),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,Z4874,Z934,Z934⟩,⟨Z1769,Z6077,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R Z7119 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3854,Z244,Z244⟩,⟨Z1098,Z5341,Z1098,Z1098⟩,⟨Z1943,(R (R Z6316 u30 30) u94 94),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z4296,Z386,Z386⟩,⟨Z1315,Z5494,Z1315,Z1315⟩,⟨Z2079,(R Z6715 u16 16),Z2079,Z2079⟩,⟨(R u60 Z2959 60),(R (R Z7533 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4567,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u12 Z1430 12),Z5726,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2300 45),(R (R Z6908 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7782 u30 30) u94 94),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z991,Z5203,Z991,Z991⟩,⟨(R u107 Z1815 107),Z6130,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨(R (R Z1145 u88 88) u94 94),Z5367,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1976,Z6384,Z1976,Z1976⟩,⟨Z2770,(R (R Z7372 u16 16) u31 31),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5606,Z1353,Z1353⟩,⟨(R u120 Z2095 120),(R (R Z6771 u16 16) u31 31),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z2995 u124 124),(R (R Z7601 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z753,Z4668,Z753,Z753⟩,⟨(R (R Z1490 u30 30) u31 31),Z5768,(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,⟨(R u109 Z2321 109),Z6954,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3716,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1007,Z5256,Z1007,Z1007⟩,⟨Z1853,Z6209,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z7259 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z328,Z4025,Z328,Z328⟩,⟨(R u23 Z1204 23),Z5406,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1996,(R Z6476 u88 88),Z1996,Z1996⟩,⟨(R u63 (R u23 Z2807 23) 63),(R (R Z7414 u30 30) u94 94),(R u63 (R u23 Z2807 23) 63),(R u63 (R u23 Z2807 23) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4464,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1390,Z5638,Z1390,Z1390⟩,⟨Z2193,(R Z6810 u31 31),Z2193,Z2193⟩,⟨(R u63 (R u45 Z3117 45) 63),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u63 (R u45 Z3117 45) 63),(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4788,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1599,Z5956,Z1599,Z1599⟩,⟨(R u45 Z2337 45),Z6999,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4847,Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6032,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2480 128),(R Z7061 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨(R u23 Z1057 23),Z5305,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1887,(R Z6269 u16 16),Z1887,Z1887⟩,⟨(R u120 Z2666 120),(R (R Z7324 u16 16) u31 31),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z365,Z4248,Z365,Z365⟩,⟨Z1293,Z5464,Z1293,Z1293⟩,⟨Z2053,(R Z6608 u31 31),Z2053,Z2053⟩,⟨(R u113 Z2928 113),Z7474,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4534,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u12 Z1416 12),Z5691,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2234 107),Z6864,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3196 128),Z7748,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,Z4887,Z960,Z960⟩,⟨Z1774,Z6086,Z1774,Z1774⟩,⟨(R u113 Z2519 113),Z7132,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3861,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1105,Z5347,Z1105,Z1105⟩,⟨Z1953,Z6330,Z1953,Z1953⟩,⟨(R u113 Z2726 113),(R Z7355 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z394,Z4326,Z394,Z394⟩,⟨Z1322,Z5588,Z1322,Z1322⟩,⟨(R u120 Z2083 120),(R (R Z6722 u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2964,Z7546,Z2964,Z2964⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4571,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1440,Z5738,Z1440,Z1440⟩,⟨(R u45 Z2308 45),(R (R Z6920 u16 16) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3324,(R (R Z7787 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z995,Z5216,Z995,Z995⟩,⟨(R u107 Z1828 107),(R (R Z6136 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z7217,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1151 23),Z5374,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1982,(R Z6420 u31 31),Z1982,Z1982⟩,⟨(R u120 Z2774 120),(R Z7383 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨Z1357,Z5611,Z1357,Z1357⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7633 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z761,Z4687,Z761,Z761⟩,⟨Z1504,Z5777,Z1504,Z1504⟩,⟨(R u109 Z2325 109),(R (R Z6974 u31 31) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3724,Z160,Z160⟩,⟨Z1018,Z5268,Z1018,Z1018⟩,⟨(R Z1861 u44 44),(R Z6236 u16 16),(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2604 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,⟨Z1213,Z5434,Z1213,Z1213⟩,⟨(R Z2020 u47 47),(R (R Z6536 u30 30) u94 94),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u120 Z2867 120),(R Z7429 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4475,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1395,Z5656,Z1395,Z1395⟩,⟨Z2202,(R Z6822 u88 88),Z2202,Z2202⟩,⟨(R u109 Z3139 109),(R (R Z7665 u31 31) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z828 u76 76),Z4794,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5968 u16 16),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4808,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),Z5989,(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7017,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z177,Z3759,Z177,Z177⟩,⟨Z1029,Z5275,Z1029,Z1029⟩,⟨Z1867,(R (R Z6246 u16 16) u88 88),Z1867,Z1867⟩,⟨(R u113 Z2616 113),(R Z7301 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4214,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1255,Z5444,Z1255,Z1255⟩,⟨Z2035,(R (R (R Z6570 u30 30) u31 31) u94 94),Z2035,Z2035⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7447,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4508,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,Z5664,Z1401,Z1401⟩,⟨(R u43 Z2216 43),Z6843,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3158,Z7691,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4857,Z926,Z926⟩,⟨Z1731,(R Z6054 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1089 u87 87),Z5318,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 Z1899 45),(R Z6284 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2681,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),Z4278,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1304,Z5471,Z1304,Z1304⟩,⟨Z2062,Z6630,Z2062,Z2062⟩,⟨Z2946,(R Z7507 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4548,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u60 Z1422 60),Z5709,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2239 107),(R Z6889 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R (R Z7772 u30 30) u31 31) u94 94),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z983 u87 87),Z5196,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1781,Z6110,Z1781,Z1781⟩,⟨(R u49 Z2526 49),(R (R Z7143 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3868,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1127,Z5356,Z1127,Z1127⟩,⟨Z1962,Z6352,Z1962,Z1962⟩,⟨(R Z2756 u56 56),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z4350,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1337,Z5593,Z1337,Z1337⟩,⟨Z2088,(R Z6736 u88 88),Z2088,Z2088⟩,⟨Z2982,Z7586,Z2982,Z2982⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R Z1461 u124 124),Z5755,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2313 109),(R Z6927 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R Z7798 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3691,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z5238,Z1000,Z1000⟩,⟨Z1840,Z6160,Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z3984,Z300,Z300⟩,⟨(R u23 Z1160 23),Z5382,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1989,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1989,Z1989⟩,⟨Z2779,(R Z7395 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z475 12),Z4449,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1382 u31 31) u59 59),Z5623,(R (R Z1382 u31 31) u59 59),(R (R Z1382 u31 31) u59 59)⟩,⟨Z2155,Z6788,Z2155,Z2155⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7646 u88 88),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z774,Z4704,Z774,Z774⟩,⟨Z1510,Z5826,Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z6982,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,Z4832,Z883,Z883⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5997 u31 31),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R Z7053 u16 16),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨(R Z1036 u88 88),Z5286,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1877,(R (R (R Z6257 u16 16) u30 30) u94 94),Z1877,Z1877⟩,⟨(R u60 Z2636 60),(R Z7310 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z353,Z4224,Z353,Z353⟩,⟨Z1281,Z5452,Z1281,Z1281⟩,⟨Z2044,(R (R Z6582 u30 30) u94 94),Z2044,Z2044⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z7455 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z559 u76 76),Z4516,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1408,Z5670,Z1408,Z1408⟩,⟨(R u107 Z2226 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7703 u30 30) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z4862,Z931,Z931⟩,⟨Z1755,(R (R Z6068 u30 30) u94 94),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1094 u87 87),Z5322,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1930 109),(R Z6304 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z381,Z4293,Z381,Z381⟩,⟨Z1309,Z5486,Z1309,Z1309⟩,⟨Z2076,Z6680,Z2076,Z2076⟩,⟨Z2953,Z7526,Z2953,Z2953⟩⟩,⟨⟨(R u109 Z657 109),Z4564,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u12 Z1427 12),Z5715,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2270 107),(R Z6905 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R Z7777 u30 30) u94 94),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨(R Z988 u87 87),Z5200,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u43 Z1792 43),Z6120,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2530 49),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z277,Z3876,Z277,Z277⟩,⟨(R (R Z1142 u88 88) u94 94),Z5363,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1968,(R (R Z6368 u30 30) u94 94),Z1968,Z1968⟩,⟨(R u120 Z2764 120),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4363,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,Z5601,Z1347,Z1347⟩,⟨(R u120 Z2092 120),(R (R Z6767 u16 16) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2992,(R (R Z7598 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z4656,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5762,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z6939,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z7820,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z1004,Z5245,Z1004,Z1004⟩,⟨Z1847,Z6194,Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z7248 u30 30) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u23 Z314 23),Z4007,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u23 Z1174 23) u31 31),Z5392,(R (R u23 Z1174 23) u31 31),(R (R u23 Z1174 23) u31 31)⟩,⟨Z1993,(R (R Z6462 u31 31) u88 88),Z1993,Z1993⟩,⟨(R u63 Z2801 63),(R Z7403 u31 31),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4461,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1387,Z5632,Z1387,Z1387⟩,⟨(R Z2177 u44 44),(R Z6798 u31 31),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z3105,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z812,Z4782,Z812,Z812⟩,⟨(R Z1516 u94 94),Z5845,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2334 45),Z6994,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3551,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,Z4839,Z906,Z906⟩,⟨(R u128 Z1670 128),Z6012,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z7058 u16 16),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z191 u76 76),Z3771,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1041 u88 88),Z5296,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,(R (R Z6264 u16 16) u31 31),Z1884,Z1884⟩,⟨(R u120 Z2660 120),(R Z7317 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z359,Z4235,Z359,Z359⟩,⟨Z1287,Z5458,Z1287,Z1287⟩,⟨Z2049,(R (R Z6590 u30 30) u94 94),Z2049,Z2049⟩,⟨(R u49 Z2911 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u12 Z579 12),Z4531,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1412,Z5682,Z1412,Z1412⟩,⟨(R u107 Z2230 107),(R Z6857 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3186 128),(R (R Z7736 u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,Z4878,Z936,Z936⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7128 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1099,Z5342,Z1099,Z1099⟩,⟨Z1946,(R Z6318 u31 31),Z1946,Z1946⟩,⟨(R u113 Z2719 113),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z388,Z4305,Z388,Z388⟩,⟨Z1316,Z5497,Z1316,Z1316⟩,⟨Z2080,Z6717,Z2080,Z2080⟩,⟨(R u60 Z2960 60),(R (R Z7534 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4568,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u60 Z1431 60),Z5730,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2301 45),Z6915,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,(R (R Z7783 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3674,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z5206,Z992,Z992⟩,⟨(R u107 Z1818 107),Z6132,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z7196,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R Z1146 u94 94),Z5368,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1979,Z6412,Z1979,Z1979⟩,⟨(R u120 Z2771 120),(R (R Z7374 u16 16) u31 31),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4423,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1354 u94 94),Z5608,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2097,(R Z6772 u16 16),Z2097,Z2097⟩,⟨(R Z2996 u124 124),(R (R Z7602 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z755,Z4674,Z755,Z755⟩,⟨(R Z1491 u30 30),Z5769,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2322 109),(R (R Z6962 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3719,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1008,Z5258,Z1008,Z1008⟩,⟨Z1856,Z6214,Z1856,Z1856⟩,⟨(R u49 Z2591 49),(R (R Z7261 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z330,Z4027,Z330,Z330⟩,⟨(R u23 Z1206 23),Z5410,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2006,(R (R Z6498 u30 30) u94 94),Z2006,Z2006⟩,⟨(R u120 Z2816 120),(R Z7424 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4472,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1391,Z5641,Z1391,Z1391⟩,⟨Z2196,(R Z6819 u88 88),Z2196,Z2196⟩,⟨(R u63 (R u45 Z3119 45) 63),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u63 (R u45 Z3119 45) 63),(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4789,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1601,Z5960,Z1601,Z1601⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z7001 u30 30) u31 31) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z4849,Z921,Z921⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6040 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u128 Z2481 128),(R Z7062 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1076,Z5314,Z1076,Z1076⟩,⟨Z1888,(R Z6270 u16 16),Z1888,Z1888⟩,⟨(R u120 Z2667 120),(R Z7326 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z366,Z4254,Z366,Z366⟩,⟨Z1296,Z5465,Z1296,Z1296⟩,⟨Z2054,(R Z6612 u31 31),Z2054,Z2054⟩,⟨(R u113 Z2930 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4535,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u60 Z1417 60),Z5693,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2235 107),Z6869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3198 128),Z7750,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z4889,Z970,Z970⟩,⟨Z1775,Z6092,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R (R Z7137 u30 30) u31 31) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3862,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1107,Z5350,Z1107,Z1107⟩,⟨Z1955,Z6332,Z1955,Z1955⟩,⟨Z2731,(R Z7356 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z397,Z4329,Z397,Z397⟩,⟨Z1323,Z5589,Z1323,Z1323⟩,⟨Z2084,Z6724,Z2084,Z2084⟩,⟨Z2965,Z7547,Z2965,Z2965⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4572,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1441,Z5741,Z1441,Z1441⟩,⟨(R u45 Z2309 45),(R Z6922 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3325,(R (R Z7788 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,Z5217,Z996,Z996⟩,⟨(R u107 Z1830 107),Z6144,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u23 Z1152 23),Z5375,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1985,Z6440,Z1985,Z1985⟩,⟨(R u120 Z2775 120),(R Z7384 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4431,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R Z1358 u94 94),Z5612,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6779,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3045 107),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z764,Z4688,Z764,Z764⟩,⟨Z1505,Z5781,Z1505,Z1505⟩,⟨(R u109 Z2326 109),(R Z6975 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3733,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1019,Z5269,Z1019,Z1019⟩,⟨(R Z1862 u44 44),(R Z6238 u16 16),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2605 113),(R Z7297 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z4189,Z341,Z341⟩,⟨Z1215,Z5435,Z1215,Z1215⟩,⟨(R Z2021 u47 47),Z6545,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7434,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4476,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1397,Z5657,Z1397,Z1397⟩,⟨Z2203,(R Z6824 u88 88),Z2203,Z2203⟩,⟨(R u109 Z3141 109),(R Z7667 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4797,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),Z5972,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2358 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),Z5992,(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7022,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z179,Z3760,Z179,Z179⟩,⟨Z1030,Z5278,Z1030,Z1030⟩,⟨Z1873,(R (R Z6248 u16 16) u88 88),Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z7302 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4215,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1266,Z5445,Z1266,Z1266⟩,⟨Z2038,(R (R (R Z6572 u30 30) u31 31) u94 94),Z2038,Z2038⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7448,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4513,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1403,Z5665,Z1403,Z1403⟩,⟨(R u43 Z2218 43),(R (R (R Z6848 u30 30) u31 31) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3179 u64 64),Z7693,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4859,Z927,Z927⟩,⟨Z1742,Z6061,Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R Z7086 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1090 u87 87),Z5319,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1918 109),(R Z6286 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7335 u16 16) u31 31) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4280,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1305,Z5476,Z1305,Z1305⟩,⟨Z2064,Z6638,Z2064,Z2064⟩,⟨(R u60 Z2947 60),(R (R Z7522 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4556,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5710,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u107 Z2240 107),Z6891,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),(R (R (R Z7773 u30 30) u31 31) u94 94),(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64),(R (R u63 (R (R (R Z3236 u31 31) u47 47) u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z984 u87 87),Z5197,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1782,Z6112,Z1782,Z1782⟩,⟨(R u49 Z2527 49),(R Z7173 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3873,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1128,Z5357,Z1128,Z1128⟩,⟨Z1964,(R Z6356 u88 88),Z1964,Z1964⟩,⟨(R Z2757 u56 56),(R (R (R Z7365 u16 16) u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z404 u88 88),Z4352,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1341,Z5596,Z1341,Z1341⟩,⟨(R u120 Z2089 120),Z6738,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2989,(R (R Z7588 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4616,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5756,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),(R Z6929 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R Z7803 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3707,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,Z5239,Z1001,Z1001⟩,⟨Z1841,(R Z6170 u16 16),Z1841,Z1841⟩,⟨Z2574,(R Z7232 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u23 Z308 23),Z3986,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1161 23),Z5383,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1990,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1990,Z1990⟩,⟨Z2780,(R Z7399 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u14 Z478 14),Z4450,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1383 u31 31) u59 59),Z5626,(R (R Z1383 u31 31) u59 59),(R (R Z1383 u31 31) u59 59)⟩,⟨Z2173,(R Z6794 u88 88),Z2173,Z2173⟩,⟨(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R Z7647 u88 88),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z775,Z4768,Z775,Z775⟩,⟨(R Z1513 u94 94),Z5830,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z894,Z4833,Z894,Z894⟩,⟨Z1657,(R Z5998 u31 31),Z1657,Z1657⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),(R Z7054 u16 16),(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨(R Z188 u76 76),Z3764,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1037 u88 88),Z5287,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1878,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1878,Z1878⟩,⟨(R u60 Z2642 60),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z354,Z4228,Z354,Z354⟩,⟨Z1283,Z5454,Z1283,Z1283⟩,⟨Z2046,(R (R Z6584 u30 30) u94 94),Z2046,Z2046⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7456 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u12 Z567 12),Z4517,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1409,Z5675,Z1409,Z1409⟩,⟨(R u107 Z2227 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3183 u30 30),(R (R (R Z7733 u30 30) u31 31) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,Z4863,Z932,Z932⟩,⟨Z1756,(R Z6072 u31 31),Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R (R Z7110 u31 31) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1095,Z5325,Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z6312,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z4294,Z383,Z383⟩,⟨Z1310,Z5489,Z1310,Z1310⟩,⟨Z2077,Z6682,Z2077,Z2077⟩,⟨(R u60 Z2957 60),(R (R (R Z7531 u30 30) u31 31) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4565,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u60 Z1428 60),Z5720,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u107 Z2273 107),Z6906,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3306 128),(R (R Z7778 u30 30) u94 94),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3654,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5201,Z989,Z989⟩,⟨(R u43 Z1793 43),(R Z6121 u88 88),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),(R Z7182 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z283,Z3877,Z283,Z283⟩,⟨(R (R Z1143 u88 88) u94 94),Z5365,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1970,(R Z6370 u31 31),Z1970,Z1970⟩,⟨Z2768,(R (R Z7370 u16 16) u31 31),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z4364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5602,Z1348,Z1348⟩,⟨Z2093,(R Z6769 u16 16),Z2093,Z2093⟩,⟨(R Z2993 u124 124),(R (R Z7599 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4665,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1466,Z5763,Z1466,Z1466⟩,⟨(R u109 Z2319 109),(R Z6947 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z7821,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3713,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1005,Z5248,Z1005,Z1005⟩,⟨Z1849,(R (R Z6198 u30 30) u94 94),Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z7251,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u23 Z317 23),Z4010,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1202 23),Z5401,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1994,(R (R Z6464 u31 31) u88 88),Z1994,Z1994⟩,⟨(R u63 (R u23 Z2802 23) 63),Z7405,(R u63 (R u23 Z2802 23) 63),(R u63 (R u23 Z2802 23) 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4462,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1388,Z5633,Z1388,Z1388⟩,⟨(R Z2178 u44 44),Z6801,(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u63 (R u45 Z3108 45) 63),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u63 (R u45 Z3108 45) 63),(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨Z813,Z4784,Z813,Z813⟩,⟨(R Z1517 u94 94),Z5855,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2335 45),Z6995,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3553,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,Z4843,Z907,Z907⟩,⟨(R (R Z1672 u88 88) u94 94),Z6020,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u128 Z2473 128),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R Z192 u76 76),Z3773,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z1885,(R Z6265 u16 16),Z1885,Z1885⟩,⟨(R u120 Z2661 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨Z1290,Z5459,Z1290,Z1290⟩,⟨Z2050,(R (R Z6592 u30 30) u94 94),Z2050,Z2050⟩,⟨(R u113 Z2921 113),Z7468,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4532,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1413,Z5685,Z1413,Z1413⟩,⟨(R u107 Z2232 107),(R Z6858 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3189,(R (R Z7737 u30 30) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z941 23),Z4881,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1771,Z6080,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R Z7129 u31 31),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3859,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1101,Z5343,Z1101,Z1101⟩,⟨Z1949,(R Z6320 u31 31),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z390,Z4307,Z390,Z390⟩,⟨Z1317,Z5501,Z1317,Z1317⟩,⟨(R u120 Z2081 120),(R Z6719 u88 88),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u60 Z2961 60),(R (R Z7535 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4569,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5733,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2306 45),(R Z6917 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3321,(R (R Z7784 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,Z5212,Z993,Z993⟩,⟨(R u107 Z1819 107),(R (R Z6133 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z7205,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R (R Z1147 u88 88) u94 94),Z5371,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1980,(R (R Z6414 u30 30) u94 94),Z1980,Z1980⟩,⟨(R u120 Z2772 120),(R Z7377 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4428,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u94 94),Z5609,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6773 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R (R Z7603 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z756,Z4676,Z756,Z756⟩,⟨(R Z1492 u31 31),Z5772,(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u109 Z2323 109),(R Z6972 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3721,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1009,Z5263,Z1009,Z1009⟩,⟨(R Z1858 u44 44),Z6218,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2602 113),(R (R Z7263 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z331,Z4032,Z331,Z331⟩,⟨(R u23 Z1207 23),Z5432,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2017 u47 47),(R (R Z6533 u30 30) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u120 Z2819 120),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z512,Z4473,Z512,Z512⟩,⟨Z1393,Z5645,Z1393,Z1393⟩,⟨Z2200,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2200,Z2200⟩,⟨(R u63 (R u45 Z3121 45) 63),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4790,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1604,Z5962,Z1604,Z1604⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7002 u30 30) u94 94),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3561,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,Z4851,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6044,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,(R Z7063 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1077,Z5315,Z1077,Z1077⟩,⟨Z1889,(R Z6276 u16 16),Z1889,Z1889⟩,⟨Z2670,(R Z7329 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z369,Z4272,Z369,Z369⟩,⟨Z1299,Z5466,Z1299,Z1299⟩,⟨Z2056,(R Z6616 u31 31),Z2056,Z2056⟩,⟨(R u113 Z2934 113),(R Z7502 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4536,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u12 Z1419 12),Z5696,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u107 Z2236 107),Z6872,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3209 u94 94),Z7755,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z4892,Z971,Z971⟩,⟨Z1778,Z6102,Z1778,Z1778⟩,⟨(R u49 Z2523 49),(R (R Z7139 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3863,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1108,Z5352,Z1108,Z1108⟩,⟨Z1956,Z6334,Z1956,Z1956⟩,⟨Z2734,(R Z7357 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u88 88),Z4330,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1327,Z5590,Z1327,Z1327⟩,⟨(R u120 Z2085 120),Z6725,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2971,Z7552,Z2971,Z2971⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4582,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1444,Z5745,Z1444,Z1444⟩,⟨(R u45 Z2310 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3327,(R (R Z7791 u30 30) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z997,Z5220,Z997,Z997⟩,⟨Z1833,Z6148,Z1833,Z1833⟩,⟨(R u113 Z2555 113),Z7225,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1154 23),Z5376,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1986,(R Z6453 u88 88),Z1986,Z1986⟩,⟨(R u120 Z2776 120),(R Z7386 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4432,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1359 u94 94),Z5615,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6781 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7641 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z767,Z4701,Z767,Z767⟩,⟨Z1506,Z5805,Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z6976 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3436⟩⟩,⟨⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z1023,Z5270,Z1023,Z1023⟩,⟨(R Z1863 u44 44),(R Z6240 u16 16),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2612 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z344,Z4191,Z344,Z344⟩,⟨Z1218,Z5437,Z1218,Z1218⟩,⟨(R Z2022 u47 47),Z6546,(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u120 Z2869 120),(R (R Z7435 u30 30) u94 94),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4488,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1398,Z5658,Z1398,Z1398⟩,⟨Z2204,(R (R Z6839 u30 30) u94 94),Z2204,Z2204⟩,⟨(R u109 Z3150 109),(R Z7668 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4800,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5976,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2360 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37919 ok37919)
