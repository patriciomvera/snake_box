import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s16054 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 882793497424855054) (lf 57349) (lf 57349)) (lf 105015642841255) (lf 16443613413) (lf 3408193)) (node (lf 5301723147) (lf 106115624304816) (lf 13429788193594314408036) (lf 3375473)) (node (lf 123708011454623) (lf 100949364644900102929465414) (lf 68727597867061) (lf 113261777895476)) (node (lf 15906250923) (lf 1007643) (lf 1139548160517701820) (lf 138551887888456))) (node (node (node (lf 4630814725) (lf 11141382182) (lf 4630814725) (lf 4630814725)) (lf 3825655849) (lf 15503777959) (lf 3391821)) (node (lf 1225023082331226120) (lf 1035941177416278150) (lf 69826572574799) (lf 3416479)) (node (lf 1324114368224616454) (lf 5436465225) (lf 8523817079) (lf 113262583201856)) (node (lf 1062946280492531852) (lf 8389402717) (lf 3178765) (lf 8855446073854818779212))) (node (node (node (lf 11208302727) (lf 11006312484) (lf 11208302727) (lf 11208302727)) (lf 16980123837) (lf 136904835899561) (lf 3490135)) (node (lf 10671546515) (lf 128107668971721) (lf 62129856946257) (lf 105563719991326)) (node (lf 57727649128487) (lf 123709085556937) (lf 66528306077753) (lf 138552156323916)) (node (lf 3691421747) (lf 1585320401457348688) (lf 3490079) (lf 15973638254))) (node (node (node (lf 1138699) (lf 13154877508) (lf 1138699) (lf 1138699)) (lf 140200551833759) (lf 16040960235) (lf 3228003)) (node (lf 10671579275) (lf 59928820162573) (lf 132507192074417) (lf 139649252048936)) (node (lf 128104447402149) (lf 974871) (lf 8523833459) (lf 8855446048566051340318)) (node (lf 134702859460757) (lf 1990885) (lf 3326251) (lf 96766150443016)))) (node (node (node (node (lf 1106053) (lf 12617629710) (lf 1106053) (lf 1106053)) (lf 1107989974220161190) (lf 15369543845) (lf 3522881)) (node (lf 113260302033034) (lf 1613893) (lf 16175177963) (lf 3506545)) (node (lf 123158188531870) (lf 100949364644899552838074382) (lf 139104933028083) (lf 138550545711156)) (node (lf 15906201741) (lf 2056413) (lf 14093884496544365527102) (lf 136353267253326))) (node (node (node (lf 13221568645) (lf 114359947362360) (lf 13221568645) (lf 13221568645)) (lf 66524816023605) (lf 66528037642281) (lf 3440975)) (node (lf 12013756563) (lf 44535120437257) (lf 140203907735787) (lf 3539325)) (node (lf 100066833784966) (lf 5436448841) (lf 8523800679) (lf 139650862661696)) (node (lf 1450033) (lf 15101305037) (lf 3440913) (lf 14161117196))) (node (node (node (lf 11208417415) (lf 11140530214) (lf 11208417415) (lf 11208417415)) (lf 4362592311) (lf 136904835670185) (lf 3473755)) (node (lf 12282159239) (lf 7969930299079227113608) (lf 62129722695761) (lf 123155906297886)) (node (lf 31339370061861) (lf 1080978823360118984) (lf 1693419988130267192) (lf 138552290541646)) (node (lf 133053122248883) (lf 193520556818512) (lf 3227941) (lf 87970057486344))) (node (node (node (lf 2885902347) (lf 15973449838) (lf 2885902347) (lf 2885902347)) (lf 1581121) (lf 16846282987) (lf 3228009)) (node (lf 10551960982613777399830) (lf 100344827939109294114947084) (lf 132507057660081) (lf 1638472)) (node (lf 97318121808009) (lf 2023641) (lf 16980599019) (lf 7527172394363048755240)) (node (lf 1098977826827436180) (lf 133056612319460) (lf 3162419) (lf 104462731952136)))) (node (node (node (node (lf 1204359) (lf 7231916391796985692180) (lf 1204359) (lf 1204359)) (lf 9076653868811560468630) (lf 7449927719) (lf 3293509)) (node (lf 5435940877) (lf 1026932878649892996) (lf 139104396091597) (lf 3424633)) (node (lf 1315106069458231300) (lf 8191291231262545068174) (lf 139104933028021) (lf 112162400469046)) (node (lf 12685025421) (lf 1728667) (lf 1148555360443547838) (lf 139654889193596))) (node (node (node (lf 13221798021) (lf 12751994942) (lf 13221798021) (lf 13221798021)) (lf 8120705081) (lf 108807456308923179341512744) (lf 3424597)) (node (lf 434197) (lf 12101424440460528091144) (lf 140203773485263) (lf 3441023)) (node (lf 126456052375686) (lf 6510223433) (lf 16712130791) (lf 131954818023496)) (node (lf 7583834161) (lf 778319) (lf 3424537) (lf 14161330214))) (node (node (node (lf 598025) (lf 12617908272) (lf 598025) (lf 598025)) (lf 69823350956063) (lf 9150666052579047833768) (lf 3408225)) (node (lf 153933104447496) (lf 5302231115) (lf 111225344864161882050265136) (lf 139648580960286)) (node (lf 57728185999397) (lf 1990867) (lf 136905708437736) (lf 138553498501216)) (node (lf 31339638579221) (lf 1013431976714764448) (lf 3211559) (lf 6493992579054663139336))) (node (node (node (lf 13624254603) (lf 129756331606096) (lf 13624254603) (lf 13624254603)) (lf 175926223028280) (lf 15772246187) (lf 3178861)) (node (lf 88521357615247) (lf 130306155323533) (lf 1085498367650955440) (lf 1966192)) (node (lf 792726454291169416) (lf 9076798002143725928598) (lf 14020088513050675347548) (lf 109963377180726)) (node (lf 31339772698647) (lf 7852630117) (lf 3424567) (lf 114358336749576)))) (node (node (node (node (lf 2483101701) (lf 9932570644) (lf 2483101701) (lf 2483101701)) (lf 66524279136309) (lf 15638257831) (lf 3408201)) (node (lf 3288440841) (lf 5302198343) (lf 16980484301) (lf 3187075)) (node (lf 1026919682362613892) (lf 44535523156041) (lf 1135043461982863540) (lf 138550679928886)) (node (lf 15906349221) (lf 9224371956932425629850) (lf 3252619) (lf 7600977402648716738632))) (node (node (node (lf 2617434119) (lf 8560036937906308562980) (lf 2617434119) (lf 2617434119)) (lf 1414197357364789290) (lf 136904835915977) (lf 3359063)) (node (lf 1237015) (lf 128106595147913) (lf 1144046262788341966) (lf 92369580261406)) (node (lf 22542605918217) (lf 123709085573325) (lf 17114783927) (lf 113263388508236)) (node (lf 16174817457) (lf 1827023) (lf 3359007) (lf 1540191))) (node (node (node (lf 900812293645844612) (lf 1540152) (lf 900812293645844612) (lf 900812293645844612)) (lf 69823216672799) (lf 7315742763) (lf 3514795)) (node (lf 153935386148872) (lf 15772262603) (lf 132507192107241) (lf 105564391079976)) (node (lf 57727649128457) (lf 186923151294484) (lf 136905574121688) (lf 139654083887216)) (node (lf 99517816152213) (lf 876647) (lf 3162411) (lf 8560036922513145774088))) (node (node (lf 1207006482449645572) (lf 106115691421857) (lf 68727060930661) (lf 3342701)) (node (lf 8191210140627843104918) (lf 8707854109071898132620) (lf 68727597867123) (lf 100067638165556)) (node (lf 163834346430474) (lf 761931) (lf 139104127525053) (lf 113262583201856)) (node (lf 93696104730989123407855638) (lf 15906709733) (lf 3391803) (lf 12617613324))))) (node (node (node (node (node (lf 90117) (lf 1062937482520002574) (lf 90117) (lf 90117)) (lf 105015642841239) (lf 15906676933) (lf 3440961)) (node (lf 5301854223) (lf 106115624304800) (lf 13429734148749317144652) (lf 3408241)) (node (lf 12886220958) (lf 100948774286038799349235726) (lf 8121131109) (lf 123157382692916)) (node (lf 12684976293) (lf 12765696389844770045978) (lf 1139544861982818492) (lf 139651399532616))) (node (node (node (lf 9463472261) (lf 11812470832) (lf 9463472261) (lf 9463472261)) (lf 66524279136297) (lf 1908841) (lf 3457357)) (node (lf 3422724115) (lf 1646665) (lf 110621361578709332567834702) (lf 3441021)) (node (lf 10847144912192706764806) (lf 6510223439) (lf 8121147447) (lf 131954281152576)) (node (lf 1062952877965000844) (lf 761933) (lf 3244301) (lf 9298240000213807661152))) (node (node (node (lf 13355786375) (lf 12617809956) (lf 13355786375) (lf 13355786375)) (lf 16980091061) (lf 136905372803273) (lf 3539287)) (node (lf 12282159251) (lf 128107132035209) (lf 62129856946225) (lf 109961766567966)) (node (lf 31338833174537) (lf 132506252353741) (lf 1693419988264583272) (lf 139651667968076)) (node (lf 11289920813158069854226) (lf 1585320401457348688) (lf 3522847) (lf 81372987424776))) (node (node (node (lf 1006739467) (lf 13960183888) (lf 1006739467) (lf 1006739467)) (lf 1144019871287656606) (lf 16846266603) (lf 3309923)) (node (lf 86871821664394) (lf 59928551661581) (lf 132507191877809) (lf 1474612)) (node (lf 97318121824393) (lf 1540295950055555094) (lf 1040507) (lf 100066832859176)) (node (lf 846776247694688404) (lf 1925351) (lf 3211569) (lf 882780298319167496)))) (node (node (node (node (lf 1138821) (lf 104463134605326) (lf 1138821) (lf 1138821)) (lf 1107989974220161174) (lf 1892455) (lf 3547567)) (node (lf 113260302033030) (lf 5167980613) (lf 15906726093) (lf 3252619)) (node (lf 15033958561) (lf 131405666967695) (lf 136905641320629) (lf 139650057355316)) (node (lf 12685025445) (lf 1810587) (lf 14093884494345342271550) (lf 136355548954736))) (node (node (node (lf 10000375941) (lf 127554087092280) (lf 10000375941) (lf 10000375941)) (lf 3825639465) (lf 62129453998121) (lf 3457359)) (node (lf 1220629) (lf 57729259970569) (lf 140203907735783) (lf 3359103)) (node (lf 126456052383911) (lf 6510223437) (lf 8523800631) (lf 112163608428616)) (node (lf 4362477609) (lf 16980386013) (lf 3522833) (lf 14161133582))) (node (node (node (lf 13356032135) (lf 12617826342) (lf 13356032135) (lf 13356032135)) (lf 4362592287) (lf 9150666052579048063176) (lf 3490139)) (node (lf 3825393685) (lf 8560226109437932765320) (lf 62129722695729) (lf 131951999451166)) (node (lf 26940786647049) (lf 1080987069898670284) (lf 136905775554793) (lf 139651802185806)) (node (lf 133052988022930) (lf 123709622460577) (lf 3309861) (lf 1062937482117349384))) (node (node (node (lf 5033517067) (lf 16376103028) (lf 5033517067) (lf 5033517067)) (lf 35738356228145) (lf 16040943819) (lf 3309929)) (node (lf 10551960982613777399822) (lf 130306155323589) (lf 132506789224625) (lf 1671244)) (node (lf 128104984289445) (lf 1777815) (lf 17114816755) (lf 8855355982071061905448)) (node (lf 1098981675319459988) (lf 7315726437) (lf 3391797) (lf 7674728314962298044424)))) (node (node (node (node (lf 1204363) (lf 96766955749396) (lf 1204363) (lf 1204363)) (lf 35737953558581) (lf 6912794663) (lf 3342661)) (node (lf 3288457225) (lf 125357748953220) (lf 16980517101) (lf 3449251)) (node (lf 12148088997) (lf 8781650092566125297806) (lf 136905641205941) (lf 113261912113206)) (node (lf 15906349233) (lf 2056395) (lf 1148553160883421374) (lf 7084369478396991160372))) (node (node (node (lf 1105927) (lf 13154648132) (lf 1105927) (lf 1105927)) (lf 8120639529) (lf 108807751488355205487591464) (lf 3473749)) (node (lf 10000416900) (lf 12101532530700077023240) (lf 1144046262788374758) (lf 3473791)) (node (lf 1384489) (lf 7583965257) (lf 16712130743) (lf 136352864600136)) (node (lf 1369155863667154984) (lf 1040479) (lf 3473689) (lf 14161412144))) (node (node (node (lf 4899282953) (lf 104465416306736) (lf 4899282953) (lf 4899282953)) (lf 4228309023) (lf 9150666052578913616040) (lf 3440993)) (node (lf 153935386165268) (lf 5167996939) (lf 13577312605488510795824) (lf 1376296)) (node (lf 57727112224777) (lf 1728659) (lf 136905708437720) (lf 139653010145376)) (node (lf 64325255864371) (lf 1013431976714698912) (lf 3227943) (lf 8560027915313891016712))) (node (node (node (lf 11476787339) (lf 134154378182736) (lf 11476787339) (lf 11476787339)) (lf 175926223028272) (lf 1941613) (lf 3195245)) (node (lf 105014166282391) (lf 130305886822541) (lf 1085497268139327664) (lf 2031736)) (node (lf 1044931881915957412) (lf 15101272265) (lf 1711436586065756252) (lf 131953610063926)) (node (lf 65424767508519) (lf 7315693637) (lf 3506487) (lf 134149546344456)))) (node (node (node (node (lf 4630585349) (lf 12617678868) (lf 4630585349) (lf 4630585349)) (lf 35737953558569) (lf 16040911047) (lf 3424585)) (node (lf 5435924489) (lf 12027736546106405347334) (lf 9298240007368016167116) (lf 3219847)) (node (lf 1368103) (lf 62127843434573) (lf 1135041812513980596) (lf 139650191573046)) (node (lf 15906152589) (lf 1810525) (lf 3293443) (lf 8855355999663247949896))) (node (node (node (lf 4765048839) (lf 91270471270436) (lf 4765048839) (lf 4765048839)) (lf 1414197357364789274) (lf 136904835915945) (lf 3408215)) (node (lf 253975) (lf 128107132035269) (lf 1144045712696983758) (lf 1294366)) (node (lf 57727112241189) (lf 132505178595533) (lf 16577781943) (lf 123158993305676)) (node (lf 132504104607913) (lf 2089183) (lf 3408159) (lf 1827004))) (node (node (node (lf 900812293645844612) (lf 12751192120) (lf 900812293645844612) (lf 900812293645844612)) (lf 106115691372703) (lf 7449960491) (lf 3539297)) (node (lf 253979) (lf 1679437) (lf 132507192107217) (lf 112161460944936)) (node (lf 57728185999369) (lf 186924762103828) (lf 2056315) (lf 138555109113976)) (node (lf 134702322573477) (lf 1594336947366314084) (lf 3195179) (lf 91268592222216))) (node (node (lf 13758472325) (lf 106115691323553) (lf 62129722662989) (lf 3162479)) (node (lf 8191210140627843104910) (lf 8707854109071898083468) (lf 8121131123) (lf 105565196386356)) (node (lf 15704875146) (lf 761883) (lf 1139548161054703836) (lf 112163608428616)) (node (lf 93696104703966975552176150) (lf 16443580645) (lf 3506491) (lf 104463000387596))))) (node (node (node (node (node (lf 90119) (lf 10738581518) (lf 90119) (lf 90119)) (lf 135802505322675) (lf 16443547845) (lf 3473729)) (node (lf 86871016292486) (lf 106115624206496) (lf 13429788191944845590604) (lf 3457393)) (node (lf 15033704606) (lf 100949364644900102929465358) (lf 8121131061) (lf 131953475846196)) (node (lf 11476967565) (lf 1810643) (lf 14093884496544902529118) (lf 138552156323916))) (node (node (node (lf 10000343173) (lf 97867272749106) (lf 10000343173) (lf 10000343173)) (lf 8120639543) (lf 66528037642343) (lf 3490125)) (node (lf 10403094675) (lf 57729259987013) (lf 13503584177088541573222) (lf 3473789)) (node (lf 100616656707719) (lf 7583965263) (lf 8523800691) (lf 136352327729216)) (node (lf 1062952877562298508) (lf 1024093) (lf 3293453) (lf 9372026976508780085344))) (node (node (node (lf 11208351879) (lf 8560081975002093977638) (lf 11208351879) (lf 11208351879)) (lf 138551351550132) (lf 136905372803241) (lf 3391835)) (node (lf 10671546503) (lf 128107668906121) (lf 62129856913489) (lf 112160789856286)) (node (lf 57728185999399) (lf 132506252353737) (lf 1693419988264583224) (lf 131955220676686)) (node (lf 100617462112403) (lf 193520556818524) (lf 3178789) (lf 747685508200841224))) (node (node (node (lf 2885787659) (lf 15570796648) (lf 2885787659) (lf 2885787659)) (lf 139650863194270) (lf 15906726091) (lf 3178857)) (node (lf 1302559) (lf 100344827939109294114947140) (lf 132507057856721) (lf 1490998)) (node (lf 128104984289447) (lf 1777875) (lf 17114833147) (lf 109962437656616)) (node (lf 1098981675319574692) (lf 1990887) (lf 3244337) (lf 9127264264)))) (node (node (node (node (lf 1204357) (lf 134149948997646) (lf 1204357) (lf 1204357)) (lf 1107986125593821334) (lf 7449944167) (lf 3178821)) (node (lf 1006739465) (lf 11953940561512800755716) (lf 132507057823949) (lf 3375481)) (node (lf 1351717) (lf 131405532684431) (lf 139104664576181) (lf 105565330604086)) (node (lf 11879620749) (lf 2056415) (lf 115457101795695841518534718) (lf 138554572243056))) (node (node (node (lf 11074117765) (lf 1310776) (lf 11074117765) (lf 11074117765)) (lf 8120639541) (lf 108807751488355205487820872) (lf 3539279)) (node (lf 172051) (lf 57729796874249) (lf 132507192058063) (lf 3383707)) (node (lf 126455112851590) (lf 7583965261) (lf 16712130803) (lf 113263120072776)) (node (lf 62126769446953) (lf 16980353229) (lf 3375385) (lf 14161281080))) (node (node (node (lf 1122313) (lf 12617859114) (lf 1122313) (lf 1122313)) (lf 8523358271) (lf 9150666052579048063144) (lf 3318163)) (node (lf 3825393673) (lf 8560262142083443769480) (lf 62129722499121) (lf 136350046027806)) (node (lf 57727649128485) (lf 1080987069898670280) (lf 136905641238745) (lf 131956428636256)) (node (lf 133053122240658) (lf 1013431976714764496) (lf 3326245) (lf 10738532360))) (node (node (node (lf 9597722763) (lf 114361960628286) (lf 9597722763) (lf 9597722763)) (lf 1441187619047669808) (lf 16040943787) (lf 3342697)) (node (lf 10551960982613777367054) (lf 114912724033677) (lf 1085498367919587504) (lf 1687630)) (node (lf 128104447385737) (lf 2023623) (lf 17114816747) (lf 109963242962996)) (node (lf 31339772796967) (lf 7047258181) (lf 3359031) (lf 8707745983091911983112)))) (node (node (node (node (lf 80273610948740) (lf 936830091722686484) (lf 80273610948740) (lf 80273610948740)) (lf 31339772813353) (lf 16040927463) (lf 3293511)) (node (lf 5435940873) (lf 125358017388676) (lf 16175177933) (lf 3473785)) (node (lf 12148056197) (lf 8781650092016033906830) (lf 139104664461493) (lf 123157516910646)) (node (lf 15906250893) (lf 1663131) (lf 9408965512754617893054) (lf 9371810780636921724982))) (node (node (node (lf 2617319431) (lf 15839002732) (lf 2617319431) (lf 2617319431)) (lf 3422904347) (lf 108807751488355205353373736) (lf 3490133)) (node (lf 12080816274) (lf 12101532530700077006856) (lf 1080995317913796814) (lf 3506559)) (node (lf 26940786663461) (lf 7584096337) (lf 16577880247) (lf 138551887888456)) (node (lf 12953460905) (lf 778271) (lf 3490073) (lf 1728568))) (node (node (node (lf 92368171745412) (lf 8707746005082144538672) (lf 92368171745412) (lf 92368171745412)) (lf 8523341879) (lf 1925227) (lf 3473761)) (node (lf 1261038683465875464) (lf 7181295691) (lf 13577312605488242360368) (lf 98967321215016)) (node (lf 31339370061833) (lf 7852302357) (lf 1121531563521933528) (lf 136355548954736)) (node (lf 11363716797751741530148) (lf 1013431976446263456) (lf 3309863) (lf 90169080578056))) (node (node (lf 13624500363) (lf 1441187619047669808) (lf 68727060930667) (lf 3244397)) (node (lf 105014166282383) (lf 8707854109071898132676) (lf 16443662515) (lf 2064508)) (node (lf 1044931881915957384) (lf 16711950553) (lf 1711436586065690716) (lf 138550679928886)) (node (lf 93694038668630720082395158) (lf 7315693605) (lf 3522871) (lf 720654015100207116)))) (node (node (node (node (lf 2483134469) (lf 134150351650836) (lf 2483134469) (lf 2483134469)) (lf 4362543159) (lf 16040911015) (lf 3457353)) (node (lf 5436219405) (lf 13893181639) (lf 1957999) (lf 3375485)) (node (lf 1324087979945549830) (lf 5436465229) (lf 1135043461982748852) (lf 109964048269376)) (node (lf 846773498378748044) (lf 794717) (lf 3350935) (lf 8855365006862502707272))) (node (node (node (lf 9597689991) (lf 8560081973902582349860) (lf 9597689991) (lf 9597689991)) (lf 12953559221) (lf 136905372803301) (lf 3424599)) (node (lf 450583) (lf 114912455598217) (lf 1974385) (lf 98966650126366)) (node (lf 31339370061863) (lf 123709085573321) (lf 2039929) (lf 131955086458956)) (node (lf 131954281685160) (lf 1826975) (lf 3440927) (lf 14161576004))) (node (node (node (lf 109962438189190) (lf 15570108472) (lf 109962438189190) (lf 109962438189190)) (lf 140200686117047) (lf 7181262891) (lf 3162467)) (node (lf 221195) (lf 59928820162629) (lf 132507192107185) (lf 131952670539816)) (node (lf 97318121824421) (lf 974919) (lf 8523849851) (lf 139654620758136)) (node (lf 134702322573461) (lf 1892581) (lf 3244331) (lf 8560081958509419560968))) (node (node (lf 112159649513604) (lf 106115557105825) (lf 68727060930637) (lf 3244399)) (node (lf 8191210140627843072142) (lf 1695823) (lf 8389566579) (lf 109963242962996)) (node (lf 11879669925) (lf 1007691) (lf 1139548161054703804) (lf 131954818023496)) (node (lf 93696104730989123407757334) (lf 15638241477) (lf 3350935) (lf 765699907113009166))))) (node (node (node (node (node (lf 1161938600137375748) (lf 9529917454) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 855784546461073558) (lf 16443547813) (lf 3506497)) (node (lf 113259295359110) (lf 106115489988768) (lf 132507057873101) (lf 3482023)) (node (lf 123158188531870) (lf 100949364644900102929432590) (lf 8389566517) (lf 136351522422836)) (node (lf 15906201765) (lf 1810635) (lf 14093884496544902398014) (lf 139651667968076))) (node (node (node (lf 11074084997) (lf 11946688562) (lf 11074084997) (lf 11074084997)) (lf 4362543157) (lf 66528037642313) (lf 3359055)) (node (lf 12013707411) (lf 57729796874309) (lf 13503521126143666995278) (lf 3506557)) (node (lf 127005875314855) (lf 62127843418185) (lf 7986896951) (lf 138551351017536)) (node (lf 1062952877964951692) (lf 8389369933) (lf 3375377) (lf 14161084424))) (node (node (node (lf 13355835527) (lf 96768163708966) (lf 13355835527) (lf 13355835527)) (lf 1564735) (lf 132506789159081) (lf 3440987)) (node (lf 12282224791) (lf 8560262142083443769540) (lf 62129856913457) (lf 113260301500446)) (node (lf 57727112241161) (lf 1008921229322191048) (lf 1693419988264484920) (lf 136353267253326)) (node (lf 133602945179827) (lf 1585320401457348688) (lf 3195173) (lf 801728703729385480))) (node (node (node (lf 2885804043) (lf 15839232108) (lf 2885804043) (lf 2885804043)) (lf 139650796011678) (lf 15906726059) (lf 3211625)) (node (lf 10551960965571011592206) (lf 100344237589254090412032012) (lf 132507057856689) (lf 1572928)) (node (lf 128104447402121) (lf 1777863) (lf 16980599027) (lf 112161460944936)) (node (lf 1098981675319574676) (lf 1990891) (lf 3326257) (lf 12617580552)))) (node (node (node (node (lf 1138823) (lf 10738630676) (lf 1138823) (lf 1138823)) (lf 1107989974220062870) (lf 7047274535) (lf 3227973)) (node (lf 3288457229) (lf 125358017413317) (lf 16175177957) (lf 3408249)) (node (lf 1315106070263562277) (lf 8781650092566125297862) (lf 139104933028069) (lf 109963377180726)) (node (lf 15906250917) (lf 2056403) (lf 1148555360443678942) (lf 138555109113976))) (node (node (node (lf 13221601413) (lf 1540256) (lf 13221601413) (lf 13221601413)) (lf 4362543145) (lf 108807751488355205487820840) (lf 3391829)) (node (lf 172037) (lf 12101532530700077023300) (lf 140203907735759) (lf 3408255)) (node (lf 1035927981128999046) (lf 62128917192777) (lf 17114800375) (lf 123158724870216)) (node (lf 7583703081) (lf 794719) (lf 3408153) (lf 14161313828))) (node (node (node (lf 335881) (lf 11811618864) (lf 335881) (lf 335881)) (lf 69823350956087) (lf 8855486620552901755048) (lf 3375457)) (node (lf 3825377289) (lf 8560262142083443753096) (lf 13577312605488510992432) (lf 138549069316126)) (node (lf 31338833158153) (lf 1080987069898653896) (lf 1121531563521933528) (lf 136354475212896)) (node (lf 1482805) (lf 8302034753247350751392) (lf 3162407) (lf 6125057697579801018376))) (node (node (node (lf 11476770955) (lf 129755526299716) (lf 11476770955) (lf 11476770955)) (lf 1441187619047669808) (lf 16846250155) (lf 3457387)) (node (lf 86441664369572064459407374) (lf 121510062301325) (lf 1085498367919390896) (lf 1835104)) (node (lf 128104984289417) (lf 2023575) (lf 1144052860663513322) (lf 105565330604086)) (node (lf 34638441930791) (lf 7047258149) (lf 3408183) (lf 107761266884616)))) (node (node (node (node (lf 872488965) (lf 1098959680723943444) (lf 872488965) (lf 872488965)) (lf 3825655861) (lf 16577798375) (lf 3375433)) (node (lf 5436219407) (lf 1630279) (lf 15906676941) (lf 3506553)) (node (lf 15369412773) (lf 1712209) (lf 1135043461982863588) (lf 136351656640566)) (node (lf 12684927117) (lf 2056347) (lf 3187075) (lf 9372080996614564446262))) (node (node (node (lf 2617368583) (lf 6494001601647080685604) (lf 2617368583) (lf 2617368583)) (lf 1414164371210584090) (lf 136905372803303) (lf 3539285)) (node (lf 12080816260) (lf 128107132035271) (lf 1144046262788374734) (lf 3539327)) (node (lf 31338833174565) (lf 114912858317001) (lf 17114783975) (lf 139651399532616)) (node (lf 16174686377) (lf 1843423) (lf 3522841) (lf 1728700))) (node (node (node (lf 109960357789828) (lf 8707746006181656166450) (lf 109960357789828) (lf 109960357789828)) (lf 8523341855) (lf 7449976939) (lf 3490145)) (node (lf 153935386165256) (lf 13893214411) (lf 13577312604388730732592) (lf 100066832859176)) (node (lf 57728186064937) (lf 186924762103876) (lf 136905708339416) (lf 138554572243056)) (node (lf 134702859460787) (lf 843877) (lf 3326247) (lf 6494001586253917896712))) (node (node (lf 1155085) (lf 175926222979120) (lf 62129722712141) (lf 3309933)) (node (lf 8191075032088930599054) (lf 8707800064226900869260) (lf 2007157) (lf 2080894)) (node (lf 1044931881915941000) (lf 16711885001) (lf 139105067180221) (lf 139650191573046)) (node (lf 93696104730989123407855654) (lf 6778560549) (lf 3359035) (lf 87970325921804)))) (node (node (node (node (lf 4630618117) (lf 11007164452) (lf 4630618117) (lf 4630618117)) (lf 66524816023607) (lf 16577781927) (lf 3539273)) (node (lf 5436219401) (lf 15503794375) (lf 62129856929871) (lf 3391869)) (node (lf 1324114369164148775) (lf 62127843434569) (lf 2023543) (lf 112163071557696)) (node (lf 1062952877965000868) (lf 6510321741) (lf 3547567) (lf 8855365009061525962828))) (node (node (node (lf 10134560903) (lf 96768029491236) (lf 10134560903) (lf 10134560903)) (lf 139101174472885) (lf 136904835899593) (lf 3473751)) (node (lf 3691241495) (lf 128106595131529) (lf 62129856946281) (lf 100066161770526)) (node (lf 26940786663433) (lf 132506252353743) (lf 66528440295481) (lf 136353133035596)) (node (lf 1466419) (lf 1843297) (lf 3473695) (lf 15839420524))) (node (node (node (lf 109962438189188) (lf 12752224318) (lf 109962438189188) (lf 109962438189188)) (lf 140200686117023) (lf 109412288176133265261412394) (lf 3195235)) (node (lf 10671579283) (lf 44535388872717) (lf 132507192074449) (lf 138549740404776)) (node (lf 92919941079177) (lf 581655) (lf 1024123) (lf 139654889193596)) (node (lf 134702859460773) (lf 1925349) (lf 3309867) (lf 8707655911099364409352))) (node (node (lf 1171471) (lf 869299194305052832) (lf 110016824881924623630630988) (lf 3342703)) (node (lf 8191210140077751713934) (lf 61028331806735) (lf 8389599349) (lf 112162266251316)) (node (lf 11879669901) (lf 614427) (lf 1139548161054572732) (lf 136352864600136)) (node (lf 93696104730988573316399126) (lf 15638241445) (lf 3375425) (lf 87970460139534))))))
set_option maxRecDepth 524288 in
private def p16054 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xeec2ca458f8776163a07ec3bd01f903de1de80f681f30ef407c40fb877a03ea2c8c3bb0b21164e1dd8592879f0dcc1e7497d8aca24ea4bdc25d12691f161b987c481ff0ef407f429f853e0dc2438c47d10e125e6073837f060520d623e8834878302f41d780d712020f024bbc2d705f1167e2cf865a92eb1a342a248c58046015229bc537118925ce2b288b292e30ee414e837092df17e42dd496d85720dc21e7c3b707520d041e7496b835e1352307c4830ba7174c30746258cb21892483c60b0d4d234e1db890685cf0a6417382b111a618824b4c3ff089d259e29785530aae142c46043c5875e0f124b2c55f1185236605d88d892c7035c458854692c31a3c2a1495f8a9e15ec211847309a125761da80bb01d115a62d880d68acf15a42b383e88c371a4c30d495b92020362478c94101ad14561d5891e8a1b143428a88f092630ecc2b189308d571ab41d986ab0b0d25661db88bc92af22ec2a349558a6614442a949538ac60ecc12a852b0b0d25462998556929f088c4a6c5230a8d22ce1de82611165252e31386169293250c13b4947876e040c1e8492f876a24ba10dc299056506b610d81ad04e9166e2978552800f001c326859a90f3013c06b4635876a096443c460b8cb218d22d5c60b0b55189e3568626928b135447486809287034c4a0c5b10c051a163438684875b0eb4248857a927f14c421b854e927b0eb42bd493b877614bc2c848d98abe148449c469f8a8a0826104869e9173092c05d82711172236249cc25711130ecc444492b92561512471c3b311c524de21382b292270ebc1d0855d12250826350868e840f081c1b782089217242c2a14889911203a249ac53912370eec48d4933884e1352498c521049a238a497c0e9125b22e413a48b7916e09ca495c4330d1d24a606d892891870ebc1d088c2925307e4493c23b0bde17e635085f88bdb1ab42f649258d1e1512346c8e90d1918e6356863906c5248e0df81f892430e04472491f876e0d141b983cc8c13182c304491d8d6618ae343862a923715942c8491980a2035a48bc523043221fa48ac3af0a46158c12a89138b0e23ac1e24911849209c2487c4270a8d243619783c092170d7415949098a66154a483c3a906860f32482c35f01a1240e02880d08b87182c2e145f18d2617c2480c6530b631a4c2d848ff8a6214b41f448e1849e238447348b7916e1aaa137c5ff04dd23f61dd825f01f20e5c2c848fb861612d247cc56d0ad60fa21e3c3a1075e17fc327869d04e60f1c26685748caf196432b405f8176236202ec05d0012017a460c43d1181156620a83f90ab123de211855691eb142c28983e891e7157c2b948f1895212ac1f448ef842e07e22dcc3b30b71232e1de825b018e03e22dcc3c50c9e1ab42dc86ab119522461d988908beb182c2fa48ed86ee110c2ab48eb8c9e23a635686aa91cf0ecc295824f0b0d23961d9852b04b2161a471c58711c31aac35688df8bfe09c2448c3a1112222d246ec0db0abe0ed405f81c104a608ec2fc86a10b7603a2463c3b7118d236e350869e91b30ed412580db01d1235e31a86590d4e15ca46ac2b50c5f18bc469c6a10c3118c6349863091a31a7c35086ae919f0d6c06988cd8c5e1a842d748cb81d20d842c348c98c5e1a842dd48c786ea22f2462c4150b1d230e2b98891878a224434f48c18a5e0eec21b83e90ada12a42c748bf8a12143c1f445c18cb2170245ec3ab07a122ee32b86590d2d22e62dc88b78d5a17fa45ac55d0ae510860108110883f108420f8370916714e42c848b18d2e16d632c85b4915f0ddc1b848ad88b622a2455c41902ca167230ec36706d218720eec0a703ba2272454c06702f115561bb84490aa9228617d85c48c231934308468b88361712240c4bf090119e603280788903115c240455989b2113a2a8c55106d21562334c68b0cd117a62ee830d0f39174e34586748b6f1a642f4459f81ae160e2cf85b68afb15f41c485828b9f012c1b8459788b2165a2cec0450259165e03282e3090619c42cb88a08b33167433c441b8d32173a186c5990ba5011e023830d08360a82232c49b08c611941cc48a78192083a2edc5d10d36176a204c2fb0b4100c6018840905211766018840905250bee34c85d885ef0bec1c382f68b4b19342d248a58b46228e345860e914317640bc489f8cea172634585c8913b13d40e546618b3219841ed479f8bb21a64338479d806e0482045c6ad0b710226044800f01151e663cf87990f360c743ce4799865a0c943cc479f86660ca4190879e913700d444cc40f0241225e27a83fb0a2d2256039846702f5224e34886930c0518761db83cb0b1e0e4c18744538d0e1872228c45307ba11423e9c141026a1f4a442c3b706ea0f42235c3b706720b5c188446988da12d2167c88501fe0386070801485970b3c1b382ca886b11ac234839888671a8431743d7886a0f5c21948918d421942173c2d105cd1f1e1b983b7067a1f1c1c383cc911f0ee414e82d7066e0c423e3c29d076e0cf418847c5876e0d041d483cc83db1f243e281ed0f8d12e6236817a896f12e41f184b6911b035c445c5b90d5a16b2444c5870b82196435a4887881a116c25348858182037c07f488387f6112a440c213049221fe0e081f890fb08942a2487b875e0e741e24879817e03a243bc3af066a0f2243ac02b00f9) (q (ReplayFast.packedGroup 6 0x51c0a6814102b21f3a0a3c14702a604ec3eb4147828e1f4251bc1eb014e073251ac00b002602ca519c009002202ca518c1b50501285e2368a16945f0ce41dc4837884e21920a3c147106d28b62148957078928ae38381c10e2d28a60178a2780da01f2512c06f00f9288e279830b09d928862de83b5053218f2312c37d0601038616884a105d218942c240c5818203f407d80c501c1282e036808692df10c432685cc81f314ac48940df92de08ea060c0df018203e2309c6130519249e06d855f124d17ce12980bf1416036c2f985c101dd287e185834a943b008c03e4a1b85a20c1250cc19f034e285e037817a941f282c50788bc919f02c446749278382094c4938a0a942b02f405d86be934f148c290871a91fb269c1e6836906d623f24d3c38b0712097c4d3825f0b2127fe1d489fe86c7114c1b14a1388fa157c2ba4a1186e60d141ea4a0b817e282a4f5c0b113d5283e2e085f2941b14044b24a0b84a6245a321c6430d4d233e1d288ce91af235c1ad4a098b92168a44ac6a311e51e5e0ce8895034d190629185210f2d17d61b583cc858317d432042b785820adc1b848d5864e2352495c505074624aa1acc28b06b1241e48388b492eb15744ba85869177151445d83c293d70e944f54a07867e0f42502c1b5034d280e2fa86b6940316c406949ff86860f424fec37307991a3643e868d12a527ee2cc8482816f14cc47640b5816e003405a49f989fe15124f5c0bd0a0e27aa4fbc419026127d646d85ba93e7002c02b49f186ea2422284c3ab06ea14224f7c8db0ae50056039801493db0fe42a849eb842e233a4f4c3870771074606880d703a208ea4f3c0b1042e034a43cc23310f1279627b89db8cba21f24bec5ed0b59160601482948a1f196c2d580a08a131594297897d0b1e09e42cd85570b02143c284841513b51106220855093c7036c4ae49e1882a23e24efc5910b26166c2ab856d0ad610541fd83e88b73036c12b85630b71277620089db88c20fa2324c6490c220a324ecc5b501ad275e2b684b483f711242ab41e78106039a08dc6530b62193c2f680bd01a6035c055804d03ce05d40df811b03f5275612e88f90b2126b606d89ac93a7052c42743c1809e0f02309c6130b99274620182908d6b163c2c8849d048e274418342a185420dc2350c0bf0d41189631286b48c2b236c30a49d18c5a170c07549cf8c7a1ac24e6c405051d272e32b83c493930a7418749c7895e163a4e2c2990cfd270e2228556938311142a849bf86de155a4dec52f0aad26ee2b289b98a5e163a485c61b0cba242a44bc1e3112e07aa45ec25301b622f24dbc4a1136b0c1c182835f06fe039a4d9c04102e526c613080f891ab0a2c1d188d506b124ae495835a935f12742c249ad84ae257206ac0bd042e03524d5c02f052118ee1d980bd0a5618ec35a8584935316c433649a786de03e24d2c2990106269433645438a860d6a4d2c61b05652416058854313450ad615a82b306aa24124d1c3a50162141c1ad49a18a7209842ca46a181b61a824cfc03d00ad26762ae89938a42264a4cdc6b1017a18f24ccc0b1119d265e2ae8584932b0d842a24993894216124c8c2f5005e0a4a466c8cd01b124861be85848c6b022c47489210c69197e22b83eb0862120c32f8666931f18ac182498d8aba262e29085849313009402b498787ca145a317c2b50c5e0d5a472c63d0cdb16f4314866c916325e4458887c91b3096446c88e4930b158c4c1c5210b0d2536112894c930302f410b80d692f302f411280d6926f14844894925885e191c333490b89fe109c485428985120d5a337c37507a90326064866e91b31ad42e080ec914f0dd41dc45778aee0e62311c8eb07890b96145835905ca188c319489b853224da444c5210aba161a269c47d09a51f4e20282908a3b0b5c18745198a3a0f8428c46ad89fe0e941ad88cf08660d8449246a18ac6094c444469b86fe0c0a34cc41d026110d621a84b4800f001c32446938a721642348c3fd0521150e46680d0824b049445342af8a860d7415746878aca163a33fc2d1060107660ec8161041919ee1fe828e878308841e040438192010c1b8467389ee11cc2b8466f81860052336c3b112f10b3e1de82ce8cc7036c46c442187ee1082240c3eb0901196609f87d28793051c44d40eb876a03aa1d7c3af07910c0e1d883028b0f0ecc2c340ef876a03ba073c3b501cd03b61da80ec8b130ecc2c44585876616122c6c3b30b190c261d88308860f0ec4183430187620c02182c3b10609190e32c86428c77196431d46478d36191a2e3c69b0b8d197e34d867288bf1a1c22f46238d0e188a31ec6930c79197634986908c7f1a8431f46218d4218822f5c6a10bd517de35685f68bfb17f433f464d8bfa19b2309c5fd0c250a6e326829a87b71a641ed464b8d3219ea22fc66f08bd0f6e32e83da8c93198c1ed46478cbe0f6a1c1c6490705191632383828c87192c1c1463f8c8a0e0a1b1c63f06c5190632183628c7b18f41b1463b8c820d8a30ac63b06c50a6e30a829a92ff148449cc56301b624e2091c40f024524361d7890c917b02fc074c3b501d10f0e1d783c28b170ecc2c5487d8a4621f229bc3bb0a6d0f4e1dd88bc87a30edc1e943cd876e0f421dcc3b707990c461dc831087ab0edc1ea431387720c4a187c3b9061d0c561dc83148b2b) (ReplayFast.packedGroup 6 0x8c4498448d891a0fa256cc0b1042e233256bc51313d917960d985e5061a00da2f4c5e911512b56297859295a710642ce429387fa0a4a568c45911512b3e15d828e959b003c00580589597003c00580549593130c53044c1898229822ebc5d70bc22b1e090800502f10b265148a2705912b161cb80fe94f3087448848cd919a0d6218dc31b14f124863f382ab10c1004e0088013010d029605280e2923b0b8c44f4579804e04661ff81188aef15e42bb41c989ea07222cac0db017e094c077458d807a015c005808685670d7c15940cd86be03341594545846215122bec25b05050e060a68a3c80b701040af805a8543107c15041fd8a5607f21bfc2430af90d461a8851a861314e42ca40ed860e0c141ae892081d703b4075835f06c20dfc1c08309123a1632561c01707d60b8c560c2ab0519272e12788b711cd10fe109826c887310fc21c88f8936b189c04589ca88e3020c04586270d36091c2c9849d136901d6238807493ab14e44ea42e786320b9a4d7c35d0b190c560ed84f50a350a5e0d7842b01420acc03f829706ba26bc18a458781b623a404585630b0d1e26041878881cf020c0738304957f05940de4abd880e146a55dc5310aad2ae62ae85748bf713dc45a458b8b160d742fd478b8f1612843c44ab5809e2ad255bc33507812ad611080d68d37189c045808301da03ac1af869a86270b5c189433b85ae0cec17c49b7810626da4e5c0831369253e1198a2c866f0b5c19b89c8910714e412e85928f2b10a44a7450d89421c821d6c565075a14342c7476f8ede094c3ca444b8a6e112c441857a83b305d40ec8170904317f42eb46079396181a32ac7cd103e04e441044d58caa13521e9c3d306d2246a09fc13f14a927be058870a875b15941d649c58abe0e944f742b185320c64158462d805602ca073c62d0b86039a49cc49d1389235e1d288d6855f13fc15748f38e6a0a2c3a04805846220b230ec1b104e5135e49c84d6895f0e9427f88f2870f0224402430f8c3a12bc19f838707120c3c1b6858e938b0c644e24ab387420f12558c5fd0b991ab605886ac864f06ac36942af864e0aba3a6c47d0e990d5e1458356855f0e8c1458427055d2a8e1688aa286af0e8c1ab429f8a760a7a557c403051d20c61318830955b0e9c4794aab86e60cf41dc42af86ae18cc21984530d1e0aba554c1b104ed2a9e04182d1074e0ed406d824b0abe18fc0754aa593ea22f2551c31d06052a86213894c8f2708b411287928b4f169c0504a9f8c0609d230ec4af067e281c30e83b895370ed454d4a9d8a72163a54dc2d10106039c31fc63f0b75235e05888d688970fe42254a9983d610045384a9789fe15ca1c1c62b070522e611888b889370f7424d4085807a021254ac20f040e14d40e54a93836a0a1a548c05d0f99191631e864482b305641474963809e258a228c2c308a128de51b81e4825704a40958049083d01d603a817a94e705dc0b8841911051a9653986a4940b044c502469185761a4224dc3e309352a3e01e80549073157441c469384ba1a4a28bc3df07ce145a061c207041e030c0e5454982e615240bb4295805e0a52544c3e115112a3629c8592907320e444443e187c20f9c24d4a8b880e0462544c4010a2d16f62de85b110f12a1e290892e925708b4495495d92ba05da542c1b905012a0e08a81a6936712241f4495d9366015a2a4c04102610826104854892731a14302492f817624e246fc0090016021223dc25111be022c474847a91bf08c446f46ab8a42094413a892f0bfe0e04355447b84a2260c1c0895c88ef11ec23b86469503044c0b84a7f807a008c02c4a7d8d5e17e411d4a7b874618fa53cc4a10b16247450d45f583d6078c27a81cc81f703ec07e838b0be924ae058892a919f0934124871a86b30e8c1ac45078a0e233a509c3a71425236605f88d8946308f45184a77847e15f2473c55d11cd28be1d48a2e8b370dd42cd49b1818e26c247ec10111f929d61d588a6908b158c12689828a13142446345fb894218942c445c1847617ec2fc85c10d5e2112539c68509ad1a7e290869f116929c60f581e309ea145a2bec5110af9235e28388d690731abc46d857081c30c6c07047dd847a0a1a3ecc3750cb30ea41e64147828e1f7432c883902961f62422c0db0b0f095c2c3836101d120f60dd82868fbb051c3ee883d02722112537c0c7041d29b608981b502ed134e11880d288c728e424d84630b1d08e619684d2846f08e41c0823693bf0dd429789de91d723ac4a9412f82ce04ba535c2c300b1165e1f98596825f1064020812e94d311640bc49638176258a533c41d0255299625086ec94c70114094477981061de2530c45709051dbe12c876e94bf16e437b4a5d808204b252dc04114b3106409646a18a561a8252bc3a10b71295601a8a4694a7058c528c041149f10740964a4d88b605e2525c4c7149310342184037806e291e20881208917122c1f44899806e2262522c0730971290e32685d6914310742ce41f7914205e20fac1f706c207d2520c019022128fe02580450621227e1fa8a3d113e120a4b7c40d07de25bc51e48fb88c2107426d88fa947b00740884a3b857a00c2513c023144d28e6230849a8faf0afc1fe802905251f461fc84010a9d0a4601483fd057e0a423e7c17b03391956342865482b3100c202857c828f))) (q (ReplayFast.packedGroup 6 0x75c054889c8c8327ac3b94639869219641a6462986c22b922eac3f5148117460638a948b87044c44b45bf87520e622c5c3ab02060f422bcc3690d0d0c7e31486b1063d15ce29180bd0c7109be10e826e8a07158c4c9444389fe110a23bc1b10ac6093425088b688bf109c42e40ed8abe0ec416880ec81bb01443f3400781ba001a221c57311b62582203c2611166031c56241fb86ee07ea1c6c0830ac60c94183436f82aa050c423436381762a6a183c5c30d6e16fc31584a104ae26bc183431b87560dd44a3431586ea234a16ac4c315710b364fc84ff138a1a3a14dc23d140908e60b68578846b0e3c1c6837083fb02ec16641f9891e26ca0e6c5fd0bc1051e203831481c303d4042401384b6097c00980e10202051c3774175811e20220a3c6e50dee1bc4475887681c327dc009825b04be091c0e680e1028e05d41b9895904721e4432087850f1a1dd44c286b10cba1e542f886b30d5e158c1d980bd044a21f44a681fd03f218f428184fb084a00ec09085d10baa191c23b829b05aa127c22f823514f508e600986f10abe051c070825b04be08e43bb8787074a13fc23e857113b61a8a11cc0e1028e091c1d284ff107207b623e86ea82eb051c07081cd0026097c123877d0f061dec4c286af11b605d4509878082eb091c0e6825f0f060384009877d130a1ac432e825b0ee223bc3ca876d02ea1d920a3c1cd079e1ba2070c1cd01c2051c3bf878f06e62baa0a3c8c70de9038600983a50de2097c37b81470ac6073412d824708fa1b9437486f30a5619bc19e86ed04720c6c07041cd84be1bdc12d86e500261bc44a986b10cba1abc46d852b15ae07345098146839b1bd446386f282eb08fc54941478de61f64375413190ea0672095c6e905161baa07cc29905160b44158894b0605004e07c810113fe284412d825f0026231c1d58a070de61bdc37286e90dd6269c37683b3017a014414580f785320d8c158401384b6097c12380130de61bdc37286f5044a25d2009c0f9020227fc508888506ea19bc1c5833f0886279c27b8131122a004c21186eb0c5e1ba2009c0f902022844442838b06ea19bc19f8443026224541c2825b077a04ac4f3855706de14b407b8013039a05d40dc8287028e077c55e417583da1d8a098c375086e0404442838b04b6162c22281bb02ea0dbc098804501ed279e07c8101110a0e2c50883750cde0cfc22189c10f9a245602783c180a21d9207cc6ef04b6097c07c86f30dee1b941ce891481f3096c372825f048e02f437b852b01f21bd41ce83c114fa279c37143c194ee144424889c10dd60f043694af584322162560c247126d27de4fb86ee94fb091c2d685ed0c861b8a4fbc82f13ee280e12086f493ef096c12f82470dca270e07c86f6937f088441649a98292211a0b8c17113ee05da4c5c56314f9243e12a88ef8a5623bc4a9426f8362093c128826e88971594225462586ea255218fc299063e1284312898a8d2f13dc2bd42b380a2109c199890f0d2a1a5c22985b505650db6028836c934b14cc2c5499d8a66270a477ca030c8702f40e088ee8b170dd44e140eb864a03aa128c8e90c4e1284192858a81d7094407540ed8c86284a075c4a101da020c07548b7916e1622345c68b1481263e4ce82d10942038411c86b3011e263a18dc08f063518fe19f83d4888701742c68445137e03da1b6c22711990b1e1ba8345088623b42a8836d058d173e1308a8c8b2b020c1908299017626a448c458181b618fc2ca42cd80a22692163c2c7059a10142c042a18b9e0a824eec2c3069d24a60b38a5a817f02fc49444378a6210dc2ab44f18a6214b427989dd09e1072e1f2853b0396082a412c2171049006e00d8ac095e709741074ab5817a087454fca9f123110e629783770872155a4f0c52f15aa27842c84047808e03fa173c28b05cd298e1dd8a6702560e3c4dc48cd81622332094c0bd156903165318129001203121e0c32b078118be1d1862e8b4f020c4da85a695b3014456c4929838224a2521c38913711a4617686908a830ff44d543d789921504156815b07ad1e76207843114861e724f4c64b094d274601489d084eb01441188333084e09d4301861b0b620ace159891881db170c35b85bf0c56020c25080ec93930dcc19e89e9139126861bb853303f526560228086925b26c41cb89a0843f092c10f892d117925d627f852112e9134e118899509a525064a080d895e3008c02b8aef801e01f2576c37502020f52575c10112b11aae05d82310d552a7e2d88a9e911b02ec117888c958f0ff42a742cd86ee0b32560c3ed158122a6208845b158d134623e84d087b3106c17d879d07b222a24adc95b078925ae214896a95d311640328079144310240bc40df84a6165406d80de92c7148c05f82530106036c51080ee914b229403c48af885208cc4b1444d889e113429988ae93c72164421813710952236027888d13c5073612d81cc8c5f0ca4145862e95cf0fd451e4ae58642186c2d8821b0a7e246211cc4a1064a157411c86810b0b189c474867f06ba1612571c533041517ee2fd89f095c323445094ad7844a243a20bc375075608fc53b851115ae105a53ec1c114fa254a56fc60704e529e6025812c918323042b589b8908b0e843038a788aff188c42244178afe15442a984170acd238610e88e095bb148411888e295b7) (q (ReplayFast.packedGroup 6 0x189420b434187560d0428884178ec21bea1a0c71d0e461474392426384c61dbc42f41d1820e0d04377850906ea29d43c681d10c4a14cc4f884f710b2155c3c784230162033c37f87e70c5e0b0c37e41d187561e64555863b0176036c2b186a10b0e26b412b870f0b5a16ec20b80510bf2074437c47998c761a844d68773071a1c4a31dc71b082e18ec385478d882e1af43b0c0b10f1d14261a086bb0dee02ec4bf86f289371d0c145873688c7294c4254341820e1bbc284897b10b21bcc11286e484cb099442f824b0dcd07b65528a12820f0d0408381ed0d921b2c36286cf08fa219c24d84630d9a1d844ea88210d7d0d0608381ed06821bba232c34f10c50d0637a86f10dd611f443384630f6e1eec509869d011622f4379834107120e5c232876188021e321a0c6930dc9082627f8208820f1aec41786e703da041c37587610eae22e402f87550b760d042cd47618dea1cee50989f500bd11c623885fe86931e641a4886288c714bc231456f874e2ae21a0c8db09ee2ab20f6c56f03da1cec39e86cb0eae0d043ac473b8dd61bd435d862b0ded17ee40488390ff107b60f6873d0d961d5c3ac83a70d42161c33187730d3a17ec3aa41ed83da1bd22b7c56f08e61d843a8873b0d9218ac3a947618f4a1e843b087a306830e9c2c383408adf15bc433474d90b2210c4f1814f14a61f9a2b7c7510e9a1cea204c409149911be237856e888714842ae84428c5718ac50946b380462572315c5870d390c96072810283cf0e3425081e7064a0d8431586b3132d18ee10b88588a77128414c863a824f14ec093469792fa245a28ec44b106d12ce259851c8327064c34b479589fe0d6a0d6c795112606b221ac0f108691516507877284a709c44498544817f094c05f48ef8822129a475c3eb11dd0986130892c87f714cc1fd48bf8a722bca44cc01911311a4617188ea87030fbc1c0402f805e1a4245bc9bb095212ac45f43078ac60c1a05fc55f017d09d60d88274911b092c446465f881a197a0fec32103f9159e0d8824d116d0c66471827106c2250a07cc31901f114c62ae88d68a5b14c429681f8834307e40d0454f836e265221ec93f0a9e10f427285670af50b1e18a82c684a309442ff47818f660dc228ec3a90f01107e19c851c86e30dc420f8a789283250455442b580a20cc415a4823837a208a46ac42311a9241e1fe844e86b7241c1ad448b892e122a135c26b10bd257e04d87e6927b0594453c53904c229ba0d1c023159a01f20aac19f02aa068a26cc4e509b2290c45342b7856e0a82481c3751379033648183330199126624c893c8b6716cc27b868512bd274e47a859a8a2314442cd44cf88fa133a231c56508c5028602883210141226e1278ab48af3040c4fe45698c060d842b44535893a15e21a0c69d15710c7e199831f0c3608d6028889a808f12ec13080c70a720d041e588b30b9e0e5c0238234841714d41054995888a044c2a4498f82260a6c512819e8fa31484196847d0aba0e9c4c7400980122bba1eac33d07a91ad629787d108c513be041829906421ad216cc99509de0a4c16b82d8928b096c13f42f984b60a0217ac591047a156a149c4f305ea0a4c17c4503884e12844a28502938b214413d885e9363161c3278876897726c41cb88b285b30b6425d494f8a42253a4dbc53904ba16444d4855a891b06e43ee4487890e123203dc07b150526be2118a6c935308f4542498b84ae036c4c5484984c2277a0ddc4450375210611e8a1882ab00b408c41538fce210c0a98864825f05544d7812f1076213c09a8848907704dc4d44155908220fc0aa813d0faa04bc41d49b3935e210441f81550fa926be4d787e502921f824d7c14f13a520960e08824932b13bc20a84f2932708fc37145c18ac6036c12b85c0930f13dc4844293805e0a4a1eec3dd130d0a0e4b0823d050515e62bc89588a1f0cd42878876925b14e4063820f125a228407e4087807a2b2c043476b866a0cac3b54991836a1b4a4c2c0c1018e03f42e881cb0b3925de2ad869292c314bc2ad85908caf2b844a9437f89320dfa278c6571565029e05a80a703c906ee4e081bb09e2155a4a5c33f0cdd251e01e830b00e523be25f8a6091d70fcc00f828c8cbf12fc32f407380e6021a44cc3ef02a6044244bc065027202ca439c3ff02d6113a42ec8df151d211e15486128ee30cac3b84839944e1f9a410c22510b1049e093820e902f09e44ef47d984ba277a3cdc22b0db91e4611680b10a0a205a1fdc3fb12111e3e05a881a8ab7156c371478d89fe21aa3c2c107105d09ae13588588acb14bc1ba859b07f70fec2ab455b8aca156c46b478391422a322b2c5650de91e0619c82d7132225da352c47d0d4a284a303c24d0c0e09c23bfc3fd159d1df60a088988017002c0bd477b82be297208fc411023d1dde22d8a4d098e10342f085fd0949137626e8461096918b60b18a5a86a70d4c3164037882200dc41084a68eeb16b406c44b387ba0f7c259477186620cd43cd476d81ea09ec081476589fe21ca084c58b0211176e1d483ab147102ce22d8a550bb605e2053c0a701651d8e1538612851f0a3c4e68ac68d6f01b418589948d1f138c50f46138042184a070c07301c1016e013805a864b0c944db42e587460b92343c16714b919661ee83e50a35184e1fb86130841191e1fa81108153) (ReplayFast.packedGroup 6 0xac016807d00da0bfa015c19f00de01f4015817910350bfe049880882f31f9c0678858806f0fbc431880910d2131417f845b110e19f43348151081a00dc218884b0546058c56640778842171420d82fb115222b4425880902ce29fa033c84310a20efc2568865029a0c5c239807703122134169886909b6287c1a7880905460af403388610842184c2e2839d075e0bec32881790c42117417442d3895a21941f7814d068e0a8c15e8a4b05a621821a3c4ad10ca131c0a6834713a20bf4430888715621082256c4e513b9102e1f7814b0b9a193404988388807210c1f787e710a2052c1a784db10d2100c430892114960b4e33385c7084100be4218851005e21841fb83bf09ca0d3c1518317029611cc03b8a410c2617141ce83af05f61944049862110120ba441b82d310d229340c4884c880b0ab40a88864866305fc42683f508b20ab4432833105460af44308821084221a42e6864d07ad0cc61568865004605fc426834f09c621a420681b714fe016440480410bd2212a156c4eb13b907360998185109a0734432815782ae21620e6c45905861adc1a7834714fe010425e84df05fa2024425886915a2073447741d190ce21441df81d110c613340c2884d08b20ab4151833110ca13cc1f584050ed6057c425433190c6219c148816d10c20b743b342ad877e0744431877109e615040b683310ed107464288867147621841f98185109a074415182c30cc2219440484cb15a21e742ee884b0cd210c4205877a83a30614426885110ce0d3c1a382fd0f0a20241568ad110ca13b42ee84ad061a1dec0e842ad897a05b435b84df00820ab443446b7804629aa330c86710ca0fac42884cb030a213422c840510961adc43484ed149610341a5866505fa27a2202c40f086219342eb43fd908614743f343d7897e2922155c4bd09d6138c43288690556292214ac8430fce1984430851d0fce17542e6864d052a0ff4202886510d60f5c42c466190861f9c15482dd0a3a184a27dc32b00f1128e0468808885b1f9c25188430fce0a8c08383bf12be218c15d886502a60234404868f10d212fc4b7439f909a01943d2839f011e202441b8869098e116c2068a4d0eee17743348661149610b4292815709f622ea452c8510ff2027443147a3854618bc1f986910c2202743d2808f0cee218c03288090f46213244bc6910c2219dc1f98107077e1e94475806310d21a3c4044893870205342e6864d011e20e6525880910d220de26d8a1e83ef054422d81f7084120863478a531012212c09d83d90b8a10823d2c01f114a0a323d1c2c3128e219447588688f431674404450d8ec2041c1df850d10ca22642e282fb011a2024347818110d22934426450d89d2041c1df8181109a02341a58809061622ac286479990861f9c171861302a604e4425878f811a22ac4044149908610840a4885888cb1fe44288107077e0274232478d90a2041c1df834702ea1e16013803d144605b402c476f82be2942335c41502da25a2324c7f9094702644284031897a1f9c08383bf0136218c27584e310d200c423fc2fd068d00c622b8865081a1f9c083847f10c200c442181530baa27a42e2447f88ae10341f5801705c60aac561860d0c22192432586770cd6128c23f8431085a14841d0815b09f222ea3b0c06503022132350c3bf069e026c431454190c6219c27982dd0a81100e20189aa8a83150443042e185c20b7c43389d110c1139e27388648c770bfc3a2462f85c20b8c4318625857a21822c6c2e10dd515e60db86d282a3054442c451d829e2162286c869112e212a0d2c867109a1164099816f02d2058c43281a51096289c20785e9101112de0288730855b212c22b803684c7104c01d812083a31df442541a9861611a2083c10703a21bbc4178101035203d442f85fb0b760c3c4598389123e163406ec0dd0dd106a60d4885110120ab4049808f04c50ab60d48851068a105a0d4c82f020206a407a885f0bf616ec18788b30b9e0e2427184e1123e218c432858d0fce0ab4396831d0e5506a60d4882f02021bac37384b70a3a1ba4203832900a217ec37b88630fce158c56e83cb00ba267437944b7868a1f1c431831d0dd9074608381d10ddd0dce2b1853a86931434394429f919e1ca412a870c83a31bc44178101096e20bc3db87bb0af20d240e883730c4a031c45985cf053e275a312c1010dce1b9410e88588b771b9c12486e48af320bc08081bd0af203d442f85fb0b7622cc2e7893d07120c2c4328aab10c61324453832d10ce058c3958aaf124116ee0d4851d067a218c19686ea8af320bc08081bd0f8e15e420385bb10be17ee373824d0ded16ee37382470dd61ba4196805104ea218c3f386f3079605bc4a845798f8e20bc08081a90a3b1b9c288c6e90dca14261248ab4896f21441eac1b10dcd09961b983d484c71f9c57887f883a312dc4348a650ded041e08381d10d761bbc1318264882f142443141d1882e041c41786ef0d7614440e888508a2306a44e282570ded07462848863067e0742284c09d012e027c2fd41d183a21aea20bc1070dde098e35d830f03a30224404815981061bb2083c10703a21e141d5857904c60564430826506831b1414586c284c7098c1d5857906360eac2258865068222e437943418d961b3421386c284c70eac2bc86c106821ca41318a870e4a)))) (q (q (ReplayFast.packedGroup 6 0x178c0478079101201940184005800600a417888430ff20bac430801f0056214416d81490b8a172c20d85a5011e01e440480050066212c09a8a468067059c569400390a200cc4318003006f02743fc400390ce00dc43283eb10a2132c001802b00520b6c03e886710d2115c019803709e6218c4288865099600ac001802905b601ac47586710c9600e4425814111de0c8432f4039807a21a401382db00dd00ce433803710ca0fac42884cb000600ac01482db00721fe401988690ede212c0a0840f00d2213402dc94702e900ce43380290056000c01b80390ff2024c428886509960b6c22b840d11d619c420d82fb0c96016c42581410efa22a447781211012213417e803300e5024e01588510f46189201cc86710ca0b6c176803907d6214426582db00fb1dbc4258141081e01a40c2884c80732184433886510a21ee4434807d10960504206845707d6132c32f88eb054a19c433a85990836192c1ed86690bce047c09084a50a4e158421781b3049e00e44e7898280fb009c4338851008201be0af80590546055c32f40378056000c0b6885114b6212c01b802b000605b4369406d858601b201bc13d10b1000e4288003006e13cc4338863099a1bc2034c45913f6175a001c86710a200dc43184cd0052210c1fa82db00d2212c09a806f10d2025c4048a45109a116424186710cea0bec2e48a690006191a037c13507ea130433886750836172452380010c8d01ae434886300522024189863a806f00dc0d34069925200aa01bc86710a2210c1fa802b00520b6c01182ed10c2008401b88650996053432386130b8a1734151841b0b3223ac241886908b221344a388090efa212c0208056806f210c010886710a20fd43dc802f109604d432385c50b9a106c17d8599159221a450b884d14d2098c002806910b100be02081670d6d00ae01587e710a200dc01482f1005d00ae3f38851005e21443f3803710ce00a4176886107e600ac3f3885105b60614426845900d62194265860f003501ae015802910a21f9c037886905de105426f87e710a200a43db87bb012620bc404830b01ba1f1421a810480d311641f985c50b9a106c17d8599023a29a424281f303e201a403583a50abe1912037c2ed10c20fcc16d8ac90ce219d420d82fb114604fc00d884b10ca10640b08185109a2b443d0402b8fce2144014802b005e2144421814b05b60bc41798863108e2182015c7e710a200bc42887e7005600de04f886280571f9c01482db10a2219c42183f50032052c32385cd0b322b2443485cb0c220bb4430801b10ca1054015819f03520bfa015c4bd09be120c22b8868805300a401b818f00de218c03e82a3108600a40158037032a1fe400e8761020e13ec2d185c901322184148886507de054451e409987ee0b7c3d2407d805200ac01b81950ff2041c4e882e110c21cac19782a709ce1cf2037c8430056041c1df8037005213a41a782bd10c20ab443281950ff21d840c0884d104207dc434403790a2105c03e82a3005600dc51d88610052066c3fc806f10ca0fb418b8851020e0efc0c3839e80fb041c1df834f005200dc0cd87f9030e2134032806f10ca041c1df84bd09b621a452685e10bfa11fc443406f806e00a40cd88a5005200ac08383bf0959019e2d185c9029100de4288417108621440158029020e0efc03387f9006e0a8c161886507de224a01bc843020e00ac01480670ff221441df89d110c2052423285c7097a139426d85e310ca21a4047814d10120b4c018c84d105e038413581b2805700ac018818f005100c63f3803110c600dc04d87f8806f00ac0ca802880631f9c421802b0052065428687f880571f9c428802f0056066c014402b8fce2144015802f81321fe2015c8510fce00a4083802b0546105c4218851077e00bc432840b113100ae4288029020e105c3f383bf005e100c43240298056219c3fc806f006e00ac3fc8867020e0efc01882ad10ca00a44218169004e28ec43082e30db601f4151889680fb016402080719096051442c4029820e0efc01b8031055a219401587f910ce00a4151862f057a225c4304029877e0ab4432834f097a138c4348151081a115c1f58ae7123a17142e688610b32193401487d3090210bc43584f907b500c601587f90fce128c3f3807110ca00c40ad8858806300c4151886700e221941f58037020e0efc347886907ae1994325840d097e115c03e834b05fa129a03ec579006d00c601b802b0ff2219c08383bf00620d3a038c0710fce00dc01587f910ce041c0b584eb11561a8442582bb10c20b8c36d814310b101c601587f90fce00dc433810700e200c43504071806e00ac3fc8867054610b43cc886080df1634431406d89be19aa01bc851082e00dc3f3885100561fe44338107077e069c51d88610f461e341a7403780561922016c04500e500ae0158867020e0efc0bf818d109a210c0168a270046069403e81a300e201b4431806f02f2219409d8463006d05e6431810705220ae4430831105ba0c8c39c406f86561b6a036c405066100b60c6884302fe21341df87e7052a218c1fe85d50b8a0bec0168ad1101100b60c688430baa173432685c505f6106c1fa817f109a28a4347886110d20aac454834f10960a8c45583d710c900ae015802310a2219c08383bf00fa01bc0cf81d1039a105a015c8510fce) (q (ReplayFast.packedGroup 6 0x11ec36540678a0a02c426940658a4602f443f406387460b9a030c299076614ac4cd88e680b713fc1d2835a80b3234402bc3a5152d01261d284ff0d3d0076476801c807f02c4371400f801e27ca01ec1fb00ad00e620089ec8063106452c804b006100de0138a8a806b152c2a6896d00b900ce1bb85d880630124226402f85860172015c8ff03f500a6028873680470f543784021864e1b9a00fc6590aa10076359817680370324106401982b21aea00bc5950d95001620f8367145d000e01f80548003000c000818f000a000c3a6884300020014001802905b6005c3f3801b109a06543fc801d0056168c2e4811108420fbc430886502de0afc2ac40179086000c000802905b6005c425801f10c6006c42680190ff200ac2d185a1061a0f64010401980320b6c179886107ee0aa4146860d08360254010c8090062216200fc843000200a416d82eb05e221843fc83f7003621340158a091481006e00081810005005e421804d000a00040018029083a137416b8017147e04b40b288650302008442640178002001401482f111f61fe4017880880030014001801f10ca005c000801a802f008c0148003000a219c00f886507d60b6c00087e714a605a4013884b081e005c43184c902fa213422c85e90906202433a803d0cd201641518430802f294c4258169002e20240be884d08b217a200bc30b010d0006019884b000600140148867003e219400087f9002e008c16d817d109a19e42d1830d079100ce0148003000a219c00f886500021fe4011815d1142128a011c01f10ca001400188430046054c09d8462804700a4001800510ce007c43280010ff2007416d8ae70b9616940158079109a018425c401b8fce294c038400180020634421400182fe213422c82db00361f9c529884b0276294c425840f02fe213422c83eb0bd2202401e8a0b0616218c26484830ce219d420d85c90cd2191c087842f00022bd4091401b87d60b6c44c85cb0b9a18442cc801b0906218426482ed10c5007e4338005000600a42708415003e212c01187f9006a00cc001874d000900ce0148003000a007c42580230ff2105427088670066210c01ac87302fa213401a87e700da0afc17b403580520b6c00b80350b4619e201ac2a311461a4404d88610576218a019c0290006001400f884b00461fe420a84e110ce0b6c00e8ae70b9616940158079109a018c23488090616218c17b809b0fae1f9a011c867031a1d340c6884302fe21341fa841509c2008c40483d90b8a175421087e710c205bc15f890680470634421885900661f9c0b78023151d00ce52085c5083600c601a882f0eda217c0f7811c803f001420a800309c200a43db87bb14a622ac0b287e714ce04b40258049089a0f7c1ff84b5111e1d341e04005800600140c7801e805f02343f3402180520b6c44c85cb0b4a1844015801b10c20bcc3fc401f90860014434800300520b6c0ca81810ff221343b0845b144200aa002c86910ce115c001802905b60014432840d097e23ac33882fb0c96007c01087e702fa21344568a4d094e202403282fd007a282c3fc4021803e21a401482db11d619dc2d2800300520b6c0be884d031a1fe4032801700f1007e434802905b623ac33b85a50cea172433882fb0836000c42188990fce007c42688ad101200ac3fc8021109604ec454402b803a19e2010c163007a282c19b8a7e803f12fc22b8843000600a416d817f0ff2054444f400590ce21a4001802905b600140c687f900421f9c0be884d00ca29342ef85a500f2007c3eb88608043000c0c687f900520b6c00b817d005d00164338869000600a416d8843000a1f9c01087f9003a00ac017cae9109900ae4218029000621a443380050fce00843fc801d05b618b4015880900c601e42d185c913c62b9a015c16f007a01cc19b805c804305bc42183f508ae0b6c0bf884d0056212c20880211012278c2f4402187ea00f453f86b705460afc4318861098200842e9828c805722ac017880910c622b43cf84c0800b210c1fa8869000a1fe4018884b0f1e000a002c3f510d2000c002884d0056212c018c035027210443458120805722ac40488ad0bba172428e85d4800b05fc001c067108621440158865029a0014431800300520b6c019402b90862144014802b000600c400288630072213401b885100d2212c09a82db05e6008c43084210c26171415183d900b500e60028863000600e44284069882a1a1a01cc189006d00c6002886310a2000c01c803080cf0014431800310a200e60cd803680630014431800310a200a416d8843006221940a68033813a1fe4179876310c100c6421800510c621440188097101100c6002886310a221a4001802b00520b6c018884b026a02743fc82f3031221844268613054601da018c0330055001600180050056009c01482f10ff20bac430801f10a20b6c018886900da21941f68039109a019403c87a50b460a8c186876f10961df402dc99f101100e6015803110d2000c01482f10ff2016c42840318006001401482f10ff20bac430801f05b600c40c3884c806301942048078800b000c01482eb10c22144033800510d2000c01482f10ff20bac430801f0056214416d808f00f22024032894710990016001802905e2210c3fc82eb10c2007c015885105b60014432814d098e0e042e585c70b4a) (ReplayFast.packedGroup 6 0x8c3c0400991c2011c1ba806900120a7c3878051015a08bc21b854f0dad002625e8375000a0edc29980c7134a0a3c02e85530aae10dc28588f503ae077c0fc8455041a29641b880090f5e1ed43df87a90f7a1e9c0a7891c80d30b1c02340678ac60c62030c7430a621bfa02bc0050dd5013636387d10da1011e37980470482013402b85190ebe13fc05a89ef1039015e11e8046809b14840268047074608f402b803f0f29015e4958708809b011c026823f132602d411680b1103101360028743000a011c3a08531047a1bfa024c345067a0482023c0470e4a0124023800504861bec394871f0a4224aa024c057008f1bcc1188005008e090c0388231009201ac037851506da01b2024c9310e15011e087823115b613fc05784af0abe013401486a9013618241a280928077036c277401791ee07f2003c7fb10da02744294005875200141ba83cd000e09e418a87c5145e277c120810107720c5c00b823d0076011c02487010e961c4c363821704b2216a024ca1500920dcc368875f11ba1c2a024c71b0d7e020c12b8098808f1d1436587050ee6085c2ca403b802e242429984f70aae108c01d86ed00a20a640fe821b0da21b3c30b86190942189c46d80dd060100ee3a281fd0d95005e39a872d0e6e1b0c398855d0942020c4da81e711b21a741bd870f130e22d2003c6e7000a001c1d4837507720f340818047062a1f140118510800f1b9c0028375145e1f1400b8007053e00ea003c005000e012400b83a906ea0f340818a2f0f8a0edc29980c700c21d2c38587370052089c0d880670c0616a413680a1048e01fc07f8391072e0a8424c80a90421019e2d889ef01b1018623b87010e5a089c0288059849a158c0564049848a001e002837f000d00ee0d8803b0e6e2ad438d403b8092226c30e82510e25001e3e28005062a0dd451783a9079a040c37a83b9000e018403380590aba0124034803b0e1901a6470853b0e41019e1ba83b7018e155c2a981d7041a0adc55f80230f6501860028017862a1bc2003c7c5000a0c541ba8a2f0dea14cc00b800700b31ca4014807c800f00ec0248051000d012638e872d04de1c3a00bc7230e8a1cc43ac80610ee500161d487c5002e012419c8a2f07a20da4080824100b208f400286cd0eb61c1c399805b81760144482405984f20bd2002c049002e001424e823d0482146405a87910e121c2c2ae80591319012637980170482019c00b809700921bb447e832100b61b2c11a84530d2a2a8435f823d12ed016e14c8321076202ec041859503fa19b429f863c8093005c033809707521f14088804900d2027c213831f03fa1b42024c10107a20c5c1d280490e8a03243a5404989fe0e9402883b1053201244858894809313fc1d287590a42016c02480cb1169025e3e286e880cf005c1d487c513fe234c1a1810104fa09e41b486e900ce16442c983930ad612ac243829280cf0904033874900d31b1c331874a80cf090419080670a3202d43b2809680cf09e44d4401787521f141db812d026a005c002833905ae28bc1e8810906ca0d9c1b4846b01ea03c448d85770965005e09a812d0f8a005c390871d0e4a1c8c0598321046a014418f861f0e52160c4b989790e19005e0338135025a1f142c583170206005c39987550e8e1b3402881b101d6169c29a875c802f25641b4823100d20f4c123810704ea005c3a2410784621cc4361872d08e22aa2034c06903620474355810680cf04d409687c500ce04ec3aa81b1023e1d744b985090e2d019e3e287310e6608c455486030cba16c403382430df9047e2b1811e827708c409d89730b76008c13a826d0e8a1dcc2ff83b1053215ca09dc23100de04ec199831f023904ee11887450e9614841594135825a0ea43e28491068604d416b833b03220a4a09ac6e70de608c409689ff0686042446983690f8a04d44b985bb0dd2014409d8713075a02f44bc86970e0104ee09683430642090c05a803f102904e6028823104e222c412986030c521c4a09ac2310f8a01b449883430e960c8412180b513de2052059c71d0e4a1c8439180b30d8104b637387c50de61bd4374812380a202ba090c3490e45015e39380570e49047e3aa878b0acd047639b875d0e961d6411a82310c3e182455441118eae1d6c3af8735063e1d22087c75b15b61d7a065c0cb0c2903be23e80b101dd034611380ac815f08c425782cd0d4e0d844ec40578e52157402b869d11d217ec44440ad84e215a4471407d853e1c6c30e821d017a23c201dc4bd00f9001e394870d12a61ac42f885b10d5e236c2fc852b017a0a7c2ae83b3074a18f455c88b501a204a423c847509ee13f405580af015a1b6408981e9037e07fc11d84130076001a083c6d10d8e140c36140ef874e0d64172863106fa1a8c2ba40e181b60d8a06ec3791169032621384428167109c0fe409f8eb22a1c365409b874a015c04d86a70846182c14482ca8137082402b409981b60c1c07740978f221c2204ac38d1359024e134802304ee08c437940818c02236c50984af0e7d01f6134802313961b9203bc269053e06c430e89cb0c0201dc388407988fa15ba03bc47d11b615ba039c0bd0492070444081f5046e0d744c08129154619fc04080b280e324c43c3406f92621d62036c9310e6d01ae11881b104ee180c49885b10cba019c38540698eb2))) (q (q (ReplayFast.packedGroup 6 0x6bc26886810d06189c3108a1b05d202343e54017800a0dd4003866f120614bc44283890b1e137c35a805711fa12ec01180470072005c41a802d0ee5011e3378007120614bc44283890b1e137c47e80230892208a00bc72308fa005a01cc00711fa00e439340458e3a0994390402184860082016c5090e6100860038029008a00b440b86c0802f1dfc00b871d00a20a2c3f6802300ba05bc42a401788920b0c36c8021037a005a022c0070052240c211837500ae011436789670d960cb40244045800e240c02b8039008a011c13484230a5e0dd40318385071216444dc824701e612740118059084609cc3028685099e018410e80bd153e0c7439889710e8901663b9832d00b1018e211837507720c5c02c837507720c5c030c0bd043a108c03089110c0616c409480d70dba112425b4061836211f426b8aa880b31dcc024c1b10d49011e003837512cd011642480068073001c481837512ce1d5c0d888490e320874124850904da1cd430184490b6204a436f4029805200b411e86c0805b001c47e86e680531bd435d86f300520e2400388b304d208c42dd82710c02236c2574029846200b401486f0805b00140408aa8805308c448f8029005a148c166402d82461c3a014c007061e229c45985cf080e1074022802d0b3a15ac5058113036e068200bc04f0fbd001e00386f6801327ac48280290e35001e02380390cde0c5c003806f002e01a40048067009202ec02c8051120a18ac38240598a621bf2024c6cb0d8603bc35e400980d2011c0048039110a0e6c463800700de1cd43678051017608f438485c1016223340e98542802f002402380390cde0c5c00383b300de0dd4002894b002e012405d805900c61cb40288905047a1c0202cc005008e0dd403783b3000e00e433783171296005c463806700ee025a024c005008e0dd403783b3000e00e433783171296005c36186c700a2006407c40178e561b1439c80bb0106005a01cc0390092016403c869d0b0e01bc35d40598072001403380608093012401c800700de1b2c25b80bb00ce24143824049807200240038047000a01a402480bb00ce018c1ba805900e20144194828b120a1c0419f81bb00d901c61ba872d0dfa0cfc48281bb1229018e1d3855d01c1005e00b82990a3e2392024c069001209f4003806f008e0dd400286c300a20ca403186c7067e01240dd834100db01743f54063808e0024037800700d2019c13e80050d7a1b0c028834100b202d405880f900c6023c40840698072001c03780050e561b1402880bb00ce241437f403994060022003c04700d201f455589c900720cf4038800700da0cb443840398072176a036c009008e0904034806f0d9602ec0338705010e01b44d0879a80fb01c42ae8007074e0024034806f047a01f403c85310d3a161c35e407d8d9603843a2407180120904003806900de011c367875701760cb40388749067a019c05a87090162205410b822b0e32268436f4071865a0b4425080db01cd001e03480050e7a001c13280710e71001e023800900d2001439e806f0d8a0dd413e827900e21ce43e3829d067a0b2412b800680e3001403780950d8901be023800900de01c408088850716232c38d806713d61c2a038c37515d61d7a037c04700120404033809300de015c442838b11960dd457580990aba01f432b807081331cd438c8ad90e11024e0048067008e04041ba863f00de015c442838b11962bac0028097012602c44d186330c6e114c2c180990516014415880d50e2502664f5870e81270ecc37e86f90e020a2c0494097876623cc39a87190e92024e05e80510a5603da043c7570c821c12037c009008e0404576833d110a0e2c465801300dd01f63ab88d70e0901be08080fb050a06d44c8818b018a021c32a406d8eae141c3824067847a002202cc9cd0cf61542024c67b155e13ca004c0490e52011c00480590eb2019c38d821d017a06c403689ef1291019e1ba89550e16089c4f78941005300a402789a10dc1012602c80670e46011c0048a7500ae0dd42b1806d0df6243c38685330162012438e805111aa155a024c317067a01244d087210db21614027822b0ee9019e03680670dc501b6121800880cf089c058824d00cd016602380590e52015c002807c80b3011c004851500b21c7412180510df6243c04b870c80b3011c0048a75067e1454121809300a201b4380822700b101b602380090a2a015c121809300a2124c04b806d053e09c403785ff088a06dc313893909d9025e53a851507560dd40028533134a10f402e89cd00d5024e37e824d0ac6243c068870f134a245203ec2c70e6e00a403e871b017a08742848919035616bc3708433138213dc1ab407d89360dd429989a5051e1b8402e822f0fc5002637b80090dcd01de50889a500ba01dc02787cc80ef1b5429886de8013002412240718df214c438c406f80ba24543f2406d843a089c37c406b82561fba004c04706ea00140e78009020619bc2b188e100d614cc2a98557105a07840eb81df045e1dfc4078827103e20cc06780a308421f342e282c30b6e0d040e18525125d01ae12688308013158c4708009008e0dd4002806d0a66031c03585530aae144c0f081d7041a2afc20c8023089e213c4098167019e1f82036c71900ee1dca035c375076e14cc06389a10aa6155c0eb820d157e) (ReplayFast.packedGroup 6 0xbe36980b3008600142be804f008a19bc1ba85330aae00bc3e640458de6013c11987c900ba2b2c04283cf0ffe28743fb80910d7620a419e8158808702cc02281b90086096c03389848087011402180b3009e024c06982330182025c3648a870ea50306060875e812f0e8404b86ba812702dc5484045808602cc06880c70089010e05989b70126098429c83bb0085028e119822b0e0d010e379804f04661f2456580850ffe010c051882a808701743d682c508a2010c41488c501221fda059c6d3137e1b9204dc09b01661b9204dc09b0e9d034637780d10d9e1d7c4d8875681a71d3c3ad86cd14ae1d72068c6bb019f0e8452f40b384461bbc1d080b30de1013636586c5009a1b3a065c0bb10f2222c07440c98252240443b40c58a4210a44ab887681831b3c4d680bb0b7902fe3af8719121e1c22011c6f900461c2a059c523145902be37a86e3141a1bca056c2550ded02a636487510e2a1c0c493874e81371d6c1d0809a814710a437840a1835e1bc204fc7f30fde0d543e1409d8f8a0d0c24a83a905b1026e38b8ab70ea900de01b883e81331bd41d086e5156e1bc204bc0bb0b3e0f12039c3df07c601ca029c053052d025601d80650ce6067a049c25d050501ee01d807a811f2434197842b09a902361f283dd00d9011612d80fd0182011414281cb0ba206d42ce4087809e06bc2874083838e082a040c03b07be045c2478a1880fb097c140407984be229c3c1840680ef0fa4039c8f9061211b4230819e80e313dc02fc6530cba08944a6842300bd01be11686ac803f10ec00f406d807628da034c03b0be9019e01d894480cb00ec0f5406380760792030c03b03c5017e01d811a80b300ec4c740578076170a01cc039050d012601d8a98800f001c538404780760be2022c57d0077090c003c0070de9008e3118952802f095442d4007800e00ec1d08017008a08f401180170e4a17ec49b40178abe0e8401c84bd0a7a005c1268607008e2ae41178ab31226193c28f88e911da162422b8ab30ca616c430d89130a52149444883a1008e2ae41f886e9124a0ad2023c4f10d4d00e600386f50de200ec2ae8017049a00e2022c57f0de500ee01186f680730e845598adf078e194447488db05aa1622016c5b90d9500a628984408047001c00b80230dea2acc327808b00be1aea011c0170dea0014134810b0976211437240218a26278200ac015059d005e11e86e6800f1bbc002c0070042008c12080170ab61a4c47e8005005200b41ba852f12c226e435a82790cde15942cd85570a36072429b877f07ce12d413286e50dd61b8c37886f508fa04ac0e08856805b1c1c3ad86cd11ba1c5a014c0070042008c12080170ab61a4c47e830f00520dd42978961137209e433784df0aad00a63ad86cd0e2e28ac2af878901bd008e0028007002e0084014802306361bca011c3ab0ab600b401c80450dc600ec392872306ea14bc4dc80b1065a02f410b849d00460e8c4cc85b301a500ee37183ab0426011c4b08247004600ea023c2130eaa0cb40d8824904da14242ff86030e6617b42fb86270b622aac0398746808b1bfc38f873d042606c4124803b817a10fc30180b1140100e64b986e4805b156c37983ab092622dc2bd4029802e0912010c0210482005c003855b00421a4c47e802d0dca148c0148219007202fc37a4039859a1b3a014c005000e005c47e855b0d261b9401487050d7a07b4384402d800a005c003802111fa156c3498029061e00b401c803b02b217ca01dc8fd0d7500e635e87090e020ed40ac83a70abe0b442c0402d8ab623f418780890d2614f438c86bf0df214040ac8519101900a637f87410d8a249c38840218dce00140038017048a00841d5853d0dd600a42c58317005a08c401d8045036209dc2ff808b008e00e4555844b08be1b0c45e870e808f06c413b86030cba17fc31385f70bda011c125869a808f0b4435f82490382245c29181f5046e0d7c2a381ad060619fc212849f0bd101162a286ca80771c1435e86f90362087a016c58b062e0eac2ad8935153a008c123849d0dc608a413685ff0c0a1a1401686ed15561bc449986e8805b1a6c35d4029802e0914118800712e6008401185bb04da17fc2f680290dca148c3214029802e0914118800712e600842dd802304da180c32e83ab0ab61be443e8193109d00862ad83ab092615ec0108515061e00a401c802d0d76283c37240398d8e1c045078712805b1bf435e89630df100a62ad85390dda1aec01d86e8804313dc28a830f12e616ec01086fb0e1a1c8438e87930a460ec414c80bd05820192010c9730b7604e43744017848608f40248021002e015c00380290e461c9c1d1832d01b6157c0168725110a240c1c485371372127401c84b113a500e61da87790e420b441c18304805b0e8c15780ed008900a60248021002e015c0038005005a0dd448186b50cde0dd401482650b3613dc02388350de900a631c8449007220d40144039911a1b7a016c0490042005c02b802d100a00e2024c007061e008400b80e502b20e1a023c73100be23241ab40398e761d52016c75b11721c9a014caa70e89008611e8325002f090c002802906ea001c010866f120614bc44283890b1e137c35a849d0efe0e6c02b80170d9e1b2c23e802d068221ba016c47d0cde0c5c21182650586112436386b905a2)) (q (ReplayFast.packedGroup 6 0x90400040038dea00340048005000606d400a8113001626dc54289a50022145c040809d000e28d40bd81308017000c0da8009001a005400c8113000a0a0412e8011002e0dd400988f50a16002c0308a35014a003c233848b0261003e0018113000a0edc0da829b033e0d4c43a846f00ea16fa005c003036a0024002800d002a044c1408011002e142c00c825d06ea004c47a89a1076e04cc1348201038a2a0400780e3010a002c14d819f143a12e4237807507520e643df87c10f561ecc3d884c30bc9002e233800a802f000c0da81130a2e21040248a8914661f1400b40198202019a00bc98914e500460328063014e08141018201004a0762006c003002a044c0048005036a1f741408101002e00345198267036a14bc0b881fb131100360da87dd02020014140811300d2099c0068011036a14bc01e8170802f002400a8003022602340da854900ae28cc0b88989004a111c3e28003022606d402c83e1151201b200ac009000a02d401f881a802710ec55d400b833a122c50e4009800606d400580090076044c0098445107a00a453681730082005434c8047020900560da844509da1224015852d003a003c3e740138dde004c00c8003036a002401d801505f204140698ac104fd00560da803b019e0be436840138032000c004811300261d4c3a78715134e09544a980bd044a1a3435884f70be2248c03140138012000c1d081b50de60f1400b86e48013002c00181b50012006c22289c10026031c12d80b715c622740a3800d12b9004e001800b0036270427b81b5088a007c00c80130ea61c0c38a81c104aa14ac32182170bde17ac0ea810d0a91004e001800b0036270427b896480130064005801300121b243818015016e016c39740098006002c00989c109ee006444886d10e1602ec00440138dde006406780128033002c00181b5003200ec246807d02090066001802104be006400d40218ab6002c4db84bd000606d401084450a5e270400f8105137a15244e381c9107a00cc0c18199032e0224011815910021ff440185970fe9008e35f88250d79008605480430025005e291865313ca017a00ac7150d921d4c4c5870280171bbc00b8003036a0084013802d0de2031c12d85330006049457183a1024e06d437b855d10ee194421988db0046044c04181c5005e13dc0ee8571012a11f400a800b0dd500be08988770ca616c430d85330aaa019437480ab131201444ad89af019900b602380ae804f1bbc1d08027005a1d62013c6bb13621bda011c9a30dc500863778003002e0084011825d018e020c089803b024e14e409281b500e601dc420849708020fe40328177004a0b3c51387968047005c12e8003003202ba010c003002e097400c81b5020a00e400dc0af0ddd005e37780170dca02b44e140178dde1bc43728003002e097c00c86f3066a0e8400181b50a460f0c329865d015e01c443e40199462258200bc0450d75000e3698003000a00bc082827904fa00ec00c804f002e031c571801b113a00440068a8b00aa26ca00dc90906ee02d402e89b30066027a00bc961009e02fc00d87530e06005c38a401b8abe0e84461802309ee08ac2a887e5047204ba00cc003000a00ec00c87510e0601bc3a74019800600ec0574017842a005a009c6c90d9e1af450686cc8017122c03d4003805e000c0058013003206e41408247003627c418a82c700ba2734027806a8037040437b86f3018208cc4ba4019805e004c1db800b0006028401380210a660dd44f8855707f6006413d87b3109e00c41b7883b0fc220fc565811503b6006a00cc027001600bc0018013004227c41ba85330aae0404140804f0dee006446f88ab151e081c3ed87e503b604dc3ea40198d76095c3f4801910150086379804f020208cc010885d0fc9009e01780130016009c05083b704f61ecc42780a30a660dd44f8855707f600c41b7883b006e1f82013c02f0006004c1db800b004e14cc1ba89f10aae0fec1a88031040e13d406140278202013c01388df151e028c3f240278de6008602781010466201c3f2805d0f8a1f1c0ac804c802700bc00581050026096c54286ef0dea041412d83bd018e00842ae8533041e21ec32786530cb623a430d85ab0de2013c043833500fe03fc1c8839506e20ddc02e86e90fe2014c1a6402180421d443ab875b04660312010c6ef07421bc44a786f28027000c37b400b8006002c01781010dca1bdc00986f4803305643e3805c8027088450a855d0d7618d446c85ad00fe056448c87c70dd1002e01786ef013204140098a84800700bc00189b700161a4c4418389093a00843ec86f300321bc2010c6930ada0e4c1c788830a720eec45f88a1149e10741b8804b096a0f2c188401986d602e41dc8019062e25aa00cc6890b6a21e2005c003005e01e40824003805e022c47e800303720c3c140824700320dd4297855712ce1364460812f02320554254800a80331bcc00c86bf01b6032a00cc08904460064403400391fa0eec050808f06ea14bc2cd855714c6008413d884f0f6604bc1b787e1004e000c01a402180422582047c6e5011e148c379408f8de61bc445786ba811700bc082825f011e022c38c875101921d5a047c1b900f9022e04d893b15aa127405083a50dde21ec32985b102521dcc21c808f0e1d011637780439566193c04588bd0dc9) (ReplayFast.packedGroup 0 0x10006001c01d80b5000a042c4074007816200ec37140038006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16054 : (runProg 6 (evenMask 217) (s16054,get4 s16054 0) p16054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4133 u14 14) u23 23) u78 78) u87 87)
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u42 := (R (R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87) u106 106)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u44 := (R u43 (R u42 (R u12 Z2246 12) 42) 43)
  have good : Claims4 f s16054 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7061 u16 16),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1397,(R u113 Z2553 113),Z3615⟩,⟨(R u8 Z304 8),(R (R Z1673 u92 92) u128 128),(R Z2756 u22 22),Z3826⟩,⟨Z813,Z2017,Z2959,(R (R Z5120 u14 14) u78 78)⟩,⟨(R u86 Z1125 86),(R u45 Z2311 45),(R Z3208 u128 128),(R (R Z5557 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u12 Z1421 12),(R u113 Z2617 113),Z3672⟩,⟨(R (R u8 Z378 8) u16 16),(R Z1833 u97 97),Z2795,Z3875⟩,⟨(R (R Z959 u17 17) u23 23),(R u8 Z2056 8),(R u43 Z3005 43),(R (R Z5150 u14 14) u78 78)⟩,⟨(R u86 Z1144 86),(R u45 Z2332 45),Z3372,Z5828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u86 Z1560 86),Z2669,Z3722⟩,⟨(R u107 Z551 107),Z1880,Z2843,(R (R Z5063 u14 14) u78 78)⟩,⟨Z996,Z2086,Z3067,(R (R Z5170 u14 14) u78 78)⟩,⟨(R u29 Z1255 29),(R (R Z2456 u44 44) u64 64),Z3465,(R (R Z6706 u64 64) u128 128)⟩⟩,⟨⟨⟨Z194,(R (R (R Z7781 u30 30) u64 64) u128 128),Z194,Z194⟩,Z1617,(R u113 Z2708 113),Z3769⟩,⟨(R u109 Z659 109),Z1959,Z2873,(R (R Z5087 u14 14) u78 78)⟩,⟨Z1019,(R u43 Z2224 43),(R u45 Z3117 45),Z5303⟩,⟨Z1352,(R u113 Z2508 113),Z3525,(R (R Z6828 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1408 u92 92),(R u113 Z2558 113),Z3619⟩,⟨(R (R Z350 u72 72) u87 87),Z1731,(R u86 Z2764 86),Z3831⟩,⟨(R (R Z827 u72 72) u78 78),Z2022,Z2973,(R (R Z5125 u14 14) u78 78)⟩,⟨(R u86 Z1131 86),(R u109 Z2316 109),(R Z3235 u64 64),(R (R Z5569 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7356 u16 16) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1426,Z2646,Z3683⟩,⟨(R u65 Z449 65),Z1850,Z2815,Z3879⟩,⟨(R (R Z983 u81 81) u87 87),(R u8 Z2062 8),(R u43 Z3016 43),(R (R Z5156 u14 14) u78 78)⟩,⟨Z1201,(R u109 Z2357 109),Z3394,(R (R Z6098 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1573 29),Z2674,Z3738⟩,⟨(R u107 Z558 107),Z1885,Z2852,(R (R Z5068 u14 14) u78 78)⟩,⟨Z1000,(R Z2098 u72 72),(R (R Z3078 u44 44) u64 64),(R (R Z5176 u14 14) u78 78)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3491,(R (R Z6769 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1625,(R u113 Z2718 113),Z3795⟩,⟨(R Z747 u16 16),Z1967,Z2882,(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1027,(R u107 Z2229 107),(R u109 Z3139 109),Z5382⟩,⟨(R Z1357 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3553,(R (R Z6862 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7231,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1412,(R u49 Z2588 49),Z3639⟩,⟨(R u8 Z357 8),(R Z1780 u97 97),Z2774,Z3860⟩,⟨(R (R Z906 u17 17) u22 22),Z2044,Z2985,(R (R Z5130 u14 14) u78 78)⟩,⟨(R u86 Z1135 86),(R u109 Z2324 109),(R Z3260 u128 128),(R (R Z5586 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u12 Z1432 12),Z2651,Z3710⟩,⟨(R u42 (R u12 Z475 12) 42),(R Z1859 u44 44),Z2827,Z3883⟩,⟨(R (R Z988 u81 81) u87 87),(R u8 Z2067 8),(R u107 Z3033 107),(R (R Z5161 u14 14) u78 78)⟩,⟨(R u8 Z1221 8),(R u45 (R u43 Z2393 43) 45),Z3434,(R (R Z6398 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,Z1582,Z2679,Z3759⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u45 Z1892 45),Z2863,(R (R Z5072 u14 14) u78 78)⟩,⟨Z1004,(R u109 (R u107 Z2140 107) 109),(R (R Z3100 u92 92) u128 128),(R (R Z5185 u14 14) u78 78)⟩,⟨Z1310,(R Z2484 u128 128),Z3500,Z6781⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7839 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2726 113),Z3810⟩,⟨Z752,Z1985,(R Z2891 u128 128),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Z1036 u92 92),(R u107 Z2241 107),(R Z3179 u64 64),(R (R Z5523 u23 23) u87 87)⟩,⟨Z1368,(R u49 Z2527 49),Z3575,(R (R Z6873 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1417,(R u113 Z2605 113),Z3653⟩,⟨(R u8 Z365 8),(R u43 Z1789 43),(R u86 Z2780 86),Z3866⟩,⟨(R Z933 u81 81),Z2050,(R Z2995 u106 106),(R (R Z5136 u14 14) u78 78)⟩,⟨(R u86 Z1139 86),(R u109 Z2328 109),Z3322,Z5789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z7406,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u29 Z1488 29) u30 30),Z2662,Z3716⟩,⟨Z512,Z1873,(R Z2838 u87 87),(R (R Z5057 u14 14) u78 78)⟩,⟨Z992,Z2077,(R u107 Z3044 107),(R (R Z5165 u14 14) u78 78)⟩,⟨(R u86 Z1242 86),(R u109 (R u107 Z2419 107) 109),Z3460,(R (R (R Z6599 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1591,(R u49 Z2688 49),Z3763⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R u109 Z1924 109),Z2867,(R (R Z5078 u14 14) u78 78)⟩,⟨Z1008,(R (R u42 (R Z2177 u41 41) 42) u44 44),(R (R Z3104 u92 92) u128 128),(R (R Z5189 u14 14) u78 78)⟩,⟨Z1341,(R u49 Z2495 49),Z3517,Z6801⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z1654,Z2745,Z3817⟩,⟨Z773,Z1993,Z2947,(R (R Z5115 u14 14) u78 78)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u45 Z2299 45),Z3204,(R (R Z5544 u23 23) u87 87)⟩,⟨Z1383,(R u113 Z2549 113),Z3591,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7064 u16 16),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1398,(R u113 Z2554 113),Z3616⟩,⟨(R u8 Z309 8),(R (R Z1674 u92 92) u128 128),(R Z2757 u22 22),Z3827⟩,⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z2018,(R u42 Z2960 42),(R (R Z5122 u14 14) u78 78)⟩,⟨(R u86 Z1126 86),(R u45 (R Z2312 u41 41) 45),(R Z3210 u128 128),(R (R Z5558 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1422,Z2628,Z3675⟩,⟨(R u1 Z414 1),Z1837,Z2808,Z3876⟩,⟨(R Z960 u17 17),(R u8 Z2058 8),(R u43 Z3009 43),(R (R Z5153 u14 14) u78 78)⟩,⟨(R u86 Z1145 86),(R u45 (R u42 Z2334 42) 45),Z3375,Z5864⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u86 Z1563 86),Z2671,Z3724⟩,⟨(R u107 Z554 107),Z1882,Z2844,(R (R Z5064 u14 14) u78 78)⟩,⟨Z997,Z2089,(R (R Z3073 u44 44) u64 64),(R (R Z5171 u14 14) u78 78)⟩,⟨(R Z1278 u17 17),(R (R Z2457 u16 16) u44 44),Z3467,(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1621 u93 93),(R u113 Z2712 113),Z3773⟩,⟨(R (R Z665 u78 78) u93 93),Z1962,Z2876,(R (R (R (R Z5102 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1021,(R (R u43 (R Z2225 u41 41) 43) u44 44),(R u45 (R u29 Z3121 29) 45),(R (R Z5328 u23 23) u87 87)⟩,⟨(R Z1354 u92 92),(R u113 Z2511 113),Z3546,(R Z6841 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7151 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1409 u92 92),Z2575,Z3620⟩,⟨(R (R Z351 u72 72) u87 87),(R u42 Z1742 42),(R u86 Z2770 86),Z3854⟩,⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z2032,Z2976,(R (R Z5126 u14 14) u78 78)⟩,⟨(R u86 Z1132 86),(R u109 Z2317 109),(R Z3236 u64 64),(R (R Z5581 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7357 u16 16) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u12 Z1427 12),Z2647,Z3684⟩,⟨Z459,Z1853,Z2818,Z3880⟩,⟨(R (R Z984 u81 81) u87 87),(R u8 Z2064 8),(R u43 Z3018 43),(R (R Z5157 u14 14) u78 78)⟩,⟨(R u8 Z1218 8),(R u109 Z2358 109),Z3399,(R (R Z6166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1575 29),Z2675,Z3739⟩,⟨(R u12 Z568 12),Z1886,Z2853,(R (R Z5069 u14 14) u78 78)⟩,⟨Z1001,(R Z2099 u72 72),Z3080,(R (R Z5177 u14 14) u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),Z2479,Z3495,(R Z6775 u16 16)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1630,(R u113 Z2719 113),Z3799⟩,⟨(R Z748 u16 16),Z1981,Z2885,(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1028,(R u107 Z2230 107),(R u109 Z3143 109),Z5393⟩,⟨(R Z1359 u92 92),(R u49 Z2523 49),Z3564,Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7237 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1414,(R u49 Z2591 49),Z3641⟩,⟨(R u8 Z359 8),(R (R Z1781 u97 97) u106 106),(R u86 Z2775 86),Z3861⟩,⟨(R u86 Z920 86),Z2046,Z2987,(R (R Z5131 u14 14) u78 78)⟩,⟨(R u86 Z1136 86),(R u109 Z2325 109),(R Z3262 u128 128),Z5588⟩⟩,⟨⟨⟨Z88,(R (R (R Z7382 u16 16) u64 64) u128 128),Z88,Z88⟩,(R u12 Z1433 12),Z2653,Z3712⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z1862 u44 44),(R Z2835 u87 87),Z3884⟩,⟨Z989,(R u8 Z2068 8),(R u107 Z3035 107),(R (R Z5162 u14 14) u78 78)⟩,⟨(R (R Z1223 u22 22) u23 23),(R u45 (R u43 Z2394 43) 45),Z3436,(R (R Z6490 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z7666 u64 64) u128 128),(R u8 Z160 8),(R u8 Z160 8)⟩,(R u29 Z1584 29),Z2680,Z3760⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R u45 Z1899 45),(R Z2864 u64 64),(R (R (R (R Z5074 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1005,(R u109 (R u107 Z2141 107) 109),(R (R Z3101 u92 92) u128 128),(R (R Z5186 u14 14) u78 78)⟩,⟨Z1311,(R Z2485 u128 128),Z3501,Z6788⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7842 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2734,Z3811⟩,⟨Z756,Z1988,(R Z2892 u128 128),(R (R (R (R Z5112 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Z1037 u92 92),(R u107 Z2273 107),(R (R Z3181 u30 30) u64 64),(R (R Z5528 u23 23) u87 87)⟩,⟨Z1369,(R u49 Z2528 49),Z3578,(R (R Z6883 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1418,(R u113 Z2613 113),Z3654⟩,⟨(R u8 Z366 8),(R Z1807 u33 33),Z2781,Z3868⟩,⟨Z936,Z2052,(R Z2997 u106 106),(R (R Z5137 u14 14) u78 78)⟩,⟨(R u86 Z1140 86),Z2329,Z3325,Z5792⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7410 u64 64) u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u29 Z1489 29) u30 30),Z2663,Z3718⟩,⟨(R u43 (R u12 Z519 12) 43),Z1875,(R Z2839 u87 87),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z993,Z2078,(R u107 Z3045 107),(R (R Z5167 u14 14) u78 78)⟩,⟨Z1245,(R u109 (R u107 Z2420 107) 109),Z3462,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1604,(R u49 Z2694 49),Z3764⟩,⟨(R u45 (R u29 Z634 29) 45),Z1943,Z2869,(R (R Z5080 u14 14) u78 78)⟩,⟨Z1009,(R (R u42 (R Z2178 u41 41) 42) u44 44),Z3105,(R (R Z5190 u14 14) u78 78)⟩,⟨Z1342,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3519,(R (R Z6805 u64 64) u128 128)⟩⟩,⟨⟨(R u86 Z292 86),Z1659,Z2746,Z3818⟩,⟨Z774,Z1995,(R u42 Z2949 42),(R (R Z5117 u14 14) u78 78)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R u45 Z2301 45),(R Z3205 u128 128),(R (R Z5551 u23 23) u87 87)⟩,⟨Z1384,(R u113 Z2550 113),Z3595,(R (R Z7015 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1399,(R u113 Z2556 113),Z3617⟩,⟨(R (R Z347 u72 72) u87 87),(R (R Z1676 u92 92) u128 128),(R Z2759 u22 22),Z3829⟩,⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z2020,(R u42 Z2962 42),(R (R Z5123 u14 14) u78 78)⟩,⟨(R u86 Z1127 86),(R u109 Z2314 109),(R Z3232 u64 64),(R (R Z5564 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7343 u16 16) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u12 Z1423 12),Z2633,Z3677⟩,⟨(R u65 Z437 65),Z1840,(R Z2809 u23 23),Z3877⟩,⟨Z970,(R u8 Z2059 8),(R u43 Z3011 43),(R (R Z5154 u14 14) u78 78)⟩,⟨(R u86 Z1146 86),(R u45 (R u42 Z2335 42) 45),Z3378,Z5865⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7507,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1568 u78 78) u93 93),Z2672,Z3735⟩,⟨(R u107 Z556 107),Z1883,Z2846,(R (R Z5065 u14 14) u78 78)⟩,⟨Z998,Z2092,(R (R Z3075 u44 44) u64 64),(R (R Z5174 u14 14) u78 78)⟩,⟨Z1283,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3488,(R Z6765 u16 16)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z1622 u87 87) u93 93),(R u113 Z2713 113),Z3793⟩,⟨Z724,Z1964,Z2878,(R (R (R (R Z5103 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1022,(R u107 Z2226 107),(R u109 Z3134 109),(R (R Z5331 u23 23) u87 87)⟩,⟨(R Z1355 u92 92),(R u113 Z2512 113),Z3547,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7172 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1410 u92 92),(R u49 Z2576 49),Z3632⟩,⟨(R u8 Z354 8),(R Z1754 u33 33),Z2772,Z3858⟩,⟨Z883,Z2041,Z2979,(R (R Z5128 u14 14) u78 78)⟩,⟨(R u86 Z1133 86),(R u109 Z2320 109),Z3237,(R (R Z5582 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u12 Z1429 12),Z2649,Z3688⟩,⟨(R u42 (R u12 Z463 12) 42),Z1856,Z2819,Z3881⟩,⟨(R (R Z985 u81 81) u87 87),(R u8 Z2065 8),(R u107 Z3028 107),(R (R Z5158 u14 14) u78 78)⟩,⟨Z1219,(R u109 Z2363 109),Z3432,(R (R Z6254 u16 16) u92 92)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7604 u30 30) u64 64) u128 128),Z141,Z141⟩,(R u29 Z1576 29),Z2676,Z3756⟩,⟨(R u12 Z573 12),Z1888,Z2856,(R (R Z5070 u14 14) u78 78)⟩,⟨Z1002,(R Z2100 u72 72),Z3092,(R (R Z5183 u14 14) u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z2482 u128 128),Z3496,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7807 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1646 u16 16) u30 30),(R u113 Z2720 113),Z3800⟩,⟨(R Z749 u16 16),Z1982,(R Z2888 u128 128),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1031,(R u107 Z2238 107),(R u109 Z3145 109),(R (R Z5512 u23 23) u87 87)⟩,⟨Z1362,(R u49 Z2525 49),Z3572,Z6865⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z7251 u92 92),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1415,(R u113 Z2602 113),Z3649⟩,⟨(R u8 Z360 8),(R (R Z1782 u97 97) u106 106),(R u86 Z2776 86),Z3862⟩,⟨(R u86 Z926 86),Z2048,Z2990,(R (R Z5133 u14 14) u78 78)⟩,⟨(R u86 Z1137 86),(R u109 Z2326 109),Z3263,Z5671⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u29 Z1483 29),Z2654,Z3713⟩,⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z1863 u44 44),(R Z2836 u87 87),Z3885⟩,⟨Z990,(R u8 Z2069 8),(R u107 Z3041 107),(R (R Z5163 u14 14) u78 78)⟩,⟨(R u86 Z1238 86),(R u45 (R u43 Z2395 43) 45),Z3437,(R (R (R Z6566 u64 64) u92 92) u128 128)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z7669,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u29 Z1585 29),Z2681,Z3761⟩,⟨(R (R u12 Z589 12) u44 44),(R u45 Z1904 45),(R Z2865 u64 64),(R (R Z5075 u14 14) u78 78)⟩,⟨Z1006,(R u42 Z2175 42),(R Z3102 u92 92),(R (R Z5187 u14 14) u78 78)⟩,⟨(R Z1329 u30 30),(R Z2486 u128 128),Z3505,(R (R Z6792 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1650 u16 16) u64 64),Z2736,Z3813⟩,⟨Z758,Z1990,(R u113 Z2928 113),(R (R (R (R Z5113 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Z1040 u92 92),(R u107 Z2274 107),(R (R Z3182 u30 30) u64 64),(R (R Z5530 u23 23) u87 87)⟩,⟨Z1381,(R u49 Z2529 49),Z3579,(R Z6885 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7292 u64 64) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u12 Z1419 12),(R u113 Z2614 113),Z3656⟩,⟨(R u8 Z369 8),(R u107 Z1815 107),Z2787,Z3873⟩,⟨(R (R Z957 u17 17) u23 23),(R u8 Z2053 8),(R Z2998 u106 106),(R (R Z5148 u14 14) u78 78)⟩,⟨(R u86 Z1142 86),(R u45 (R u42 Z2330 42) 45),Z3328,Z5798⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7429,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u86 Z1556 86),Z2665,Z3719⟩,⟨(R u43 (R u12 Z522 12) 43),Z1876,Z2840,(R (R Z5060 u14 14) u78 78)⟩,⟨Z994,Z2080,Z3052,(R (R Z5168 u14 14) u78 78)⟩,⟨(R (R Z1252 u72 72) u87 87),(R u109 (R u107 Z2421 107) 109),Z3463,(R (R Z6650 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z7762 u64 64) u92 92) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1605,(R u49 Z2700 49),Z3765⟩,⟨(R u45 (R u29 Z638 29) 45),Z1955,Z2870,(R (R Z5084 u14 14) u78 78)⟩,⟨Z1016,(R u43 Z2222 43),(R u45 Z3108 45),(R (R Z5191 u14 14) u78 78)⟩,⟨Z1343,(R u113 Z2506 113),Z3521,Z6824⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z1665,Z2748,Z3821⟩,⟨Z775,Z1996,(R u42 Z2952 42),(R (R Z5118 u14 14) u78 78)⟩,⟨(R u86 Z1122 86),(R u45 Z2309 45),(R Z3206 u128 128),(R (R Z5555 u23 23) u87 87)⟩,⟨Z1385,(R u113 Z2551 113),Z3613,(R Z7055 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R Z7136 u64 64) u92 92) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R Z1407 u92 92),(R u113 Z2557 113),Z3618⟩,⟨(R (R Z349 u72 72) u87 87),(R (R Z1677 u92 92) u128 128),Z2763,Z3830⟩,⟨(R (R Z826 u76 76) u78 78),Z2021,(R u42 Z2965 42),(R (R Z5124 u14 14) u78 78)⟩,⟨(R u86 Z1128 86),(R u109 Z2315 109),(R Z3234 u64 64),(R (R Z5565 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u12 Z1425 12),Z2645,Z3680⟩,⟨(R u65 Z440 65),Z1849,(R Z2810 u23 23),Z3878⟩,⟨Z971,Z2061,(R u43 Z3015 43),(R (R Z5155 u14 14) u78 78)⟩,⟨(R u86 Z1147 86),(R u45 Z2337 45),Z3392,(R (R Z6026 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7511 u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1572,Z2673,Z3737⟩,⟨(R u107 Z557 107),Z1884,Z2847,(R (R Z5066 u14 14) u78 78)⟩,⟨Z999,(R Z2097 u72 72),(R (R Z3077 u44 44) u64 64),(R (R Z5175 u14 14) u78 78)⟩,⟨Z1284,(R (R Z2459 u16 16) u64 64),Z3489,(R Z6768 u16 16)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1624 u87 87) u93 93),(R u113 Z2714 113),Z3794⟩,⟨(R Z746 u16 16),Z1965,Z2879,(R (R (R (R Z5105 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1025,(R u107 Z2228 107),(R u109 Z3137 109),(R (R Z5332 u23 23) u87 87)⟩,⟨(R Z1356 u92 92),(R u113 Z2515 113),Z3551,(R (R (R Z6855 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1411 u92 92),(R u49 Z2579 49),Z3635⟩,⟨(R u8 Z356 8),(R (R Z1778 u97 97) u106 106),(R u86 Z2773 86),Z3859⟩,⟨(R (R Z905 u17 17) u22 22),Z2043,Z2983,(R (R Z5129 u14 14) u78 78)⟩,⟨(R u86 Z1134 86),(R u109 Z2323 109),(R Z3258 u128 128),(R (R Z5584 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u12 Z1430 12),Z2650,Z3708⟩,⟨(R u42 (R u12 Z474 12) 42),(R Z1858 u44 44),Z2821,Z3882⟩,⟨(R Z986 u81 81),Z2066,(R u107 Z3031 107),(R (R Z5160 u14 14) u78 78)⟩,⟨(R u8 Z1220 8),(R u45 (R u43 Z2383 43) 45),Z3433,(R (R Z6346 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,Z1579,Z2677,Z3758⟩,⟨(R u12 Z579 12),Z1889,(R Z2862 u64 64),(R (R Z5071 u14 14) u78 78)⟩,⟨Z1003,(R Z2101 u72 72),(R Z3099 u128 128),(R (R Z5184 u14 14) u78 78)⟩,⟨Z1307,Z2483,Z3498,Z6779⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7829 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1647 u30 30) u64 64),(R u113 Z2725 113),Z3806⟩,⟨Z750,Z1984,(R Z2890 u128 128),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87)⟩,⟨Z1034,(R u107 Z2240 107),(R Z3153 u93 93),(R (R Z5522 u23 23) u87 87)⟩,⟨Z1365,(R u49 Z2526 49),Z3574,(R (R Z6868 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7255 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u12 Z1416 12),(R u113 Z2603 113),Z3652⟩,⟨(R u8 Z363 8),Z1784,(R u86 Z2779 86),Z3863⟩,⟨(R u86 Z927 86),Z2049,(R Z2993 u106 106),(R (R Z5135 u14 14) u78 78)⟩,⟨(R u86 Z1138 86),(R u109 Z2327 109),Z3318,Z5707⟩⟩,⟨⟨⟨(R u1 Z100 1),Z7399,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R u29 Z1487 29) u30 30),Z2659,Z3715⟩,⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z1869,(R Z2837 u87 87),Z3886⟩,⟨Z991,Z2076,(R u107 Z3042 107),(R (R Z5164 u14 14) u78 78)⟩,⟨(R u86 Z1240 86),(R u109 (R u107 Z2409 107) 109),Z3439,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7714,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u29 Z1588 29),(R u49 Z2682 49),Z3762⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R u109 Z1918 109),(R Z2866 u64 64),(R (R Z5076 u14 14) u78 78)⟩,⟨Z1007,(R (R u42 (R Z2176 u41 41) 42) u44 44),(R (R Z3103 u92 92) u128 128),(R (R Z5188 u14 14) u78 78)⟩,⟨Z1340,(R u49 Z2490 49),Z3506,Z6794⟩⟩,⟨⟨Z247,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2737,Z3816⟩,⟨Z772,Z1992,Z2946,(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87)⟩,⟨(R Z1041 u92 92),(R u107 Z2276 107),Z3193,(R (R Z5531 u23 23) u87 87)⟩,⟨Z1382,(R u49 Z2532 49),Z3589,(R (R Z6922 u16 16) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1420,(R u113 Z2616 113),Z3660⟩,⟨(R u8 Z372 8),(R u107 Z1818 107),Z2790,Z3874⟩,⟨(R (R Z958 u17 17) u23 23),Z2055,Z2999,(R (R Z5149 u14 14) u78 78)⟩,⟨(R u86 Z1143 86),(R u45 Z2331 45),Z3339,Z5819⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7433 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1558,Z2668,Z3721⟩,⟨(R u43 Z531 43),Z1879,Z2841,(R (R Z5061 u14 14) u78 78)⟩,⟨Z995,Z2083,Z3061,(R (R Z5169 u14 14) u78 78)⟩,⟨Z1254,Z2435,Z3464,(R (R Z6698 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1608,Z2705,Z3767⟩,⟨(R u109 Z657 109),Z1956,Z2872,(R (R Z5086 u14 14) u78 78)⟩,⟨Z1018,(R u43 Z2223 43),(R u45 (R u29 Z3115 29) 45),(R (R Z5192 u14 14) u78 78)⟩,⟨Z1351,(R u113 Z2507 113),Z3524,Z6825⟩⟩,⟨⟨Z300,(R Z1672 u92 92),Z2755,Z3825⟩,⟨Z776,Z2006,(R u42 Z2958 42),(R (R Z5119 u14 14) u78 78)⟩,⟨(R u86 Z1124 86),(R u45 Z2310 45),(R Z3207 u128 128),(R (R Z5556 u23 23) u87 87)⟩,⟨Z1386,(R u113 Z2552 113),Z3614,(R (R Z7058 u16 16) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16054 ok16054)
