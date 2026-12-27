import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 1008911880251703440) (lf 9298059816646293913624) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1581241) (lf 122606955397162) (lf 1581241) (lf 1581241)) (node (lf 1843297) (lf 134154378182736) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (node (lf 828755251310133384) (lf 6862945487022662680606) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262142083443753096) (lf 12349145096) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15638257833)) (node (node (lf 44533509398543) (lf 954870334929666092) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132547092496) (lf 138550008840236) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858316945) (lf 12349194254) (lf 114912858316945) (lf 114912858316945)) (lf 8389566579)) (node (node (lf 12282159239) (lf 7084306408210998558736) (lf 12282159239) (lf 12282159239)) (node (lf 135802505322663) (lf 138552290541646) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 8560226090190170095654) (lf 6510288981) (lf 6510288981)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 1008893184392282140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 1728696) (lf 125908377215173) (lf 125908377215173)) (lf 1990887)) (node (node (lf 7379454317793767399558) (lf 864780748316999696) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8633913990596238000266) (lf 9297978755151535980574) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928551661581) (lf 9002947931467330224136) (lf 59928551661581) (lf 59928551661581)) (lf 16846250155)) (node (node (lf 10134659219) (lf 1008913531800387648) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 123157382692916) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101206673) (lf 101165002260500) (lf 15101206673) (lf 15101206673)) (lf 139104664330421)) (node (node (lf 101715094446217) (lf 7527136352371890192400) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288604825) (lf 122605076070412) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 1507376) (lf 761931) (lf 761931)) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 3691307015) (lf 12080021532) (lf 3691307015) (lf 3691307015)) (node (lf 15503843527) (lf 15839420524) (lf 15503843527) (lf 15503843527)) (lf 7852564517)) (node (node (lf 42334217707533) (lf 10201096216) (lf 42334217707533) (lf 42334217707533)) (node (lf 15839109290) (lf 138549069316126) (lf 15839109290) (lf 15839109290)) (node (lf 1695823) (lf 11408850956) (lf 1695823) (lf 1695823)) (lf 15906676909)) (node (node (lf 83417800140907063963435012) (lf 13691805772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025331) (lf 105565599039546) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 101166076002340) (lf 134704470204565) (lf 134704470204565)) (lf 206716105818200)) (node (node (lf 837756402512576650) (lf 900803493189877784) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 936826793389326350) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 1044949469739221040) (lf 1826971) (lf 1826971)) (lf 3473693))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 12885426204) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 738665108900970504) (lf 114912455614661) (lf 114912455614661)) (lf 16040927463)) (node (node (lf 113809185431687) (lf 954870333990141982) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449436175) (lf 112161460944936) (lf 7449436175) (lf 7449436175)) (node (lf 1712209) (lf 15838576652) (lf 1712209) (lf 1712209)) (lf 1958121)) (node (node (lf 1677910035) (lf 83572547584016) (lf 1677910035) (lf 1677910035)) (node (lf 11437512784544503578662) (lf 113262583201856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777875) (lf 101166210220070) (lf 1777875) (lf 1777875)) (lf 2072701)) (node (node (lf 12819095703) (lf 7527046284777389129752) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 14161313828) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 882809992917844030) (lf 8389369933) (lf 8389369933)) (lf 3457327)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 1614019) (lf 1004407181917274154) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 134156257230956) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 6715389548831227346974) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13893214411) (lf 107761266884616) (lf 13893214411) (lf 13893214411)) (lf 128108474212521)) (node (node (lf 44533509398537) (lf 12080930868) (lf 44533509398537) (lf 44533509398537)) (node (lf 92484965266054652776169490) (lf 102266661453876) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15101206735) (lf 104463134605326) (lf 15101206735) (lf 15101206735)) (lf 8389566549)) (node (node (lf 1261021641035644936) (lf 7084360451406527102992) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 828760199379959850) (lf 6510288969) (lf 6510288969)) (lf 3326211))) (node (node (node (lf 2483101701) (lf 3457357) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063557) (lf 864783491727163420) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311429) (lf 129756533555308) (lf 125907840311429) (lf 125907840311429)) (lf 1925283)) (node (node (lf 5033517067) (lf 1135014318145765392) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131661) (lf 7527109338470707314718) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 9529573388) (lf 114912724082885) (lf 114912724082885)) (lf 68726792478797)) (node (node (lf 12013756563) (lf 12885450816) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 7527136373262611120182) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 1098979474081218580) (lf 1745107) (lf 1745107)) (lf 1135041812513849524)) (node (node (lf 14564139161) (lf 7527172381168909221904) (lf 14564139161) (lf 14564139161)) (node (lf 864792845361676440) (lf 116011227922444) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007699) (lf 130854232637488) (lf 1007699) (lf 1007699)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 1008906378532012060) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 16376291444) (lf 1646665) (lf 1646665)) (lf 15638241477)) (node (node (lf 81000834017446539126980612) (lf 107214597963804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259883) (lf 9297969753449839362088) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929465358) (lf 114354578391052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127590605)) (node (node (lf 117108257235091) (lf 14227767363) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973625493) (lf 9298113878533520130106) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 12349374500) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 1279072873654468628) (lf 10200776728) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1126002723126591642) (lf 950349691261059092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 12349489202) (lf 2056395) (lf 2056395)) (lf 3408159))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128485) (lf 954875276826345500) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 747672308155727880) (lf 128106595147913) (lf 128106595147913)) (lf 16577847527)) (node (node (lf 711647915559436422) (lf 10603487262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600015) (lf 138549740404776) (lf 7449600015) (lf 7449600015)) (node (lf 53331750412361) (lf 1044942872669356044) (lf 53331750412361) (lf 53331750412361)) (lf 1941713)) (node (node (lf 2080563219) (lf 819734300642738192) (lf 2080563219) (lf 2080563219)) (node (lf 93696104730988573316399126) (lf 138551351017536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777815) (lf 8560090982201348735014) (lf 1777815) (lf 1777815)) (lf 1711436585663037532)) (node (node (lf 12953313433) (lf 7822230218754297856024) (lf 12953313433) (lf 12953313433)) (node (lf 105015911309471) (lf 1044951123033391140) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 1099005864776204392) (lf 15101305037) (lf 15101305037)) (lf 3162419)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 138548666662936) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 1728560) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843409) (lf 8781587035567761784900) (lf 1843409) (lf 1843409))) (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 3959775243) (lf 6715425577628246376478) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 130851011411976) (lf 13893197963) (lf 13893197963)) (lf 7315742763)) (node (node (lf 10035389090457605750792) (lf 1135014320695902262) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319406406267060242) (lf 9298023803242437673012) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14027432137) (lf 7674701296663068655630) (lf 14027432137) (lf 14027432137)) (lf 7852433461)) (node (node (lf 1261056275853246472) (lf 7379517363785671557136) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101717107974313) (lf 1004393985495842824) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973286937) (lf 104465013653546) (lf 5973286937) (lf 5973286937)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 810742494416699420) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 14966833214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1876069)) (node (node (lf 11476885643) (lf 107212584484888) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 8265006123018195828766) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960662733) (lf 9932275724) (lf 130306960662733) (lf 130306960662733)) (lf 13429720636300764741676)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987412501) (lf 109963377180726) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 129752305074196) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 1946378251) (lf 112159850332176) (lf 1946378251) (lf 1946378251)) (node (lf 11585104751532957909018) (lf 1004392886386851854) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608356753915930) (lf 13959299120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408153))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981128999074) (lf 927843783054671900) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535120437257) (lf 950373883738456132) (lf 44535120437257) (lf 44535120437257)) (lf 15906676901)) (node (node (lf 2080514063) (lf 116561319460892) (lf 2080514063) (lf 2080514063)) (node (lf 3288653839) (lf 7084387486198430908456) (lf 3288653839) (lf 3288653839)) (node (lf 113813078204559) (lf 104465953177612) (lf 113813078204559) (lf 113813078204559)) (lf 9298226494919463764140)) (node (node (lf 117110136316053) (lf 15033720928) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 7527172407557188288576) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729111) (lf 1098979475154960420) (lf 729111) (lf 729111)) (lf 8255332411)) (node (node (lf 10551960965571011592206) (lf 7084261376612771282968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592315) (lf 14966489108) (lf 4362592315) (lf 4362592315)) (node (lf 1810525) (lf 134152364916786) (lf 1810525) (lf 1810525)) (lf 3522847))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335525) (lf 1008919572671741980) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906181) (lf 8560036922513145774088) (lf 128107668906181) (lf 128107668906181)) (lf 15503777959)) (node (node (lf 927828394321764486) (lf 900827139132686376) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288702993) (lf 7822239236948668891180) (lf 3288702993) (lf 3288702993)) (node (lf 44535388905489) (lf 7674593210272011567118) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691)) (node (node (lf 10268893331) (lf 1134986279256293392) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091735) (lf 138551887888456) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827015) (lf 1044936279760633894) (lf 1827015) (lf 1827015)) (lf 16980549853)) (node (node (lf 15101075615) (lf 7084387477402337886232) (lf 15101075615) (lf 15101075615)) (node (lf 1581121) (lf 1004396186532397094) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 129755123646526) (lf 16980353229) (lf 16980353229)) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 24741763391493) (lf 837756396002066460) (lf 24741763391493) (lf 24741763391493)) (node (lf 97926681115943859833552900) (lf 130856044576816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990885)) (node (node (lf 6198790635083801870468) (lf 878285499884830736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022219) (lf 98966650126366) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928551710733) (lf 9002866866674037407752) (lf 59928551710733) (lf 59928551710733)) (lf 15906726059)) (node (node (lf 14026940559) (lf 13087752250) (lf 14026940559) (lf 14026940559)) (node (lf 102816485367955) (lf 113261777895476) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027432081) (lf 8781713106670514438158) (lf 14027432081) (lf 14027432081)) (lf 139104664576181)) (node (node (lf 12416393367) (lf 7527109330774125920272) (lf 12416393367) (lf 12416393367)) (node (lf 101717107875993) (lf 950363984107126792) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 129753781469226) (lf 14564368537) (lf 14564368537)) (lf 3326217))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 864790088797028380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302181895) (lf 13959323728) (lf 5302181895) (lf 5302181895)) (lf 7047258149)) (node (node (lf 24740957888523) (lf 954870333587488792) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 882795691481792524) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 139104127639757)) (node (node (lf 46731190542357) (lf 1135019269370642508) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387172460461703188) (lf 116560447045686) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632852) (lf 7674593222366639472676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 10671579275) (lf 138548129792016) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 122607895691278) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 16375513136) (lf 2056413) (lf 2056413)) (lf 3522841))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 918839882200645660) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 882780298318807048) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449944167)) (node (node (lf 5301854223) (lf 1597468) (lf 5301854223) (lf 5301854223)) (node (lf 7449485327) (lf 105564391079976) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 12751192076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 131407344877774)) (node (node (lf 954862087250813074) (lf 16912769148) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 8265060184905422045248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974919) (lf 134151425392676) (lf 974919) (lf 974919)) (lf 16980598971)) (node (node (lf 10671579287) (lf 7084306412609045069848) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 1071972719723921428) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 15570763880) (lf 6510321693) (lf 6510321693)) (lf 3326245))) (node (node (node (lf 79791760605869320014209030) (lf 3408249) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128105521160359) (lf 14227767324) (lf 128105521160359) (lf 128105521160359)) (node (lf 7969930299079227113608) (lf 855758700152225800) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7047258185)) (node (node (lf 26939175854093) (lf 1134999473396146216) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 112161729380396) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632368042000) (lf 9529851918) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16577880243)) (node (node (lf 10671546515) (lf 7084261372214724771856) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 138552156323916) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 127554489745446) (lf 1630359) (lf 1630359)) (lf 2072769)) (node (node (lf 105563720712336) (lf 7527136356769936703512) (lf 105563720712336) (lf 105563720712336)) (node (lf 175926223028272) (lf 14966636582) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 129755526299716) (lf 778271) (lf 778271)) (lf 3408183))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 123158188458128) (lf 109961363914776) (lf 123158188458128) (lf 123158188458128)) (node (lf 1597507) (lf 122607895920682) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 129757942218856) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 9297915704756752678942) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 855785093397463048) (lf 1663051) (lf 1663051)) (lf 128108608430249)) (node (node (lf 26939175837705) (lf 918841538447507508) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 855785093800116238) (lf 123709085573321) (lf 123709085573321)) (lf 7852679253)) (node (node (lf 6715326495144419672198) (lf 7379454313390888255504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 9298167936022699835476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 8781713119864653971494) (lf 5973385289) (lf 5973385289)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 1134993975837704220) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111478853765) (lf 1827000) (lf 117111478853765) (lf 117111478853765)) (lf 1892547)) (node (node (lf 7379454317793767399556) (lf 878307490117713936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1053944578863022218) (lf 100066161770526) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939109294114947140) (lf 747675606019325964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187)) (node (node (lf 10403094675) (lf 1135014321366990912) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 138550545711156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8265082710607389065360) (lf 9932505108) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 134705544077493)) (node (node (lf 119307280490633) (lf 7600923328666862616592) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992488) (lf 14161477644) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1007709) (lf 104465953177648) (lf 1007709) (lf 1007709)) (lf 3440913))) (node (node (node (lf 882795696851320965) (lf 3359067) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 6912663591) (lf 837769590141796380) (lf 6912663591) (lf 6912663591)) (node (lf 13893165191) (lf 15839518828) (lf 13893165191) (lf 13893165191)) (lf 6778560549)) (node (node (lf 42334217805837) (lf 13087473688) (lf 42334217805837) (lf 42334217805837)) (node (lf 129753983303844) (lf 94569274638376) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 12348424204) (lf 61028331806735) (lf 61028331806735)) (lf 16980484301)) (node (node (lf 83418980840614172431630340) (lf 13826023502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 109963645616186) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 11006246948) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693418338862825560)) (node (node (lf 15944730714125) (lf 927825091356753944) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078634) (lf 1044957718626762766) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 1062963868517138480) (lf 1728715) (lf 1728715)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 57727649128487) (lf 918844280247222300) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 90169080578056) (lf 128106595147973) (lf 128106595147973)) (lf 16577798375)) (node (node (lf 113810124972175) (lf 1008913529518686238) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228177935) (lf 113260972589096) (lf 4228177935) (lf 4228177935)) (node (lf 44535523156041) (lf 15972810764) (lf 44535523156041) (lf 44535523156041)) (lf 1958097)) (node (node (lf 2080579607) (lf 711647907975233552) (lf 2080579607) (lf 2080579607)) (node (lf 11437512784544503578646) (lf 9298113881832055013440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827033) (lf 11140464678) (lf 1827033) (lf 1827033)) (lf 1711436586065756268)) (node (node (lf 12819095695) (lf 94568200896536) (lf 12819095695) (lf 12819095695)) (node (lf 106115691405495) (lf 14966620196) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 936853188446388286) (lf 6241755165) (lf 6241755165)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 9298113859841822457880) (lf 417827) (lf 417827)) (node (lf 1630403) (lf 1071979318270083114) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 7674728344649111994430) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3391869) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 6862963501421172195358) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 114358336749576) (lf 15772262603) (lf 15772262603)) (lf 15638012073)) (node (node (lf 10035244958226898321416) (lf 13087703092) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92487031319406406334308386) (lf 7379562419573154644020) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573265) (lf 114358739402766) (lf 123709085573265) (lf 123709085573265)) (lf 8389566517)) (node (node (lf 10330573011789929414664) (lf 9297969740255699828752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651826838) (lf 1004380791356112904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794713) (lf 12349423658) (lf 794713) (lf 794713)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 900812289282998300) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182341) (lf 130856045183086) (lf 125908377182341) (lf 125908377182341)) (lf 1990851)) (node (node (lf 10403045515) (lf 9663963152) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 102265185058846) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 936826793187459084) (lf 130305886871749) (lf 130305886871749)) (lf 68726792429645)) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 104463537258516) (lf 1728707) (lf 1728707)) (lf 1103514964915290292)) (node (node (lf 7969822186296669536392) (lf 109960827043856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1531963) (lf 122608297689100) (lf 1531963) (lf 1531963)) (node (lf 1007691) (lf 134152767569968) (lf 1007691) (lf 1007691)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 12214255644) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 16376389748) (lf 40136939708425) (lf 40136939708425)) (lf 15638241445)) (node (node (lf 81000834017453136398098442) (lf 107215269134364) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288686607) (lf 98967321215016) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644900102929432590) (lf 127550328537100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 14228676692) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 116560715481146) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 936849888569327652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615731)) (node (node (lf 1279072873654468620) (lf 6346391613663047041048) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 9224227823600260169882) (lf 950350790772703252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 936849889508851762) (lf 1663131) (lf 1663131)) (lf 3440927))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 1008918473160097820) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013061) (lf 6567788562548890320904) (lf 119311039013061) (lf 119311039013061)) (lf 16040911047)) (node (node (lf 7600770206283894702214) (lf 10940039198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328850567661961230) (lf 6715425585324827770924) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 44535523123217) (lf 1044949469739221004) (lf 44535523123217) (lf 44535523123217)) (lf 1908945)) (node (node (lf 2080563207) (lf 837748699420655632) (lf 2080563207) (lf 2080563207)) (node (lf 105015777091763) (lf 112163608428616) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728711) (lf 12349390886) (lf 1728711) (lf 1728711)) (lf 16980599029)) (node (node (lf 15100797081) (lf 98966247473176) (lf 15100797081) (lf 15100797081)) (node (lf 105565935583414) (lf 1044957720103157796) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980386013) (lf 107764890763326) (lf 16980386013) (lf 16980386013)) (lf 3277107)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 774706000279355420) (lf 1466531) (lf 1466531)) (node (lf 46734412128261) (lf 1826864) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 8781695121958818873412) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181131819) (lf 7379508364282998194206) (lf 7181131819) (lf 7181131819)) (node (lf 15772246155) (lf 7231979435594699227144) (lf 15772246155) (lf 15772246155)) (lf 16040960235)) (node (node (lf 10035389090457605734408) (lf 12215148598) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 105565196386356) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912724066449) (lf 9002866869972572291086) (lf 114912724066449) (lf 114912724066449)) (lf 68727329169461)) (node (node (lf 10268893333) (lf 8264961079325340647440) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974297) (lf 122604673695752) (lf 101717107974297) (lf 101717107974297)) (node (lf 729113) (lf 107763548586026) (lf 729113) (lf 729113)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 819749693805658140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 13154017348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7315726437)) (node (node (lf 13624500363) (lf 878294296514854936) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 105563719991326) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 90163174998028) (lf 130306960629957) (lf 130306960629957)) (lf 16980484331)) (node (node (lf 46731190509587) (lf 927853686511222860) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 134150351650836) (lf 64327135043605) (lf 64327135043605)) (lf 974951)) (node (node (lf 3959660571) (lf 116557896908816) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957843482) (lf 950350790370050062) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827037) (lf 15570108464) (lf 1827037) (lf 1827037)) (lf 3424537))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 1035920284480454790) (lf 954865381221548060) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 1099005866588143720) (lf 57729259970569) (lf 57729259970569)) (lf 16443547845)) (node (node (lf 43432789811215) (lf 123158389325852) (lf 43432789811215) (lf 43432789811215)) (node (lf 7449485351) (lf 102265856147496) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717199) (lf 114361557975052) (lf 131405532717199) (lf 131405532717199)) (lf 1957999)) (node (node (lf 117110136283269) (lf 15033172035) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 7822320312737077985344) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 680007) (lf 104464611000356) (lf 680007) (lf 680007)) (lf 8255266875)) (node (node (lf 10551960982613777399830) (lf 7526983234382605828120) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 950367283447365652) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 12752191550) (lf 6510321749) (lf 6510321749)) (lf 3195173))) (node (node (node (lf 79791760533807327459983364) (lf 3309941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 92919941079177) (lf 13825064988) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502109321) (lf 93467615510536) (lf 119310502109321) (lf 119310502109321)) (lf 9076870068535266164902)) (node (node (lf 927828394254614662) (lf 918841537642201128) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477609) (lf 100067101294636) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395921) (lf 8707610878401625505806) (lf 53331750395921) (lf 53331750395921)) (lf 16846332147)) (node (node (lf 10671562903) (lf 9663905808) (lf 10671562903) (lf 10671562903)) (node (lf 101717107859607) (lf 113263388508236) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 104464745218086) (lf 2023647) (lf 2023647)) (lf 16980484317)) (node (node (lf 12953264273) (lf 7822257240352062128152) (lf 12953264273) (lf 12953264273)) (node (lf 175926223028272) (lf 122606686961702) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135030266232471756) (lf 130854635290686) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3506485)))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 864777994168942620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 130856849883184) (lf 117111747322053) (lf 117111747322053)) (lf 1876163)) (node (node (lf 7379382255801213173892) (lf 878288798419763216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837764100167843978) (lf 7084369466302363254814) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (lf 16846282987)) (node (node (lf 14026940553) (lf 918839888039215168) (lf 14026940553) (lf 14026940553)) (node (lf 133603213615283) (lf 8265096207105371308084) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101206729) (lf 90169885884436) (lf 15101206729) (lf 15101206729)) (lf 134706483601589)) (node (node (lf 10268876937) (lf 9297996761853464100880) (lf 10268876937) (lf 10268876937)) (node (lf 106115288703145) (lf 1004407179635572744) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272265) (lf 130853293113386) (lf 15101272265) (lf 15101272265)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 954862082686615580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 14161674320) (lf 13893181639) (lf 13893181639)) (lf 7852630117)) (node (node (lf 15944059559941) (lf 1135014318682636312) (lf 15944059559941) (lf 15944059559941)) (node (lf 130303739125925) (lf 116558836432926) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 11140382732) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 139104127639725)) (node (node (lf 46732801155093) (lf 13690830883) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461588500) (lf 123157516910646) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 134704738771141) (lf 8560036937906308562980) (lf 134704738771141) (lf 134704738771141)) (lf 135805928259766)) (node (node (lf 12550660251) (lf 756688302966538264) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 14161133582) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 936853181466918960) (lf 1810587) (lf 1810587)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 954868679756480540) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 936823494652559368) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 7047274535)) (node (node (lf 87420906365067) (lf 878307491057238046) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210727) (lf 7527172394363048755240) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297806) (lf 13153894412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040960233)) (node (node (lf 954862087049461892) (lf 16913031292) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098979476296204436) (lf 9298077853035035983936) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 581655) (lf 7674728330355460833316) (lf 581655) (lf 581655)) (lf 16846315707)) (node (node (lf 10671579279) (lf 7527028270378879615000) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 1004393987374891044) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 15839199340) (lf 6241820749) (lf 6241820749)) (lf 3162407))) (node (node (node (lf 79791760605869320014209028) (lf 3424633) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168319113) (lf 1135030259721961500) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 882780298319101960) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7047028777)) (node (node (lf 44531361898509) (lf 11275624488) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 113261241024556) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858317001) (lf 936826793187737614) (lf 114912858317001) (lf 114912858317001)) (lf 16846315699)) (node (node (lf 12282159251) (lf 8264852992934283558928) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 8265096221399022469198) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 129753513033766) (lf 2023575) (lf 2023575)) (lf 1843393)) (node (node (lf 123155906756752) (lf 7822284261949826400280) (lf 123155906756752) (lf 123155906756752)) (node (lf 21475369008) (lf 1004407181648838694) (lf 21475369008) (lf 21475369008)) (node (lf 1843423) (lf 130855037943876) (lf 1843423) (lf 1843423)) (lf 3424567))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 90119) (lf 90119)) (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 565315) (lf 14161362986) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 130857453863016) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 92369580261406) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 1044936277747367944) (lf 5302231115) (lf 5302231115)) (lf 15638241481)) (node (node (lf 44531361882121) (lf 954870335466537012) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439284441139) (lf 100067638165556) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448521) (lf 936849887092932622) (lf 14027448521) (lf 14027448521)) (lf 7852679221)) (node (node (lf 1253401) (lf 92368640737296) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 729173) (lf 101166478655530) (lf 729173) (lf 729173)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 10603446300) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 114361557999696) (lf 125908377247941) (lf 125908377247941)) (lf 1990891)) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 7084387480700872769566) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 78068546912268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610)) (node (node (lf 12013707411) (lf 12885426211) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 7084387493895012302902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 696403) (lf 97866467393556) (lf 696403) (lf 696403)) (lf 1135041812513980628)) (node (node (lf 12416393353) (lf 9298023783451228373008) (lf 12416393353) (lf 12416393353)) (node (lf 864792845495992472) (lf 1728524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761883) (lf 114361557975088) (lf 761883) (lf 761883)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 864791188308672540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 15973638254) (lf 15503777927) (lf 15503777927)) (lf 15906709733)) (node (node (lf 80999653353768227677749252) (lf 107212987154460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15839109284) (lf 7527082322370501181480) (lf 15839109284) (lf 15839109284)) (node (lf 100949364644900102929465414) (lf 393228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980484269)) (node (node (lf 83418980840616371454885892) (lf 1135023667417153620) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322573477) (lf 112162668904506) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 1044925280483147812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 206716105719896)) (node (node (lf 1279038238836817932) (lf 1008889885857382424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126004372998078618) (lf 1071972719321268238) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 1098992666072973360) (lf 2056403) (lf 2056403)) (lf 3522845))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112241161) (lf 1135017065582231580) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 7231862342004387381256) (lf 110514274869385) (lf 110514274869385)) (lf 15638257863)) (node (node (lf 113810124955787) (lf 1134996726899245086) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449600039) (lf 116559507521576) (lf 7449600039) (lf 7449600039)) (node (lf 53331750412365) (lf 16375513100) (lf 53331750412365) (lf 53331750412365)) (lf 1941737)) (node (node (lf 1677910023) (lf 756683904920027152) (lf 1677910023) (lf 1677910023)) (node (lf 11437512780695877238806) (lf 116561118134336) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777863) (lf 1044926379994775590) (lf 1777863) (lf 1777863)) (lf 1711436586065756252)) (node (node (lf 8191210140077751713934) (lf 6715425574329711493144) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 950363985986175012) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369885) (lf 1071961177267748926) (lf 8389369885) (lf 8389369885)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 116558433779736) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 14161477680) (lf 1663171) (lf 1663171)) (node (lf 1843421) (lf 8560172060188781084734) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 7527046288075924013086) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 127552476479496) (lf 13758980235) (lf 13758980235)) (lf 1049465172316979368)) (node (node (lf 10035389073414974177288) (lf 918841538581725238) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 7527136372163099492404) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027448465) (lf 129751902421006) (lf 14027448465) (lf 14027448465)) (lf 7852564565)) (node (node (lf 1261056275853262868) (lf 98965710602256) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9076653868811560468630) (lf 950340894362599432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288921) (lf 1062950678538584106) (lf 6510288921) (lf 6510288921)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 1134999473395925020) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 130856850489454) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990819)) (node (node (lf 11476787339) (lf 9664225296) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 7600923336363444011038) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1071934784021839884) (lf 121510062301381) (lf 121510062301381)) (lf 68726792233005)) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 8265006136212335362102) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990867) (lf 107762072190996) (lf 1990867) (lf 1990867)) (lf 9298262528114529304756)) (node (node (lf 1269787) (lf 8265060158517142978576) (lf 1269787) (lf 1269787)) (node (lf 11584834533905444192282) (lf 950340894765252622) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 614427) (lf 12751192112) (lf 614427) (lf 614427)) (lf 3326229))) (node (node (node (lf 79187223900077411688054791) (lf 3408225) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 127005875298439) (lf 864793387331960860) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259986953) (lf 1044957721847988286) (lf 57729259986953) (lf 57729259986953)) (lf 16443613413)) (node (node (lf 81000834017453136398098436) (lf 112163272884252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7449485355) (lf 7822239234749645635624) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644899552838074382) (lf 101167015542796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 130307497500845)) (node (node (lf 99516071190661) (lf 1135030264486920288) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 123157785346106) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 1044936279626416164) (lf 729159) (lf 729159)) (lf 8389615723)) (node (node (lf 1279072873654419468) (lf 6641539518842936737816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1564735) (lf 116010825973780) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 104465550524466) (lf 2056347) (lf 2056347)) (lf 3473695))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128457) (lf 1135019264605519900) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 828753600028393480) (lf 128107132035269) (lf 128107132035269)) (lf 16040911015)) (node (node (lf 927820697673220230) (lf 10603749406) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11142328850567259275278) (lf 7527082324569524437036) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 53331750412305) (lf 1098992666072973324) (lf 53331750412305) (lf 53331750412305)) (lf 130857723298000)) (node (node (lf 3691241495) (lf 864770297587531792) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023635) (lf 855785095410728998) (lf 2023635) (lf 2023635)) (lf 16980599021)) (node (node (lf 12953313425) (lf 7822239225953552613400) (lf 12953313425) (lf 12953313425)) (node (lf 105565935583390) (lf 1062965521542905892) (lf 105565935583390) (lf 105565935583390)) (node (lf 14832804045) (lf 114361960628286) (lf 14832804045) (lf 14832804045)) (lf 3309875)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 810734797835190300) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 122608297689136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892581)) (node (node (lf 110512261177481) (lf 3383707) (lf 110512261177481) (lf 110512261177481)) (node (lf 102815948431499) (lf 7600869293167915466782) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 7674701293364533772296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603)) (node (node (lf 9731956873) (lf 13087719478) (lf 9731956873) (lf 9731956873)) (node (lf 100617462112403) (lf 109963242962996) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101206733) (lf 8781587005880947834894) (lf 15101206733) (lf 15101206733)) (lf 112434676543674628493180980)) (node (node (lf 84122774184073) (lf 9297978747454954586128) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719529) (lf 122607895642120) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 114360618450986) (lf 15101272277) (lf 15101272277)) (lf 3227913))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 837764092583575580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 14161576004) (lf 1630279) (lf 1630279)) (lf 7852597349)) (node (node (lf 909820593553129611) (lf 878301993096364056) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 59926672416805) (lf 109961766567966) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898132676) (lf 101166075904012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726093)) (node (node (lf 15944596496389) (lf 954875284275494988) (lf 15944596496389) (lf 15944596496389)) (node (lf 1387137825643986964) (lf 113261912113206) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 102762974726248130400632900) (lf 747687701318516772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974903)) (node (node (lf 3959676955) (lf 9298167898639304491024) (lf 3959676955) (lf 3959676955)) (node (lf 11585104749883086422042) (lf 122605076348942) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810643) (lf 15838576688) (lf 1810643) (lf 1810643)) (lf 3473689))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 12482723868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 101164196659208) (lf 57729796874249) (lf 57729796874249)) (lf 16443547813)) (node (node (lf 5301739535) (lf 138551552344092) (lf 5301739535) (lf 5301739535)) (node (lf 4228259855) (lf 7379562412976084877352) (lf 4228259855) (lf 4228259855)) (node (lf 131405532684431) (lf 129754720993292) (lf 131405532684431) (lf 131405532684431)) (lf 16040943823)) (node (node (lf 810731505810817156) (lf 15033983072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098979476296319124) (lf 9298059838636526469184) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 974931) (lf 127554355527716) (lf 974931) (lf 974931)) (lf 16980599027)) (node (node (lf 10551960982613777399822) (lf 9297870665461944008728) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 1044951121959649300) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 13154844740) (lf 6510321741) (lf 6510321741)) (lf 3227941))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 1008922871206674460) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 101164196954120) (lf 128106595131529) (lf 128106595131529)) (lf 1908841)) (node (node (lf 1187857) (lf 954855485616971816) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 102266124582956) (lf 3288670225) (lf 3288670225)) (node (lf 53331750363153) (lf 93468018163726) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515)) (node (node (lf 10268893319) (lf 6346391609265000529936) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 116561923440716) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 107763280150566) (lf 1826967) (lf 1826967)) (lf 1139548161054703836)) (node (node (lf 15100747921) (lf 102264782405656) (lf 15100747921) (lf 15100747921)) (node (lf 21475369022) (lf 122607895887910) (lf 21475369022) (lf 21475369022)) (node (lf 794719) (lf 114362363281476) (lf 794719) (lf 794719)) (lf 3522869)))) (node (node (node (node (lf 1597579) (lf 3408201) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 927828389891653660) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125907840344261) (lf 14161428530) (lf 125907840344261) (lf 125907840344261)) (lf 1876131)) (node (node (lf 7379454313395251101828) (lf 878294295977984016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 7527091324072197799966) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535388872717) (lf 8560172030501967134728) (lf 44535388872717) (lf 44535388872717)) (lf 16040943819)) (node (node (lf 114358941237384) (lf 918841539252813888) (lf 114358941237384) (lf 114358941237384)) (node (lf 102816619585683) (lf 116560312827956) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085524113) (lf 828755799856988180) (lf 123709085524113) (lf 123709085524113)) (lf 139104664461525)) (node (node (lf 12416393365) (lf 102264245534736) (lf 12416393365) (lf 12416393365)) (node (lf 106115288703129) (lf 1044957718224109576) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272217) (lf 134151828045866) (lf 15101272217) (lf 15101272217)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1008905279020367900) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 15570985064) (lf 15503794375) (lf 15503794375)) (lf 7315693637)) (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611226276) (lf 9298167906335885885470) (lf 11611226276) (lf 11611226276)) (node (lf 1062970472097464516) (lf 1071947978161569804) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16980484325)) (node (node (lf 46731190509573) (lf 13691543628) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 138550679928886) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510330671253) (lf 828755800930730020) (lf 121510330671253) (lf 121510330671253)) (lf 1693418338862825560)) (node (node (lf 12550627475) (lf 774702701744455704) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 14966439950) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 936856480001851440) (lf 1827019) (lf 1827019)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 1008911876090232860) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 78074452492296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449927751)) (node (node (lf 113809185431691) (lf 918821190502735902) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228210703) (lf 109962437656616) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125265038) (lf 13959299084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1958125)) (node (node (lf 954862087250813060) (lf 5829855753602429288464) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 8560172045895129923620) (lf 974871) (lf 974871)) (lf 16846250171)) (node (node (lf 12819095707) (lf 9297915701458217795608) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 122606552743972) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369941) (lf 15973417070) (lf 8389369941) (lf 8389369941)) (lf 3522857))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160357) (lf 15033171996) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262138234951729288) (lf 1044909887320358920) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13282128667113555558440)) (node (node (lf 26939175854089) (lf 13087604776) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605713) (lf 116559775957036) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085573325) (lf 1062927584633159694) (lf 123709085573325) (lf 123709085573325)) (lf 9224480056519836713138)) (node (node (lf 10671546503) (lf 9297870661063897497616) (lf 10671546503) (lf 10671546503)) (node (lf 135801968418983) (lf 116562057658446) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002143725928598) (lf 7674728331454972461094) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16913268928)) (node (node (lf 123158188507288) (lf 8265006119719660945432) (lf 123158188507288) (lf 123158188507288)) (node (lf 12953575609) (lf 1044957720237375526) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 127557308317776) (lf 1827023) (lf 1827023)) (lf 3506487))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 614467) (lf 14966669354) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 130857722298476) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110512261111943) (lf 3219847) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560118005452542083208) (lf 6641602572536254922782) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99740291179273090748661770) (lf 104462731952136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15638241449)) (node (node (lf 44533509398541) (lf 1135014320561684532) (lf 44533509398541) (lf 44533509398541)) (node (lf 63225878470707) (lf 7822257255745224917044) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912858284177) (lf 1071957875914293262) (lf 114912858284177) (lf 114912858284177)) (lf 8389566565)) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 138552693194836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 11408900138) (lf 5973385241) (lf 5973385241)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3440973) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 810740295393411100) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 127558315606120) (lf 117111747289221) (lf 117111747289221)) (lf 1925315)) (node (node (lf 2885787659) (lf 1008913528579162128) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 7379535385880762466334) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 101164599328780) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1941613)) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 102266795671606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 680003) (lf 12349243412) (lf 680003) (lf 680003)) (lf 1135041812513980596)) (node (node (lf 14563877001) (lf 105562780467216) (lf 14563877001) (lf 14563877001)) (node (lf 864792845495894168) (lf 1826828) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1007711) (lf 127555697705008) (lf 1007711) (lf 1007711)) (lf 3490065))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 954863182198259740) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486430125394151096454) (lf 15973736558) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16443580645)) (node (node (lf 81000833945388945089052676) (lf 100066497314844) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288686631) (lf 8264952085320225423400) (lf 3288686631) (lf 3288686631)) (node (lf 100948774286038799349235726) (lf 104457765781516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906480301)) (node (node (lf 99516071190675) (lf 14227767331) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 113262180548666) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 97867541135396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 206715971502168)) (node (node (lf 10478164980977407000588) (lf 1134990677302804504) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998013082) (lf 1071979316391034894) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 1071986461069115440) (lf 1728667) (lf 1728667)) (lf 3359007))) (node (node (node (lf 40133852209159) (lf 3342697) (lf 40133852209159) (lf 40133852209159)) (node (lf 26940786647049) (lf 13422362652) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 8560027915313891016712) (lf 114912455614601) (lf 114912455614601)) (lf 15638257831)) (node (node (lf 113810124955783) (lf 1135014319085289502) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449403407) (lf 123156577386536) (lf 7449403407) (lf 7449403407)) (node (lf 44535523155985) (lf 936856480001851404) (lf 44535523155985) (lf 44535523155985)) (lf 15906709713)) (node (node (lf 3691192343) (lf 810727101253779472) (lf 3691192343) (lf 3691192343)) (node (lf 11437512784544503480342) (lf 123158187999296) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2023641) (lf 1062940778772693030) (lf 2023641) (lf 2023641)) (lf 1711436586065690716)) (node (node (lf 10671562897) (lf 7084360455804573614104) (lf 10671562897) (lf 10671562897)) (node (lf 106115691372703) (lf 1004407181514620964) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305045) (lf 1098992670636671056) (lf 15101305045) (lf 15101305045)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 14966784048) (lf 1613893) (lf 1613893)) (node (lf 1843417) (lf 8560226103384309628990) (lf 1843417) (lf 1843417))) (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959791659) (lf 94568603549726) (lf 3959791659) (lf 3959791659)) (node (lf 15772278987) (lf 129751499767816) (lf 15772278987) (lf 15772278987)) (lf 7449976939)) (node (node (lf 10035389090457605750796) (lf 954870335600754742) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 92487031319405306755432466) (lf 7822284277342989189172) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085556937) (lf 130851414065166) (lf 123709085556937) (lf 123709085556937)) (lf 7852564533)) (node (node (lf 1261056275853262856) (lf 6863008529720864587792) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 106115288719541) (lf 1004392885984198664) (lf 106115288719541) (lf 106115288719541)) (node (lf 729161) (lf 1098979475557613610) (lf 729161) (lf 729161)) (lf 3358983))) (node (node (node (lf 2483134469) (lf 3457359) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 11274616860) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 14161526846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8929278100447367282850)) (node (node (lf 13624270987) (lf 13087408144) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 7822284265248361283614) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 101165002031116) (lf 130306155323589) (lf 130306155323589)) (lf 13429788191944845590572)) (node (node (lf 15944596496403) (lf 927851487487967304) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987412517) (lf 105565330604086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728659) (lf 114359142055956) (lf 1728659) (lf 1728659)) (lf 1135041811574325428)) (node (node (lf 2080612379) (lf 9298077826646756917264) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957909034) (lf 950349690858405902) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007643) (lf 13153894448) (lf 1007643) (lf 1007643)) (lf 3375385))) (node (node (node (lf 9597689991) (lf 3440993) (lf 9597689991) (lf 9597689991)) (node (lf 819747502366670982) (lf 918836583665713180) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874309) (lf 1071979319612260414) (lf 57729796874309) (lf 57729796874309)) (lf 15906676933)) (node (node (lf 1171471) (lf 116559171977244) (lf 1171471) (lf 1171471)) (node (lf 4228259879) (lf 100066832859176) (lf 4228259879) (lf 4228259879)) (node (lf 131405532717255) (lf 1507340) (lf 131405532717255) (lf 131405532717255)) (lf 139104127393965)) (node (node (lf 117108257235077) (lf 15033172003) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 138550948364346) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 1062950678135930916) (lf 974937) (lf 974937)) (lf 8389615675)) (node (node (lf 1302559) (lf 6715326495137909162008) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 14161182740) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 114361155321906) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490079))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 13690830876) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912455598217) (lf 91268592222216) (lf 114912455598217) (lf 114912455598217)) (lf 16577781927)) (node (node (lf 927828394321764490) (lf 13087522846) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4362477613) (lf 98967589650476) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 6567779558648170446862) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219)) (node (node (lf 3691175943) (lf 1008885487810871312) (lf 3691175943) (lf 3691175943)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 936849888703545382) (lf 1728663) (lf 1728663)) (lf 16980549869)) (node (node (lf 15100797073) (lf 100065759117336) (lf 15100797073) (lf 15100797073)) (node (lf 105565935550622) (lf 1071972720797663268) (lf 105565935550622) (lf 105565935550622)) (node (lf 16980353237) (lf 127556100358206) (lf 16980353237) (lf 16980353237)) (lf 3326259)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 819741997224149020) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 127558314950704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1925349)) (node (node (lf 110512261243017) (lf 1597475) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 9297969747952281223198) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 8560145008904202862600) (lf 1679437) (lf 1679437)) (lf 15906726091)) (node (node (lf 114908697059465) (lf 12483584058) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945179827) (lf 112162266251316) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085556881) (lf 9002947934765865107470) (lf 123709085556881) (lf 123709085556881)) (lf 139104664576213)) (node (node (lf 10268893321) (lf 100065222246416) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 14161084424) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564368585) (lf 127554758180906) (lf 14564368585) (lf 14564368585)) (lf 3293449))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 11543085084) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302198343) (lf 14966882372) (lf 5302198343) (lf 5302198343)) (lf 7047258181)) (node (node (lf 15944059559947) (lf 918841536568459288) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416781) (lf 9298077834343338311710) (lf 59926672416781) (lf 59926672416781)) (node (lf 990906280989769924) (lf 11006148620) (lf 990906280989769924) (lf 990906280989769924)) (lf 15906726061)) (node (node (lf 29139004497941) (lf 1008918479804039244) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461703204) (lf 9298113876334496874550) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762089264516544363790356) (lf 828753601907441700) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 10671579283) (lf 123154966773776) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 116010825924622) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810635) (lf 15972810800) (lf 1810635) (lf 1810635)) (lf 3490073))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 900825483422728220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485877828) (lf 9126903816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15369543845)) (node (node (lf 2080497675) (lf 1335324) (lf 2080497675) (lf 2080497675)) (node (lf 7449600049) (lf 7527136365566029725736) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092566125297862) (lf 134152767569932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040911055)) (node (node (lf 954846693886673028) (lf 16912449571) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002839869819446395028) (lf 109964048269376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 679959) (lf 129753378816036) (lf 679959) (lf 679959)) (lf 16980599019)) (node (node (lf 10551960982613777367054) (lf 86871619387416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 1062965520469164052) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 13960151120) (lf 8389402717) (lf 8389402717)) (lf 3309861))) (node (node (node (lf 79791760605869319544422404) (lf 3375481) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 1135023662652096540) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769540) (lf 9127198728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7047274569)) (node (node (lf 9346855575561) (lf 954870334661230632) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 105564659515436) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632502292496) (lf 101164599607310) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16846348531)) (node (node (lf 12282175639) (lf 6641539514444890226704) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 123158993305676) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 114360350015526) (lf 2023623) (lf 2023623)) (lf 2072801)) (node (node (lf 15101075601) (lf 7379562404179991855128) (lf 15101075601) (lf 15101075601)) (node (lf 175926223028272) (lf 14161330214) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 127556503011396) (lf 778319) (lf 778319)) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 954849988058529820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 1507411) (lf 112713432342661) (lf 112713432342661)) (lf 1925351)) (node (node (lf 7379454317793297612932) (lf 878301992559493136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1053936882281627786) (lf 8264961087021922041886) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162573) (lf 8560226073697495678984) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787)) (node (node (lf 3422724115) (lf 954870336271843392) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 9298167918430513791028) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 93468420816916) (lf 14027399313) (lf 14027399313)) (lf 139104664461493)) (node (node (lf 14563877013) (lf 7379562399781945344016) (lf 14563877013) (lf 14563877013)) (node (lf 101716973658265) (lf 1071972718918615048) (lf 101716973658265) (lf 101716973658265)) (node (lf 14564270233) (lf 101167015542832) (lf 14564270233) (lf 14564270233)) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 3691323431) (lf 1135006070465789980) (lf 3691323431) (lf 3691323431)) (node (lf 13490512007) (lf 15838576723) (lf 13490512007) (lf 13490512007)) (lf 7315693605)) (node (node (lf 42333143965709) (lf 10939990040) (lf 42333143965709) (lf 42333143965709)) (node (lf 129753983303844) (lf 123155906297886) (lf 129753983303844) (lf 129753983303844)) (node (lf 1062970472298815684) (lf 101166478606348) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 15906676941)) (node (node (lf 46732801187861) (lf 13690830915) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 8265006138411358617658) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206549) (lf 93469494558756) (lf 134705007206549) (lf 134705007206549)) (lf 206716105818216)) (node (node (lf 12550627467) (lf 864774695634042904) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 1004407180038225934) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 1044942872669356080) (lf 2056415) (lf 2056415)) (lf 3440925))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 1135012667535654940) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 6125057697579801018376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7449927719)) (node (node (lf 87420906365063) (lf 918841536971112478) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600043) (lf 7822338313941447966760) (lf 7449600043) (lf 7449600043)) (node (lf 8781650092016033906830) (lf 15570108428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040960209)) (node (node (lf 1237015) (lf 7084234350616960499728) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8265069192104676802624) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038938879508502) (lf 8560226089090658467876) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1135045111048913082)) (node (node (lf 10671546511) (lf 92369177608216) (lf 10671546511) (lf 10671546511)) (node (lf 4228341791) (lf 122607895871524) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 16376070260) (lf 6241820701) (lf 6241820701)) (lf 3359023))) (node (node (node (lf 92918464454791) (lf 3473785) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 16912449564) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 8560090965708674318344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15638257865)) (node (node (lf 44531361898505) (lf 918841537910636588) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416572945) (lf 123156845821996) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027448525) (lf 1098956382188994574) (lf 14027448525) (lf 14027448525)) (lf 2007157)) (node (node (lf 12282224791) (lf 86871082516496) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 123159127523406) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 8560172046994641551398) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 123158188507280) (lf 105563317338136) (lf 123158188507280) (lf 123158188507280)) (node (lf 1581247) (lf 1071972720931880998) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 129756331606096) (lf 1826975) (lf 1826975)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p31991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201a7c3c5e5026e3ccc788818c9edf164c7b74f859dc61d027b0c52502723d827c1cf8106aa1c6c391862e9f03054c0a580229eff17fc0bf81bb03c93df638587f89ef706cc7994f798af215dc1c34f778bde1dd27bac0bf038d3dce24485ce9ee3172c25e4f6f831a3b343a04f6d827e177c3888ee4870b223443c4383870615ec1c24f6b8f8621544484f698e9e3d9e38587649e6b3cd439e4f658b7216ec1e24f638a4a3d8638485389ebf0f441fa4f5d85ee0fea7adc12d03913d662cc8f209eaf1b0c25e4f55817e072a771ce4910f10226044807d00451fe62fa858b0bae3b8a1d8c36307621fe4400c88d10011fde44a87f6908321e43a0455f912a21042af4eff9dfe0fe22a3c5990a8d3d4e37f8740901f2044407482f90e220ba7a8c6c30a3212ea7a7c1390e123b9a215c42b00453d36035818e98ab02fc0358c549e970f541fa4f45835e17e47a24f49827206327a3c1af0bf2162c7a2c5d90c0e212c44a87c71c370f8470d4f438e161d02712c7351c493d062c585d90c0d3cfe1e783f49e7b0c147134f3b82a2151a79cc52d0b9d3cde28684dc9e6b156422e4f33826e0722798c64b04693cbe2ec8ef89e172014406889510aa1f1c4298f0b03a53af62948ebc9e5b3be40b1885703a61f4640887d09e5721f43fd4f298bb2163477c818d1e4f213c792c87d0f653b5676a81d29e47223444587669e072014406889510aa1f1c42981d30b4a181a77ecf030f8d1f3e3e78efd07ed0b861708db69e4314a42f685469e3f14a42a34f1d8836150a78dc80d1dba075278cc5290a853c5e42a88529e2b06cc0e44f1383923c4676d87b09e1f38a40c640a3887e15f2050c0a10012028a786c5f901a2075a785c5510c0d3b962928ee49e130c4c1e04f078e9e1d92782c31307893c0e44a884a9dcf161c2928ee69e030fd477fc8531dfb21544064efb86260e1a776c13f1dd93be62c686069def10ec23f4ef5911a222a779c5f907a606d40e94ef1911e20e429c4eef909a387240ec88d103920e643e88389ddb177c775c5250b0214e4774ce4b1c393b9e29c818d106f20dc44687b09dcb14e441c887d0f7e0722771c7650c0e3906720888a9dc316bc3b24edf8dfe1d9276ec8550f9d3b6e44687bc9db3214c42a88809daf0f5c70f8ed587ea3b4e3e3889510093b463e388950f75124e24985ce843f00d410f4ecf8bda106c2a24ebb8b26063a3edc0750fb622143c846718ce219bc2be4ea5841e19c47524375841e0e8c1ba857d0ce23aea766c8811d9721543db47e38ca6150439747d38fc61f4a750c6671d413b2605885ce9cff19b434f8e7f04ad3b1e34c829c9d7f084c75f4ec58ca61c9a761c0e91d83015c2be4ebf824a0d1c73a4ebd8bce151a75dc05f04a50df61be857c9d7302b414f4eb7880a128420c4eb584260d0437a83249033212440c4eb3887a11fa758c6630c5d3abe21f8022882f101429984169d5b084c30f862504ae00541944eab8426004c00c82570c420ca2754c5970af93a9e35b862e9d4b017c12a4e51807e3942751c1bf037a008a750c05904ad1e6e443879a8eff1dfc0034e9f8d3e1bb274ec1bd07891e063c080069d371a842e748738b2e151a3f4c4b30956173a3dcc8850fd11e360c7878d0f711c562e484ba828b1c540a2878710e51abe34786590d5e184c434888510b110ce20484329d33017c2be486f80b2094a3f1c8870fc51e2e3c5886e9d2f0834020865704712186309878b10c13a56205805b09aa19ac2234e938d2a1a5c2e74e918c5e008c126862f00461ce4747c18107153a3600c8295064d3a2e10686550dea08ec00683249d131bd43934e878012002c129861f053d3a1634c829e8fd7047c18447838f061faa741c4090082195c2174e818812010432b84308f57050c3c3c7870f5539fe009829e897f15a41c544b9897e16dc25c4e7d891a12ea73dc59f08fd39e6436879d90921e7240bc875102d39de43486b09ceb1bd41934e73841a010432b82368fab21ac43a87d49ce31a8c05982a09cdf1a7c14f40f1912a1f1a077c0ef002603c2736c6f5068a1caa735c0b30b9d39a637a86470e49399e05785ce9ccb02b434c82a29cc719b434986d89cc30fe472fc87b10fa202272ec87f1cb721c44104e358bf614a42ca857c98cf098c12d8c66975717ec27e848909b111c62fe8e3488c711c4231857c97532ea45d5857c9cb31a8414f46f78dee1cea72bc75d0eb618ba72ac6c903ca394e0dc8022890310f421f825688f712042b2847a9ca310242a086530865393e34e869b0b9d39362cf81aa9c972134724c88d106d391e41c887d0f7d39162ec81c70c0a390e3de8e41911a213271fc485094938f624884de9c77166c281843b1c731a2c23f4e37873e05440d544fb8bfa10ec24484fb09b138d621d84dc9c671d643ba4e31891212d2717c69f054538b62fc859302c6075c715c18f1c531f1c44a87ae9c4f06cc1d848158d46173a1e1c815110e20ca1e0c3c30b9a0f02364c179036e079235cc6b90d9218ba70fc5f9035e387a35dc6bb0d9618ba712c30506c5388e04b847c9c43164c3a04e1f87ae386a70ec5f50b02174c3034e1b82da074a70cc5d509e6129270bc5d50bea13cc301c58d0c0518a63148617007a08ea70ac125064932e6102821e805332e4017802918b132e665c802518c9) (ReplayFast.packedGroup 6 0x4e47b08837031540ae08a808b10f93a3e1238e8e88af115c39e5029819e0472813c7092039156602086570475115e2ac8456a04b03c4425860aa043164c3054fd9890a13127a0cedb10e13cde2ec90209e530c4c1c14f0b807e10ba781c48909b13bae24680228f0301d43c087929d8f10ec23b4eb7825a3c82746c03700761512743c1811cff01542be4e558dfe391609685489c6f00f42a44c6782f6008a44ac5df1fb122362fa8f28910f17d478148858bea3c2a43ec5ff1ca921ee2fa8e4488bf160c22f48758ba63baa438c5e51e65219e2fe8f36843f190c10f485f8bea3d0242ec2111d8d216e31e8eb690b3084473f485584c2319a00dc01b1d191fae10587ea9093084474348118b3238da0eac5f903a9182e2fa860a8623082c188430d84160c32185c20b06150c3e105830e8613082c1844415880a105220cc40508310876102821c8443081411044c78bee131a29cc5250a7114d629285348c1317d430441d18bf207420ebc5f903ad13362fb84cc899717dc26544c58bee1312264c5f70991086e102821a8fbb20443ee47f590221fd22d8c8550b611e9e42a87a68f8721543e1479590ea1e52411c88710451e064438780905321c441447a590e21e92423c87d10f51e264468788904b223441247f1911a1fc23c7c8950f1d013644a804c8fff22543ff47df912a1f7a401c80310cd206e401881a8f2f21243cb4845910a2112243c885090d1dfe442877e8c272174309484590b2184a421c85f0c25208e42d86128b63211c2d8478f908616c23c4c8450b61121e4118486809b1e3c02640078f12001a122c2070489408e0b681d38bf2074a810c58d0c0b17d4302501f80320c9a78ec5970bda3c7280ec7351c413e9e2f78fa69d43083c7504eb984223ae2437c20f10dd39961088e649cdb19547364e75842639d2745c3451d15120610784809cb3084472c4e3d8bfa38f2717c2111c5d08ee106823a8473083411c442d881210b2218c40908611bf629686fc825714bc0954235841a08d211bc20d046d08ce106823284ab083c12a4257841e095a14dc2110535094e107825284a3083c128424f841e093a2a5c5290a95151629485448a9314a42a44495881a1252217c409085d13662fe84d8888f102c22342a384220a8a14ec21105390a8610882a0853f084414f44db8bfa136a26bc5fd09ad13762fe84dc89bf17f426f432784260c9a194c21306510c9610983248647084c1914e15842638527bfc3e91efd39c61088e708d9317fc364445f89e2117a0f2c5ff03c9406e21e857ca03310ec283847e8c07059c2c685f5031e3c9c30150178b1a1e3470e5015891212ea3c6c78d10ad404e0b383669f4f14a438e8fa69fcb04ec7f245438cf6150a808c6630d19401e2fe843b0af93ea61998d489e5f20043e44ef987d205fc1c347b78e261eda778c5f51f51214e2f28f1490571c4c808482190aa20aa3dbc5250bca1eda40ec4371c7e116440e88248f6f1d9409f8ef08f6717d477c8853109e215443e88810f663fb23dac5f51e5d150e294806f0b26401c2ae8559031e1ed43db887110aa2084440845b0e8e103c37f85428e873b8c3a14f618b2617947b04fed8b2601bc33d8feca02317947ec46078bea181a807c1af1c35403639a8740a0171d3c3fc50099e260622803c5290b2619ec80387450ab621fc440887110aa20843db845b0312103c0968544a00f164c037867b031e3b343a250058b961a92445c88d11161d92801c6010ef940062fc816303a53ffe2ef81391e293cc61068f309ffb0f441fb4ffb825a3c7a7fcc58f0cf61d127fbc7570eaa18ba7fac5bb0b9a1dd240fc87d103d3fce79381888d671af43594ff18f6621f440483f49fdf3f841f94e2d81b238b23e2c8110f893fb67f1818e8d671acc3174feb9db21d12729c1b71ca53fa639a874488bf19ec036841108bd3cee2cc8f3a8a6f149429b4fb99f720fea7f3c1370bbe3f963888ee68f8f17e41fc88051012225443e87c710f6074c7f1c55d0e893f8676d88068ff71f2c43e87fb1f413f7e41687a09eeb178c7ba4ee58bbe3b927eec20d06a53f6e40683fa9fb304fc7724fd78822115a7e1c3531f860d527eac33103913f4e3f68785800e21243c24fd18bb206bc796c5f91e593cee3908f3a9cdf08447374fcf8c8a18ba7e6c1630319151e29485ef0a8d3f2e034818e9f930c4c1a94fc78a4a04b429c4fc5909a1ef644687bd03953f0e01e82369c3717e470d4fc18eee3e9241ec85510791ea640887a8905b22544164e858eb23c120c8c2111d0906260c8855103113efe3fb88049f7b16bc2d181c89f77144425c4fb9831a3ede79288089f6b15442a783669f6714942c2813f0e22177c29c4f1d8a523c72767c5291d9d117633d858f00da10dc275845c9f63215c7d7c80f07f53eb61ea83f29f5717d47808f409f53059c7944f9d8bea3e727d3c4210a8510a6214804290e714a42f7872110e53d262c38f489e7714a42f78f3a9f4b2b0c57b8aff1f4717d47a0885310aa203417983fa9f4308fc1b34f9f8a0a11c27ceceff1e813e6e17983f88fc321c43f04f9982ce0d94132818e9f2f1b0c2f887749f2b04e40e44f9382c63e461ec8ed58bf23b527c7c5291e750e161c2888a9f1b0f4c0b183f51da63bca78dc5f905ee034478d83f69f170fd47b48f899dea)) (q (ReplayFast.packedGroup 6 0x182c79390549047208c33e51c5841e083414251c3807a152a8e0c03d008215127f5cfeb0c09003e30e800f0c5a05543938f1ea37f1bfc76c51bd900619f28dbc41b22c944d64238f25236d3b3e2cb8f1d1d9e1bfc0969134a29f453c42651bb8b2e44c28dcc593031946de2c9901d1ff606328dac5950bce469c37a8e15235144d639a9134a3671bd48d8c64d0e4d46be2ca85e7234b3c648d28f1ea35b17b42a551ab837607ea8d4c7270ca615128d3cf1f1e3204948d2c03f02a9468e2dc85bb078d38e628f8e38a343147c741519f8ce2095a8cec6c70581466e2488022a333165c7675197811601fc01151958b1a181a8c9c67d10061f628c8c5c90969463e1f281bb07894636078900ea1fb43f48114ed9a03a3b643da518b8886038426c50458cea41128c4c65308f9461e312872aa2cb02548b251858e2621d2823c5d3208d40d60db9034a307058c88c40078176001a8c0c67d00ea21963cb8864a2ff059c88c517d836e173a8bdc4e5090a13227b7c6ff1edd41c62c290709c4b38943fe90aa8fe704ec3f950d38b36434a8bcc759078945de0de832482f305f40bc517580d606228b9c735149545c611280229dbb1c2476e451d8a3a02542cd847ea2df06bc800516d8e9e1d9a7c2c06308f13b767c285349c4b05b471247fd9dba1ff28b5c70b201538961ee8e248fe7177477343398a721fcc19c51698d5a1d9a8b3c2bd1cca0b128b2c68b0a3e11ea8b1c7351679458638587091635457e36282c4a2bb45748b0915f1b0d458615382b31981457e1568cc4a2bb350c69f82a9196d456e310872aa2b300f48abc655047545561f083db1555454e2c591529e1f058c7879000a2a716142c98a08a2a31994331857ca29f2094253514d8e6a265a8a5c1670319452638885db2141451e2088536a28b1c444c551438e823b6430251418e6a27ba89fc735167544f62c988471e4a1d142ae818ca2770f1472c83c0a273002c14f483b882220ea89bc2970c5d44d60b38f6e8fe720f43f95133836617940e551318876141423f488787ae05b444383f4a20f441c23b512f8fde1e2c358512d826e0632895c3e306263d92786c16d1e19392e7258fb2a25301a40c44eef9db63bba0aec5f10d8612d20acc15d001a0562893c063051521ee27980bf10f5449609c888ca2471c243a051218cce095a88fc7090ec9447628c811ca23706c43c25119826e2232003c0bf016e105440d8006a22f02b4011511587ce419a889c1391081444670e884d1c923d82887ce430f69443637a872aa2171bfc423901ca21313fc26d5107807610ca882c40d0b9d440e32a8724a20303640e85027a04e3b6470e50ff8ba6181287ecefd1c3943ee06881109e1b0f8478650f98d4643de059829e9df715a42b383e31df543d60da90f387be0752878c1bb1d091a2634186890c5d43be32686938d2618ba854c0d321521322876c0d303a143ae4278f2510961fdc0b3818d031e04b40318355051243a6181823d06c9439e0da83df2001180e0348602a1cb193c21750e3835e074a870c4470af920ee2ed8e3f107614d286fc55d0e794376389813f1a65436e3dd80f1105a436685681d0a1af03440ea50d58c421c9a869c68b0a3611fa868c48d0979433e7218606a19b3c5c30350cb8de61c9a864c57708fd431e21d84d6a07f3b6c77a903e88af211c40f8456a18b06bc0e450c3890a1e3a860c5cb09753f6621b8fd8a087174c2c084ef0822410a85fc0e10045411e8238538a17b10c432784baa17719ec7f450b981aa131a848d0910ee938c627f8e309cef211473b4f3580da19ec79a50b7889e114c64550b59dfa1812859c31f0df942c62b28579035542be32b84329cd30d44734835a90a320bc42850ad8ab6131a855c3dd036a408a854c5ad03a1429e0298282a11306bc84450a582ce3d22851c5c90ee942867c28538a13f111471a509d9d1a0a2a84dc50520ad426640f8458a12f034408650958dfe14d2849c5dd02761c4c29c505b8b221bfc2a5840f20b61162848c5c90979423e12487390ce542363088202a11700ec04d508981a20742843c8290f814216027809aa107026c840c01502a941fe41787cc8147015c0514fc78dfe3f1a83ec18d20f715743a05079807612e283bc5e31db620940e390758b5a1292839c48b0c5d41c67d987111f091ae635c906f891612d2836c737062e1bf2835c62f20d3123c36a84d6a0cf06ec1898f7f078a0f043ae8eb8a0cb0efc2e7506383760792830c01902a9417e3108724a07b05ec81e505d815a39ba766d0551d9a407282dc55b031d416620784b89ff71bfc7fd4e4f9c9e134c24a50578876136282ac167031d218e21b84c69047208c4315053881e14d2828c48b0b9d319e0c08c66a09f058c0d781d0a09b03c44258606a097392c29a50498bb2181c0d7884b01e20742823ce49109a181a41dc8291075411611e8284a08714dc7249041909a18120bcc179004540fe7de8764a07b0c54095503b8ca610ba771cee30a691cbe24484d68e531cbc30c87289083161c38485dd0a723b9c724855d1081112e39a85870a4a1c242ee901d10ee21e42af8e49089614d23e9ccb90fa60c0281cc485098d40de2d684c6a06b05e409550338a9640c6741835aa05f1e14421444d889a157a7f1cf25108e164c7f18f48a05b1794783418b8b26) (ReplayFast.packedGroup 6 0x28ce5f98c3084f309e4376420198462fd41f885fb0bfe48ac9168201177e2ec45d0921f172207f41f882c70bf617fc1cf8fa514652e461598bb484030fc4163922b245a2e441c882011cc64902100c5710ae615d42b18ba917ce08045cd9219185a305290cc26718292e46916922b0b8216fc91783c724320fc4163820124b2304c5c89231974e3024561522fa4560fc41fe522da4560fc42e085bf067a0f1490f83fca4570fc42ff83ef243f0fc490f522386de0fba90bc66704a10c3e377830e840317ec2ff81a5022a08025fac3f10bf62fd43be500187de0f12627cba7181330245f14c4d84d230b61598ac297eb308c1f880cf185a17042df85fb0bfe16cc0ff81fd072606941fe83c506822fd43ba43fd87fa30c2616c5fb0bfe48c260bc013053d30261598c129807191c3464bfb836a40025fcc5fb0bfe2e740ff4bdf8c962f7a5fac6e902392fae2fd85750bfe158c9114bdf84fe2f7601c823697870c4c1f74b9d812207f2519ca1307ae28ca5c7cb8f173a099c5f54b8f84d22e3a5c9cbdd172609ac60b4bbd8d8a1dd21fec5ff07f92e2e6078bf504b62f7a1fed15524822cba163cbbd04b217fc6098b8b18460b1c128824f1786199c02983fd24650b1e6118b8b18262ef42ff83fd17f22fec13182d3058e3134627922d18112fe61678bf897870b5c613921687fb0ff41f74b8b98262ef4915838f17862e2c16c82cb185a48bc6014bc3a4560ffc5e1522b9846487e1c9921e971f09b45c74bf38bfe49049258bf2984f19b41284bc38ae615d49154bb980b2093a5c5c25917162ed402c824f071e303a5c5c259184e2e2c5e1866704a20e3c5dc4b8b84b209b45dc8b8b071e306a613c2590bfa17fc077805910de093c333838f022a2e566138b95173948ce5cd826d1899309e1368c2697e749045a04bdb97222fcc5c9825d17b92e465c8825b04c22e3a5c8cb9104ce2f6a5cac26d1729487e2fd85ff03f9398e2e085bf1e0937a63339250981737a45ef8c0f04b2096c1338bf518162e526a8c05304a5306e029824e9817014c5fec66704a52fc65f88c0b17b609a45fe4c0b84c6096c5f54bf197ba305c12f8bf2977b2fc41ff8bbc97e32ef45f88223058a0e6c15e9233178e02b491b4bf18b8216fc5f883c5062630c42ff8c01950a0f845674bf197e230042ff8c0b177e2a1406c925a981702b47178c1b189d300690f83df15a52fc61608c0117e249146044bf18bfa0b2416782d717e2398c6054c018bfa305460082db1aa2398c5f9525b8bfa2b8a91bc5fd0bfe486491b8280a4ab03d40fd4bbd977a4952926c5ff076e0fb25e3cc1b178d48ce36d922f0505306e60d82d72465306e9268c14978f2f1c62782d5183549662fd85ff24af0e7c0fe52558bf6457c3be524f8b122d4a910c5fb0bfe07fa5ded24f0b8216fc5de9221078d494e2e085bf0ae615d42ff8c47878a0e241f74bbd8b7e16cc5de82bb188d494612980170c5d489e2df85b3188f1dd49134bbda49e17042df85730aea17fc1a5834507920f141f78389243248bc6238c1305b22ef2126c24d0711493e111924f248630c2927cad315b217fc1e98a84a49b0b641698bbf24322fea925c3df1565492602992478cda094a922c2cd0bfa313c1638e6317f5490e2ff83eca48317fc1ec83d1155548fe1ec8a84a46348c41f7523d81ea03ba91dc0ad01e548e62fe85ff246f013c079519387220fba10ec6390cb2464c10e52358cb219f2910c5ff24420fba919c2e517e648641748bb4a4630e4c0fe5221a4420fb2917c5fd243b1a7c90e522d8bfa1a7c33086d8a4570e3c1c55229815a38ba913c5fb0ef948960d785d9038d488e0d581fca44317042df9220a1ff160487f522186260f2290fc5ff1509487633686d8a43719b443752198bfa17fc90a52178bfa17fc16482d518162f1c90ac0ad00b203ca6f4cc27181e09a45ef4d51982a300416f8c1a86c335446f482691b550d7e1b0855d06bd484e1a9854106a1484602f805909b1483e32882bb19731de436847d58c7e32e43ea86b0997300bc65c520d9d0610bc01d828aa41711bc741502581a613b481281d4a41310dc27484c6a40f1bd419252058dae110426b52038bda122427f86bf084a12d2900c4750c9200ec21851ff8a72391c7ba51fd8b1213a430251fb824602ac01151f98b12182a357c6330d5d47de28686eca3eb15342ad86051dfa074a8f9c5d923e33c0430351ef998a350c15c8db49ad30b1414e4d358076192423a842e98d33534642825d1ae131862f785f10865317e630826904c609b462f4c6198c209ac12f8c6898c334d46304c7f8caa0d2c3954c6b98fe09ac12f8c6a98ff35a412e8c7ea3db00dc04f4d3fa3da34fc66082af196d34fe1588d3ea3db33846ab82ad1b3147ae005801902ad47a6004801502ad479e2e791e583b602ac07451e38f52215a527c0bf0225266632a823492d725ac06180bd13311fd638887f492d725ac0608a4e9a7f0ae469f51e1a16a0742666c2a91999477e3d88edb0389410676d90408feb3ecc09f883f0fea0cea8eec69f053934d61328d34a3b7443c7bd51d98032056a7b6c5851ed907363288234838b07142d281cca3af198c39d51d58b16181a8e9c12d233147463459130a39f175430251cd8ed6173a8e5c0e701ca008a8e4c6ff1e39471e2c684f500d6))) (q (q (ReplayFast.packedGroup 6 0x4c2e74681aaa613193c21653078e123b8a982c177073206aa981c43b0a0e231a8b4c5e122d12e0e19591610e222e0a980c71f0e3218ba97fce610e814bf63518494a5f7139c71f52f99cae173a97bc31317f14bd6423907a9d7b165475e45038b3610ec2818478a5e7088c1d34eaf88163aba978c2ef07f14b8e38592e2a20f140c21d859b220e49928c5c80907f1142e285918aa5df1a2c376473f890a1cfa941c5e125054bb6111915ea5d7178435683f51daa201c2d78f2297870f245e183c68d971c7436587748d7b1c7435e8774831b1cd42c9880510121fdc4238f2506c64074198818c8c5b141c238461d8c3a18b439350d58c2a4352974cd491b920cb469352e78c3618ac39352538c4618ac39d92529d430a04750828aa5cb188c12952e38e122c72850c58521414b8626f86e309b14b7e1f08b3aa5bb013c07450af808242ba96dc34925b300f411c52d7807a4a7a96ac22306b54b4e30b86190ebd4b460928326a59f1bc439386150e754b36127825100ba19c2965c5951d7a40ec5f552c984a601741c352c798ce15f2962c0b305454b0e21f8ea8a5831a6415052bf80fe091c14052bd841a084415e52bb98ce0e1a95cc22305894ade09283c49ec716147b152b58ca208e2959c5670ad20e1a958c6f30ebd4abe30b86250e4d4ab60278098a4eb185c312872486f70a0c93a828a86f30dec1bc857ca557158c2e752a98dea49e2953c43f08fd4a962cb91d0a5471c2c93f5289852a4a22950c4e5239d4a7e328823aa17f037485f529d852a0f1a94dc6a705814a6632a8238a52f0f7c5a6529581e23c32949c64d0e494a4639a88471e5640741b1928f8dfe4a361818354a4db08f4936528b8bfa10ec7544ee38cf6176c2088ee2a513091c01150a7a14e0a2a943c58b0baa1c4482552859c823c1a93dc7370c5a49ea941c74f22d112fe2b384bea50330b411190a7a14e026a93fc58b0c0e213c4238f2520f949f6029809ca09713bc208904b0c0949ee21d900717ea319a93cc6550e4d49de3568762a0673c7c2cb9032a4eb014c12b5273a1961c9c18f83c4a30f185c8c35271841a0d42937c7110a7149b62c9818f0e8a018c33a8288a4d70a3c1d952699f9a3c9c8ca4385870a153a1ebc3d707a62c9a467c8cf155549761fa8ed5100e16bc77a8f66a29345242ae925c9f133e241fb52678012002c07452658b36140c77b52638c2237b283fd07f098d3efe1fc8fbf06c5498617e83faa4bf0c0c1ac525d8bb63f9292dc739088238d292cc6111b6138a63088da497f70f4c0b18bfb1c523aea92bc5930e892d8e3088dd696231cd45974b0f96221c2c3848b0e96232c443888b62a4a7102c295857c9dc7161477152518632490a922c6170c3e1a32921c171025548de6d78db90a66348a030c43f00c1233e1e99236918f11fc23c87478c9210ca39fc5250bb61e2203dc8cf11a2008a03cc8c9118e008a000c079000201ea2a7c73f0a9e1d1a771cee30e8d239647288e70045415e2839056a48317842088edca293164c09d9148a28f176c8a35237879e2a8a919c20f24a137a61078de8843b09a410e47d585721f523f9c7130fe53d562f18f54a25b059c896522f8b263f2a766c5931d99393e2db8e4e9e370f6478d4c2d873630b2907c699241d43c62c98fe8a0ab164c82a50c58bb24312243c407090d0ebe32983aea12702b414d4efb871e3bea42dc3e921e1087e2c39092840b081410f40318062216a5f5c59517d545661a791589f4f165c7d3522d86060ed4915c28d05813d3e2f28f4ea44f16143db47cf8f9e07528cdc4dd09b6110c8cd4c15862608ac1148c149d5314a475444c589d210dc262521f8b9e393e0578e4ea43315e42b4868b0dc611fa90bc177012e20428a7c05508ca111a5d0cba106b51ede41585af0f6d35960dd85ff0eb217c42e74d3b890a4822483cddb199e12846ea49059a76241438489069a771c44385894498e316542f38f1898bf1024315861b0b32151478c81510e4d06560ca857c9863147c6b2485598be30c442a8d3b04ce31c287fc51902b90ee61dc85ce9f4b35a415f4e238b3e1024205868b1c453d5e3ac85ce926713fc0ae492f92661394277892e926724cc274892c82bb1024206815c9d8f17542728485229e43fa6b2c4090816024c6a2c59f08f1312e204840d0be23d5a61bccc319aa0aac65f4c3198be31f46a2825d1ac930b6111828a984725044988411129530561c1824704923a8c72b83c497f3088c1a94bf581ba124426c4bf38a0a3b1a5f5c5e70a892f9e05e80bf15190ebe2a08430875b0ebc2d783ac8ed300240aa47638ec6168c3b44bd186b619345d0c3510dea1c925c7cc131742301a2d9d217171d0ff6163820115ee313c2fd85ff0b66495c2d983fd17f22faa5c8c627053d0ff61a18b9107f915ce2578e8287fb17042df85730aea0f2492183fc97230d3c1638b9110ba489a5c8c5730b7e0d0c1a786fd0b6608ac10685c10bfe0f14913869917220074317925304920fba5c8c2c703210ff61c383fc8b67158c1638e730b662e441a48545069608045b28bd1189614cc61b4b91858e2e4411b803d00722faa5f1c009001603ca5dfc3df151d2ed61a183c49763084c10883c897533a143be4b9380a602625c7cb8f17252e861538be29737310c60982b517c52e463288655244d) (ReplayFast.packedGroup 6 0x14c139809e9a8335046a682631a6d47bea0b91ef05663382a0bc2b9056a331265bcd57196e47ba870c67121c15056350829ca82717542798608a18717dc2ea90c2a823048c0aa53b189ea4ec29b9c3d123e542a618e836d0046089414244c989da42a442593730991503e1db8e2ea81b0aec94f540b827e32c2a04c6991d71501e09c8f0ea7a342ac9e1cefd267d440e8818354a593176430352c58706188439b92c8a44b06d41e981d4a3ff075c0ea8551244942a641680f121511326304860b0b421322467c40107490f5e1eb88ce9c9f172c7275147837a4f42859c58127853ab639b90b28b07160c8a34eab8d464b121bbc377076e3aac75682a2982b083460a401f8bbe47fa007c01f001d3cd62c78f34a0fb164c83e444b82ce112a22bc58f08ad2076271881ca76b122c35252858bae4a14996472d868a1bd4396533989121d645d886c309fe4ce49da87750ca64eba9a1c0ad268513262a884c8a6e7169430444c981a64dcc26454058d8e12f2a01c12d10e9500627a91f8a7ff1b1c9fec5110975222e2d7888b100d4fee32a872ca7f30b0495a82bc996f0adc65b53f7807a08ea9fad15925ae1dd29f9c4011a814d468ab935104754fc6206840909794fbe655810319f54f9606c93e4a7db214426352698b1a49a299cc75d0daa4ce281bc82d01e2034c0eb81d50ab640da9f5c16303ad4ce62fe848909fe4ce439753e981a20bdc175526f8b1649ba9dec39f27794f9e334873aa7bb1a149ee53e587b2075a9f1c56907194f861118350a7bf0f647cd504da09a43ca9eec67f0c5d4f6e24680b4a7b31b1c25d848b258a0b02882c52b22094f5e36384baa7ab066c1445103a2060d429e9c08326093eee3618fbaa7a30c749215271842649c2726c0851c994f3e24484daa79b1b3c3ba526f8ba649ba9e5c4b90976150485153c982c646e29e3c74f0bae4cb49e2ce410ecd4f0e2e98534a78314bc2968328a77f122427f84baa77b025c72653bb8d1611da884c48922114be629485fd091213fc90292f89ee717f47b950d989da034c41680f10b5e16ac86c53b9884e15128e9d1d316e14ede7868b26a76b17f424484ff240a38c435f86b51e713dbe0968f6ea767122c14f50a981a642a42ad84caa1d719d487550f3836a43ca9d8c06b02214ebe2fe92051e714a5694a884aa3fb13b42ea8605109603c441691fca0a7414c25c52f9a4064be279cc62f1cae3ce2912c5a50c0947f624280d321b143ce06890f2a19f110443350998cfe11ea7a8c5f11ea13606274909923f9327e2a78e5d08b5097664f8d5f04ba36023a1c5d9219e489229cc7430a714eb624690bca75711042be53a98eee2d9a725ce4b1c394e9e4288604a74b103c09685369fcf058c7f346b987be2c92344c3df1fa1144e2f88513012a3c7420d871708f61a0c35c8688a7473c7c2a585971d054e862e9813b0e2249fa9cfc64f08654e76092939b807a056a9ccc08b1d450ebe01f83aea72717c49c9539785120a04343823aa72b04b478a503b8a8a40ec78f50cda19a20329a7c5f10d9e4d3a9c9c6c31c654e4676b8b3aa71f201c1fd5251828e49427adcf5b1e3d4e364038edb1f794e2e44283f4a7131c8475e53878dfe3af29c2c71721654e0e520813b14f14e06109821107813dde3908f76a6ff0f6478753798dd238ca98bc163262d42ee39a937921754df63a785dd11154dee36382c4a6f321dc3fb8fa182da0f847d053778c9e193478c53758e1640323fdc16d07c21fec70d537390621f440e8537190a63c447e64f038bca3c0a9b7d199069a3c729afd35f0f113c0e35693571ed61d9a280c5011e054db637f8548a6d7443c8994d8591023c5c99f4c378d4e30dc15882b71b094da621384b69c57058c71581d0a6cf1c2480553658a26106c25b4ec180b63b029b1c71b20d93cb62eb8f2ca6c310fc079535f890612ea934c5d724d14d762cf851308fd448e2c29122a483163c92050bb8b1e42ea9adc3f71fc2072a928c1bd24a142f685e84b6a6b33f841fa53578bc6030c0e553558bba1c2478353538a3212e2990d32107e939e60648e790d611fae3f587ab823e1eaa9a8c4250a951bf638d86fca69f122428084baa69b18e4110534b852a0f223d5c7ab0fd94d2617e83f6a68f3edc1fd5345817a072a7c8c1af1f214d0e02c80e8a6830e44129404388463a348e080429fb3138c7ec5087890a421c252533f8b164cb299ec12d1ec717747b1533b8cf6153a99cc56b0b9d4cde25485cea66b17747834f898e9e3e243b25333884a31c284cd099109d4cc62d28606a65f1ca42e485b92196109432684b4a65b175c30351438b16450a995c7110a9d4ca61ec925c9f5f3ebc44153278276210292ec70b07ea2024423907b24ba169476a507b8aa241ea990d3211da93b162a28ec51e3d4c961ec81d4a6473dac0e550db81a6121486d81caa643202497ac55125e94c7e1ec8faaa63b3f841fd531b835e3c6a98cc2cb07654c5e0d783d903a522562c2871111293e4e0d78f92a62b04dc506531382c604dc0d785e326233c4c8dc530f948204e44f5530d87e21df244ac1af112940e62729038910f162c44351618822458296ac39f25a945862c285db0a692e0e04b91d0963f2e0c8b08b1ea0371ce480d5189970a3cec5904e698b3e025c1cf822321622e841ad8e692311)) (q (ReplayFast.packedGroup 6 0x2dce1f88f4f140a39dc5bb8a6f10be52744d8884f1e4a213476d884b105a17642c9888d1fe644f478a81c92296156c22a8b450b5a2ccc7bf80cf01c6131c5b9531da63a071289ac18716f244d43bb8b76a26b3d3c5028f0114dd3e4609c9388831b059c0c64f4f94de079c4d88e7716ee3c6e42f8857101e3d7273bc1870eee2de20c3ca6f030e3c6c50241878bca061c58b8e77026e3b6c77a8fbd1ecd061e0c38b771f222ccc0b38f4f16ea16542f39135219b20247a541878ec20fc49518187162e2d147c890cd16653e463b083f11f222ddc5b5885f030e2b844268b451db63ffc5ba835708553e467c88ab903de26c49e48f91157205fc2f28edb1c923bd47b08b7528462d140dd83e90626527c570839129363b7c1c3880915f21cc442380bd1c42507c0e2549f85fe01a41fd8809108e3c949178189283e41ea78dc76107e23c6c55c81eb20062dda9e4c7c9100e213442f8b77279228140f581f5157226c40d790d6a7933e44a4d8ab89cef1ec443c870b1cee41ec502813723713b7e111831307220f141a987491dbd061e5ae8a6f030a061c7804e778e1639da0c3cb5d030e48361ea8b32830f28145ae8a6f16f22dac57083d9157218047bf8203022a038c5b98b5d07b22ae47bf80cf0f6a215c407884d1db6212c41685d907f60b5c906855b099a16b443881c9162e061c1c88c80a41b1ed44278f250b1a063c7a4911916ea0d5c58b4bf59ce615225b5cb5d1f4629ba1abc60116d6527c1ab4b6b90be213c792884d1db617648018873025a4f2478a8ab910b62d121abcb5d10be213c792858b0c022dac8dc812d06ae1c843be43578722152c741835706264dcc5a24b6b90be213476d85d90c02058c0c38ab91e2a2d1449ec85b0ef910ae537885f293a26c44278f25103e211c2ec858b128224f482a818f03122ccc2ad855d20f604b409b92570dfe2c5c33a94a11e3e152c2b28597081e3a0c5b58d811fda11645b98ae109c22fd41c88357241a4afc18a842aa9431804a4fc5ef0ef95276300818501ea080aa4dc3fb03de0bdc4d84e779cee07ac78d8ab89cef24ec49f8b771e36162c42f87f91572213442788570e9a1d2c0f38ef5108e203c4d887630a9e1d0493086330e6639da7b5cf6b10a5526617b92fea92f054475e4f1b8ec23e4450281af261a07d478d89b09f23058c7c88a6ea7132dd4096813727122c5aa4ac1672269470e02091c2a92701ac275810ca74f05e42be44cb886e13ac2654d3b89ca4e9c69d506d8eaa41b2a3fc2f128fd524609c8536a91f0bbc1fd548d8e12411a8b4d3570b5e45a2951c5e5026e4a8a832c3bd20c9522e09b948b038a1efc76d8f25100e062408483faa917041c08283fb1f6e0622a3ec8791102220c76d8ecb101e04dc0e2947d0311010e0a98042838f177c09c81c6a91313ac43154878bc602fc97d505ba0b604b40c454858bde173a41dc58f0e1220eaa41c08d03554cd67d8885e821f043c30445b18e9e149438485b111224cd286dc1af017e139c86d5481a1e63b4489950b5a1e613cc85a547f817a044a86bc3d921ad51f608183faa3173c948c547a78f4e2032797cf2f28b951ee0da8f2ca8f3172c2dd9364a12317c43679090a8ef19541e083451d114b6632a92d89a73084c107838284bb51dc69c826504b951de10a826b04b951d60158028a8e717b420d84b4a8e30f449784ff39fe6181a7e4cc151f913c0678087b4a8df04b475e546d842608441e54e5d9cba117240dc0af01d901ce40d879900e551ae0ba8e7ea28b45144d9446788ce015422351458e124512a34c0bf00d613c462d53a78baa4e9aa33c00d0651349e6938fa91bbd0cbe6a4832f1b9151960118ea32539518e36a90c6a8c306a40cc857c86e70dcc966545f852a008aa2ec74f24d5389e3a78e26a8b740b409683030dfe0d5a912d31924494146828862ea8b3017c12950cd8bae16348668f3ea8af1afc3174d818b1210dc6c054559d1a40eaa29c5e71d1a4b2a8e7c4e5239e430c42554518cce21ba24dc64908610dd624d845108290dce1b98374a89f1b1c25c5449835e1fea6e8c47528913566009800b0139351e15d8bde9a4b0ccc68d8d590662351a199c3331a4a0cbc699433386660cb46e84143823e050aa26c6ef0619512e06c816d03ad5126324868c9e9b16447a654478b3e3abc011808508f1306660c85cea10f0e3c1898f29070e19bc437507f8bc63af4638812d081e421c0e2407781b20f640ea91f520fd012e0258076a88b0d1c70a47278c8e1c9aa21c015003203b29fcc00b015a4fe27f5c58b1fd5510676d884d0c1116ce2d992cca87f3a5c11c864b08f947860d7858b0bb24782a1ec58b209150eea09810fa3c6043aa1ccedf1d7905060a181410bbe14d2a1bce4310a550d601c94338c9608e2a18c52f0a52056a820c5e1017e410489952d9869e4b62a17c1a5013150b605682a2a8573e0475e483f9f6604fc41f87c5038950a6027809b23df002c0764cb7a3de32daa13c4f119153e3e2cc8f8e8087165c021429987c6305418983c107060d441a98249048e3e04391871b053218ba60ac3e31829509635082a0a847179476d8ef510a6507c78354218f762224429902d283f04b49c351a98b3217b48d48f209c833874720902ca83b1a6434a83c6a837135c26d844301d150661a59298a82f) (q (ReplayFast.packedGroup 6 0x17cc2e88943081a14ac6b287610b16100c44b894b1282236424284e52542212c426884f105a209472488471e4a3ecc485885b122a1cd480690a50e8a1c0c461859f184624c425284a31fb2030c35745f38b1618042ff89431eae252c4a092a1109a213c7248f250be623647d9890b10b6494c48a8173214a230a7cac94b12b6236488988c29eaf10342958d6520053d0642b8e55901e3d2a711d01d1caa452a459c313071e440a44ec8b3113930fe2fd840d0a5617ac7ab4c37835e07525fdc0631b0124d60d78870925b16247ec882d29890c961e288e30649240e7a0884c91ff058c0d7910091e70f5478048e7803a005c471c0ed1efd23862ec8f94913704b437f8f6a8b632fec4aa889b0b62250c46c88e10ef2239c45d85d90366162c204936720164cfc45c86ff109a3b6c47181c9116e04b48d648e78f6a21342ec88ff11e6139447348ff8812103428c9353096e1a9c2f68ef51db606cc0e4813922da2512479c5d9109a3b6c7bd8ef507561024313801d1272240c3a7900b26ce214c37f8767126a04b42a486a70b2e24b43d988f308024ae41508c3711fd239e2ec884d1db606cc0e5884b0366239ca5f90c291cf10246198c3909421ba461f48e39dea3b6c2ec81b30e9e44cc8e78767094230ca470c8af11b2226c5fd85b11286238446185d90b1613b4302884d1c92102420694c711c61de44ad8f6120822404a02893491c717642c58605109a3b6c0d988e30be225044a580bf038d238e2ec94c70b1618144268e490756189c00e895b0be63d8448082a3233923862ec858b09da18144268edb08121de44ad900b2082214c37f812d0a9617b44a048a78ef2235244dc5b103e62fec4aa889b0b62250c4578e2311c2229c1ef88c4914f13b42c585d90c0a212c07890f30ef2229a470c4ed0b1623842ec8605109640dc47748e1a982162c81288c4914f237c47390b926ce238244dcbfb1286226c0da88a70b1647f445748a791a63d3c453489b91c6388c44d48e397f64cd471188e2a66b250c2c592a1109a3b6ca6888d89c4707a42d84bfb8ef616c22edc94b0e12256a2d8c5db1256250c2d88bfb11b230c62c5937297f71024008840b002e25542cd93bb0a36533428f84090816166c23c88c300c62feca6c45b191b206cc7118c31266a17dc4aa8777299250d44ad81b10b62252a99ac8d9115e23f417f9334a9ab088c1424f6b9ed640b2a0dc9b310be215c40794a891e3034c45745db9256250c4788931283623622d8c5db090a16c2a0dd4d529ae18ac1d586270eee1d7c2fd89410bd207bca0d54d7a9aa535c7c694d983de23baa6bc7770bc612140d985f7118650d44a585b112b55356a648941299222bc2f181b308123d543e08829290e308c5f5812d29a6230c3bb9434a9a701ac80454c988121034a6448f1a9a624c2459c8f11165534e495895511b216249b948cd830e2332a27c519289d42e62f68c5e886f138c2428437217153460d98f54a99f16642f78544a99b026423c54cb97d6456463854c98bd2145425b53bb8812102c2cd851b277523c6035806911e1531e0d985d91e6e3f1605e8fc4a097160482554c590964a82a61c32f1bbd53060da81b3118952fe3a7895a9f6f164c79f8fb722954df60d78f131f9944163ac9104a247448c384937d10f152f62cc8544a20b17fc0dd9104a91b162c096948ca947162ca4654358bce317a66ac599294532fe13f9434996b17142df857c855f32d465f82af19a952ee1e88b4c9e1f164c78754b98bde3c624d8c0c3017a26c267fc2d705d233fa753c6c11d4d52de326862e806718d422980328e5b195439651ef83c64b728eac27b28313f7600491ee9e4f059c8dc8f2723a93f0e7ee8fc2a96b00e404f51218502448414554b3a4a2008aa58c77915ed52be0b3806b0b22462c0c7506d88fe11ec20f8eae8e331c6483654ad8eee2c02a55c3a924360e2a226c1670e6a43c42269054a9530bdc7fe54a78e6e529618f8386a88b5114a094e43817e504c72181c4a94705442a454a18b1605b40689048a80f1dec57b4be787b2501a4bacbe712e943868e091569d333a648704ed1835e431476881d2a2fb14bc8be54459c863d5240ac815079535be37a94449a9736946b7825b1a9543de2ff83e50376173c87b83c6a10700dc8414f1182ce3ffc7888f48a93f35c41348d60a8970f84a25549d86de309aa03c1af0b0e501aa4dc58d22594be62c68fcb82ce3f2a7d0c5ed25f11ff67d087fd1e19506e00e8021038244129e4c505218d20ae0d7882aa7131884346520d89e6180a89ac13b24dd3e4603490089f0f26648e182329e9f178c86d4f0f835e058c7c34e77835e3c3a5b9d41b01dd0dd626c86d880e7011c015863d08a20dd407f8072882f166478c40338066105a122c0490cb609941224b6b8bda470a187c11f061d29a61ae8185074d26a601d90e48f03127408289a8885729a406089b286af18943684145823e1bbc1988144836329bc0c3c187140a0d5c0d88ab903ea4c6c4d8435783622ae498f8b76830f06c455c81af0b264dfc0d88185030e2de41f88f9103f906c61f8893b127e3d3c502859314de39dc5bb8b6b0bb2217c426949d1db60d5c4468ff3038a07245b9816102ca00940d8878086af0fc47a78a051cee2ddc5b58ae1226a29bc09b8139162e2dd421583572419) (ReplayFast.packedGroup 6 0xf149148f430d3e0844296852b0cda18bc11791dca08f14b429586610c9618ba820c2d117753d0e5dd82d117ed2f5e5eb84a117a51e7e7a186e30f3d314e1418897158519069a682210c82314a81bc02f005a2f22812c5290ad61584812479f8f3e2f3a812d39f261200ec23f479f9e860aa4053802d204a30ec62081070d22127c064879f0dc21e2c61e86330d61409636e8f429fb314b429590ee9f9b09cc6a84f9583c607f27b7c6110ef92fa61318be89eaf078c1f74e798d2239e27a1c2cd18893cbe01c827b285d3bf685793fd1d013b76288847e9d6304549564ead84fa50ca33ec5290a5e4e6a31cc4491d01097e31c825f0cf91a4e3308692877714b429483ba8cfb196c33e46938a5a14ac32286929d23011c07e80749c9f1dbc9494e458ac24aaa71cc5ed0975372e6da8cc50562361a5f6c2b3056e2fb26e3ce8325b23c626c1c30b1b95097612e8c8a9ae308bc1a94d6783622d726a5c017003a03a26a0cefd21e534de98d8a988f0311443c04d198bfa15ac26885ce99e702b40744cbd908e3c947f643bb8c8e1caa1dcc3bb077132b6012810500e932ae39b8eb0990b1c248b04c7589e6410247bc5f111ed23c62ee88f08be716042f94c6d8b26452a62fc0ad23dd30fe2ea920c8b0f161ca48494b8b2a514a4a2c5d5209500d63218034861f0cc4187494380c651d24a0c48f28c524e601c94168e4f1bc439348c98eb62322499c5c31c9d24c601c91d4925f02cc97e492385ee0bc457b491f90de187c75c490f82ce4a42486cd391d212416296927a800f101400349018bde4f2a47bc933267114e62c2853891e3161476e48e78bda4d42471c5931e8523462c68fcc9197025471c48c98e6e4e1235ec5ed26c910662f786bc806b00d420c48bb8506069414248b987be3cba45ac4f3287522c605f88a98bc23b6c77a8f55038a16bc0969438914f06bc9a248a58eb63ab2451c27d2831227e01e8349046522762f693b8913322646368d6104da35c244cc89904c2098c642489998ea09946d348979132225c6a04899a93e34da44bc25b04be369a311c6231b060b64679462385a60b4468c4605856e181416982d11959181665e82d91945180e6b38dc705ce33f22afc449088d148e3638519289e1bb4900811c80f33c5ca004077928601e446c852300ee217c42580f1125606bc075c0d9264901de03c807711b2148c0d780eb030e157c49188bb0c062f9c4a246039176164c2048beb025a4dfa2afc07701d63e5403c88d90bca148c0758187035e10245f58c71025a1bfc0e487bf108e3c9483e88c2830f073c0fe40eb92aa250c03c807711b2148c0e7862b003a186c00b94350e4a07d407581871246247c451870901a6184468b84e7299224720c3c1f5115e157c2f290db2992061a2afd4c901a624e427380bf0c2232aa291c8d900ee1dec291860312b62554973890b10be213476d84091c963df47de855f1295180e3bd807911b2250c301816d0c0a2554478943c8c0b07cc2914603912e01dc29189150bb70e74313862b003a188c30d83e31e5244ac1898c5f07821c9491985b186262fe414f455f8b323912291c94300f223643bd88c30806255219fc16d067d01de03b85230eee01dc03c89430abe1de487f8921123a162c24284e52542212c41680d9215a47822afc079035e1ddc03b89430ef2312c490891d1146162c8fe45238ef2232a03bc77700f2250c4aa858b11b206bc964884b01e201dc0d890ff21ae22ba03bc5d9035e121427280768807058c19fc0d9287901e62d8891900f223bc00e8017067e148c7bf433f91de0cfc201815f037630fc46184091f2a24545f58c710e6a3dba291c1ef01d9100e47785ff24a6165419f81bb187e3e5219fc8ef03d601e64aa88ef080607a42d88079123101ee39a81670abd01e600e801703da01e40768f7f00f601e40f689411192234203cc1ed003a005c47184a303da0f940dd80790812007400b80ed20c615a461185db067e3c6437f8f5711850cfe00880170136180420480210bda3d9449785231916180c75a833f0a91180e00b862304ae004404d8d4b224222722edc5d10b723d945da83450a91174678c834f0a890c961a183450a9505760aa854a80f307b403c407b8ef2176a03cc8b5112e0f940dd862b0042007400b807900f624143ac832480f7128c2cb8c2280f3226445a86ff112e162c4a184090022008400e801711ce01ec2cb8f1d0a923c6409685d102ba181442788471e4a180c711890d00f1180e2c5914b113d057627684e5114901ee45a894300f6138427684e5136622940ae8709115101ee45a80110042007400b860300f61c244534603912e239c44c88b50f6a213c79286031366429444f46038f6a213c79288470bb2239c3bc88b1121e180c878905511ee19d40318401185a240445bc0bd199d22c638490a51221226645a8899116222e4384893091631bfc20485971e3a152445888b7025a390a45ac89712863f6445885d911693f660f688e71eaf236476c8914921b390c4864c2388120044010815525ce1522464c58b0be6387442788e7108e407446448d1921e3b644684941916217644a188b583da226427688e7116a1cd48a149318ef222ea44bc5b1123117ce09c9046880723bc2d889190c02100c3be84a38bde4412201c403220a400a201c6010efa))))) (q (q (q (ReplayFast.packedGroup 6 0x369e2b7856d070d361613a8f309ae700e41194d4d88020a2a6a3c10901fa4fba69ec61520bd34a699f8bbb109931461a58998988b04b49474c3d8ce2354261dc0e51c7930d63ac8c2f8be24f32615c58b20192ffe30c823897ef2b2c54289df1e1e2ba25f7c5ef1c652fb60ba8e4c97d3369c1338d4c97cb0f3c79e821d07e92f660248bd78cb640ba5eac59f20312f4e363944f0a324dec1608e811d5638e2410c5e526211f0e05f87c3104241d47aa4bd185ee0f547df490f9e4a243c0968c6c979b3a641c44bcb9fde4d125e4c39f06a91ae614f90f9053a06fc2e743d787ae1ae41ed83e115491ae635c8a9a85730abc15882b91a792f161cf9482977f06d41e9938a9777179481f4bb798e23c2c75e4bb3a68e063a5d7c0ad01d92eb60f180f2973f0f6455a4b998be212ea5cbc5ed1ee52e362f6901495bf1764a2081c495b71c8c78f4a6987b60f7c54849fb83661794991902c91f316548d248f580124202436c1371f210e161c2902c90d709241c548619dde238242cc13f026e27ea421c00b20c120660bb88179d320e32409c67107191e7e3cf94c28fb3035490447d5887a51823d6c58b0e16361480647ab9a824cfa3cfc19d1a4904ee09d8a5a8f1704ec3888d28860b0c141c646ef8c92191c78c46af8bb2476a32fc00d013919662c683cf23e519066c382df85be36da31fc11f005a1eaca2645c78e163d9c448888f1d96211c83e452b8b2a3b12236c5991d8910b602c919e882b17943a485b91db63bd40e48ffb0ec90dde6b182e71b6d0dae15e915d16010c161cc837284a3201c1fb421d8ffe20120a2cd731b5a096c13182611aa637bc64380391d59009e0138144843713f480a4071860a3722023cbbf15e901161c981aa8067078c08c81fe806300c4019879f180a0844296852b0ad615b40228699008e086c10e837700e219cca5b835a843b14b42948e4f06b1086e617803305ae3112103c35b0ede2f42064c1070fa501c6296852f076e0dac19440478dca01160228031008e032401982c5040e310410e821b093e1284038421d958614a4324821b092e1a2c216421b8faa1a3c6224207988201140238031058a0cac81b80c904361f643c580330f3e30142e3832b0c7e14a46228c3d17761a3c128821d0faa30d42248497085a185c75c4143834a0282064c03117c1011e15980310f3e30145f682a500662fbca04804680630324019879f180a15ac2b6803102860a94103863c828700c4022879f180a2b0c15d8c410f3e3014022803115860aec2da80c900660cac2e28c21067a0d2c3ba8bcf1892311460e8c3d0dde047c105868f0c7600b42948659082a1c2447a88610f5a1fbc0a1944d080229a220ac8f90d5d00c620a8229008a00cc3cf8c05042214ac297846d015a008c02785c30a5216d477e803088db00cc23682710c822ffc1688bc48c830b4c16c8bb28c7b0adc620446d98560b645db4415819200cc3cf8c050ad615b4349867304e23082103c6510d2608dc4248672819316d410385c308da12f402280330a52032413f8bdf054a31045e78c45186a18f4128802d094221ac56f88170a66105462484491806199c1698bf68193081c2368045006600c2038c6eb18a100c66208b97179e311461a82b70206009431e84a104a221ac43688170f2a1e7401880c9019a001409c8070840f01143cf8c050422170c296852b0b6a1a6434982bb1a8e1a049ee86e71ce612dc5cb8c351876114424e8ada808b00cc3cf8c050ad615b402282071026081c32086e510b1081e320825b17c21904131820700662f3c6108c41188a30f419e834b0d1e197c2368c1d189230d4377863b0a66101442188190061204e34986e50ce519060228bf684a31a3c25086b0808f0b645d74045808a011c3338be104d230f2023c04504b200cc3cf8c051aa20944320804706de0ddc1a846418c820b5c5f7464184ce0b5c5cf404797ca099c5cc40458c823f345cb8b8d0f3e30143208693008a0964136802d188231246108c3d067a51442368c1d177630d4105811f014a011c20285330efe204c0184b8d86963082236c5c30a5216d48578e8108da12ea349c2110a5a14ac34c86510c5d1906333864104da30f2320cb970f3e301401c852b0a5e08440298023015a2eec01985c785b23112022c0330f3e3014108832b0a5614bc5ec80450c82199c5ea826d171a00e40298023015a171a320c32b0f3e3014022803317b209647e68b8d04da2f54a2885c785b22eb2022c259042214b42958529206e2f24159826904ce2f545c694510cce48045d68bd3014a03e432182210fae1e740648bd70d323f3a019c79f180a01140198bcd0d262eb4108852d0a560b445e5866d0b8e3a9c16240338f3e301402286410065216612d8be88d2701143cf8c050c83417431cc6dd058900ce8208639008a40dc3cf8c05054a1a7c108832b0a5a14ac6108be117ee0b1433686930c5e3f6461e86410c9e0d6462487d7186a0db440c803304a209dc5cb46398f3e30148208c2117ee171e3368e6f10b2004c9a040458f3e301434f8211208e308419e834b0b8e3d0c60e8c49179e30f45fb8263208200b4108869f208e30f429585290a5e02b482e9229045a0eac011830f008a013c3f68b9710321e5c081803300ea18e461a4f4384e252722e3cc21067a1e7c60285c70b8a) (ReplayFast.packedGroup 6 0x24d458187250a022c1c5c24725941a2e1c32c8b75170a1ed44268a0b0a0224d40f689b315fa2ce461f87b5109e3c9442390f120aa19d40318c2d15c914063a189350e4a14043a1893514121c960bf8f7f07ca4454189838f210e4e0477c8bf90e6e1c9430d9060926b283449a8b850f6a212c0788abb201e2ce249acb850f6a213476d893515761d0c1f183131e060e3c7bc8b850f6a212c078858d02c6412406792e111fe2df2781c5c90b960f12505cef51db645a23a1c7430ef22e1a4f9c1b326ad1d0e53c8b850ec21d0c50589f28e872d2c5c2865916ea454c63a89b31e0607b43a14f03941a0e3c3a781b30bc21ed4781884b109a1ffc7a08afc856b376c15a8d488cb31dec24b865917092c7e33a8744963717943b34a7587fe36b2504ca75141205643948b1f163604dc6994bbf851a4a6a32cc22114f1087610e926a844308847a88659177e079ca0d4f519ea22d925dfc2211ea22efa840c5b90b9212da5dfc5d9177e2d9283ac80729512efe5df8aba9ea3088432c8f511366176442f884b109a1ffc76d8f3715fa1de459b8b870ff24b8c1ce8f409a83350442f4f5183e619626c0c06b1b013d0677a8edb0e9e214c3b28c4503661ef41da4f3783664d123a1c74316713cce42f8b4987be18fe425884d0ffe3b6c77a863e966f1d3c5c346598cb208845ba8b49166d33be31d874f0366517471383b3289a0a4c8974b378c02454c59b91f316c92d2650687b5109a3b6c42587ff01e2282c1c781b321ce2aec3bc8b870e9e402c42991330dfe04b45a48afd017a2c0a5a4c6c720bd2cde1e88b648f7b0a3459b465984421ef432c8b389657517410e94708cb3283432c8b648f7b08842ec86010f7a26cc8a986071096213c3fb88471e4a2ce4506816725f20f6c39a8ae506ce10049364a0b963a1abc50647bd967218048a981ed0e871764303884b01e242ac55d450194162832110ca791696140411087430f79221635a94568f7b2d9455d81e71e3626ca3a1c2210a022dd40d785d916ca0f6442f88851f36212c57280f121ae30dc4d980cf01224472318d44f1d2e4dea26fc5af0f790c2626f80768443140411081e915750886595839707c634e40bb835d16920cac1898efb24a23ca46d383c1070e398c338873703e626cc3bc88b30bb604b40a68949128e162c0688743287a02ec05e80b702d205ac57e8785052a0a5c3eb87ed004618bc18480590c6208bc1108cee96931de40f98b491365363e05e810e96932e1c42f92e301a2213c97a943c966f3bd494d8766965707a455d8f4716712bc6068943c93d31444977450194f22d2c28086010efa140450689e90c022dd45788f7f10b6080c06780e316552b363da884d1db617645668b1d0b5a3cca595cf5109062d94566c7b510ae203c425882d163a2df47d5911907f6156c5664af18a0228343da884b01e22d9498b8aba959b0b5c26645018a022d2a523c84d259114063bc8a0d13d22dd41f1850102fe3dfc0f68a0b062644ac1c791151df20f041c18297210e1cdc05680590b6203b439286530c9a38c2505cb1d25462e1a280c9e9141a2dd43da884b01e2282c55d904f071e0f8c1898f79019e23fc0688b7d0a0226ca505ca0d0ef21ed44268edb126b2e1c55d8935163927a679b89e9141a282c5ba8b37148e1ed442b880f16560fec17782f315e227b45664b37966e29dc52d858d1e824cb259bc8f316c9282e59c8a79141a282c3da884f108e163459b84010e6a2d2259bc7b5109e3c9457292f9160707b44d94a0b941a1ed442580f1201e2aea4f6c22326f527a679b89e9147629dc3d68a4693d327a479b8d8f166e4a8c58149e99e6e27a450587ad13d93cde5ba8a79141a2ce45a585f10d8646fc7194d8f8f6a213c792949b16392d2676c90f10dfe43aa583c159141a2ce453c8b1d1b1e526c3d88f251db6213c0e28f37020e348a529c0bd038927ce5a48a5313e64a8c5835061a22a0f8c1898da71cc63bec79481bb02fe3dfc1e2867110de395c7e4864d2571417e9168354a0970f4431f50479e82217a7eac74f17c92f560498bd48c7f06cc71385e5205a214c8998fd50c7d371e81f8dc6a0830dfc1c08e98a07f3a0c2e85037a38242726e3d1c11b8e4a649d14d198bd23dca40dc05b0ad6173c68c881aa03f457415e8ac29fe71b5c8674ea5912e226401c92b490b3143408e413b90b204ec4df4d8d89de47e26a7cc271d4a219a15cc58d1fe50abe15c8d8d055e0ab46a750198b320684a2a4ffb8de21cea7ecc61927113f3e024865b2301366e2b285670ce533d66cd82d919e93efe3ac83c8834710340d14f918816103426b80769e87368466782b71bb53a7618c8e9c9e7b102c20680770a1a372a77ec7592829372e26b8db9a0ba43e426c4d9da27208da153cd491b160a9c6d041a38816068c03b4c13a52e2afa39fc5f70e7d301e6dc8ce5055236725d3cc13180e0aa45d342ab9b960aac77e82a919c13bf66cc82ab856e0aac6604ecb8a525212762c3db1675068e28684d8832b068ca18819498330054004815a978f39c4849829b23ba2f1c0588c189d5b1664737c5ef0ab24384a5c4e4f8bde152a690c2a91a41363e09f93149b1305dc0d58567070d347668e8d8f06623622726d0e11e3138f68a8868c9c7319c48a888969bdf002c8ec4c0d856e3032150d01f0541)) (q (ReplayFast.packedGroup 6 0x204e40a87391025497e09685950a2a179c0078c230bf614a437f90d5255e15049978bbb289e201c35c8e87079a0fd2743d35307820c7c442499b8b2a14542f3800f184617ec2948beb1d7a14ac44e842521aa4abc39b899518ce475471a8e8700b604724cac1bf091a3ce240bc5e70b2a17ec2948ebd0a56227439b86f518ce205a4c5c82f178501c64ca898b00e2266a022c177008939568068e5511050946a1083d304a227ec07880f9186d48360d9874f241a50823d3c7a704a1495e4bf8ed7132d48ce8168aaaa45b4ca44c652258bce165491248a9817e0bdc1fd88a9100d4896a4a88091e7d483607887ff04a20f4c91251fda846201c7af51f9908e44f4a0f854ea19b179c2ca9495219947ce8cc8f1d104304b437f8bba8b8f1c2c2e381370b5e2eec410887920f547be391842118e147863919332a3b70c6481a51d982a6227240cc529233211b437a8818a3ab14a48cc889d088e4b1a856d0ad100d3f7e7ef9492a28f05248a351cf8dfe51bc0e4425187a6508c12851bf9a32110c75145178a2e179c29484891a32142c9b48ea2a37b0c4c77c50ad8bca3b6c77a90ad287146b6361919d8a22462e88294729cfb146473e46a58daa0a5c35251858bfa1ce49d546b38e721aca882c48d2332106c2888149288d2f0e2429104860f0c4c38f850d0e32093485f8bc323363fcc2dd86d5060d460679d877c843b06cc10e92f08613102c2068308860b05dc1828386a2f71aec7bb4be5826e2f928bbcf8d169d205672b88150c5d45b64eb8137153145a68b489b29d6f1bfc75b5169a88a08828a1c0770a1a3e42897c51927ad44162718862a203053c44e4ed1878245dc1e34a47a18a3b4476d8551148d3f564ce89971faa2632436cb4f14222de45748b230366178c4365075a84641d283fd4430d913b8605f907e903b3b6c77a8ee11ea916465bc8b711702178c05f806b0b22207287fc40f25f543be03191d097cb0f3c5f2938d07e9390ea098e43288a43bc426812d0b5e103c77a936d0ec943be05f9413288a21342d688251c3141463578b229f130f447c44f5b9cae4142304c4e50c1245ea20ac5290b5a120c20a85ce90a316ec0d68f5a8c13214430450db808211ea867c4d900ed38de2ac8e369137466444d8f1ca18717b478e91a51d2a1b2285ac0770bfe083c0bc8e98a15b04b40e24fe18bd22cda59cd4ad16723f849a445b1872216c2855c39125ed2ef62dd85cd17791cbe39783529ae30c4c78483832566369c14b86712465093614b82950c5e008c39c824c8e3f1c7c6b8509d8e7221ba5c1c59f170541ce0968ff0857f0a5c15f5061829a08b41a84fd789de3f5a2c1c58316dd3fc604893049fdf0f541e88b26935b030c4d64fdb8b6a170c25e480190024e3a7e3c3d5132d3ede15f83b716f93e2e17b82ef130d3d4659d823f15cd3d06278806d149d1f0e3e18fda9e473fbc78a4f0580c644c276fd2cd1ac133be1ec83d515452f5e98d8aaa978b12e425d841d20e52df61118bf90e5f3f1c1a844fd89fa1cba5b6c57d0ce251625a5d18b21492ce652994ac900304fc4004b1d8a2e12e257ec18118ce3a8c9a54ae584920a0a400c7131775070e76d880103850dee30a868706f521160a68bc48f2321143c84acd8bd2086a41bc5df1e9220dc2c342e199f20b846c3437786ee33e20e1cef503852836338886e90e304b49824853827e46123f7cff122951e9e07887ff263230da183c71926021acc71941c39c4e516c429410b941a30fc0858f931575042e50681c3187e0c1c085850104061e9c5c28b391efe216c06780e315991e9e4798b848aaf088c92f41c3987e0c1c08585010ef9042e3bb83ab03de26cc17b824302162dd45c383fb100e3bd476d80bf0bc60bdc0dd8a0b038a2ce457e813707d23dfc58e80cf1dbe1e9c572410b875607bc4d9824305ee06ec2f4851503860f345c38b390bca0fec7bf8807019e3b6c77a810a838707bc4d98b8705ee0fe44038ef51db614542f483ab048606ec2f28b3907d23dfc067810b83861d9c08586a7202a2df20e1c5af0e9221c47828b1c8217202c3d287bd16da17dc2f288071dea14542f485930b8e1d9c58e86a70626042c031806915ca0e447bc90d28217202c3d288091e4a201c0c781890216155c0e1935e84870bdc2c983d502ce1cd4a5783f917a24bfc40288090fee211c792836724ae452c7e582430c6a1fbc1874b378a2a4f5a183c307187d1ef603584eb02210c1e5068bd7060e3c045c243078eee2f5c5c3830707ea179440288070ffe282c57e8b4b03662cdc3de83b297af0f445a54307970e1794183835d07ea201440387ff1db63bd45a58b37205a3e2c78a8bd70ecd30fe2808b648fdf46f43f74bd7825e33ba3d3c06907f61e9c08549498d8e1bb24a3c6110dd9171e2f281370b8d0c1e59c894712922d2c1838b86876306cc0e543078e6a059c2f281b30e9e3cfc1e78fb7076220144038809026a04bc18387f70ffe3b6c77a88471e4a0d9c1d99133205a1d9c87890550092029c383869117ad2c1e40d857c916b1a9c79146a5891e1a923a1c5d50b1642d2280c50114f119661368fe88a0314040f48abb0cb22dd42808743035e07cc45a4b0387c60c4c4598a098e6e0e1a49ac59f01264c0a45ad44513651d0e3bd8b848a031dec53c87790a011c9605f88b48a03) (ReplayFast.packedGroup 6 0x2014403882d082a218a01ac1bb0bce16542fd82f701aa0fec4028807105a2eec20a812d23325224501400f806a003c0388a1104f207bc01a800f07e201c45088595164626e45a78d67013204dc43681b30bc61bfca699009050e43bc5b8407180e20de42e38b091f1a2a621bcc9eb0e162cdc0f0c9f507a6275a038c1ef00e2171c5849075131901c60f783f113ea359c4f58961017e1c2c4fd400f806a003c03881e104f30fc45918ac12626359a038c00f006a07bc03886ff18e209e40f0428787e22c8c4dc8d671702522c7704279881e0fc459189b91ace522c2f182f70f8507860078a1080e307bc007807081330fc459189b91ace04dca3e907d017e477a038ca110b262c8c4dc813728fa0bdc83d8fb8801f003c03886ff0e163af4096809924d501c60078b3700e2171c04cc3d9153101c60078b3700bf0f644eb400f8bce078447c803503de017c09680990e1601c41e686c918e209e42108595234e146c0dd81ef0bce16540078c230ed2250478193ae84f30264385805f006a07bc13c83e91efe0a1c84187690a120fc46b38b1528d22632143c0990e1627aa038c3f100e23b6c0e28d67017e263213cc5950bce017c0f08c71006a3c2c37786151d0607bc84180990e1623d409683f1074a095c1438acb05e60fec40488471e4a27ac2c9914b1fda44a44c841e18dfe026602f812d177621e440383fb0f6241f40f782f712c101c640383f480bf06ec0f780350bce3af429586ff0eb61bd402f83cd0789017e1fa85e507e2201c76d8ef50eca359c2d78f5512c2171c4c64035806a017c0388a1122ee2b02038c05f006a01c409681e10e1627ac5848a990b264dc2038c05f006a3af437f81e1166e0f648b6405f806a179c0f7805f025a01c404c8f1d210609e41e19263190e0de44dc4099806a017c09680710dfe02641e1c3d1169d026604c83f484f314541e693d9167226e204cc809108e3c9483e8a1080e3165401a81ef00be04b4038809902fe210c1f885150bce003c611852903c21bfc38591a711f24ccc0db907f1ee6496c1e183a9088e0e3413c82710536457457744478aee1cdc83542798d8e16542f391a702fe145471a838d218609e21e1cf79070e41a439b875e83c33dac5dd88790f6241f44fa4099879a0782038c05f11ea210c09681ef07e200d42ca85e7001e308c1d291b516c60f0c45a8071079a02621e1c59507e20e945b188f5108604b42f381e1079a3f5404cc37919023a3404c908302f221f4345841b17e61da21bcc109020a4c720f0c3f5100e508c5dd870b1611017e01a85150bce16540078c230bf614a45f58ebd0a5622748cc932f0dea1bc481a81e102fe38d402f81dd06f2173c3f48eab27b252b44738d3e80bf05fc1c6805f1d32008c072887c86f3165444e8beb0a2a179c2fd8529079a07742e787e91d564f644738d3f07ea201ca118af483c33af42f3852b0dea1bc428a932f21aa1bfc8cc8595113a2fac0f783f1006a0e945b181e100e2458c27c8883101e0fec08081091a02421464041e187e20e940f08fef1ba507865b181ef0a520f340f081e303ba0fd471a8d011a32201c8a79423190203fc4ce40358a2a125c300853107e2205c0fc80f506f211248cc841b1e3a46dc1d492d91bae375401a8d4886f30fc440b81f90786165461185e7001e145c500899b06f2111c2f385950bf614a48d388f9114a4ccc0de817b1025111e42185e70b2a003c61190d5255e1504a27829f1d0d0de647a884303f2165461185e7001e145c2fd8529208203cc1bc8c71234e23e44529333007e06f40bd88151eb608ec30f829f06d50de628a85e70b2a17ec29490d5255e15049978447289e0de414f83c90b9612da500c817078622d41ec8ac0902f0fc42ca8c230bce003c28b81ef102e466492f8a00902f07bc1f885951846179c007851714020fa440b8f7e940306ec0f783c307e2165461185e7001e145c28a91b5140242d483f88f8a16b4cbc1e24a01879a22d61fa8b231422063459e44f99c421d042c78a0087870fc42ca8c230bce003c28b84970c0214c445a84492332106c78e90b503f203d48db83a925b235245b18dd5006b13e41e18034a16b0fc42ca8c230bce003c28b88b5233207bc85a925f87d21da47bf50b587e2165461185e7001e145c45a926d2331145e7d085cd0376145c0fc48b5916a497c85a926d825a06ec0f791b5075614542f385fb0a5249b41e6907f11f24abc2a0932f079612e436386b8a4db17941fa88071db63bd47de8f67131a2c1412189eaa16b497c45a91b507e20e942ca85e7001e308c2fd852917d63af444e9035084a435495792cf132a42d40bc80231c6a1b6402d8d6b1bba0b9c680525f916a497c0968cef24d717941fa8b37100e1c2c76d81c9035e2a6292fc8b51d7a1bfc6778b3787ea2014403880901e22eec423907b21c645b245ac5e70b2a003c61188b503de06ec1f48f7f1f42205e40b8769908641fc3b480ec902f179c2fd8beb1d7a205c21290d5255e265245ac5e70b2a003c61183f103f222d428b85cd1f4122d61f881f90bca16542f3800f184617ec294899b1086497c8d388f9114a4ccc00a81bd02f603cc40983cd208220547ad861f0e72454414f8e35079219ac3a483f5100e22d44a348158a2a1b1c318937b166e047465f848b04f61bb431786690711))) (q (q (ReplayFast.packedGroup 6 0x161419c83f7017a201c5478e490d8e414a399c7090b0a395219cd35b11160fda003c00f0d92003c19c80070bbe1614384911313ea4d544fd8891017a02fc41e89e3068f06c429a85150d8e416219cc339001e0fa40dd8347000f255c50882f70272177c2c28fb907f615740b08165100e20248508edb1c923c947f1870d038a10940c48453000d0d1e2ef83330e12444c4f58313068e3bd43b2874907890ce600783390e66284459e8f11169d1cce8899141224627d2364c9d722262b0219cc00f07560ce4508824316790ce62c28709222645044f783d52931003e007810b067207d44d94339a636003c19c810a8667003c1998895021607d44d9931b06671ddc19981eb001e2aec2ef8fb31eda20e42d7888f1ece2b0219cc1eb15750cce007810b0b0a177c09f87110fea0ce418187770656056439483328d7b262c3e646aba6b20722354cff722f518ae89b83c68c3b0c0c78146138c5e1ce4583400f8eee003a2d8c3f51cbe38822c8d0831295161e035806d13bd145e1c88fc88a0f0e4460a42518c56094227ccf912335138e1a292a8889b045462f44258bbe161a20ac50114b50f4e2cc9100878714144a043798b7a24ca19bd1c521510c462c9844c8617164c711429987220a62182c39b25010a1e1f1908684a3141c482407b8b2601ea0f0c4e3107502ee2f288a680bf1ce422340359d5e11fa007c035001e07ac56081f5263626e201ac00f03d607d401a805f133a48344bf405f801e07ac01a805f0bce3e3c37f80bb04a22f5a05dd0751555017e00781eb006a07d41859075026100d600781eb03ea00d402f80bb07a625fa05dc5e71f1e1bfc189839306ba0614298834706560eac2f28edb1dea2eec3b285af039602ec3f58dc880bf003c0f581f50262017c7ae4131a45a25fa02fc809108e201c77a87f11db6003c01a817706ba0eac2f281eb286a179c2ca85fb0a520fc469b88b10e163d9c0d88bbb0ec6153c2d7874b0e9a04b409886a70c6619d49a286b117d63af4236919910d2109430e90d5255e1bd437893bf0f72265418291d51d320c441e6946b27a60cdc92e8c6b150900d600781eb03ea179c02f8f8f02a21bfc92b82870e6a3b5c1ea82f71e964bfc403858f116200d455a405f801e07d40f59257050e34dc39a8ed70e160f5417b8f4b25fe201c2c78bbb11622ad40968035a33206c2007c05f006a28445a7800f1f1a2b02007c1ef006a017c5a78a11244a2cf44dc81b3001e0f0c1fa82f7100e202476d8f251eaa2de40f08ae9072236820f0c5e70b2a150c8e9912880bf00d402f81e11f262b020f0c03503c22cf40f789b900be0eac12141e1806a07bc4dc895b00be003c2f3859507e23dfc04c872315b6478463881531ace103c21080bf16e21644842806b09e2142462d405f942200d601a805f03c247f4185c3d3155507860f781e107f63d7c13cc2f71339078640388092846211c792899d116206c40f086ff1d7a3c740969175168507865dd907b025a3d348cc8b4280bf00d402f89f513ae07840d9874f0f4e508202fc03503de27d483a8960806b003c1f8803500be07e430885e70b2a0fc48668287062610541bc8d6704f20f349c086130a2e13e47848c71114a0a5c14a85b1247e150c5cf8421061618ba309ca0b100e523a28bc3d9151d13e638d8723079a4e0418985e70b2a3c2414b82950c5e0c2c5cf8543247e0e4426fc24907050c2e2ca85fb0a524f7421e84772036108c63342798756179419583f504f2201c40488ed11d23b6c77a8a0b108e2a3c18586ff1d7a04b47de81c50ece127c35382c506922d8a185c5e50ec61d9471086ab0d5216bc3a587330c26072c3c1849f0616373a20ac8ef07a70f6413c4379a3c216548ec90cd050e179c2fd852906f20f349c084df0e3610541e985c9247e150c35e8b9e89bf0f349c091e10b2a47642f385fb0a523c744528b9f07a6150c91f4415879a4e048f0859523b20c4c2f385fb0a521c6c1e9923f0a862e7ca3c83c487a70c4c1c883830492091c7518f5a86f3478418983ab0bca179c2ca85fb0a520fd413c8807101223ac76d8ef51e4a0de4a1c87650ece04b437f86a7237222944288e7d02be3d6ca158739213d0de61fa880923f23c9442388071db609e447488ed0656179c2ca874b0e9a3ef40968ebd23321bfc55a907b0a8619e433b8ebb150a184c22a83910f06360a143caa319de09e202fc1ef001e00d402f83f11ace179c2ca82871efe22a445780990c2e4ddc3918c710842195c4d58543130a0e4497b8eb9055e261a143c2871152265a1a3c2f7271d0a1e2f38595292a20243df83f51f8e02fc45881c510f204b49c3901c80bf003c8f094c900be02660dd85e70b2a17ec294831302fe0fa49c0881300e31d6c9b1405f83de53240dd800f006a0eac2f2805f079a3f1c0388f8b07f60a1c4038099017a137a143c24315e501c628a803507560fc436393810a2e090c59a80711662466478e9473068e3c0a02fc1ef299206ec01a85e70b2a0fc41fa8807101252544cb89130a2e2cd403891f3166100d601a89d700be09e60d785e507ea3b5440388090aa2157476d8847239e1d0201ac1ef006a0fc46b389611162201c7ae89608133498405e90ac806b07bca6481bb07e2258445f8517140e00d437f8f1d140601c627585e70b2a17ec17b80d507f6) (ReplayFast.packedGroup 6 0xc0c105830d06aa1fb437f87870f0a10140a041118746217c42b880f08320f6497893df15861aac3d381310f720e4c42580f1035e074c0af90d701d604441f89251062641843ac8ae311fa23ec18389848d570e8c42f8857101e10649ef884b01e2387c567441988320f4435944198832044455581310f720e7c1d1885f10ae203c088800707e21aac0bb831311de23ac3a98a8f25e20f3479492b3048e21147518ba88ea71ee409883a310be21342ec858b25da208a359cfab074510661d181111f462a12098c3a31f560f6409883a30b1604449b98aaa8593089c16241318d6604c40888a98826304c435583a31f560f3442f8857101e0fec4268e491f661d6408887b91f460b2417782f711de2aec5428a8f12fe16648a388c907323fc46c58419029e0a5414b890c8263044454c83a310be215c40783fb109a39247d98fab02221aac76d87b915822aec7be85991f460bdc7de923f20e604c2359d31f07451aae1d1885f10ae203c0888cef07e918ce13a86ec8b432ee46a743f3967644fc3fd43a3800e1ee41d187a70c660fcc2d08b85112a2c8435582ef25da2bfa355c0070c660e8c4db87b907e6024400383d9035e1f3c06780d9023a14345bf45a18746001c4db87b90f4e168431983f3073216647f8812d1b420bbc57f800707b206bc1fa86ab100a178c07881b101d64d3c5bf43f3800e2b9c00389b7035e0f6417987cf07e603644028b7f01e2074c2a887c70cea19ec5ea8b6e8b431684319c00702222afa2d0c00727210e8e088800726362afa1afc6c51c650c3e03b80e30345047e0a38315206904463dc8111061e047a19cc1b903c90c3e0f3885f10ae203c152880a855f0f44595416f817a26b208fc1110f72001c08f94bb169a4bc410e88070b463b6c79b8800823f047c0b781e7073e001c45b89b682df079c0038b21023e06ec4aa8951054a05cc2ff89b7017a20fc5c285290b3205bc7bf875307321d6446485ef1cde173c40d90f90afa1acc157416f800e2c844db80bd107e2e142cc8529023e09640dd82ef054a17fc89f8b3b07aa0fcc40388091db6211c0e2812d02de1d642f785cf1e3e43e437f907b17a20c0c7df416f800e254c4a786331711047e0f383a3000e0eac1f889b7127a02f400382ef07f6201c76d81c5100a1fdc4a9894f07e244fc59d8f5107aa05bc1af91811f6a047c5c283390bbe04f41878bcb22361fb21d1c1e7000e2b9c59082170fea2e142cc852905de0a942ff83f1136e02f41d187531cde32ca1d1cf5107463b7a1bed0e5058904461be81110f723c6c61881e713390df608887b90b423c6c1f481e71efe217c42685d90b1605cc4c3837d131a216c189839310460e1c84e838286fb079c1f48f7f0376217c42b880f109a39240b985ff000e3eac7d983fb1f4626cc16789850a5216641cc930d0eb217bc1e28d6b10360df2411c3930626392485593e116fa1bfc096815117762e1a405cf8b07f51f0e37582888f4b17b47c7465b844622ea309c19d27a9168608887b910be215c40783fb1e960bdc0f3899682231ee432d87c30c26001c57f8b4d2976001c088832b0726462440085df03660bdc9ad86c5000e02fc0d885f1277e2dfc06a8dd303c63402088c00716420fd440088071db6001c0d98f6d170a17bc362895512a23d540d883d3235a2dbc08893bf16fd044617b880b0f4a202440f8805105a001c0d98f6d170a166406a845d09d6522457381110b42018c4388f228f871ee432d86130f85206600593ac8f870d743dc8007169a2e243e194a91003079c4db461383760fa4400875928da3a140f38f7f02e617fc0038aff12aa26dc59082f7078a0f1c1fd831f052e201c7248fb3170a14a42cc85ef0832184a400c0070ea60fa47bf8173062649441c98aff12a2255495983871e521ce443780591e122114a2f475387d2079c0dd85ff000e26dc5908b8905ee1c2c40085e507f62e1440385290b323bd440e8bbb0eca06c409687490bda3c847b991a90e6e20623a6c75305260eca3a5c5e51ed1196e3dc81e70f7220e40038b3b000e0f546d682f7136d18ce2f28809108e201c77a88050fee1c2c7b393750ec6153c3a6874b0b1e3ed4319865b104520ee7908e829073001c4db82f71b42078c0d2881799f231dc07b8cc4902b146436186ec8f73001c3dc8a0f0483217c42b880f291d05be120816e8f731ee44f147eb8d8a2fba3dcc7b907e2001c0c347b98fd61ee461889f490271b8c08e47b98fd61e9c4eb875903762ec400383f10f720fa47bf88c3078a080c06f80db1f460c748af917113bd1fae0038a0e8f87201440387ff1db63bd49aa904a82df05bc1b347b9a08e27ba3d3c00726191b263d689ce8667025c71d400f8bbe0cca003c777000e1b2400781f51371003e3d386c9001e2f9c50847a7800e1b244dc81ef15811e0e85884788d931b2400783d9035e1c2499046c9801e444c00386c903d607d44bf46c9800e003c4b081ef0d911cce730900c800f4c6c003434787aa2d2a199c13906650ce639a876886673b9c2ae90a0800f001c19981eb15810cce003800f0e12177c2c281eb06662aac91989fb112202f405f883d068e2a3a199c5df0e120bdc19981b1103a4e3a199c5850e1207ac17b833315321ccc5518313072605dc28a8339079a0e1c39887699f5e1d0219cc7090bbe)) (q (ReplayFast.packedGroup 6 0x3dac4fd812d017e11b475e8beb16ba1bc437a841b0d8e086c5e6430d800e2da40fa89a7244e2d9438581770b3a17944958927035e034c6b38f4f017e20747aa8b610f9221e43e087c524b6142441488930eca16ac1868b5704f21a142108bf281a714a40bb859d1256249c2fd851507a6034c92d9203088e395c8df857c861b07d44d38b690e16163c27884a5081e2fac0cd80d1216e437c0e840d392561b1c493851507a6462c5ab859d0a5207d44d38b690e1605dc2fd81cf16c2034c27580ef19f6345c86a92af0db234544a382d30e4e3a6467840d7835e001c5b489ff165e035c38581f51622269c70d80070f921f2c5dd88b1108e04b45ae87412332163c5ab42bf857e1de400393a9057d01be186898100de267a186c06b00d22b5215fc2bf0ef60c3459043359cae18aa186c18d057e1dec183c5c717110afe149818c855f1cdc18f8ef88527001c58985c716d10a3e72e933a84f31414223928a848316640bb846d1e3e1cdc37a838684631dec10ec0071625063610e818d141e07a455f421d831a08060038b6681af001c58880d6831b1dec00781eb02c3001c5594131800e269a06bc0b920e22c4a05cc00716c9003e4ff800781ae3e4c003885f10ae203c0078230800f001c0078abe80cf36841598d48801f003c033885f10ae203ca4780b881d71ce443540b9817204c406b859326e62bd205cc241000e0fc449e813101ae23cc5794067801e0cac06b8185000e03ac0c694bb07ea201440388090ffe3b6c792821d06ba08040d98161051e3ffc4f982af129e254c0d885a30ea23ef41d6810b17120ec40978135061a1c8478e80b90fda2dbc3c2816500ce3aea10ec0072976001c06b83f510123c9442388071db620140c68185040205847ff89f3167606c42d385a902163b3c1888b6e8403001c5a640eb800e0fc40dd893d031a0bbc1fd8007227e080440288090fee3c943d38b3b0eb204c406b818502ce42941ea810b06c63b2c18190f90791003e00780eb05260afc10e817f04f10afe06b911902be09e2075c00f01d60a4e42f8857101e08c609883fb05de2a3a075c85f10ae203c09880eb291e2bba10ec85f10ae203c1fd82ef0262035c4798aea81d706ec2ff885f10ae203c42687f11db6213c2ec813101ae061488c93a11f5604dc1fd815f02160f3415c913d038a0794031867501d61e9c3ac8ecb21f20f2c1818335042a3134142836d051503ae06b8137037617fc098818507e20e9407587591d9643e41e58303066a08547508c4c831b04c40038afe82c30f4410e400f800e2afc06b8185000e0584085800f0e222c820b0c18d02c21e9c3ac83e9037604c42ff8ecb21f20f1a105cfa70b2e406c354413187e2001c06b818503fa08c406b859326e61e9c10586c504620afc7fa885f10ae203c42785d902621c6442d817f01ae061448c891705264bb456987b31f362d0c1e6851f03ca036c160922905461bb430f86a10cea45ec7f1810a8527035c0c2800707e2080a118c7a70262082c42d800729761e9c36280d7030a001c5a681b307ea201440387ff1db63ffc0858f770e9248ac1d9420b8f4e04c40bf80d7030a001c1f8820b046209e606b859326e609e406b8f01079a217c42b880f07f6213476d884b105a17645849119026e0b5c16a855b039206b42d681e5099a038c5a3427990be215c40783fb186209e2118c3f1000e035c0c281310f4e082c0b0c0072976035c0c283f5100a201c40487ff1db6211c7928b4d1642253c4a981b31ffe04dc7bd91b920fa042c89e8189038a3ef42f1816102ca1bfc3878705004a0ecc5bb829105263c74817867716dd082e362817f0eb20fa40dd8f7f27020f141e38203063e0c7400d8297061e046406f915f0046089411883a90c5e1ce4a55838b1bd21bb2098c0d70262164c9b98007167604c406b8593000e0fc439a8be502ce3cfc1e7880510121fdc4238f2506ce3fa482a823d04ca19d41058063030a0e941448ac6857f035c0c286ff0e4217cc08541d38e421faa098c7a703a60afc0988b270eb204c406b885f109a392442785d9030a001c1f886c51eee042c89281391fc610940af82b90cea103c2298063060e0f3467790631662080c08c847a860f217c42b880f1f3a3e6c17b89971662459456742bf8f4e074c0038b3b000e2d343ac80d702ce061400386c504863ddc0858139214a003c1a388370f621bfc17989b7081e392461a8ae722ca160c5bb420b8b2606141f881671e960f5440288090b621fbc3fb890f0dfe04b41b18557074d074e06b81850f4e063442f8f0111e6213c7f78b05108e3c949d0813720fa042c37f87ea831b035c0038b3b1e960f540c68b2082d3089c1bd413187aa035c42f884f1e4a41540318593108e3fa433a81670e6a212c3fb818507e20d9c487823d29aa0e9a075c0eb02622cf406b92a3160904c682380eb800e2e2406b80070b8e2c8206bc3a310be212c078841907b230dc06781af10ae203c97880eb0f72035c3d3813102d2024442c8afa82d30e8c0d7885f109603c41ec813110ae203c97890d7130d05061898b7c82634bb40984111857e18ba06bc4190746217c42580f107b230dc06b81af03a605ac0b48857101e4f7c70f8131065621347248edb0ffe17642c587b90d560e4c0888ad307623c547fe802d025a0b2c1d983ad0ea2) (q (ReplayFast.packedGroup 6 0x28147878ab8927b0bd456c49338336515248ec12d2351245e0da8a4c915f0e448de44fd8bba22ba10dc21b0dba13f247dc0071476497447d4913828e490a482d14f0f7523f62fd8beb1296119475448cd919a247247dcaaf000e287a47cc979000e258a3c5ca41139205643c548f3835e2a92477cced1942040c6e248ed947e1e2c4e345df82c606bc2ef81391e263d22475ced327d523a639a901291cf4ca44b348bf9da64f922c1c0070b0509e62108278916f12347f048b58dba3e42458cdbb198e041463c48af8bc22dd2454ca7f114f4ca4520489d800e29fa44ac1051949105608584149127177488f42439116090c448c0071495222e00389c89113164c0b18bb290f313c45334871800e25ca436c8630cf621ae0038a6690cb001c51b45878b0e2b72431c007145d216633d8b56906f058c2c690488f9f1f3c41b48518c2a187c36848458d320aec3288d9c9073052c43942ad855a315a41bcdfd1916114c6fa42ad98e60ab46314833906e20cc41c483f8552337241ec40b081a433a41bc837195120e667c80fb1b61208e34c882310b920de662810119b920ce08380f91a1520a65f08c1105662e92411c7590d7100c60188c10903b32c466d853319c91aae3558c77198a04146d842e18de249e2165c2cb05c11a163428da08cef19dc6a18c7704d636ca3e2c1e326851d2e3a587c518ed206e30a8617182e094a359d41900820d2c96c86b2902f0a9414f46a98d52205a405c5cf077202c471747c58f8a36c2400c09f0feb014473f470580921c123f9ce970e4242ba3f8c2350466185c89c47158b721c523f6c5bb21810f3e35683ce8fd71e1c76147cf8f9e37dc22a8c888f9f113c2288c8c8f8f16546e347c581fe33e23e0c09703f51efe4e4806b14cd1eee0d381970af91ee6009800b013d1ec67418b8d1d011d4e3d882f705e62592355c7530d551ec651482f512d90fce1f98a5e853b0a9414e47a782c61fca3c3c5ff274d1e160bc81e48ea704240818cdc8ea31984325868c86eb48a434f8eab06e91d2e6a38c8b02023172387c0391725033663383888197010425e40038196000c0664705804a01d2018c03117491ace63f94cf07511aae62b810719151aa63548c5701f23172354c0fd020632a2342cdd904da3202165ccf5059a0b2c68746778cee318c1368d548cef09a41338c8c8c57112421740c588a603122d8c059175d031601586371d22219491a4005804a1e743cb8005018916b61399248800b001465645a98f3620ca2d3c965137601ac51545578aae29341ed8a448b4729842c1c3d114a9155e1e883d514851546350942c899b3b145a644a592be27dc03689d888db11b406880d9134511b64bc80d51559111e537841114cd101634c8eab1d920a8a1f9c70908290c1e7558e9a846302f406189ae81a71a843af40bb84620c1c06982a50176101496b818510860fca20cc15528224ada202c293017606140ac85ef10861064069430781a602ec1498137080a348c09b8185060e042a20cc2a5055632dc9fa8759284910161528d23080a34c43b78e4f0ab232c41598d1a880b0adc6584307860e34c43b787111a650c1e15b940a852702ec1498b2101760a4c18343f3832245721e7c0c319c10a4e3bd8292875b266471b82328743302c5b643578c320d5a1a3c5990a010afe2cc855921c2105a0c6c007017a030c4d040bb81a6063405d8a0f000e2d9c3bc8b2117121c2c2f2895512a2001c5b381af01a60a940f98f6d136e140405e934513f61eec3df87c5169a20b4423889324ee1d8c3b28b770d4e16ac3a485ed06762dbc2c7933b201a2b9c59d83a107c609040cd82be86770f4c8ce42bf87a617b42948b2117121c2c4aa89510b1e4cec8068ae716764e5c1238ea301a23dcca448b7e81771dec00389ff0eee001c0d78b1303ea269c7b68b650bce02f4495892716d21c2c05d87c511261d8c93b86a716ba0f4c28a93bf19ba462c5b084eb16ad08c61188b2081af1de45c440d3857e034c06b8aff15de3c3ca5640d781ae0cec3bd8b2086770afc06980d70ef604dc0b181af039e171c7f391b9068e2e2428087b10bde3b6c3f881c90bc62ddc36782c5042a0cec37f8e3318250e1627191a6868f164c73b430d87c203444cb40d781a60afc0038b67162604dc0b181af000e171c8dc8b690f5e1ec42f580f11db607242f18b5d0d9e086c47f8b6081a7034c06b8afe84031de458041d188020c3206bc0d7057e034c0e88501112a2c820e8c0d701a60afc0e88a0f16422d343bc8b890e96222407881f321e626da0e8c0d7057e034c100877903e60d1c1f18177072e2c845c4870b12aa25440d789b701a20d9c57380eb070a1f2443c81d10aa2157439e8675075a16ec7b2831f07630cd475382c8875b05dc07591470b32090481b819b0c260a2c123822707473a8c0118e5725390e165908b890e1617945dd881d025a2ddc2f6824086cf0bd46d04347835e2cec1f083f315ce0e84186c3ff1ba508060698a0e81af0804069c777057e1dec10e800715ee035c00389ff000e24ac4938b690e16489c5b2830d07322b641a38b5d0d8e14541e980d323162d045ab867b07090d1e00381f5134e1c2c2ce85e51e9e20745b088790a9e4cec33a8b57034a44c2186c00716d207d44d3922716ca179c294870b02ee16742fd830d1682) (ReplayFast.packedGroup 6 0x4d4105c007168104d61b484390d8a05fc02685ff000e044c3da884f026a18ec08589271256082c5ab8cbd0cb34ae456c463b8f6a21347248edb0366001c2f98139084a1bfc2079091057318ec6b3413586d2044c21c86c502fe01342ff85d9000e0c3c0e3810b1eee1d5c7d2820d0446082c09a41c78f6a21347248edb109e1b140d985d9000e17cc09c81c7084a1bfc20782c52122088c6b38ad9093a410c2508b571fc60ae428f826d1b8518ee7ba89a68c3b513c20d8bd28b0f001c5b4437d9d060df221cc4390376001c02685ff090e044c3da884b0fee400c3ac8553021614a42f78f7710463efc1e38303079a2cbc0b38b1106c5154e3da884f1e4a001c8528b2e890f0fa4833443986d2044c02680070f6a2d044268edb000e2bdc4f9874d0e4217bc6b386c30eea50541554369809a400a09acad90f662d5a089c00713fe01363bc8113009a04d42438a10826b0da4089839b009a0f9c0bf8d3901d604f44ad813486d31de4089804d06d210e4243cb3d073628fa21ccb010bb244540f68b4f1372443c79b4369809a284209ec3171411044e3bc804d142207b42ec8ae9137201a417a87b302260ae45b88b79025a04e409e424f8c2e08bc3608fa4827b466428041139c2e478c03240b79ce60c92026c04d07ca4e040dd8113027a0e6c0f687b5109a215c72487a9049e3d8451f8501016e05f448a899700c627b459984f3017e043406780d520c62cd42b4857925c216dc2488e8d0f0902de089804d07ca04f41cd87b5109a39247b08501049e088c427884703da16344578f0921563bec7bf8f29062602dc39886ff0b62484c008873d0cea2fcc853424f87ca0e6c3da884d1c9207b49c081bb222a3d8451f850115e624544cb8a0b05b62ccc7d08b34827b01341f289bb049e044c2ec933f109a213c42b88251c92211c79287a91ec214040f6836921e2415409e867500c626142c38ecf0b2e2b84185913109e602fc2078e3f15c50da67928acf197a265c59882f5225201a4096806523322cca104c4011b4104f682a806321e219d42008898822701341f2813d073607b499f884b109a215c3fb87a91186258405b914113de082421c8a0509e6282c05f89e302fa018c0868113019e035416882d520c6281c0af857925c218741b4443987ca07b44b088c3270206ec7d08a0705b627b44f142db81aa13b42ec80bd05e2043a104c761000e105416d94a30b5e04b44b3820913c50b6e99f884d1dea001c44984148413088c1bd8ba0827b01341f289bb049e27bc4ef823f03da258417a84011ac104be05f84f30b161c9432c810c816f0e6c02683e527021d84003911521560a6415786ff082a500c459404d880204f405b804d025e28fc593412f816e04f402687b5109a39241f3817f1a7203ac0978f610a022464104871b026908261118353062e04d675392b8825f04d409e804d15ea02f41788cc4809b01340974165909a4cfa09ac13d025e07b44ce412f83da290a05bc13d03da291c02687b5109a213c42b8e49108e3c943d48ad305ea01a49178cbd1ec2019483d8b430a0247245a2406589e6293a026c58d0bb217d40d9874f18ea4a143da816b26d61bfc425884d025a04d409780bd016e0d543ff84071dea0c0c3b38e27076a18ec10486910d6221a43bf82dd02ca019416d804d0aa610e4243878e948f2674521c7b5109a3bd442587ff0b1a17640d9874f02d64dac8168767025a1bfc1aa8303076a0ac45218986827b07b44b0933f109621343ff8ef5027a27d4521c58b0bb2402c0b58c45148504f64fa933f109a3b6c2c585d90e9e31d479b813c948706cc3a78767177e0ed251fc7b50b1a1cd476c86ff145528ee37f812d06b528ae427884721d643c23c7c5e50f1d257e2eb895e92671664499421b8bd2086a50fc48d27650f4e20683d28f8f179c3e34a01854a248a062c26d01891a963ae86a48e1f09cc38749fb9e763ab2126c211049927dea0a8bc693cf4fc45e2407f80fe40aa1e9c3d32209273e1328fce832b00dc0ca46098baa18224e0c2591d4914ae2f3852a8e3317949a2420b8a521c6410549bb82fe0a1c7bf417d87ca088c8908ea102f9093e5dc824f02fb05f4831414d8b3e05324d7c9a709e62d723a6c9f30e99009e8dc90551c3a009a4d6ca23027227524d5c6c70a321fb2490c8d3000e24823fccb2d000e29220b0c16114491e962eb895f0ff21ab43d28aa89347001c52a499b87be02a24cac967132d264636c86ec8673424c19c829a92f32ac40038a208bbb16ec7b84291913a2da20b5d437265904f64f1897915f104ce0978290815306cc3a785f5148e4b24942884b109a18fc07887ff0bba04f409990e30766389c054944d02d63f4a470c581249d1f76108911710f91d3611081b311c1149e3ee888285230f6c425884f0fee1ffc4238f250e9a0ecc148852693172ff4376498980d6416a293d0f120aa2f644744407880e149c3c745dd8a4a17743c449798ff21e9637f87090f4a14024b3c5e51f8a4cfa45cc06b09ea416a0dac1b51172439a4b1d3d11691257e9e2933e92af4acc78c4953a67e282c4264951a67e402c27a806b109e207c792905a929f2c344c489e718aa2c2a4a5c61522b505361c98177029a023c0d5478f8e9e06cc3c745a79296169c03689c0831b063457b494b830a01a42d34941962e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x392441280f50b16003c0b985d916822d940dd804b16c223dc5ae89af017e04bc067906303a60e7c5c180b916ae2bdc208904328fe38640968063090642c497041d380ca01340038b41001e012c5b081bb11ee04bc0678b5d10b6217c42b87a915b2074c17a8b570b3e0ec2097c04d000e03d44d7812f06d24bb456c404b81aa13b4003804d00ca2d0442d8b111252249442f88570f522134412884b105a003c0c2812f09961bfc381870d27262d7405f94870c1240e45e1810d1d8e104c347865d0f22012a265c85f109e211c2c58740825f013400380651682216c597885f10ae1ea442788470b16403409786ff27262d72105c065009a082a0e3c1c70886394a214c6cd20f210a222fc3e9270102e636280b886d317640038af71246363a0c6c5ef000e0da41af818c87a74f7477b43b189e614143928a4f019e018c7cf86e11ded0da62cc8547297204b4207907685b705cc1f482b987260c4c09e91028443176472141d389ea001c5978ad9099608fc5ae910909fe309c6bb40b984463eda032c1b3009a176400382b9017201940e988a110be5114426891b1db64e548cc41d380ca02e4026800f023e154c0d994451acd047e28885ed08360f4c25b410f809a400a032c04d000e249c03282b9009a001c1b48b1280cb047c2a98221001e02e42cf82b9009a05cc00381d316ba04b49de80bf000e217c42b87a9109e211c2c585d9165e2b6417a810f1fd201945b086751e090886003804d0aa6176442f884d1db63cdc57b8e4905b6162c05c8497044214443628fbb0e2a103c84a8c2e823f0b6c2c5800f0172167c15c81b3009a05cc2ec80070726047c0a689a710be213442b8edb1c921ea479b8af70762359c2798f75025a4ef40228063127a293a1d8c5d9092e144462582210762004c5f693a5288d0ec6362851118963bac5cc410f89da0bd406a810e85b70ae40d9804d22d24d9c2c340b9801e0ec4003804d0bb2217c4268edb109e211c16d858b01722c44589916b1e2a161c0968f530a8d0b6e003804d0aa6176442f884d1db63cdc57b884f103e211c00783b10b3206cc22f84f505b645ac78a9445025a161c2f786c50a8e151437f840f1e6a16ac9df9455260a2b5a2d5c12d15b22d845fd930488bf001c0268b5687630ae416d836990be213472481b31f6645a216dc04d043a02e605c804d0572003c2cc8f3b02a21764003845f16220ec437f8cd51e423a0c098835b06d213d416d43b1809a0ec222fc00f02a216641c9845f0dfe3354790903088bf01340078f3b0763402c2c340b9809a02e42a98007009a17644708607109a3b6c79b8af7109e207c00781b3076221ec0968b57128a117c37f92d515b10ec6003804d07622d722a9c007009a0ae44d344cb85ea3d021d8c04d000e238424b822126ce0ec424484ff0b0e10e63618b988763013415c80070bb24d9c303884f103e213476d89a70b0e3cdc3618af716ae2d8422e865886d3001c5ab42db873e3fac33d8ad88573079c00741d3809a001c0e981b3000e0ae20e9cedb109a269ca098b5c827f4d9c591404d83d2003e0268601001e080a026c779009901ae113862e809b04fc3da884f1e4a213476d858d009a0da40dd83e500d6074c591895912b604dc8968a5322522cf45808ae902fe0e5407582af05b50c2e9c083b085b70cd40c48687044e449a0e9c06b001e26e2035c13f254610e41b4813f0f6a213c7928847109a3924412804d0bb23d8428082db162e254c05f8aef00d62c148e392f920aa2c5456580630b2e474418590ff163101ae27980bf1212242c1f281bb0f6a215c3d4817f1efe033c392810d05ea018c0358acb162a100434580eb1a9a0abc0e942db827e1ed44268e49009a0da421c8f610a02242448583e50376213c0078fa116320b6c2768aef0aa6132c76c8b048997213c485890903763e8458c84ed0aa61b1c7bf84cb24e6195416244cb9632035442b87a9109620b478e8b15285201ac9d884cb05ae32622a9c5ed1e4a207c37f8f1d13122c5221cc13f001e0134951898c86d304fc026836920a22d3a1b4c13f001e01341b492a30f6a213477a8edb0b1a1764584911118ea05ac79b902d0a022c5c0968aef0dfe17b444d854b0d8e4efc58a840f1b022c621b4c99d0d5e26320e3c529172d04fe3bc81c7027e28443d689ee827f071c09f81bb001e3dfc06789611422214c42f8f7d0e161404425884d0b5e16ac3a48bbb0a5220b4a22812d140a17b48cc8f731406522450341d3844e0cd209fc9f50ef2071c8b58a10826b392c2804113827e17647778f14801f044c0f6804d001e16343da884f1e4a04d2089c1ed009a17fc2ec8007001e1ed4425884d105a392408981bb1efe033c071821d026e074c3ac8b61223244d493f855b16ca1bfc81c8ecb16ba120c78e920916ad074e00392a316d1044e00781ed009a044a007c1ed001d071e02689ea826b001c589912d165d044e0038b130d5e2d02026c43906d2013409a81d30216044c42d8552826b10e40268007026a071c4f88b250b1a1ed40b387351db2212c4278ef10dfe1fdc4238f25025a43c482a867500c618ec18183651f3208f4a6a8ad08c770d649798354838f0134300820306d210e4026813502261b141f581c702161c842f78f770c3a2ef43ab8fa5274604b4160855103ca057c4464135809a) (ReplayFast.packedGroup 6 0x1a9c425884d025a1ffc76d9133008e00b41ce8355060607cc1da82b120be25d2016c6010b1605ac99f884d1db644cc01685f50bb2212c203812d20161c0438386ff0e9e257c007810f0942126424f878f187230cc20081fb0a3e40c2087c1b3001e23744e981331539011e054874f12be4cfc4268edb226606cc42587ff20161bfc2c5816b025a197c18183b50562389c1c786a7001e417c02340a9821e029e05481850226029c1d88531001e04bc99f916b27a229a431f412f87620614298835d1e6502a60548113014e003c10540a986ba044c2c5916b07be02a2089c3b1025e16640358b4503e6044a097c0a70cb1044e110899c814f029c0898185076214c44b1933e8227044c05381af0bb2162c99f884b01e207cc2d7812e8227029c0c2832b035e01ac1ae81f3026a055ca2288ad1156044a0abc35d030a0cac49d893f022504d61d880a702a21664022806303e601ac5a2933f10ae1ea44ce84f3017e425a089c58b1335029e05383df03a1029e00780a713ea055c7e840a7826a217c4268a0b109603c40078601071e044c69c82dd13ea3f448278403008e033c184824f03f614344338ff309b615e424780a68807100c5a342dd871e34e44fa891915ea23fc5a386dd049e1b5436b862f1f4a0c5c11192c4826b01ac5a240a7827a18ba035c2dd169e0b74053806b076217b409a81af10be3df44b3884b21b22bd45a386c7277d04d616e813516110b7622b80a6841745ac9e88a690415029e0078aab001e2b0416e80a707610b7609a806b076217b4007889b22d62a4c4a889cc826b04d45a782dd08af350403542dd8b0e04d609a83b10bda3e3c37f806b0bb2115c80582dd00d604d41d8885f109e207c22b858b0b3217b40a88545081e011403184e909ea11642ad8af089d304d41d881510bda3e3c37f919920162d0a22bc3b102a217b42cc8545081e46647c786ff001e402c553885f09ea213442784571db619ec2a98a8113da2a2a09ac13500d50b762c585ae80d70b7403581f313390b761d8806b0b32162c2f981f31371029e2cc858b0be501ae053806b021e26747e8885f109603c482783b1079a17b430e82e905ba0b544fb8d86814f27d4035c65d0f6a212c07890e70b0e19743da884b01e2439c1d8858b0cba05ac09685ed20161bfc3a7895f0d4e4efc2fa87b51096226c4278f25108e1abc24b800f014e0c0c344868f08020d540358a91152a146418884e918491a3e549840106a91a261818a990cbf0e3c1aa465d9422162c1d885310cba258c964465d801e275a053c58b02d606cc2ec885f109a3b6c0e5802d10961ffc80587070e9e257c1da80a7056239e232cc9f525462c222f9c16b1d6e4a122d5c2b71b6114de3448a108a2f240c3da43b18ef202e200ac0150cbd055e8aa8b2680cb1404429806481731404725806582ae2c8c2808065017216042ec85aa817302e40abc5010b0201940ab83b1001e176456084ed8c0e212c0788f0d16790ec60ab83b1073a13b418983e302ee176c09e9103025a0f8c7848065001e0c4c781912b0a0216042ec860710ea213437f8e4906a6145c29b8845081e12f456081af10f62de20abc5d90a0201940ab85810b5717cc3034157876213b428085810bb2181c427884702ae16ac384900c8b57003c55141578b02181c4268e49073a0c4c1f181d3258a055a276c659169e16ac276465980ca14042c085d90c0e13b42f9c84f108e1c24068907b209116be303884b01e24eda2d5c5010b021764826806489db13b42c3c00f158113b627685008aa7003c38c85af0f4913b6007936715550ec603281358c02003c92a40658ef204d40328501228a3bb4032898d026b04d43bc850100ca07cc98794a3164502e60078a9880cb140403280b9076213b40d78e1d109603c409f839d07c605dc09e8779116604b4a5189b889db02e4007897e82af4cf445940b980ca07cc05c87790a0238744278f25109a392442580f1035e17640ab84cb02723d846368b3c8997386c4f7415787c6055a209c51f1f0902e63bc81f30a02003c20983e30171104e280800f0bb2055c05cc0b90e1217cc4eb41578a0216041898efb071e3ca47318da70c0e213472481d30e5e4b1445991e9007a094c0ab817b0ce10ec6300800f03f50da64228fcd1c660d3c02241d3871e0c4c39783e31e120504283801d1721063627d89348173003c05c413f9c36265a032c0650a0226743bc8b4f03e638744268e491ec227d2089c3cd1fa227d2087c00f155501963bc80650a02044c09f40658ef2019428081f303a61c244dc40658ef20194280832b07be0632032c7790a02003c03281f3021d01960078e1d109a3bd49aa806513a9082e7e889e483a739044dc418d8366160487e80a99fa2284445e88c1015104be70d898e821f4d9c4be40b9935a27547788aa080d7003c4bb86af12b901960d9886080973a9c352806a801f001c007804d0096082c03281e70376166429481730bfe24ac493810f1f42162c42f87591d962d744d7884d109e123c0c688470dfe1c7438b900d0c5e461459740658aa6082c0dd800f0096166402685ff000e249c0878b6110be17bc3ac8ecb09da212c4268483105a20943ec8b57023e2d7405f9487081e15140968ade8097012c026800716ca392c589404b800e0134032810f0aa6217c42b87a9109a)) (q (ReplayFast.packedGroup 6 0x2b9a1b3c06b061a2b9c4c294a115090c360358a2e850f28845118a1522d62862104c1af0b0d01ae3bd806a826b0f949c08e57066a0c6c8c7406b8d5e01ac0268401026a3682035c20900d6304c53a813585ea26da035c401026a0f8c0fd8209073a05dc35780bb058e176c6b8806b0d820b12104c13503f61004104836712fd0826357885f109e211c1d8859902ee08242c5802d07c6100469c895b1372034417a904919ee15741438ff916e10826357802d07c610041d880a70412217c427884703a2162c17a82d5131a187482441358d5e04d40168401061904d63578401026a0c3689f8b3b0d2251244bd82f507fe368a09ac6af03f60ffc1d8840110be162c4278847061a04d417a8996826b16642948fe9026a19d460d8b9525990c361ff885f109e211c2c583b10b3214a42008c0f259a04d4551858b09d20c3209acfe9201a19d437f8135112d1abe200836712e50f4e20083e3073a029c189806b0e5e1402143c40107c60e7414380ef27f214141e192dd07a51a4696f8abe8d1f00b42d744578e6a115a344ca2f005a2b9a32fc02d169904d612781348cbb28bc05c8ae68cb31cd43fd463f957a0ec4511463989124b82032cac1157e0194512461d8e1641ea2f9c02d017516ce8b58a408b5f292c1ed8a54807f00fc1be45a186924e8a2c3c5931c55154e25782c4821b01a4086453d94961eb4520453793ae2a8c8bf8a9889db44fca248b3a89d31764088848e8997275c2e38a988933460c5084469983616ca186c85f109e211c42580f10bb2162c24784690aba50f418690e288d3162c3a0870b08d1123e27689b888d326343fe8b0488b34cfc53f420b806e106209ac599041604d222bc23f06c90cb66a9832d1b990dee53e8a4b0f5a29fa184c00f0612163400785d90c0e213c4238309026e4464778855d11c62a82184c6c913a9082e74b92d92532151400692071ec904d62cc8e97082e15247b2814f17fe3852099c02d041604fc0998601001e00b40fd8135027e0ec41bd8309080e0b1420392bf27021b04372927327320a2a203d381044e089427182e121962bf41c34309a702229418483b50589100e145868705650ed63728ae51d4d0c264529381044e089418488432822319c07583348613089c452830902bd0dee0d180cf106e230a184c6c70576468c9d142b3a7021bac37086e50d023e4431783351cae0a5c8024135805a082c09f82b3026706bc09981350a2e0b8e1f08b04856700b409f82b305c64b641da42e391ea180400781fb27020ec445282e306f618e48a182c50dd23a9c20191ed061240a441b44038e72210c2cb843d08ee14f401f91a725750b8e74b803d02aa106418e85b912ad0ace016813f05660b8c1dac39d23620b121cec31f25890b8e300800f03f64e042ec8d27114a0dec4f59195106e212c06780f1034618e41718ff31d4e47da1bdc6e505890ace016813f056649e427192c485673a5c300800f03f618c40d783b10a9222949d185670ad215fc2cb85b723460e2c9968297241e24e442580f105660b748fb82e30a2e0c2634289de85c727ac47f8b1885bb1b8c90e9211248d0ace3258de884170f341f18135835e04d20b2cedb02c9057e9c082c1058a0a5414b82250c5e319c075413f835e00b41d8810f0222072c0f9933f109603c40af9023027e259c10541cb873a05449388599062644ac2ed804506a22b6c14c8bdc82bf06bc4ca8af28223043c1ce83b102a200b40e5815f02210ac61db82bc82bf07cc99f884f108e212c07883b102a24b5437f81af027e034483d943c82230ec4016810f02a20e740e581f3035e057c1e6933f109603c408881d482bf0ec4016810f02a20e740e585290b3207cc127871b0e464cfc42580f1201e0b1c966933f109e211c42580f10dfe057c0cb925305622b3c71c88970e76300c23487ba8563018c99f88570f520b1c9389251045a51dc14a82970576008c317946b22a219a437684e1132e2b3c17a90fa82bf162c0d7800f216206ac0af943d21c6033c60088990cea1bac370873d09ba45348768b34849f49440a885991f1e33541ad83550b721024116812f17da05aa0e5c3e306264f84053411386b6044c1aa411181a204fa087c111021e04ce0d781328223100408781110c02003c0d78f2d0bb246544268edb106e033c0fd820b02ae018c0e5420b87c22bca0e5cda103960acc15482b71a92362c6ed911d241d0446007860103f6043c01685d90222018c0ab4111906e033c0d181af1e5a0f349c09269025a04442ec9195109603c441b81af1e5a23fc1f082e305aa2cd42d08d608223088c61693e106f61b94340831b022105ae9c0946482af16340b1878d232904d67968133a786132a097c34310761522089c34317e9043e007860103f600b499f884d07620e3c1f1831307063c249c080a91e7a0a64424881b046e3f0c410835081530f8c1c79381014e0a648a186dd2571029e1898383014e005c97240a79e120a5c14a831300e201ac1a8835302a6052c391890c80d73c2414a8e63270208b41178c671ae1011e1c783e306263c0c7849381225614648978f3d096e0a647399212805b00b42c380a703e6011c016806b16f21d0c4dc40a7808e00b429b4047969e00b601680a9014e003c8b58a98805b02a43a781b3014e01ac007858b2016257c99f816b0dfe) (ReplayFast.packedGroup 6 0x2782099c02d146d044657c8221130d035e0d78aef0a2e278a054c14f26150196099877b01ae01943bd8133015207b460981d081530194088816d055e04cc3bd81f30152042c8898a0e82db0abc09981110ef610042058315157e2cec348816d22de1cd42c987cb1cee13b4795812d15ce0d8c18193e0862b04cc032877b03e6283a157c77b14fa04ce20581330ef20abc088806502661de40f984cb017202a41da4133826611a43bc802d05bb0f7c18a41338bae04443bd8065080204cc0f983e3062602a47948f091e0614048a98e1d109a39245be82dd22860f4a099c46902650c2e28c8948826704443bd877908020c2c0998aa313ae4cfc1d181671db2212c542888d0dfe1fdc096928d08ad0c2e5128a4b061627221bdca2f144a292c85d8a6682231dec08880bb14f904463bc811116460444234877908020dec007813315310dee52081118ef204440168a7f0ef20444186c02d0619044623481110816132c3bc849915810446205840108d21de408881330b8e275a088c40b144a10043bc877b0bae11a424789c911ae23641bd870b232a055c1f1884f00c6211c471854f0e6219d4747828b051208941138249027a006408844cb8ef229fa247c4cb091e1de414944cb891e01943bc81f309962c8c42f884f1e4a1de40078a11158204dc46844cb80ca10043bc848f03e604cc00784ca8993003c29b448f8ef629f42348a2f0ef229fc520933f109e3c94423858b08021c2c4e4907b0a9e063c1368da088d307cc03243df944a0f7c52a4459835e3f4481189e4881707b40324407a34a469c0bd838687bb292c1ee8a2487cf17b420b43b5967a2b041f083b487cb11a444b421f9392087c52043b594223f4456043a3957e28fc551431594aa2724a3d8a2486170f842c5890f0f96213c99890228613034406a8a1c860f23641d88954860b29040078b20858f0c541c142b38b323a5c8e09299082d0ac68e082c4849b05dca5383131e12494438f906104990a1e4b4800f1325093e507804d139105a64b983b1136d01963bc806480d7458451d904280cb1dec163806505620acc127828700ca01ac0fd84c9129a05a2159c065058e01ac143824f0562100492883e306263c242ed8d391e524184944424f858e0194127804d1711093e0fd82c700ca093c158c02d1711093e0328b8900d60a1c163822308020ec40a882b1049d0a1e3bd82b300ca0a1a159c2b300ca2e22159c2b303f601940078a7e85670acc0328b8903d201ac20083e300ca0b1c05c82c907462c8a159c2c701760b1c1598065001e17642c5848f06122a5a163c06514fd0ace0328a7f017617640f480651582162c2474287850e0abe0168a7e850f02ec53d4247860e0a8a0afc087254d04f672b8ea300460f14190833480cb1dec0324135932e0f844bf406580d610040af8223026a01940bf83e7027a34e495c83b503871ba445a4065850e0194016817d899a074209ac28700ca01ac0af802d1826088c20089b70cbe070c3e490f3157d01960af806b080201940f483e5026a3ca477d8f09055e3dfc123829501da05a430d801108120c120b4c3e508020abc9c0822308b104d60af806b00ca0a1c026913f080205f4031816903d206ec1118b3b12aa283c159813502ce415437f86810f5e2fe414187f721d10ace59d8ecd141d01960af806b080201941f183131e5234e478481fb20c2091c14a82c9296501960fd806b050e057c159830b044610040b482c700c90c2e111840107620b1e0a882b185620d42032cba1025a140459d8f6300ca463441a42b382be01ac127806b02be0a1c05c8501044610040b48ba1025a066c61686750615093e16384010a52166412787230e360acc616865b0106100e0cb919e861717943848f630a7220d42ae873501e22a7c844899282bf0a1c2f9828702be013405d415f80d60c2c14381fb017610041f183b1228e0b24201814f02be1d6c39b8e8f02d50b26205840d00ee352c970415f82ee03ac69c8ea70592057a201c599228e4c1412093d3011a16e40b543a388060e8c20388a4874716648a3817701d6100c11381110566091c30993d286170a1c05d8287001e07ec1858b05131a003ca508a9886170ec43d68599132e0884007885f1efa2a8c599884b21b21b1c2f693bf16690a1e53e830b00d60e8c14344c9a57a088c20083e3062642ac77d93e10dfe04b443a850102a20a6403892130e46054c03b830585662fcc18243a3a57a088c200897311b20e8c52a87ab144a05fc1f3813d08b30ed495c43a388020c4c14c93e1291a1402185ca7d06160a1c03583678802292c1b389c8861729f40f48973144a292c94a8458850f29f418684010a7a0a1c1f3806b02fe03ac15781bb11b20c2a143ca7d07460a1a186c5b314a90a1e4b9830d050d0e8e1d181fb144a01ac20083e312e605dc07592bd11b22904068870b0806101c452804b14e603bc2648cff1a25100e0bb84030e52451c274828b011a020c0cd816b0b720902274c6870e4e52941594403914a349c0cd8402874714f453e43678b264cfc39a884f221628aa186c7ab14a904469c08227044a0e8a035c06b15d21dec186806b09d201ac344806b06ce07ec186840107c60e745738985150a0ec4088885f0b322b2c42682210e162eec48e8ae086cf1dec0358acf00d60c341b384e9809a))) (q (q (ReplayFast.packedGroup 6 0x14040238723022102a6026816500ca02a40b68d731e621a120b6c04d02ca02a40328233160105960f98072826702e428081590e5223b2054c0a9145901ce032860100e6445409981fb07c60e3c1898da72256398c7948f091df63cec0bb85010ce216042e98e1d109a39240e983690e5d04ce0398065222a18040fd806500e601340e580b914fd01ce3bc807301af013453f4073801e180403981fa8153003c5648a8323062772039c04d00ca08043bc83e3072e05dca5383b10b320614007804d00ca02a415a8559080e088493c83e7234638dc2a48231281a04b40cd861326862b7c66d8c5719c201cc65440a980ca0ec42cc83ad07c60e5c02680a90b7617b48d18cb70dca50743688ae910362702054c3e3072e01341d880650b320eb4120819b196e1b9433b8ae881171664054404d809a14043b080b901161c242c0820a8117035c026850102661c2403283e3071e3ca4784804d0a0216042eb8e1d109a39240e9891f06261cbc0458761017221d4859812d116618645ee811d223a147c22341338a021d8405c870913924e0c43a40d783e6022e3b0808b009a14042c080b90e12082a045c761011607a402685010172019488a80d6811701943b0804d017228dc30081fb02ee01342808709009a140404585810ec202e443a812d04160e3c58140d79c3a2134724821e8117013428087610172387442687290e12392477a8875216604b42078709050648dc15b8ce4809b0194045804d01ae04cc1f18f092702059479e8298826701943b0813282cb0134032808b01ae0e3c0f681f307c60c4c895811306a204b40b28a1324d226f20b2c76100ca04fc54740d7809a01940b6804d01161d840328601026601940e581fa809b035c0f6808b01ae019488a804d03d2272499f884f1e4a207c4268ef50b16082c52a928314de1bfc2f68f1d12e622e4533411387a602dc95940d78116044c06b816503e60b72119cda104d6352437282691bb1044e04580d702ca044c2c583df0b32485c0a88253025e08cc5e4411381160e3c03283df02ee16640a882530356044c3918bdc84a7022c06b8165071e05441ad858b04671bfc105d28514a9059603283e31e124e040b282991e7a0b220b2c3e322560c4c7318f09071e1d8403281cb1df614a41e983530e460f7c023811182221d743688cb682231ae434c8cb681af022c1c7876100ca00b41f18efb062644ac9c080d70ba20f4c204829881af0d4c1a886ff025a34a2045c76100ca022c06b802d146a45ac51840d78116082c032811103e6035c51b41118116019451b8165072a022c10583e300ca044206bc85f109a3b6c18a80d715de04dc4e541658116082c0328ac302ca35cc79884010d09082e032816d809a28da0b2c08b02ca10040328a3700ca07cc5618d491b4209a4133825b1bb232046b586e50cce37449a9890702d905963008165072e07ea0b2c065011628dc1f181118c0207ec0bb94a70b321d8408891a9025a059418a408b8ec20c343b0808b03d2082c1198395054d08ce03283e3075a08cc11a80090c2a094c20084be8417022c7bf8065196e50248ae4157815a43e472c85ce81171d840ab83950116082c153c3a31e850a0e3b1870b1481082e032808b0ab2082c1f18157072a1d840bb859903e60afca5392790a92066c314897323463ae4354408b82ae0e5419d820b07c6019465b860103f64afc69c87610dba1b948a18283051609240458ea322ba50741ce81910da2210c3268d271481082e032820b06c218040fd83e30ec20e8c1e582a7055f156411085b9055d101e2ac8d850d0e12fc9fb840a879715649a943a380ca15641f1929f001600340c883c123460f2a105c3610c0207ec0ab839507c6019465b92bf1a721d8437486dd0dca3e44141828b0492022c751839d283a1b4410582a78afe0a9c996439d9a7214a42f686bf0d6a221472b83a286c3055c1ca83e30ec201940bb859903e6529c19d82bf0ab249e42f68549033618a48d18eb90d52263438589b119c90cee1f18157072a05dca538761056b0e540bb80eb1a7232dc2cc86e90dba1b948d88f910516221404b819b135215220abc40102ad0a9e4268a0b1281055e0328157039a3d0a0abc15704d70ad46d041578676101c20c8a2f13920a9c2c6932d109e3c941f185d70ec201943728699073a1b44326836102ae2fa4136826b27e5055e0c481571f52285220cc1f30675101e19d806503e6101c2ac83ad1ae60734798857f265a4d4c4268a0b0d0a2b1495189da880f0cec0f983e300ca0e742038cb6881715142a485bb0c8e49ca203c76110a21b9420386771aa22702105c64f0c9a4ddc2dc820b0a91101e3b08bf6873b32dc2f685290bae1d8435386b50dba450c1ce85630afe4cb44268ef50ece45743a486b8873b0e742f68d392362221439c840687bf18040fd433b8c0207ec19d83e302ee529c0328599075a1d8465b915d0dca46c434c86d10c9e15240cd8677032202b4354898486770f8c69c87610c0207ec0bb94a707be42e419d43df8bda0f8c0bb94a7056632dc85c859902ee34e429488850e7246141c58c4f1d310cee19d91b11e3904be1a2812e87a739cc2e843cb89c605721d1c31f294e0f2c2ba86b8862b43147de8f7d150d05768e1815c855f3d9427185491c6e1062110c5591c9905b65468aed1e1e) (ReplayFast.packedGroup 6 0x3ae21dac2a51ce50eb61528e7087470a9442443a1854a3a2a1cec2a51cb104fe09f8136844b089409b422d845a04da11dc2a504750aee15d8136852f0a5c09b4223844604da11ac2a5046908de152823685370a9414d43978d6e04da1cac6c7026d0e3e15286d0858b0b1409b4227844e04da1c5c6c1026d08be1178136857b0af409b4295852a04da1c4cc2f026d0dae367813686d305fc80d436180ca04dc2a4836086cf17441104361866e14021adcc07246e20741548d1f0a66364a19dc22307220d4219bd237103a0adc6988df90a66382207cc69f021d004600880f8849b0044126413d802204f2025c0110095071e00881c6866b00448e5416b802205aa197c0110fb909e60088278863b00443f540cd8022033218ac0110f0d0c3e0088784861b004419a405f8022017a04cc01101310c1e0088afc85c70044442407f802201fa16ec01119550b260088ea6858f004485f42c380224c020bcc01102f10b060088506856b004419b42af802250aa155c01127b90a9e0088f38854300449d7429f8022144a14cc01118cd0a0e00891fa84d70044751426980223fda044c0110111096e0088f80849f00447c141d18022395a0dac01110f904fe00886ba821f004431740238022008a05cc253008f011c3bd8b8914fe003c0f980a90769011e3bd80b914fa0a4c0f681f30ef6283c55f8a7d222614040f9877b141e019409b81b5169a011c96f81d081731dec0f980b91392093c05489d713de043c3d689ea817317d4054813f04d2096c05c87b5001e212c4278aa3108e3c9476790f1156a19ec1888a850736307a134c1f30152132412dc1ed144904fe0f980a90bae465442580f1027e14f495182e308b104fe2eb9195109e3c940f980a9027e292c6369027025a14048cc8a670f660d9c51742538ef607cc5028b7714de2de4951800f162e04fc55c4249a48e1bb2120c1a1058a0a7a119c0651971087e00885750ade015c7518e670045074e12c83e4838734740e181d2840317b48d8854a83870cc40e141d39a4232ba026cc01009a2b9a0e1cccd1b3d068e362813680ef084410692bd22ba04da013c5b9232100860088211222d007675f92d10df61dd200bc167004d00460108011035e2362008c0110eee005c3bc89210b1600742ea80210c0e212c07881a3019e07541ec892a8043005c18780110ef2087a00ec0110ef2312c4664017802e09040088627003a0a8c25182c8802f070c0e54011846624ac03b801100ca04dc313861b0da2005c4a688d3079e24da00bc2410812532c0e940118b160044010801d002e02a410088d51222003c7a288e48403092446c4077848201dc204840d0401092612080770812103412482018bda0802124c00f00ca04dc00886270c361b44124823b027e0f3c46f424980ca074a120c23304821dec4954241860e24ac119c00711b1087e46d80071189082e2278c96840313fc25b41d38c4e007414f81a083970aac0e4c2c1026d06b63b7872883430b0c69f8136831b122c74984b482db0e44163416595560f645a0415d90123eb20a7c3a5051104de0ae8a37026e0a4c09b8a37000e2bdc007814f150e1de451b800715ee02a40078a890f5a2c020a7ca37000e2bdc0548af31e8e28da09bc13715fe28dc007814f151e001c57b813f160105760a78a36829b05340c6414f800e52c209bc865280d04ce23284730af9044e5ac800714d504062f786ca81f3084489b408b891a2e6200dc7390c42187c0bb85991e7614a400d89fb011603e41c5838902024544629915d076e0a82080c1770a52166407c8b8b189e2b0c3408c5281f31ce43388249074248c2045c1770b3214a41cb808b0ce20dbc1b685bf0b820f14519408b8732006c4fd85990bde022c07c810102262f6c5f881a108ea1512089c01b13f60e64918808a820327ec91885ef17b61b0c80c40f997362b0c0d28bda81170e6400d89fb0e72022c0bb85990bde14a480d91510afa19ac22280f9196e2b0c42a809d102a406207cc01b073214a42cc817722a21dbc4fd85ef0a52151c0d08855158632dc411901e80371ce4310861502ee166479d85ef0a521b1400d8e330a8e1dd496885bf0ce20e241cc92db0589006e36280650c42006c1cc86b30589006e00d80650d8a17bc39c81771e76457c16082b3049203ac926838880371b141628f3b0bde0acc2cc81770a5219c41cc8739071203ac36286210c3e3cec16083b700360a8a06bc0d701f2040466940d79a0a041c653408b8b3217bc8e0915f029e17bc0bb859901160e642a3839723821dbc65b80d68223003c05d40d79f8228da054c779009a00b406b40738236045441e9196809b1de403983e300ca02a40268f0902223cf42834111815201341ca8110809b0194089855901520e54026807303da059458083e302660abc2bf92b314fe0c7427185d91646057430385ed109a284476d8137218a07140618ab68227013453f804d01520e540b281330a5201cc0f68065160217645918a110f6a04dc4268edb039243140e281ad1812030c93f8cb706d62adc19786e921f20efc2f687e9096d02a6200804d00e607b40b283e300ca180405483131df644ac7bc81111ce6044c05c85010c7e271c51685d302c61ecc5328413202d04461f183131b4e44ac7318f0900ca0134580807306a20d4c09686ff10ea)) (q (ReplayFast.packedGroup 6 0x50b408a83c30b3649942818649055619fc128804107ef1b941624251827a09441f74359850a21545174279800e0fc447d8a7683630a3408481b10a12123c26d81890da60fc40b082ef000e14241fb88050fbe4fa44b981f513920d6444441b18eee042400383f10a1209e42bc8577088610ec0b08a7f085206c4244857e8363001c53382110362121c4b981f513923e3452a8295088e157453c444794ce111c384884111e23b8c09691730cda28ba2aec25b11fa0472243c2f701a213c467d4429800e0fc4453816087f7001c1bd43b3844a0b1213cc1090a121ddc26e86dd0312001c1f88279030a145c0fc83b30c3a22a21d9c163000e28bc7cd88091e4a3aec1acc063023909e608485091756137436e800707e205844e481b103ea25cc17b80d119f633f424f8ca483130fc41ec816082131ddc0f581ef000e25cc44e81090b060d640bf85090b060d647559205000e0a3410889c914aa1d3c7af8805100e20243ff8ef51e4a0ecc9aa85a514f23c1ca1c86ff025a31c40c482790f7d0d6617b800722e627245258a550b261ccc89186ff0fde51bc53c4109913a0eac121850904223dfc0bf80ad01ce0424294859501320bdc00389c91482164c385876907f61cc42ae8809200e3c943df8eba81330abc3918098821304243848f7f01ce0fa40dd8007042227249938841148204b4243831323b619b414b8f651e06008451782a1240a08b4214886f06b206c434486470ca63b8c5f98a668213001c53c40f781ee0422322c6990c8a0e3a362c1f90d831c6ca4b402f99b237ac6a9802f1bd91afe6688c831bc61e046f046b382520d52299c53305750e3611d841907191ac61088eab1c5e0a8c26d84d724ea4abc02d825b17d51a96056846907c91a761b584b8879309ac1e446898ace4f8a330cba3181a30a207cc66101f115be13d856e8cdb0c4c09b451787e20582279c31307260d42262cb2d001e291225ac0f110961f3441792a10a9a40e2241c6fb0ebd0fd60cd820287b726cc4cf841113410da62ff836887a3068c1ed420588f637046658dbf0f0231f2017c107005e190c24e82050fa61f5c003879d000503fe5ba89b309e6139c5bd40f781fe03da084d3ef021222520b2c16507a2492a1edc6f123610b0e0ce81fc856b3a4c327838e82672c8c3da884d141602e2095c12b004503de6a393ef01ee332206dc3db167d022e6b68d0305a2368a03fc2b500fe07bc06d407f8a320ad41ca871500fe04741fa84ed041a17fc2f8808b173205e42e1848b09063a5c7bb87750a2e3a0416186690265120e15a861b041a01fc28c83f5072a022c187811d09da01cc04a827f1d02205448081cb281e40d215ac07f0a321a94361811d26a61c5427483b51eee0ad21fac03902390e3632586ec856b0254740418d8ce6043a03fc07f0be217a424b86b281b701943be407f80fe036c006829f031a18a427685c909163a5c0e5942d03c63a720c6c07f01b6003414f81b70a5e038c28c85ff076a08dc0c686150c96264214fc651046e0e5206dc519041a037c06d802300821ac425c407f81b6037c28c820d0d6201fc0118041097101fe10686b10a3201fc37686810c960a7c06d80df001a08ec0f1869c853f037c06d86b1044608a41068023036e17fc2978157039501fe358807f0446044620381ca80ff1b4c35880db01be083425a84830d36019411281790d121a04336866903c601fc0f781e705121df41d2838d056a044453081110b46038c1fa8805105a131414f8a7914fa27249d08304898b29f453384c514e51a2628c868901c61b6234ec13d08b11a6e28c84e9097112d628c862909d212d2344c0db01be1a7434d86888d731ae400386bb801e2d9a35cc5a30d6d1a960f786a48d6f36b466c82a91b211ace05c877c8d6307bc0f686af8d861df2344c5ff22fa083434480228d4b07b43be46918dba19ca344c041096d18de31b8453139d19de9bb838e8cbf2e7408e43679dd242ca152c2a506cd0cee1528c50826f0cec09b465b854a3bf21abc2a506ad055e152815686730a9419c463f854a3e1a080c101026d0f4e15283d285630ac409b4011802204da185c30b026d0936126813684430a94110403f807e04da31dd3ff026d04f609e81368c634af409b462fa2ce04da025c04b026d10a621481368c5344bc09b40b7854a02da2a9c553026d05ae0b58136814f029c09b406580ca04da313c63b026d0df61be8136890f0a94243461da57204da30dc9ab026d176e45b81368baf0a943f845d3854a206a2e8c2a5104517061528bdc8b770a9450f42bf854a0afa2d9c6a5026d161ea6a8136861b0c3409b435f86be04da0a0c141026d0c1e183813683230a940c84581854a36722bfcfe1026d15be1528d728ac718c409b4559854a36e22a4c2a51b9514f615294ca8a730a9435c4537a69e04da299c2a52581148e152889e8a2f148c09b42c9859204da289c2a51e61141e152940889db513c09b44e9854a1562265c2a521ed13268488136897f0a944cc44a3854a509224cc2a528290ad615a8136891f0a9487c4475a6f604da239c2a522ad11a6152913a88b34f6409b44579cd204da20cc2a5253d104e15292d6881b0a9442e440b854a2f7a204c2a523b9101e152905c839b0a940e643e5854a424a1f1c2a522b10f7e8af8136879f0a947e143cb854a) (q (ReplayFast.packedGroup 6 0xb8432b8c7081f718040178777003e1dec284803f01f603e4834859503d614a42fd83a5236a035c07391e5285a077c0f180990afa0f1436b86f681f70a4c4b6409989ae13740f18f02807f142407c90690b2a179c00f803f03d61dec294802f0bf6084408480fb015a039c8f2942d02ae077c0f1825b055e0a8404c857d1e06476c5f5871b233e0d1475a833523ae108c01d8587134e052c42c8c68829728a456a8ad718aa276207dc50909ba1b5c1ba8f7f01f5042628485950bce084456d87230296054c63883350cae042426e40fb807e14240f585e70ef614a401785fb042205dc2ac8375021206ec111822f074e074490f89a701af035c6618cf701f636920bbc5950a5217ec26e8c3b03be15f47fd80e7055d04262ac86dd058903e62ca85e7003e00fc28481eb0ef61ddc01782110af215dc221843b088204242e4848f0d4613442488eab20c63dfc1db825701f2096c37e8adb021d03e63008591074a03e40bb894f147103e614480f9050105de30081c70f8e530c6018205052628a2084c441088615e42ca85e7003e142429485fb042204240bb81bb0772173c0f281d109aa4ddc3778946840b19ec63441c78526295a0bbc2a31c5e1a848f384da821310ec2218579003e00fc28481eb0bce165429485fb0422002c00c80ad20760cbc27c884307721b74204903f058900fe28485e70422122425b9203240a109c01f81c70d42074414e85db054500fe2848489240a08445d590690a9202b4073942d03c604f200fc01f007e110c10d403f8a12122467984db0dba2b3200fc02f0ef6007c5b2802f0ef629843bd81610ef600bc4d3877b005e2d7428480bf01a200fc0848cdc807f1424017803f0ef6048c0bb85290b3a17ec108926517062fcc2109007010a30f456c805f19e6328c11f8b2e83ab1bc49f3401f8ef61ddc0178b690b0a14c4091859d0ef61ddc01f802f0a1213f4384816114c22d744d380d1105606bc05f8b13003e52040968b4102ee081441a80f1201e075459783cd0571081638485850a6a32142078bf316ad05de0b089a701a22d740bb819702ea0fbc597926519e60f840848d108363013c01041238ef607e201fc77b007d015e5b48a6116ca4374589403f8eee00fc02b83f6821313c45ab40e99b7a38441698d7c80af191465b403f8eee00bc284803f091e102c2a4844308763a0c29e8cf309b61d2c36d89a1134a0f6c3568df8807f042405680e900ae00fa084c777005e1424300821101f2042401c86e1002b11c400a84f8821300bc284874b134d03e6345827f04460a4c52c8a5712da03dca13403f8eee142410880ad01d24b7402d9069285a00fc869868104fa088c02580f90a5a03a402d926725ba192c2fd831d05c22edc60c81ab03f103e62ce81f8807f142405680e900b641a4a16926725ba192c2fd8211286600fc7ec80f900222dcc33185c30c1e0c7201fc59b05561b14463402f8a1217ec10883f1021206c4056803f005e03a496e926700b6015c83488170246081437082c516e6170c120859b0d16140c23182ab287e231c0fc86f1292d09060d8803f005e14240568109040a0fc43708b730b9617242e1812301d2016c8348817058a192ca16805726861ddc96e8189019e001c2fd824100221a048a887530b3a0dc2120d26706fa06241f88fd904fa088c12088a507de1afa120c4e305c2311a102c60d036202b4084803f005e4b7493281230a1203a402d9069285a205c1f8877724ce062400385fb04220b14376837d0dae134c1028223044e012c0e8852d101609044b888e711f1090617b88b0840b001c1f8875310da0812091c1b1015a1424084803f005e03a402d9069102e4d0c96e800705761b941ac403f836202b428485e9091215fc0c89014805f07d4091802f0dca0b143bb803f021206240d880cf000e0904394827904a209f43c5425190c60bcc1b84241821206c4128802f0246183c37282c50c9602b42fd82110c3a08b43469011058e1104297857d05320fea091c1b1015a064440b802f04a232dc922827d1e8500fe0178251036204241f885090eee1b9401f83410a7a32da01fc5950bce1bbc5db80ad04220ac416282c706fa40ec81f87c704ea138c17088a30246048435890cb188d00be0d880e1015a1424108803f005e179c2ca87770a8a31c408a825b0d624abc40b828d048247dc158865509a609ac150428d836202b42848777255e205c86a81090312001c1f8821105760e2c24391b307a207442e584d11e06400471a837f06b100be0d880ad0a1200bc20381910dd900be08481890362033c1f8828d042200bc15d91f70da648a436b8777022a07d4445851727d61f343f082eb05da0bcc11e88630b0e0a240258729114a0e92017c03f021206c428481f50312033c0178371800e27241fc88eb0a2d00be08a818907e20bcc431828b050a488c017403f84a206c474183410c5e00fc162859526110d0674180ad032232da01fc2511d0606c40848189000e0fc42848211007e0df41ef82c500760e2c98490250bce2edc24384d10aba1c6c16483711e060c4c1a0903706f50dc61f783b7230a0dc4909455d8b96172400383f10bf60f448d9857d1e0640041bf8371050a21549748a26890f4814164871b088e001c28b925d14fd111e0038a4084a306c407080ad02120fc410883c3102e) (ReplayFast.packedGroup 6 0x175c146813308e608ec30a86170d0e205c00982570512066c0328337068e0d82099c17700ca074c09985d7049a0c1412180f50012002c933808d102e1d2c30f82570f850a360c8800b28190a061ff817683a70934121817700ca090412885290b3201bc62781910dca004c0e98acb2242100c45d427982ee17cc520425182ee0ec4520424d860a4954099424382ee1dec0bb80a9048104ce0998176848302ec51e4133931a1de452080bb03e6019409989ea802f059c00383f90e662014404880d0fee211c7928f1706c61d149968635002d075e24284e507b2036425a81d723fe156c9f6421d8b123f5a10dc393049908660c48a60842f35a40d0402b805618da102c09326b907361e98220816f02dc31f41c58b760192069c6fb01a5063e1cb85b282db205c0324141a2ba0af2098c2130dea043a082c391028100160828004825f4e04186411f8d7a4faa022c1510d82179c2ce903f12664b2c1a8804528cd03960e88493021d01be65b82c480d301a43bb877b052101a603480e5023e01bc3bd8a6115b2179409781ef156504be5308593030a17a49be85df025a10548cc85950a862d5a037c06900de04ba08fc06900de047c097c77b134d03ae36e86e505c6423c2bc80ea823f01a43bd8a610bca03942c9818503de05849be85df023e04b49c38414823f18043bb85e90ef601a40528a610bca03942c981850a2a058c9be85df025a10548cc859516ae047c4238f25292a153c0c78b2f08aa0e445b1411f8bca249c3e5888f209e45bc81687630eca033c1e68b410d4e1d2408e8e7d1d3a01ca034c0e5030a1ddc08f8069025e0fc4148818908520bbc6d091931b5904be0f7800700de25ca08fc06f10e20e541f880e5030a1ddc0f7829100d2187421440e58ef60394003806f023e07d44b9411f8ef6222c072c06f13fe07d44d340a585262982037c06f0a2a20ca037c0a501ea17a428a81df03b601bc1ca85db01ca18c41d9811f0b361a2c0af89e9004614bca2186d71c62401c7b9841d00be1bda08fc0a503c601bc0728475044617a428a8459044e0e541d98777014a07ac07a8515159a510c2bf84b91e0610c427191ae81cb0294037851503d60e5407290791d610396037857f091614541ca8715014a07ac09885db03c611d4106811f025e3c0c74e831b01c904be03783950afe122c2ed82a30391047e03780a503d604c40f18475045e15fc2e183950a2a12e40ef85fb1d0216540978e3d1e060724914894681cb14542cd82ab20d901be05281db0ef607ac2f48515023e03940b68eb1029601bc8ae81c50422187c312869913cd07161e5915c80df42f440c848b038a03d403780070b4d071640b82ac82db05b465b850722b905b60e680a501ca076c0f1811f0eee1dec0f585e90a2a1aac031816d03961adc1e083c708321b741a283130b92301c25b840f040a10540e283f3027227fa102c2fd0c8105b63bb80a50ef607ac07280f50a2a1aac13d870f009e018c0e681db03c6047c2f4840700420e348ed816d1d3a04b42e484b7081e071417e8da0838b10544ff81c5148a0fcc76641c5817a07147238424839b02940f1877b0a2a1aac13f81cd015a101c2998946839b1adc2d180bd14023312072c0e502a703d47ee412380721aaa08fc0e501ea3f7429485e90bf6047c2e7848b0246457429e87e90395048e29485fb0a71047e07a8515014a07ac2f485c9096e106c84286aa81cb02940f580f50bd2145424480e701ca12dc20d908b0d55039605280e5023e12242f48515202a12dc0c8841f1d02457208fc4890bd2145408f90bc814b029424480f5024615fc28a801f023e122490285e9202a12dc8ae8e81057e1b0403b82e2823f10ec10d40c786560a4a052c0c7014a1ddc3bd8b68818f1ddc44e80a581ea03bc052800706120bdc67c40a581ea1dec23680c701de054c0b08a610ef61ddc0d78927023e2d942c287090f6e02945898b651dca04b422b8ad905ea33e20a9c77b16ae1dec07a846d16c203bc28a84eb1a15031e3bd80f503f102961788cf8814313b4740847480d3001c28a8a2f014201a40f78189023a0bcc067837080d3028400389c900d228ba050c007139228bc0638a67014217a40528395163a11d430785431d01031e0318007139228bc28a80a5018e0e5483c8eb109f629cc0a98517031238b20a9c00714aa07bc7bf824312e5031e003877714fe0eac4e48131014a054c0634069800e25cc034800712e60bfc63b41538b06001c1f88a551f363e3440381611dea054c9aa80a126de29e20a9c07f08e9031e43182f31b4102960038a2f02a60be40038515092e18046d88d43043232dc8ae8cc50dba36dc283883319f2029426180c70b5213da0a9c5150072052e1da829f097104c60a9814b0262289c3bd83a914720be46d041318296054c098877b0752352410b8a2e838f349c5f5872882a704c428a877700ca0e541d484b902a605de10e8a4082a7054c3f186531d124ba20a9cd272986056409291ae8297180405d41318a2a3a5c0988395097104c674b81cd097101be03784a481a70efc0694109826225ca02bc77700ad03ee5ba84f116a503e65ad84f116a9015e01f8729005e1dec00f81eb02b2015a01fc01f0a1217ec10885290bce16543bb81eb01f241a401f80fb02fe15f402f873726ee14ac4218817058a))))) (q (q (q (ReplayFast.packedGroup 6 0x52e0a585191882310c0e593530fda082c88e80410dda27a424d85ed02ad052e03f8069029602441a8414b807214640a5408980fe083428c806909da186c111871504da0d8470192010bda3ddc1a88e7d1f1e138c0a8924301110d8603f826d1b6a072c276851900d219d437683611a1a0b449248d7a86c3013c05680f306a22f543d8426d9b6a338403285191bfe03d4647911d004a000c1368e030dda115490d8d7b048a0b3c1ae83ef1be109b6370945106c1000e130826d1af651447014001830a14646ff849701ea1a6c2b18ce104b2024464783631c06115400087930f2e1e6c3f38003000e0c021b1c6e104ea0d86703835985a635ea1a8c34303f90d3616b8df0868710046ed423b80d208ea0e2c7131c0106b637481c5096d019e1a18067069a06b2033c3e300cd0d0e1f181410d321dbc374864d071e20a462785410a7e420429c42218bde3b2c72283fd04422e3a194c273064b15b40c6431780d21df2108c21109ae13e4221802085c7058c7f242df8de21caa163c1fd00fe080a157c6210c3209a41c442818ace4322125c00714f227243d38160837b006424781d3073a06f42e7416d80ca05b419b42138a3e11e408e80410041082e203881284030f5c06dc557000e003c06d84c483ef07dc64a8e0b08a6383a0fbc1f71926115470641f788a2082a0e1c3190045070613d85c083730eb4140416982d218141bb41698c46180a075c7170e3a043a069c1c319bd01ce14980c0808f1de41ff8065057605a41da82af067a03041098047062e03aa023c2bb055e0cf40328169076a030425784b3092e1b943bd86dd0d6a01cc0098019008e120c9e083290c421be40fb8ba706a206e405593cf04ae0a2448280b903f5011e15d82af02d21b943bd86dd00e601940608343067a0804109831b05c6034c02380c081a7030435a84b3095e019425580d30d6e362c16f82a9199d034e0df8065076a034c7228f211d0200c421e84cb0f8211fa039c0c10d6a0cf403283b50082084c0e0831b06320b8c0118445049619cc144857b010601cc027906303f507060608065090614cc9e08ba70fd204a40e081db059505a615d80c1055e0c941a18065040214041ad8169058e01920b4c2bb055e0d0c03280c104020c94280835b06b20d841db82af05760d0c03280c104020c94280835b06b20d8419e819100ca14041ad86e90ef61b940608013001602b41b181ed03d2418c2b4857908ee026c3a5816886c7125c05c8dd3106604d21b0c329003214ca192c5ed06490d66157831b03ed0abe06082bb00ca080420c8b6b082613a4157828d851a0192100c3e30dea0d143b793fb09d208021abc84307ce37ba1a9c039083106362b5852d03190d463f482b48693110c135424580921f6c12243478d8603021a0c9bf001e27f20d9c341036623ca1a0c91714350cd613387d2866329145268e25143508fe11f8a44863b02c4735430d8e3a1c5c00d810e861338cc00e43058072436a17ed2e906a204ca17cc01b0e550bd63b5875e85db2d844d384e716b90bae1a9813284a347ac88142319a5a34bc24e8cb0802f162c1ea801682b7020c011403182b600c41188529215e170c2da84e90c75056e118804104a214a4297834902b50b1603490ae84a308c416283b504a10b1616282eb046214a485782ed0d160a22176c5c30b6a11bc25d42c585d608c429490af0b8616d431d856b0ada08cc16286910d250bae2948231215e15ac2b0827504e63b72128c52904a10b1e189840c858b08c41da82330d061a4a15fc1f90a3a07f2128d0af0b8616d431d4231846209441a48c20857b068c3ba4253974a18f46084251806208c61288039046210642b78660846314b429482310caa1caa118c251007208c495a827b184108c633e85b500ca094401c820d0b8a14a429781cb0eea094c0428023052a08c2129c0650ad615841288cbf08ee046c846425184a2019412942518ac215ac128847c84a715842b5847908fa1b9c2b0856b08fa0eec33e85c50a5216d40e5877504a608c66248b0f0a5e14b4193823084a714b4325867f002109463458512846308c42234233980a2e941548c1084632f3c6248331183907de20680648387365c1548db28187070c68e80c3055236aa061c1c319ad030606186a704660af43bc806506ae0504328838f0d2a03040fb81f30802094c1ff86e914fe01940a082b9093a08c4020842f07860afc2c98a7d015213949e3825114a10afe4e284e51385030e3538233057a1de40328357028219441c78695018603061ff80c0846336bc0b7c2a91b250306032823102821dec06080a90b16100412893c712d503060b78a6b018225ba15ec6dd0466338c66082cd1989094603283c123463b44271834320661404857835a846309441188a6c84671a64119865105770194200806780ce333a15ccd95107e36c2061c0c304a50abe1ad8500855b09ac05582830d66070214dc15129790a4e3bc80468503128c2e74279807a08da128c231018225c2126c72924e618642954243891e0ee40e9424186ae4a4a11dc6990ca20e3a0e9c48f09323b2414d4177888e28e2099c1770ef604ca0b6c69902d904ce0e98133048605dc032823b09d20a041e091a307420934120841704a108ee099814083a705dc3bc8278826705dc200817700ca074c274824d0486) (ReplayFast.packedGroup 6 0x51e0048202826b002409a800715b104d600488631451048e6d88c7708a236ba07dc45319bd03e600487590ef9030e004877c81830024125829081733aac0e5402d856e1bac6d9806f0a3e3a0c6d7802d0182001c05c8a628183002401682b70dd636cc037851f1d0636bc5a880b988a6046c63b402d80de125c24f802d234202a205bc00710f2019a039c00901f21c2407d4067800e01a4537406582e2051c0d5404d847a161a023c1fd00130ffc05b8008805b128415b8dae8013030403384010ef600b403982bb018602e402383c11eca1de4032804d001208dc2e083cf0b020e8c93a889900864912004c0b900121dec01680730182019c02684010576030c02383c11eca1de40f980650c2e186432585d3102e226412887b90b2e073205cc0c10ef6048c15d40b78ef2125c05c800880e707b4004c009057500f61da852306760cda004c77b005a0194039877907fe00f432a84e3046e002c00481bb08d100260398065007a195411b80090ef600b41ff877909c63d942e083e3018610041da81fb053636248588d3d0cba095444c868d0dd6351201ec77b07fe00b401e80471ec900f63bd807301860ffc0168065076a00f405b8cd51e320f048d581fb0ad21a940f2403d8a0210043bd806500e60ed401e82370ca204d419b864b033601cc3bc86850cb904d60398065007a08dc32886190c2e1de402381cb04a2205a01ec03d008e0d52039c3ff0ef601ca054c0a91bfd01ce061802d02da173402383c1058205f4032814b0dba1ba43528073106604d46f9417f833e184c0c9867082fb01940f881e9005a011c8d583c10d4a05f420080650dba3d0a0bec1f1080201cc6f28da905aa341a039c17d00e6048a0bec123005a011c1e080c300ca1de43748f65018206b4353816d0d42205c00985cd0d4a1d6c3a4839b058205f40f4906304a215a420d908b0e960a1c4b09495111e25cc0078b1b136905f6091802d008e0f0406180650dd205b42e686a5058220cc09a8d0905b229d2091c0c30736048a0b6c0c3073601940168047078a06fc1e081911e85011e061833d008e048e7a1806481871de409180c30a020194274872d273a0d6c1468336818701943bc813302461404274814b0826106400584010e5201940b680c28247048c0a5c06508023d0a091c77900ca13a401680c1082617b42a584e307fe06b41e04119856e0002054c5ab19b900b61ff814b00ca00b408c8122805b00b41ff812300ce02a4609415b99be0adc6d9414b805a072a091c02d07fe019c3bc868f02f904660bf833880cf01941a18a75056e3362016c06502320cac200804700ce0d1c2748419005a1ba43728039060a1f3c5334067a5d2019ca614119868e0304032840107fe011c0ad86b50dd21b94016829302320a741c185af0d6d04660608065023209cc3558972805b019420686dd01821ad4328820d008e0ffc200802c8233194414f85c1076a0c1409186850f9e260a016c0650d6e08cc5d3802d023213340bf83832566052c50682ca8233304c01680a90231056e023840100ca0bac03382fc829705fc26f83870e6e043a08cc3dd14a9005e39a801681131b0c69f8088822f0cb469540fd8c2a188417c40c5888a15f402e867281130dac0d04075864a173a029c77b0211012619e8f43045e0042001d25102b5000600180010686269c001800110e1000e0018e070dc636d46ff810719c1000e6da83590092323c6da800301fa343400080530699000e0018dda80a71f140e540039b6a01bc001827106b1000e0018001068626040038964809336d402482cd1b31012602980491af5014e03780391b6a00046208c4304e6014c387927d0b3e0b64686802102e230f2024cdb5059e0b9c6f8844d1a19000e024825900ea323c0018db480eb01bc000825900724ab4027809d0b3e31046218db5039600840b88c3d1af6098c1b88e0280b3123c86340499a1a0b646da402588920eba000c00100b200940448bfd049100060008df90092323c3758e030dc636d470380c50232343202cc0011bf20124647802500b2343403a86eb1c061b8c0a58db480eb012401280590239000602480250112000403a8e0328a20472000c0010a3e045a03ac675004a022403a8d0d24361bb203ad0290093046c024802500a602244c54049804a014c0449246804b35ec0128c8f06ba36d2012c02504c236d2012c001004a012422480751bf2045e741806e80eb03d401584511c061bac6ff4025804a3382024c049011203d403a87991006045c701802b04be273c6fc8d570c6a3a5c704834b1bb5045e1b88db4811301bc6da81cb048a0d8c701808904e235ec16882d31a1a101c7034089822e323c12281cb1b6a000433a82890112343408e851f1d06082c1a84089880e022208bc245039636d4139827f1af60b446868407022e1bb2122cdb5048a323c1398d7b06bb0b4408a8d0c848b089c1d98ce11b6a096400080f5048a0c043f287951bb6096413e82711c0635ec1b08704848b33840128227076601946da8259000203d46ed827d04e2380c6bd836105a20914686835d07aa3d5c6f8436386c636d21b8c6e105a6381a1b0c44908a610bc6fc43519bf2052e0628e0681130464319806e800301bc034807f029602246da800106a1052e0a583b526a509b64f4868b243239ec9de81471d5d)) (q (ReplayFast.packedGroup 6 0x7bc0f5805301361d2a039c0691d0600540e5802f0a12007c08e81f5013e088c04c40378a1201cc01b80b700a602ec13f874a8177192c34687510cca137205bc03700e6192c2848ff30d1a09fc08e40378dc202dc01b80730a1217ec00f805703b6039c0f180bb0b92123c755822d1d3a05aa05dc64b240a135c346856b02ae088a05bc015039500de00a85090eee07bc03985fb039600bc01b803e81330024099850900d20a4420a813b02b24c9c0fe403f80121804052403780120374070820d007e192c04c90110d1a49142c09205285a08b42e485cb004200dc18c80cd2001026630e822904a6123c0de821080e7192c284820d002a01a41e1867f05561a2c21d859b0dc2135c26e85cb0922072c2478eab00e6045407082130a06003401b83210866093c74b40738dc2142421d84d7002a0f0c10682ab03963aac00f80570636026201fc2750325005637280148053083c10680e8802b01a4284801524ca052c0be8028806f002496d800d0472506419e903d2486189a014c0bb092217242e185b700d2142400a9265016e1ddc2fd8141102e10141c580e90052015c08e81f50c1e00dc8d890d51d120324781403780d22edc98480368053005407480bb0b6e17ec2e181410b92101424880690a12499405b8817005e1b740a5803f0882137433780f717720a2c1cf80730b2a4c2420a802908220902039c509088213740398e9d018903de284844109ba170c1898f030c1e01ca074c855050a04d2062c509088213742fd857d018a077c0c181f5003d01ce004844103c60fbc39c918506fe19ca01fc0bb0b6e17ec2e181410b92101424880690a12005493280b7102e01dc3bb86dd05920c6c781860f01920474029803f01ee4c240398028819300240644073801217ec03980c983c6032439b83ee80e700240a0802f24ca052c2848069023a1374029801f088607ac7bf841500e6095c208825d050a2b5a064c0090b86134406481e30afa04d41f7837f050902ee03b801524ca052c2848069240a02ec1c582c901d21bcc5db93090f9d03a6284801524ca052c034817d00121b7428484db01760e2c26b856b0af215949028777002a49940a580690bf618040a08e65019204d4142828b085a0db41b78391078a04cc0dd810700523c2c08b80c7043100a60a0802f24ca052c28480e90051041e20787ce819309644378854805300a464e8c5918f6326c632867b0cf20322074c141005e49940a58509128603a4083867b0cf211546de8ce71ab6040c3e9410780121424932814b028200bc4a180e919d235746df8e130206099c1698053026a35fc0f7828b24460b5c0fb40e988a2114c6e08ceb1abe040c3218334817701a4284801524ca02dc3bb838f0c9e07c205bc14b0d3205f40a040378eee04cc0ac81c71a4a0db44674015841600dc01c86dd0716062c2848069002a02dc883809b210a110c26e40b780d2179c2ca80b7207e164205bc0531f3e013c7978b63199e041c6d04015806e00e403b86dd0416068c03480150bce06940cb819b12663af45f693c909c6172c248812a802b002401b803900ee1b74105838b0346062c029850900d2441c00a822302661ca405d8007016e0a440e28a788177142403b8039002a088c05d4015813a013c00a40bb8012180405d8a60806f050401780770dba082c1c583970346062c02980630a1201a4307860d047600dc01d8e8d17e6015c00f814b040e07ac0a18277072210540398241082203a2120c00916b901ce004814b09e201cc4fc8ecd165108ee284823b009e11348f28e6500420a842e48e9d00ad08ee2848f9f09ba110c04d81eb003d082e28486dd0eee183c30680770476082c8ae423b80ee142403485fb0ca200e41a981c104760e3c1198697078641a474984db207e110c0ed82410559062e28480690dba1ddc0c58651048a0e3c34b811509b509160c586dd00121ddc0f78509048a0a440fa8429022a088c31684dd088652d2122c00900721ddc28485fb0c0207d408a860f0c5a13742bb856b1002088c0524231801207bc0b0418b80ee1b7428481410d32082c1c58115028200bc03b877703de018c2848ff309b6183c0fa860d021e3aac1188e8d031508c6004850909b6172426e857700c6180427c8321014a1bf40c5420b8d32205c283800b003213e20fec009046227e20c5c009082a0584004829114c227fc0b1818a821300240844179801205e4361831682f300240bc85cd00d21fb4037851109d2195c02084311eee1df20bcc00900d21abc0bc41b99b363aca0bcc00900d201bc27481fb07fa05e425684a90b9e072c004865b0ef905e6004806f09d20ff40fd8041041a082c034871502f201fc0e581fd0cbe0244056826d1d023ddc2f68f8f02a220440dc84e32486087a0bcc00900d207fc38a806f09d20104106820b00d208f47cb8b991eee0f8c2468e8102f24ef40a3423d80120c5a105c3b5041612bc037420b876a082c627806f10521fa2105c3b502821c5403480f90819080e13480c283f714a40188e80816b008c1358295016907ce00486bb14c1024e049814a83e31f3c0f6c47b029507a614c83ee83cb025c0a541cd823a48540a041399db604e47de873e835b03547ef84368343088c1454193a48a3f64333864b021d05f674187ce829721ac0a5416d80120faa0a5c00916ad) (ReplayFast.packedGroup 6 0x1dcc0378cc505f604d4015827b1e8503ee3b980e98152046c01540d38c02030a05dc1f5021102de2cf814a8157285c00380ba811b05e48404003811a000a050c47d029501fe083800714e1012610880b6805701fc0158001014202ac024814b01a64d4c01686eb01f6336a069c049029602ac0158001014202a40918451056e336a024c02b00de02ac0af81f10c9601fc0e5811d00b21a2c84c8235046e072c056806f102e0f945f1862503b6078c02486a480b3101c02c40ab80fe02ac28f80ab005601bc1da807f023a1a2c00f40ab805601bc0bc8e82805703a40a080ab02de15cc0b7814b01d2056c069802b0206114c088416f8156057e28f807e82b71b9c055413d8cfe052a088cc57055231ca081c16f19b502ae372807f023a03a40a0865104662e9c03b81f1008213a40818e83215e0a042cb8eb30146044405588730506096c0578220815703a40a08651020607c48578e830b2e08cc5d3807f023a0a040518ef7071e02ac74985e7018502ae05581db01e504462dc869504d219da081c17903e103a6081807f0dd203a2081c07f0a0e1b9c08e407f821204f40e5810302121aa435584ff0b6201fa081c15f00de072c000810902221aa435586eb00fe056c2d88505020501fe03f800102221aac375802904ca056a081c14b1d0600ac229810319b5057e084813d8dd21aaa088c6ab01421ba400040e78a22052a015cc77031236ca014c0290dd21b8c270806f00560424354807f01ce04446db925905ca00cc6d6411182060b4c67140e798ee0b4c648402b81ea146428f8e830296039c088802b05a631da015c2d31b6600ac6d740a198ee0adc62b407f98de358c0818cba805307c4014820900ee047403f80a1003e1b7432780e90282010474190af076a13a40dc859705120e7c0af833d0326080c02383c903ed03a608e8507003d02860f88029041201fc08e8077026a0a1432b80411d0642bc8dd85971d66057c05086ed039602b49148bad0279028601481a3018501fe09a817906160e540e5811d015a11d403f828901d20284023820517aa4d82074c17908ea01fc0fd91b70bda18a42de8e95008e07f41cc8f5903aa5182014c1f100d200a474180e8845b0d2c2d0402983e20824074860d03ea07bc03490af0cae04d4014859b08fe10fc2b58eb30eee002c2fd811d0456072c0798019015602bc15a85cf1d26088c0e892b1234908ae005923a84131aac084418988a636ba0b2cdd51bae113c6ec4111992237ec2298e0481cf31bc6ba84531af1038628f814a813f050462788290ba1026677f902080e7166c0a54057919e0a22029d4950f96512a025c0391f9a30f430a8143047100fe5398007022d00de03181f503de00bc0058161022e033407b80d9041100be00580070a2e06245398e2d139100563ac85508017002c00a806e8017183401b80150a121bb4017800b002a01cc07381cb00d2002c1bc86d70daa00bc02585fb2452014c02b402f8096002c01b801500d217ec07091f70eee1b5436b8379039600bc914803f00a70834117822d04d60a9a025c00b006e0054284801f82221bb2005c09900a6012c01b80150a121bb4005820d0bf6072c3a582530ab2123c1dc80390af2110c0da801e8133027c0258037002a142437686d50eee002c1068069039604740178817091e024404a860f037e0a8474182a50456026204fc04b006e005428486ed013e1b5400a8509039604742ac881703ea10ec3dc409f809600dc00a85090dda1b5402981cb0e96156440b843b1ab1012e284800b009607bc0f58f7f00a6059404f80d682cb012c0f780150446015c0e5400980120592100c009040108a600482c68443002411040db8012036a10cc009066106ce00481b28427002411f421180120d02107c00905d9082e00482be82ef00240bb420780120a420ffc00907e9029600480a483fb002416141f9801225e20fbc0090d71044e004811283d3002491041c7801208620e2c0090c4d06f600487f882c300240b041878012061a0cdc0091565064e0048f94831700242d14033801200ca0c1c0091edd05f60048d6682b300241b94157801240020a7c0091621050e00483fc827700240ff4131801207e2095c009165d045e0048b60820f00245af40f7801227fa06ec00914b903360048a608193002449340c580120fb205dc009153502de00489d0813f00241d3409b80120fba02fc009162501760048b6680a300245a0404b806e005428486ed0daa002c106805f044e089402584d906920a82025c0090136002c01b80150a121bb436b820d00be012c296822703a2089411186d50eee01a42fd85cb0922133c04f8729114a0fbc1e2813d0df20144307857c80a30024028805d02ea053a04fc009041a2edc17081311c6a07a4781409b8012017c01b9265012a0ccc0fc405f801200dc00a85090dda1b5c36a800b041a01a402f843b0b36426c23b90af0cae3a5c087807106360fbc781405f806e005428486ed001601cc0fa80090eee052c03487c7026a026c04f86d70daa083428485fb007e52d4117850b021e170c18d8f0307de017c30787f4813f142408e409b80121ddc003806705224c1c53c4073802a007c0e5400b806e142400a80690bf61bb43bb86d50dae072c1ba82a31d5610242b584430876002c05885cf25624b4c5db80730a12))) (q (q (ReplayFast.packedGroup 6 0x3c01b84c1009207d4077809b021201a4003803d07c23c343e6882f0482035427384371a22013628d814a809301340244057800e0172026c007007a017419f8036807b001c0954037806e052c01e803f001e001c02481af02562e0c32c8134809300e40b04037806e00f6005803e8077024408440378072001c02e812b02c216247a2402d817e06b2007c03b001601a401b81ef021200f40078007025603dc120820f007e02fc06a8485009204d43bb802d0149012608687a10f4620b479284c70a9a3f2a016c00700d20904005803f090a042405f85e3041e187435384a7005a209a01ec03b006e07bc08482f1021202f4662403b806e00e600381f2805b211c792802d203a507c6364037808e1ddc09882070bca001c01b81870092171c05581f90b1a059c79381330e6a1ed476c812d1096213c37f87f7108e3c9487890550cea018c01581c506063e641b2804d026900de0b08007035e00dc09a8659025500de0348601040e001c01c814b0b1e053c0638133006e19d4343803b10ee1cf437f8709176e042a01dc00701e2403c09540378016148401d80370056088c0e6403b807600dc015403b806e161a01cc68b012a082c01584810b0e015a016c185000e429420a401f8a1e052a00ec007079a0004300801d04360f84095401d8266030c00e80cd003e000442f8e4b109e30fc42385ef06be1bfc615812a803f073c0d982010432217c42580f1204604aa00ec133003a03347258c3e803b030c00081a3003600743ac88c9020200440e4401d8186006c2cc85ef0002068c0998077005a007c37f94b90a8e1dd400e82690cae1e7a016c8811e2e217c066401f819a073c42f884b01e241ec00490e2802b0004134813f0ee9000e7418003002a1a2c3f940158082195c630801500020af200ace83000608343ab87550555000e10690af1d06165c001802d0ede005475980eb1d3e072a00ace83002a1ddc00f402da15e010432b8c611d0600540018001034600b201ac74b00630474084402d841a1dd413485971d6618442cb8eb3003f147c0a34015800601040fd90af1d06195c6308015005a4e8c2cb820d006206ac5f6857502e2008c00f81ca806301048578e830cae318479d82b30b2e00c42b888cb03d100c6001820d0082195c0fd90af1d06318479d82b3002a4e8c01681cb0e2e165c98280350d3e4f9c018403580060834020865703f642bc7418c611e760acc00a93a3005a228c13881990b2e4c14376846128c23fec30f81cb0b2e1dac18e8611254a232c24a8ecb027603a40ed806080631f54075402d8ede4e8a00ad0af1e76010432b8c6105663a0c34590af1ca23cec020865718c20acc020865718c207ec106800103461dd42df817f04d1000e01d8003002a195c8578e8318c23cec04b82b2803f1dac18e4015802601ba001c013000601ba009c0010345000e00081a31d0642bc2cb803b0cae318490581fb041a34d40e58003012a1fcc11c87751c6608b441c826903621ddc37680470b5a0da406d816d0115000e74184650076195c630920b215e07ec69a800312621fcc04381090396035c0d88015039602b43768cf3247206dc90f40038b2e08340008775274609a40018155024232d433486ec800704241168223255a035a000c00100de00ac00181c11e85000e000806f0caa00b4000c00300021032001c6e905720504328802b007208dc00f86c30eee042405481e5028d000601a8077005600043ac803100720164001801300ea0f2401e937880eb06fc1a981430ca200e411b827300ee1a6405985cf0ada1b7c0c64003806219440158039046e0d4c03b8003003e1ddc0a34059806219440158039046e0d4c03b801f0eee0164001814680b3016400f802b046600c41a98651028607043ac8109000206fc2e780af01ad0166015803106a6050c3288039046e09cc3ac803500ee00040c880b100b100d60158001006900c6000809e803f007c3728030806b102c04f40318062000404f801e8063007c328807502261ddc03a8031003e194403b80010eda1dbc361851f060a11ec140811d083208dc8578143014620e42cb85cf015e00d2051c14303b6011c2cf839f01460ab203ac01f0dd2052c00f86510056070403a816481d307640884075803e05e44d440598ca21a6405986dd00e9007e037802d0caa03a402c851f003e0c1408e8095046d01663bb802d01d201bc02c84bf09d2459202cc06f081600b400080e90ed60f8c08c81cb04a6050c1a58721215e03ec08e8059125e173c0ed80470b3e1e0a07dc51f01d301bc08c814b1d06041c07480fb020500b601681ca81d3113c074411982f24d4a089c0950b8104460ed81dd036903fe0a7800722e500f61a28472805b000432d877480031dcc2f785f1005a42bc00080ff007a052c081844f020f336c08c8dae820736cc08c8cde807b0004016877301fe00ac01e85b7022a138404a85c10c2a185c82b899081ff00b407dc40b005500f63b985ef0be200b4857800109c217ac08480a90296051c3b8859f007a102c3258479087603fc3458279066d00f608480a90296138485781470b3e11ec23b8097087603fc01e8f42815313d42788112805b1dcc03740018ee601bc07d85eb0ee61dc42f785f1015200ac8578103005a0002081c9b1085607fc19b40a98ee602a207dc0fb0212) (ReplayFast.packedGroup 6 0x5603985950121004603480c3001b0054006868100210036006809f012e10e40858015129614ec213848d0b7a170c03b81cb0dda38bc334866b062a15f4054829901363c0a00ac00d0be2025c03b801b01464e4c7cb80150eae009c32b82168037003404b80770036027c21c848b01d603bc020806e8037006c03a8010803717c400680970dda006c9df86d8803f0964014401b801a17c404b9187010a41ba008c00d012e027c74b806e801b003409a801b0dfe01a407380c709fe19ec2a7828f110201e403f400d8112031c00d8011012e00042f8801f097a12242e585bd21a2089432a800d004a1ddc06f402580ee020c01192430292252c39584670de20652008c0e70be2025c0528001003e12f424480810eee19d4012848b0b9616f486880110036195437f800d00ee03840b9803300c205fc0cf804880c3001c0708225061e0f342c780610352368417b80a081030294000801f004a025c2f884bd091612242e585bd21a20894008801b0caa003403b86110dd60384019830f079a02040d48dd8810303840b986ff00ee02040bf804981d6012460c80ca8103001c2c78061a60a45cca4c80a08067172c01991791d55009630880de803f000411280110036195427080770952009400f80910a7601a400886ff00c2037c00082250022020c2f880e10bfe03a48e64061800e163c06f930501c2359401c806122e61d02030c0071102220c78b880f0c16037479f81bc803f007c03080850102037c07085ff02e60b7c2be40258036009407340cd816e166404840cb8de2157c2be401b81ce006c09a867b000e031c3758db305fe033200dc06901ce031c00381771f2e16fc2e280971fea4e4c052800d0be2000400d8d25048e154c1ab401b812e042c9c98077014617c400080cb044e027400a8091022a006c2a380de8037001c0c58843003605b40ce8dd2822b17c404b80a51f2e16fc2e28ff52726091a089c271005102a603b81270532481a008c5f1012e170c0fd84bc801b004400681291cea0ef4052c0970395004600680110eb21d5c052401180d2004425480a91d9617fc07080c681530034329910c8023044c371800d012e0044736806e80231bd42f88097000201dc38e854505623afc0928d6f02aa02a418680112769044e034800d0dea044c395859901be031a089c00d0caa022604b806e801b17c404b807701464e4c7cb832706461d5c0068113011200542b286eb0dc6423c11c82168227039c2f8809706123c7c03b80a327260c9c006808901220272050c0070199022600c80890cae0272044cf970eae4e4c151808880bf42c4050405980b2017a088c579032e023a086c07100ea068202fc05f0045042e2db90a2821319442e041078dd201ba081c0510fea023a080c007038d03f61e0803881cb0144072409989de24b45e182d905d20262046c715011a0e5207dd3e5026e03c409a880527bd01ee38485250e6a407476688f110ee018c225840f00f610d404540f5a92a0572079c0c903d903be329809081db212c42787f7108e23a482290f081cb023c3a3808a812b03d404a40e381ea03b2070c0f50275037e07a814681b703d409840c981c20422038c0710211024e0498108818f146408440c58a1a042205fc521021102f60f78108816b037c08440b181c6042203ec07d021102ae0f38108809709cc02540a981fa4352052c6f305e9028e00082ae813f000434e409d8002132204bc00106d50256224809c81231124218408f88fe052a045c4790295021e237814a810b106c0a5408188c2052a03ac68b029501c604a814a80d710840a5406188d6052a02fc08502950166047814a80af165c0a54051887e052a024c077021d010e44580f6807b224409540399346014201bc85b05b500b600080c2803b09ec138827d0051003e2e485cb125e0f1a003c03902c200f4003805d007a030c021802d0bfa00e40078007019200741c9839900be04d47258c3f0a5216640228159001203140a2401d80021764021802d035e00e4007800710be21344278e49103e0074084853702fa00dc067804900be3cec0a68c3f0296410c4a284ef00d604b437f822306aa04d4189867b001247d410e404990be213472480070192010c0168039001e3ecc61f8045001203146e94045803600043ac88c90202063c087403790be212c0788007006e010a00ec85f109603c4021800701a243cc00e4043830e00f6005802d805a00fa01cc02d007e002c01c402d805a00f4069402d805a015a01ec02d000e07cc02e81610b1603640c392c9109603c401bd0f5003b30dc00e8050805b00dc3bb8207092e18040078007018e04cc01e814b0086042405f802d03c203dc61f859d072605442f3903f09e60112021c03d0296010c06c8230808700dc0038bc310621f440f781f502c2413c07b403d806e1ddc1038601018e04cc24285e30bf617dc260800f000e166c28d803d019207bc0b081af03ea03dc30688ff0f921f2c07881391416211c61f8529008647bca108051062601c402480590e621554760878901e61d2414a83c880b3045402c805b087a03cc13580e480b3164c58f847e80930c4c024818102f60c1c2e480b4809301c418985292036074400883c91e120204961838100c100f601b851b021202fc2738cdc806f001c0348240801f012400781eb02c2)) (q (ReplayFast.packedGroup 6 0x221c303803d109a213c42b8e49108e203c9ef813500760e640698001008a009c01a81330e2249bc995928706ce04b433a80b7081e017a001c00702fa00240018d8d109620b400980990085004e00480031b1a215c4078013007a0f547d6803f001218046c6884f1e4a211c42587f709de011c2fa80c50162010c18888e905a22f02009c0030052002430080470b1600cc06780b1000e00fc69d817c8007001c01480090c02011c01180c9002e000c019804b001a033c0be802d0c12005436980130dda01bc325813d003600740874017801218040238029000600cc058803e8007001c004858b02fa00f402185d5002e0f5430382ef05e604d403880ed00ea000c079402f800e05840eb817c8013009405d80bd02c2002c021803f001216542f3802f00a600f2017c025014202ec05e81610eee002c003804302c600fc0be8207020210a4975802f01b204d408f83910219002600380a1004a02ec0218029017e02f40b08163001600fc0be8777040e17e400480270266210409680390022040497580fa8073001c0be803d01fe4904039807a802b00541cb81ca8053001c01c8029014200942c5817d0baa47c201cc0a1017a02ec02b4009800e081c27e80c1187e03dc171819a800f01a40618001000e025c004400f801e00e2022c0450071006e00d803880ab093401c404fa3b600e2025c45f007101061d5858280530eac0144037825e00e201ac105007100ce7bf803880631d6c01c4023837600e200ec31f007100461898038801b0fa401c40078022001c1ca8fdb0bba039c00e806901c217fc06f81cb00de08540c1800d0be23cec011822321a2091c01b858f026a03fc036867b00aa0bfc0504023801a0d3c04e40118056041c10680110dd2072a008c01d020e102c03480e101be05cc01184b102121a6432886df06520042011c01d020e01a406f84ff000a03840b981a704a6012c37181688023123c2ff81d3048641940dd86a500210076063801c803f3c2401c401d80d200b41ca8008802b0a5c01c4009801212e2008c5ff0772418a004c00300dd001e0018106800b02b402780e28007195c020801f003a000c026801e8007001c00f8009000a000c74b8069040e04cc38580491bce09ec47740098012007c008800501b6183432b8041002a17ec00380031d2e07ec1068541070a0b848659035003a01d408180e90046173c0578832803b01a43154009858a007a002c0071d2e096400e8031000e000c10381330e16007c05e8e970cae010400a85fb04b207ec1068ddf1b422d8c66782e11d12432c034862b00e2040c6408035000a08ac3f383c90602002492e85168063001c74b82751b4235ac16986e11bb9007e00380030185004600380110cae010431580071d2e00c40f2827d04e2007a018c0071d2e195c020862b00ea00c40038e970cae010431581e50006081c09980cd009a023c05d90b10e1601247288e008063001c74b8657008218ac0f28003040e04cc06682590e1601d401881131bbe39440d5403182e6044407080c8800700340014007806600c485780070bce08b40f580bb0c22002c024816101a248f46824033806200ca003c031215e001c06f85e7045a2d8c024c00b0092019c273803e809309042738116800f00c400180c303f6195c0208031215e000c3158049000e00e405e80a100af145c7c68042800f088c09a8059008e001c05383cd00160284017c517008600fc7cd8163117d001e02c80470136015c1118143026a4b340808d6d1b46001c130802e80b302f40614049806242bc02082232832195c96d8ebd0067000c061403180d208a40198031010e01a402480410446083414f808d09761fb4246805912260d147cb80c280ab09bc29387448063012432b804101223e3c37f82231e7601a40198063006200e40a181fb081e04d4103867b00aa016c33d858f00c61eec21a8c9e80b7163c398873d015621dc43f888101e2396c78b845b267e156c02e8ef303f1015609a8657008219ec2c780cd028607ec04a87f5009e0154398873d10fe220472d8f1708ba500431c807e806701a4024865700820334111814303f6083414f803300b6024403c806100ca008c18e81ca80b7039c019822300820a7c02480310fda050c0fd80b90b9d00ce0208657019a00cc02d80910446010414f80e70e29016e111815100f206ac0b980e0809317a42f880c2806301a41118041053e016c32b80cd006201240a181fb01c206ec0e5807d095a4cda03ed25100fa06940d880d680fb01f40f1803480fb05cc0dd8bb5078a0cf40d5405b806201a406f403180b6088c0208031053e072c14a80690092083403e802303263a7203ec05b006201a405a804680b7088c024803100d2031c020829f039601f414b87ed0286195c0fd820d0126033492880210156016c760808f027a0b7408786f902ad01f60208657041a02442f6807d019a49440a880790362087c0d5407d8326011c74e81df016a0cba018c0c7006101e6a0c92db1e4101860208657019a05d47c78151069606aa018c223008200c414f80690fda08a402481430082195c0fd820d0126494403e809102d6008c03085ed01660ee2030c3c927b6070a024c759047900ce063808c8027004c0614007800e084a002c007000900a6003818a804f001c53c4025800e29f200dc0f90789) (q (ReplayFast.packedGroup 3 0x48f43088cfa800b0004005803f01aa019c17b8005086e20c43d487bd03d6010a002c0070002002c01f80d50eee012417b804d00e607ac3068043001203d401e8d0b02a600340028eb1028209ec714400d805607ac0f181db001a01046f6400d800e14a403985fb001e173c018800d01c60064056801f234a210c02a400d8a523b040288739011601ac01b4009800e000402681eb008601cc005803f0bee019c3bb82070bc20bdc0138709229200e44208f8902660034019812d002203f40a9804f03620394010400380020bdc003800102fa3ec4a0940018142001c00180ab0012162c014802f00ee00fc0be81610baa) (ReplayFast.packedGroup 0 0x508003004a001c005800105ee012401f80d5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31991 : (runProg 6 (evenMask 217) (s31991,get4 s31991 0) p31991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h63 h64 h70 h78 h80 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z828 80),Z5027,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z6404 u88 88),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨Z2435,(R (R Z7785 u30 30) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z174,Z3863,Z174,Z174⟩,⟨(R Z1036 u88 88),Z5197,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1889,(R (R (R Z6839 u28 28) u30 30) u94 94),Z1889,Z1889⟩,(R u120 Z2661 120)⟩,⟨⟨Z363,Z4348,Z363,Z363⟩,⟨(R Z1227 u56 56),(R (R Z5508 u63 63) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2079,(R (R (R Z7128 u28 28) u30 30) u94 94),Z2079,Z2079⟩,(R u60 Z2947 60)⟩,⟨⟨(R u107 Z558 107),Z4789,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1404,(R (R Z5852 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z7552,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R Z5068 u78 78),Z908,Z908⟩,⟨Z1771,(R (R (R Z6534 u28 28) u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2512 113)⟩,⟨⟨Z192,Z4010,Z192,Z192⟩,⟨Z1093,Z5256,Z1093,Z1093⟩,⟨Z1962,Z6872,Z1962,Z1962⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z434 65),Z4572,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1299,(R (R Z5646 u63 63) u127 127),Z1299,Z1299⟩,⟨(R u120 Z2095 120),(R (R Z7228 u28 28) u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2991⟩,⟨⟨Z605,Z4860,Z605,Z605⟩,⟨Z1456,(R Z6032 u70 70),Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R (R (R (R Z7643 u28 28) u30 30) u88 88) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z953 23),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u107 Z1827 107),(R (R Z6586 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2531 49)⟩,⟨⟨Z263,(R (R Z4119 u63 63) u127 127),Z263,Z263⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z5312 u63 63) u127 127),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z1996,(R (R (R Z6962 u30 30) u70 70) u94 94),Z1996,Z1996⟩,(R u120 Z2773 120)⟩,⟨⟨Z480,(R (R Z4648 u63 63) u127 127),Z480,Z480⟩,⟨Z1337,(R (R Z5716 u63 63) u127 127),Z1337,Z1337⟩,⟨Z2201,(R (R Z7424 u28 28) u88 88),Z2201,Z2201⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R Z665 u78 78),(R Z4912 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1513 u94 94),Z6145,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),(R Z7673 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3455⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z995,(R (R (R Z5156 u63 63) u78 78) u127 127),Z995,Z995⟩,⟨Z1864,(R Z6781 u88 88),Z1864,Z1864⟩,(R u113 Z2602 113)⟩,⟨⟨Z333,Z4232,Z333,Z333⟩,⟨(R u23 Z1164 23),(R (R Z5396 u63 63) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2049,(R (R (R Z7005 u30 30) u70 70) u94 94),Z2049,Z2049⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨(R u43 Z516 43),(R (R Z4750 u63 63) u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1382 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2226 107),(R (R Z7502 u28 28) u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3158⟩,⟨⟨(R u80 Z756 80),Z4958,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u23 Z1589 23),(R (R Z6314 u30 30) u94 94),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2337 45),(R Z7741 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6420,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7792 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3873,Z178,Z178⟩,⟨(R Z1040 u88 88),Z5210,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1918 109),(R (R Z6849 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2670⟩,⟨⟨Z372,(R (R Z4466 u63 63) u127 127),Z372,Z372⟩,⟨Z1275,(R (R Z5607 u63 63) u127 127),Z1275,Z1275⟩,⟨(R u120 Z2083 120),(R (R Z7137 u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u60 Z2958 60)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4828,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1410,(R (R Z5868 u63 63) u127 127),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z7578 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z923,(R Z5078 u78 78),Z923,Z923⟩,⟨Z1776,(R Z6554 u28 28),Z1776,Z1776⟩,(R u113 Z2517 113)⟩,⟨⟨(R u1 Z213 1),Z4044,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1098,Z5260,Z1098,Z1098⟩,⟨Z1970,(R (R (R Z6892 u30 30) u70 70) u94 94),Z1970,Z1970⟩,Z2742⟩,⟨⟨(R u65 Z449 65),(R (R Z4587 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5664,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7255 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u80 Z610 80),Z4868,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1465 u124 124),(R Z6070 u70 70),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2307 45),(R (R Z7649 u28 28) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,(R Z5133 u78 78),Z971,Z971⟩,⟨Z1837,(R (R Z6594 u30 30) u94 94),Z1837,Z1837⟩,(R u113 Z2551 113)⟩,⟨⟨Z270,(R Z4144 u78 78),Z270,Z270⟩,⟨(R u23 Z1150 23),Z5350,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2020,(R (R Z6976 u70 70) u88 88),Z2020,Z2020⟩,Z2777⟩,⟨⟨Z489,(R (R Z4691 u63 63) u127 127),Z489,Z489⟩,⟨Z1347,Z5741,Z1347,Z1347⟩,⟨Z2205,(R (R (R Z7444 u28 28) u30 30) u94 94),Z2205,Z2205⟩,Z3105⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4920 u63 63) u78 78) u127 127),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1517 u94 94),Z6174,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R (R (R Z7688 u28 28) u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩⟩,⟨⟨⟨Z158,Z3810,Z158,Z158⟩,⟨Z1002,(R Z5166 u78 78),Z1002,Z1002⟩,⟨Z1873,(R Z6794 u88 88),Z1873,Z1873⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z347 u87 87),(R (R Z4249 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1168 23),(R (R Z5417 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2054,(R Z7017 u70 70),Z2054,Z2054⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R u43 Z525 43),(R Z4756 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1386,(R (R Z5788 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u107 Z2230 107),Z7517,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u80 Z809 80),Z4985,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1610,Z6330,Z1610,Z1610⟩,⟨(R u109 Z2357 109),(R Z7761 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5056 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1742,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1742,Z1742⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7820,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z184,Z3878,Z184,Z184⟩,⟨(R u23 Z1056 23),Z5235,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1931 109),(R (R Z6853 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z378 u16 16),Z4508,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1280,Z5615,Z1280,Z1280⟩,⟨(R u120 Z2087 120),Z7146,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u60 Z2962 60)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4840,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1441,Z5976,Z1441,Z1441⟩,⟨(R u43 Z2251 43),(R (R Z7597 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,(R Z5089 u78 78),Z928,Z928⟩,⟨Z1781,(R (R Z6572 u30 30) u94 94),Z1781,Z1781⟩,Z2522⟩,⟨⟨(R u65 Z237 65),(R Z4052 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,Z5272,Z1105,Z1105⟩,⟨Z1983,(R (R (R Z6908 u30 30) u70 70) u94 94),Z1983,Z1983⟩,(R Z2757 u56 56)⟩,⟨⟨Z465,(R (R Z4620 u63 63) u127 127),Z465,Z465⟩,⟨Z1317,(R (R Z5679 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2155,(R (R Z7261 u30 30) u94 94),Z2155,Z2155⟩,Z2999⟩,⟨⟨(R u45 Z627 45),(R (R Z4882 u63 63) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1489 u30 30),Z6112,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2312 45),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u87 87),(R Z5141 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1850,Z6630,Z1850,Z1850⟩,(R u113 Z2555 113)⟩,⟨⟨(R u23 Z308 23),(R Z4168 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1154 23),Z5363,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2035,(R (R Z6993 u28 28) u70 70),Z2035,Z2035⟩,Z2785⟩,⟨⟨Z501,(R (R Z4706 u63 63) u127 127),Z501,Z501⟩,⟨(R Z1354 u94 94),Z5753,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2214 43),(R Z7451 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z746 u16 16),Z4927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1574 23),(R (R Z6200 u30 30) u94 94),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨Z2329,(R (R Z7703 u30 30) u94 94),Z2329,Z2329⟩,Z3467⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,⟨Z1017,(R Z5173 u78 78),Z1017,Z1017⟩,⟨Z1877,Z6801,Z1877,Z1877⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z351 u87 87),Z4280,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1204 23),Z5448,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2062,Z7089,Z2062,Z2062⟩,(R u113 Z2921 113)⟩,⟨⟨(R u107 Z542 107),(R Z4766 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1392,(R (R Z5816 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2235 107),(R Z7526 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u80 Z813 80),Z5002,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1625,Z6352,Z1625,Z1625⟩,⟨(R u109 Z2363 109),(R (R Z7772 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R Z5062 u78 78),Z895,Z895⟩,⟨Z1756,(R Z6482 u88 88),Z1756,Z1756⟩,(R u113 Z2508 113)⟩,⟨⟨Z188,Z3976,Z188,Z188⟩,⟨Z1088,(R (R Z5246 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1953,Z6861,Z1953,Z1953⟩,(R u113 Z2714 113)⟩,⟨⟨(R u80 Z388 80),(R (R Z4552 u63 63) u127 127),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1286,(R (R Z5637 u63 63) u127 127),Z1286,Z1286⟩,⟨(R u120 Z2091 120),Z7167,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2979⟩,⟨⟨(R u80 Z597 80),Z4851,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1447,Z5998,Z1447,Z1447⟩,⟨(R u107 Z2272 107),(R (R Z7601 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R Z5117 u78 78),Z933,Z933⟩,⟨(R u43 Z1802 43),(R (R Z6577 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u49 Z2526 49)⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1992 u70 70),(R Z6939 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2768⟩,⟨⟨Z472,Z4644,Z472,Z472⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5697 u63 63) u127 127),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2178,Z7405,Z2178,Z2178⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z4903 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,(R Z6132 u28 28),Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,(R Z5149 u78 78),Z989,Z989⟩,⟨Z1859,(R Z6724 u70 70),Z1859,Z1859⟩,(R u49 Z2576 49)⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1158 23),(R (R Z5381 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2044,(R (R (R Z7001 u30 30) u70 70) u94 94),Z2044,Z2044⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨(R Z508 u78 78),(R (R Z4730 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1358 u94 94),Z5763,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z7459 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u80 Z751 80),Z4942,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u23 Z1580 23),Z6222,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2333 45),(R (R (R Z7736 u28 28) u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3496⟩⟩,⟨⟨⟨Z166,Z3859,Z166,Z166⟩,⟨Z1024,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1024,Z1024⟩,⟨Z1885,(R Z6821 u88 88),Z1885,Z1885⟩,(R u60 Z2642 60)⟩,⟨⟨Z356,Z4307,Z356,Z356⟩,⟨Z1212,(R (R Z5487 u63 63) u127 127),Z1212,Z1212⟩,⟨(R Z2075 u56 56),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u107 Z551 107),Z4774,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,(R (R Z5837 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u107 Z2239 107),(R (R Z7534 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5013,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6368 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7778 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R Z829 u78 78) 80),(R (R Z5028 u63 63) u127 127),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1678,(R Z6412 u28 28),Z1678,Z1678⟩,⟨(R Z2456 u64 64),(R (R Z7787 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z175,Z3864,Z175,Z175⟩,⟨(R Z1037 u88 88),Z5206,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1890,(R Z6840 u28 28),Z1890,Z1890⟩,Z2664⟩,⟨⟨Z365,Z4440,Z365,Z365⟩,⟨Z1254,Z5592,Z1254,Z1254⟩,⟨Z2080,(R Z7129 u28 28),Z2080,Z2080⟩,(R u60 Z2949 60)⟩,⟨⟨Z559,Z4790,Z559,Z559⟩,⟨Z1407,Z5855,Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z7561,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R Z5071 u78 78),Z920,Z920⟩,⟨Z1772,(R (R (R Z6536 u28 28) u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2513 113)⟩,⟨⟨Z193,Z4012,Z193,Z193⟩,⟨(R Z1094 u87 87),(R (R Z5257 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,(R Z6887 u70 70),Z1964,Z1964⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z437 65),Z4584,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R (R Z5652 u63 63) u127 127),Z1302,Z1302⟩,⟨Z2097,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2097,Z2097⟩,Z2992⟩,⟨⟨Z606,Z4861,Z606,Z606⟩,⟨(R Z1461 u124 124),(R (R Z6062 u28 28) u70 70),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z7644 u28 28) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3394⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3733,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u23 Z954 23),(R Z5127 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u107 Z1828 107),(R (R Z6588 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2532 49)⟩,⟨⟨Z267,(R (R Z4120 u63 63) u127 127),Z267,Z267⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5326 u63 63) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2006,(R (R (R Z6972 u28 28) u70 70) u88 88),Z2006,Z2006⟩,(R u120 Z2774 120)⟩,⟨⟨Z483,(R (R Z4672 u63 63) u127 127),Z483,Z483⟩,⟨Z1341,(R (R Z5724 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2202,(R (R (R Z7425 u30 30) u88 88) u94 94),Z2202,Z2202⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z676,(R Z4914 u78 78),Z676,Z676⟩,⟨(R Z1514 u94 94),Z6152,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),(R Z7674 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z996,(R Z5157 u78 78),Z996,Z996⟩,⟨Z1866,(R (R Z6784 u30 30) u94 94),Z1866,Z1866⟩,(R u113 Z2603 113)⟩,⟨⟨Z335,Z4236,Z335,Z335⟩,⟨(R u23 Z1165 23),(R (R Z5402 u63 63) u127 127),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2050,(R (R (R Z7006 u30 30) u70 70) u94 94),Z2050,Z2050⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R u43 Z519 43),(R Z4751 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1383 u28 28),Z5777,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2227 107),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z4965 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1599,(R (R Z6316 u30 30) u94 94),Z1599,Z1599⟩,⟨(R u45 Z2338 45),(R Z7742 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5045,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6440,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7797,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3874,Z179,Z179⟩,⟨(R Z1041 u88 88),Z5211,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1924 109),(R (R Z6850 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2673 120)⟩,⟨⟨(R Z374 u16 16),(R (R Z4468 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1276,Z5608,Z1276,Z1276⟩,⟨Z2084,(R (R Z7139 u30 30) u94 94),Z2084,Z2084⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z587 u16 16),Z4836,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1411,Z5960,Z1411,Z1411⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R (R Z7588 u28 28) u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z5079 u78 78),Z924,Z924⟩,⟨Z1777,(R Z6558 u28 28),Z1777,Z1777⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4045 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R (R Z5267 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1975,(R Z6895 u70 70),Z1975,Z1975⟩,Z2751⟩,⟨⟨Z455,(R (R Z4588 u63 63) u127 127),Z455,Z455⟩,⟨Z1307,Z5666,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7257 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z615,(R (R Z4875 u63 63) u127 127),Z615,Z615⟩,⟨Z1466,(R Z6072 u70 70),Z1466,Z1466⟩,⟨(R u45 Z2309 45),(R (R Z7650 u28 28) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R (R (R Z5137 u63 63) u78 78) u127 127),Z972,Z972⟩,⟨Z1841,(R (R Z6596 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2552 113)⟩,⟨⟨Z271,(R Z4152 u78 78),Z271,Z271⟩,⟨(R u23 Z1151 23),(R (R Z5351 u63 63) u127 127),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2021,(R (R Z6977 u70 70) u88 88),Z2021,Z2021⟩,Z2778⟩,⟨⟨Z495,(R (R Z4692 u63 63) u127 127),Z495,Z495⟩,⟨Z1348,(R (R Z5742 u63 63) u127 127),Z1348,Z1348⟩,⟨Z2206,(R Z7447 u28 28),Z2206,Z2206⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4922,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1518,Z6178,Z1518,Z1518⟩,⟨(R u109 Z2326 109),(R Z7691 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3463⟩⟩,⟨⟨⟨Z159,Z3813,Z159,Z159⟩,⟨Z1005,(R Z5167 u78 78),Z1005,Z1005⟩,⟨Z1874,Z6795,Z1874,Z1874⟩,(R u113 Z2613 113)⟩,⟨⟨Z348,(R (R Z4250 u63 63) u127 127),Z348,Z348⟩,⟨(R u23 Z1172 23),Z5431,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2056,(R Z7022 u70 70),Z2056,Z2056⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R u43 Z530 43),(R Z4757 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1387,(R (R Z5795 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u107 Z2232 107),(R (R (R Z7522 u28 28) u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R u80 Z810 80),(R (R Z4990 u63 63) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6332,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2358 109),(R (R Z7769 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5058 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1749,Z1749⟩,⟨(R u49 Z2505 49),Z7824,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,⟨(R u23 Z1057 23),Z5238,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1936 109),Z6856,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z379 u16 16),(R (R Z4510 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R (R Z5616 u63 63) u127 127),Z1281,Z1281⟩,⟨Z2088,Z7150,Z2088,Z2088⟩,Z2965⟩,⟨⟨(R u80 Z592 80),Z4844,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1442,(R Z5984 u88 88),Z1442,Z1442⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7598 u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,(R Z5090 u78 78),Z930,Z930⟩,⟨Z1782,(R (R Z6573 u30 30) u94 94),Z1782,Z1782⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R (R Z5276 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1986,(R (R Z6934 u70 70) u88 88),Z1986,Z1986⟩,(R u120 Z2762 120)⟩,⟨⟨Z466,Z4624,Z466,Z466⟩,⟨Z1327,(R (R Z5686 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2175,(R (R Z7263 u30 30) u94 94),Z2175,Z2175⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u45 Z628 45),(R (R Z4893 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1490 u30 30),Z6114,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2313 109),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u87 87),(R Z5142 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,Z6682,Z1853,Z1853⟩,(R u113 Z2556 113)⟩,⟨⟨Z309,(R Z4172 u78 78),Z309,Z309⟩,⟨(R u23 Z1155 23),(R (R Z5372 u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2038,(R (R Z6995 u28 28) u70 70),Z2038,Z2038⟩,Z2787⟩,⟨⟨Z505,(R (R Z4707 u63 63) u127 127),Z505,Z505⟩,⟨(R Z1355 u94 94),Z5755,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z7453 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z747 u16 16),Z4929,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,Z6206,Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R (R (R Z7733 u28 28) u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩⟩,⟨⟨⟨Z163,Z3848,Z163,Z163⟩,⟨Z1018,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1018,Z1018⟩,⟨Z1878,(R (R Z6809 u30 30) u94 94),Z1878,Z1878⟩,Z2626⟩,⟨⟨(R Z352 u87 87),Z4284,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1206 23),(R (R Z5453 u63 63) u127 127),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2064,Z7091,Z2064,Z2064⟩,(R u113 Z2924 113)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4767 u63 63) u78 78) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1394,(R (R Z5822 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u107 Z2236 107),(R (R Z7531 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u80 Z820 80),Z5006,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R Z6356 u88 88),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2381 u78 78),(R (R Z7773 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,(R Z5063 u78 78),Z904,Z904⟩,⟨Z1768,(R Z6484 u88 88),Z1768,Z1768⟩,(R u113 Z2509 113)⟩,⟨⟨Z189,Z3984,Z189,Z189⟩,⟨(R Z1089 u87 87),Z5248,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1955,Z6863,Z1955,Z1955⟩,(R u113 Z2718 113)⟩,⟨⟨(R u80 Z397 80),Z4558,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1287,Z5638,Z1287,Z1287⟩,⟨(R u120 Z2092 120),(R (R Z7193 u30 30) u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2982⟩,⟨⟨(R u80 Z602 80),Z4857,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1450,Z6000,Z1450,Z1450⟩,⟨(R u107 Z2273 107),(R (R Z7602 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z5121 u78 78),Z934,Z934⟩,⟨(R u107 Z1815 107),(R (R Z6578 u30 30) u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2527 49)⟩,⟨⟨Z258,Z4116,Z258,Z258⟩,⟨Z1128,(R (R Z5302 u63 63) u127 127),Z1128,Z1128⟩,⟨(R Z1993 u70 70),(R (R (R Z6950 u30 30) u70 70) u94 94),(R Z1993 u70 70),(R Z1993 u70 70)⟩,Z2769⟩,⟨⟨Z475,(R (R Z4645 u63 63) u127 127),Z475,Z475⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R Z5701 u63 63) u127 127),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2195,Z7406,Z2195,Z2195⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u109 Z660 109),(R Z4905 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,(R (R Z6134 u30 30) u94 94),Z1507,Z1507⟩,⟨(R u109 Z2317 109),(R Z7661 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z5151 u78 78),Z990,Z990⟩,⟨Z1861,(R Z6725 u70 70),Z1861,Z1861⟩,(R u49 Z2579 49)⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨(R u23 Z1159 23),Z5382,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2046,(R (R (R Z7002 u30 30) u70 70) u94 94),Z2046,Z2046⟩,(R u120 Z2867 120)⟩,⟨⟨(R Z510 u78 78),(R (R Z4732 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1359 u94 94),Z5766,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2223 43),Z7468,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 Z752 80),Z4944,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u23 Z1583 23),Z6296,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2334 45),(R (R (R Z7737 u28 28) u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3498⟩⟩,⟨⟨⟨Z167,Z3860,Z167,Z167⟩,⟨Z1029,(R Z5185 u78 78),Z1029,Z1029⟩,⟨Z1886,(R Z6822 u88 88),Z1886,Z1886⟩,(R u60 Z2648 60)⟩,⟨⟨Z357,(R (R Z4310 u63 63) u127 127),Z357,Z357⟩,⟨Z1213,(R (R Z5493 u63 63) u127 127),Z1213,Z1213⟩,⟨Z2076,(R Z7112 u88 88),Z2076,Z2076⟩,(R u113 Z2937 113)⟩,⟨⟨(R u107 Z554 107),Z4779,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,Z5838,Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R (R Z7535 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5015,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6372,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7779 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5035 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6414 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z7788 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z176,Z3866,Z176,Z176⟩,⟨(R Z1038 u88 88),(R (R Z5207 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1892 45),(R Z6843 u28 28),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2666 120)⟩,⟨⟨Z366,Z4448,Z366,Z366⟩,⟨Z1255,(R (R Z5597 u63 63) u127 127),Z1255,Z1255⟩,⟨(R u120 Z2081 120),(R Z7131 u28 28),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u60 Z2950 60)⟩,⟨⟨Z565,(R (R Z4798 u63 63) u127 127),Z565,Z565⟩,⟨Z1408,(R (R Z5856 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7568 u28 28) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,(R (R (R Z5072 u63 63) u78 78) u127 127),Z921,Z921⟩,⟨Z1774,(R Z6545 u28 28),Z1774,Z1774⟩,(R u113 Z2515 113)⟩,⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5258,Z1095,Z1095⟩,⟨Z1965,(R (R Z6889 u70 70) u88 88),Z1965,Z1965⟩,Z2731⟩,⟨⟨(R u65 Z440 65),(R (R Z4585 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,Z5653,Z1304,Z1304⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7239 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u80 Z608 80),Z4866,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1462 u124 124),(R (R (R Z6066 u30 30) u70 70) u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7646 u28 28) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z960,(R Z5128 u78 78),Z960,Z960⟩,⟨(R u107 Z1830 107),(R (R Z6590 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2549 113)⟩,⟨⟨Z268,(R Z4124 u78 78),Z268,Z268⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z5344,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2017,(R (R (R (R Z6973 u30 30) u70 70) u88 88) u94 94),Z2017,Z2017⟩,(R u120 Z2775 120)⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨Z1342,(R (R Z5731 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2203,(R Z7429 u88 88),Z2203,Z2203⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4916 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1515 u94 94),Z6158,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7676 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩⟩,⟨⟨⟨Z146,Z3799,Z146,Z146⟩,⟨Z999,(R Z5163 u78 78),Z999,Z999⟩,⟨Z1867,Z6786,Z1867,Z1867⟩,(R u113 Z2604 113)⟩,⟨⟨Z341,Z4246,Z341,Z341⟩,⟨(R u23 Z1166 23),(R (R Z5407 u63 63) u127 127),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2051,(R (R (R Z7007 u30 30) u70 70) u94 94),Z2051,Z2051⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R u43 Z521 43),(R Z4752 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1384 u28 28),(R (R Z5778 u63 63) u127 127),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2228 107),(R Z7507 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z776,Z4979,Z776,Z776⟩,⟨Z1601,Z6318,Z1601,Z1601⟩,⟨(R u45 Z2339 45),(R Z7745 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5046 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6454 u28 28) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7798,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1042,Z5214,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R (R Z6851 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z375 u16 16),Z4484,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,Z5609,Z1278,Z1278⟩,⟨(R u120 Z2085 120),(R (R Z7141 u30 30) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z2960 60)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4837 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1412,Z5962,Z1412,Z1412⟩,⟨(R u43 Z2249 43),(R Z7593 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z5086 u78 78),Z926,Z926⟩,⟨Z1778,(R Z6560 u28 28),Z1778,Z1778⟩,(R u113 Z2519 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4047 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z5270,Z1101,Z1101⟩,⟨Z1980,(R Z6898 u70 70),Z1980,Z1980⟩,Z2754⟩,⟨⟨Z459,Z4592,Z459,Z459⟩,⟨Z1315,Z5667,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7258 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2997⟩,⟨⟨Z618,Z4878,Z618,Z618⟩,⟨(R Z1487 u30 30),Z6102,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2310 45),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3420⟩⟩,⟨⟨⟨Z113,Z3759,Z113,Z113⟩,⟨Z982,(R Z5138 u78 78),Z982,Z982⟩,⟨Z1847,Z6612,Z1847,Z1847⟩,(R u113 Z2553 113)⟩,⟨⟨Z273,(R Z4160 u78 78),Z273,Z273⟩,⟨(R u23 Z1152 23),Z5357,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2022,(R (R Z6982 u28 28) u70 70),Z2022,Z2022⟩,Z2779⟩,⟨⟨Z499,Z4704,Z499,Z499⟩,⟨Z1349,(R (R Z5746 u63 63) u127 127),Z1349,Z1349⟩,⟨(R u43 Z2212 43),(R Z7448 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4924,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1572,(R Z6194 u28 28),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z7697 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3464⟩⟩,⟨⟨⟨Z160,Z3816,Z160,Z160⟩,⟨Z1008,(R Z5170 u78 78),Z1008,Z1008⟩,⟨Z1875,(R Z6796 u28 28),Z1875,Z1875⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z349 u87 87),(R (R Z4251 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1174 23),Z5435,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2058,(R Z7025 u70 70),Z2058,Z2058⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u43 Z531 43),(R Z4758 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1388,(R (R Z5806 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R Z7523 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u80 Z811 80),Z4996,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6334,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2360 109),(R (R Z7770 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z5060 u78 78),Z883,Z883⟩,⟨Z1754,(R Z6464 u88 88),Z1754,Z1754⟩,(R u113 Z2506 113)⟩,⟨⟨Z186,Z3881,Z186,Z186⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1939,Z6857,Z1939,Z1939⟩,(R u113 Z2712 113)⟩,⟨⟨(R u80 Z384 80),(R (R Z4512 u63 63) u127 127),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1283,(R (R Z5624 u63 63) u127 127),Z1283,Z1283⟩,⟨(R u120 Z2089 120),Z7160,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2971⟩,⟨⟨Z593,Z4847,Z593,Z593⟩,⟨Z1444,(R Z5992 u28 28),Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R (R Z7599 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,(R Z5091 u78 78),Z931,Z931⟩,⟨Z1784,(R (R Z6574 u30 30) u94 94),Z1784,Z1784⟩,(R u49 Z2524 49)⟩,⟨⟨(R Z244 u70 70),Z4076,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1108,(R (R Z5284 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1990,(R (R Z6936 u28 28) u70 70),Z1990,Z1990⟩,(R u120 Z2763 120)⟩,⟨⟨Z470,Z4628,Z470,Z470⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R Z5692 u63 63) u127 127),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨Z2176,(R Z7399 u88 88),Z2176,Z2176⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u45 Z634 45),Z4896,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1491 u30 30),(R Z6124 u88 88),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2314 109),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z986,(R (R (R Z5147 u63 63) u78 78) u127 127),Z986,Z986⟩,⟨Z1856,(R (R Z6721 u28 28) u70 70),Z1856,Z1856⟩,(R u113 Z2557 113)⟩,⟨⟨(R u23 Z310 23),(R Z4184 u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1156 23),Z5373,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2041,(R (R Z6997 u28 28) u70 70),Z2041,Z2041⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z506 u78 78),(R (R Z4708 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1356 u94 94),Z5759,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2217 43),(R (R Z7456 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z748 u16 16),Z4935,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1577 23),Z6214,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2331 45),(R (R (R Z7734 u28 28) u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3491⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z1019,(R Z5178 u78 78),Z1019,Z1019⟩,⟨Z1879,(R (R Z6819 u28 28) u88 88),Z1879,Z1879⟩,Z2628⟩,⟨⟨Z353,Z4291,Z353,Z353⟩,⟨(R u23 Z1207 23),(R (R Z5463 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2067,(R (R Z7098 u30 30) u94 94),Z2067,Z2067⟩,(R u113 Z2928 113)⟩,⟨⟨(R u107 Z547 107),Z4769,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1395,(R (R Z5827 u63 63) u127 127),Z1395,Z1395⟩,⟨(R u107 Z2237 107),(R (R Z7532 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u80 Z821 80),(R (R Z5011 u63 63) u127 127),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6364 u28 28),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7776 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3653,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R Z5066 u78 78),Z905,Z905⟩,⟨Z1769,(R (R Z6498 u30 30) u94 94),Z1769,Z1769⟩,(R u113 Z2510 113)⟩,⟨⟨Z190,Z3988,Z190,Z190⟩,⟨(R Z1090 u87 87),Z5250,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1956,Z6864,Z1956,Z1956⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4560,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1292,(R (R Z5642 u63 63) u127 127),Z1292,Z1292⟩,⟨Z2093,(R Z7217 u28 28),Z2093,Z2093⟩,Z2989⟩,⟨⟨(R u80 Z603 80),(R (R Z4858 u63 63) u127 127),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1451,Z6012,Z1451,Z1451⟩,⟨(R u107 Z2275 107),(R (R Z7603 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R Z5122 u78 78),Z936,Z936⟩,⟨(R u107 Z1818 107),(R (R Z6582 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2528 49)⟩,⟨⟨Z261,(R (R Z4117 u63 63) u127 127),Z261,Z261⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5305,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨(R Z1994 u70 70),(R Z6956 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 Z2771 120)⟩,⟨⟨Z477,(R (R Z4646 u63 63) u127 127),Z477,Z477⟩,⟨Z1335,(R (R Z5707 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2199,(R Z7413 u28 28),Z2199,Z2199⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z4906 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,(R (R Z6136 u30 30) u94 94),Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R Z7667 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R Z5152 u78 78),Z992,Z992⟩,⟨Z1862,(R (R Z6739 u30 30) u94 94),Z1862,Z1862⟩,(R u49 Z2587 49)⟩,⟨⟨Z330,Z4221,Z330,Z330⟩,⟨(R u23 Z1162 23),(R (R Z5389 u63 63) u127 127),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2047,(R (R (R Z7003 u30 30) u70 70) u94 94),Z2047,Z2047⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R Z511 u78 78),Z4734,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,(R (R Z5767 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u43 Z2224 43),Z7469,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z753 80),Z4950,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1584,(R Z6304 u88 88),Z1584,Z1584⟩,⟨(R u45 Z2335 45),(R (R (R Z7738 u28 28) u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3515⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,⟨Z1030,(R (R (R Z5186 u63 63) u78 78) u127 127),Z1030,Z1030⟩,⟨Z1887,(R Z6824 u88 88),Z1887,Z1887⟩,(R Z2651 u56 56)⟩,⟨⟨Z359,(R (R Z4312 u63 63) u127 127),Z359,Z359⟩,⟨Z1215,(R (R Z5498 u63 63) u127 127),Z1215,Z1215⟩,⟨Z2077,(R Z7114 u88 88),Z2077,Z2077⟩,Z2942⟩,⟨⟨(R u107 Z556 107),Z4782,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1401,(R (R Z5842 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u107 Z2241 107),Z7546,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5016,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u128 Z1658 128),Z6384,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7782 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5041 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6416 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7791 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3868,Z177,Z177⟩,⟨Z1039,Z5209,Z1039,Z1039⟩,⟨Z1913,(R (R Z6848 u30 30) u94 94),Z1913,Z1913⟩,(R u120 Z2667 120)⟩,⟨⟨Z369,Z4464,Z369,Z369⟩,⟨Z1267,Z5602,Z1267,Z1267⟩,⟨Z2082,(R Z7134 u28 28),Z2082,Z2082⟩,(R u60 Z2957 60)⟩,⟨⟨Z567,(R (R Z4812 u63 63) u127 127),Z567,Z567⟩,⟨Z1409,(R (R Z5862 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u43 Z2246 43),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,(R Z5075 u78 78),Z922,Z922⟩,⟨Z1775,(R Z6552 u28 28),Z1775,Z1775⟩,(R u113 Z2516 113)⟩,⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5259,Z1096,Z1096⟩,⟨Z1967,(R (R Z6891 u28 28) u70 70),Z1967,Z1967⟩,Z2734⟩,⟨⟨(R u65 Z446 65),(R (R Z4586 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,(R (R Z5662 u63 63) u127 127),Z1305,Z1305⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7248 u28 28) u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u80 Z609 80),(R (R Z4867 u63 63) u127 127),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1464 u124 124),(R (R (R Z6068 u30 30) u70 70) u94 94),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2304 45),(R (R Z7647 u28 28) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,(R Z5132 u78 78),Z970,Z970⟩,⟨Z1833,(R (R Z6592 u30 30) u94 94),Z1833,Z1833⟩,(R u113 Z2550 113)⟩,⟨⟨Z269,(R Z4142 u78 78),Z269,Z269⟩,⟨(R u23 Z1149 23),Z5347,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2018,(R (R Z6974 u70 70) u88 88),Z2018,Z2018⟩,(R u120 Z2776 120)⟩,⟨⟨Z488,(R (R Z4689 u63 63) u127 127),Z488,Z488⟩,⟨Z1343,(R (R Z5737 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2204,(R (R Z7435 u30 30) u94 94),Z2204,Z2204⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z693 u16 16),(R Z4919 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1516 u94 94),Z6160,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R Z7682 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩⟩,⟨⟨⟨Z150,Z3800,Z150,Z150⟩,⟨Z1001,(R (R (R Z5164 u63 63) u78 78) u127 127),Z1001,Z1001⟩,⟨Z1870,Z6788,Z1870,Z1870⟩,(R u113 Z2605 113)⟩,⟨⟨Z344,Z4248,Z344,Z344⟩,⟨(R u23 Z1167 23),(R (R Z5411 u63 63) u127 127),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2053,(R Z7016 u70 70),Z2053,Z2053⟩,(R u120 Z2878 120)⟩,⟨⟨(R u43 Z522 43),(R Z4755 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1385 u28 28),(R (R Z5782 u63 63) u127 127),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2229 107),(R Z7508 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 Z808 80),Z4981,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1604,Z6320,Z1604,Z1604⟩,⟨(R u109 Z2356 109),(R Z7757 u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5050 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1731,(R (R Z6456 u28 28) u88 88),Z1731,Z1731⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7803,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z182,Z3876,Z182,Z182⟩,⟨(R u23 Z1044 23),(R (R Z5221 u63 63) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1930 109),(R (R Z6852 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z377 u16 16),Z4492,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1279,Z5611,Z1279,Z1279⟩,⟨Z2086,(R (R Z7142 u30 30) u94 94),Z2086,Z2086⟩,(R u60 Z2961 60)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4838,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1440,Z5972,Z1440,Z1440⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7595 u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3340⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,(R (R (R Z5087 u63 63) u78 78) u127 127),Z927,Z927⟩,⟨Z1780,(R (R Z6570 u30 30) u94 94),Z1780,Z1780⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4048 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,Z5271,Z1102,Z1102⟩,⟨Z1981,(R (R Z6907 u28 28) u70 70),Z1981,Z1981⟩,(R Z2756 u56 56)⟩,⟨⟨Z460,Z4596,Z460,Z460⟩,⟨Z1316,(R (R Z5671 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7259 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u45 Z622 45),Z4881,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1488 u30 30),Z6110,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u87 87),(R Z5140 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1849,Z6620,Z1849,Z1849⟩,(R u113 Z2554 113)⟩,⟨⟨Z300,(R Z4166 u78 78),Z300,Z300⟩,⟨(R u23 Z1153 23),(R (R Z5362 u63 63) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2034,(R (R (R (R Z6992 u28 28) u30 30) u70 70) u94 94),Z2034,Z2034⟩,Z2780⟩,⟨⟨Z500,(R (R Z4705 u63 63) u127 127),Z500,Z500⟩,⟨Z1353,(R (R Z5752 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z7449 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z724,Z4925,Z724,Z724⟩,⟨Z1573,(R (R Z6198 u30 30) u94 94),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R (R Z7699 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3465⟩⟩,⟨⟨⟨Z161,Z3817,Z161,Z161⟩,⟨(R Z1015 u28 28),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1876,(R (R Z6797 u30 30) u94 94),Z1876,Z1876⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z350 u87 87),(R (R Z4252 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1203 23),(R (R Z5442 u63 63) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2060,Z7071,Z2060,Z2060⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z532 43),(R Z4763 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1391,(R (R Z5810 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u107 Z2234 107),(R Z7525 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z812 80),(R (R Z5001 u63 63) u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6338,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2361 109),(R (R Z7771 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R Z5061 u78 78),Z894,Z894⟩,⟨Z1755,(R Z6476 u88 88),Z1755,Z1755⟩,(R u113 Z2507 113)⟩,⟨⟨Z187,(R (R Z3970 u63 63) u127 127),Z187,Z187⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨Z1943,Z6858,Z1943,Z1943⟩,(R u113 Z2713 113)⟩,⟨⟨Z386,(R (R Z4550 u63 63) u127 127),Z386,Z386⟩,⟨Z1284,(R (R Z5631 u63 63) u127 127),Z1284,Z1284⟩,⟨Z2090,Z7161,Z2090,Z2090⟩,Z2978⟩,⟨⟨(R u80 Z596 80),(R (R Z4848 u63 63) u127 127),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1445,(R (R Z5994 u30 30) u94 94),Z1445,Z1445⟩,⟨(R u107 Z2270 107),(R (R Z7600 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R (R (R Z5101 u63 63) u78 78) u127 127),Z932,Z932⟩,⟨(R u43 Z1789 43),(R (R Z6576 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2525 49)⟩,⟨⟨Z249,Z4092,Z249,Z249⟩,⟨Z1111,Z5290,Z1111,Z1111⟩,⟨(R Z1991 u70 70),(R (R (R Z6937 u30 30) u70 70) u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u120 Z2764 120)⟩,⟨⟨Z471,Z4632,Z471,Z471⟩,⟨(R (R Z1329 u28 28) u30 30),Z5696,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨Z2177,(R Z7401 u28 28),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z4897 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,(R Z6130 u28 28),Z1503,Z1503⟩,⟨(R u109 Z2315 109),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u87 87),(R Z5148 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1858,(R (R (R Z6722 u30 30) u70 70) u94 94),Z1858,Z1858⟩,(R u113 Z2558 113)⟩,⟨⟨(R u23 Z314 23),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1157 23),Z5374,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2043,(R (R Z6999 u28 28) u70 70),Z2043,Z2043⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z507 u78 78),(R (R Z4729 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1357,(R (R Z5760 u63 63) u127 127),Z1357,Z1357⟩,⟨(R u43 Z2218 43),(R (R Z7457 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z749 u16 16),(R (R Z4936 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z6218,Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R (R (R Z7735 u28 28) u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3495⟩⟩,⟨⟨⟨Z165,Z3858,Z165,Z165⟩,⟨Z1023,(R Z5181 u78 78),Z1023,Z1023⟩,⟨Z1884,(R (R (R Z6820 u30 30) u88 88) u94 94),Z1884,Z1884⟩,(R u60 Z2636 60)⟩,⟨⟨Z354,Z4292,Z354,Z354⟩,⟨(R u23 Z1209 23),(R (R Z5472 u63 63) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z2073 u56 56),(R (R Z7108 u28 28) u88 88),(R Z2073 u56 56),(R Z2073 u56 56)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u107 Z548 107),Z4771,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,(R (R Z5831 u63 63) u127 127),Z1397,Z1397⟩,⟨(R u107 Z2238 107),(R (R Z7533 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u80 Z823 80),Z5012,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6366 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7777 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R Z5067 u78 78),Z906,Z906⟩,⟨Z1770,(R (R (R Z6533 u28 28) u30 30) u94 94),Z1770,Z1770⟩,(R u113 Z2511 113)⟩,⟨⟨Z191,Z4004,Z191,Z191⟩,⟨(R Z1091 u87 87),Z5253,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1959,Z6869,Z1959,Z1959⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z5645,Z1293,Z1293⟩,⟨(R u120 Z2094 120),(R (R Z7218 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2990⟩,⟨⟨(R u80 Z604 80),Z4859,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1453,Z6018,Z1453,Z1453⟩,⟨(R u107 Z2277 107),(R (R Z7633 u28 28) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z941 23),(R Z5125 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1819 107),(R (R Z6585 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2529 49)⟩,⟨⟨Z262,(R (R Z4118 u63 63) u127 127),Z262,Z262⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5306 u63 63) u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z1995 u70 70),(R (R Z6961 u28 28) u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u120 Z2772 120)⟩,⟨⟨Z478,(R (R Z4647 u63 63) u127 127),Z478,Z478⟩,⟨Z1336,Z5712,Z1336,Z1336⟩,⟨Z2200,(R (R Z7414 u30 30) u94 94),Z2200,Z2200⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R u109 Z664 109),(R Z4911 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,Z6140,Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R Z7668 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,(R Z5155 u78 78),Z993,Z993⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,(R u49 Z2588 49)⟩,⟨⟨Z331,Z4224,Z331,Z331⟩,⟨(R u23 Z1163 23),Z5391,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2048,(R (R (R Z7004 u30 30) u70 70) u94 94),Z2048,Z2048⟩,(R u120 Z2869 120)⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨(R Z1381 u28 28),Z5769,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2225 43),Z7474,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u80 Z755 80),(R (R Z4951 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u23 Z1586 23),(R Z6312 u28 28),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2336 45),(R (R (R Z7739 u28 28) u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3536⟩⟩,⟨⟨⟨Z173,Z3862,Z173,Z173⟩,⟨Z1031,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1031,Z1031⟩,⟨Z1888,Z6834,Z1888,Z1888⟩,(R u120 Z2660 120)⟩,⟨⟨Z360,Z4340,Z360,Z360⟩,⟨Z1218,(R (R Z5502 u63 63) u127 127),Z1218,Z1218⟩,⟨(R u120 Z2078 120),(R Z7116 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,Z2946⟩,⟨⟨(R u107 Z557 107),(R (R Z4783 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1403,(R (R Z5846 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2242,Z7547,Z2242,Z2242⟩,Z3317⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5020 u63 63) u127 127),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6390,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7783 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31991 ok31991)
