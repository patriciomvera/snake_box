import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s29518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 319523) (lf 6346436649659320827928) (lf 319523) (lf 319523)) (node (lf 34638576148511) (lf 139653010522156) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 846758097833033748) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869319544422404) (lf 734173610880778264) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 810734797835190300) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906181) (lf 7822338331533634011208) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 130852622024766) (lf 1941613) (lf 1941613))) (node (node (lf 113810124955783) (lf 123157383241780) (lf 113810124955783) (lf 113810124955783)) (node (lf 61027123585063) (lf 139651667558428) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573265) (lf 1044957720237375526) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783927) (lf 801734195516145706) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893331) (lf 1008898685171728400) (lf 10268893331) (lf 10268893331)) (node (lf 16443154597) (lf 7600833269868454576168) (lf 16443154597) (lf 16443154597)) (node (lf 15101272265) (lf 8560136001704948105224) (lf 15101272265) (lf 15101272265)) (lf 3195173))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 7822194189957278826520) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 1144030865262280750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 747687708834709540) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454313395251101828) (lf 107214463729692) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649227) (lf 927833887449874460) (lf 102816082649227) (lf 102816082649227)) (node (lf 15772278987) (lf 139653010800718) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 765702100767555620) (lf 16040943791) (lf 16040943791))) (node (node (lf 1225023082331250696) (lf 123158725419080) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 26941189333009) (lf 6420241643651337650206) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728707) (lf 1098992666072997968) (lf 1728707) (lf 1728707)) (node (lf 958525) (lf 9002857878166480322602) (lf 958525) (lf 958525))) (node (node (lf 10268893321) (lf 7527082309176361648144) (lf 10268893321) (lf 10268893321)) (node (lf 12282388631) (lf 7527091329569755938856) (lf 12282388631) (lf 12282388631)) (node (lf 1810587) (lf 846764700405825550) (lf 1810587) (lf 1810587)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553314) (lf 1008905282778464280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 7600977391653600460852) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1098969579281874982) (lf 7047274535) (lf 7047274535))) (node (node (lf 11611021445) (lf 878300893987373086) (lf 11611021445) (lf 11611021445)) (node (lf 59927477755949) (lf 900815587817930780) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 1004396184921784334) (lf 15906513101) (lf 15906513101)) (node (lf 15973843176) (lf 846766894060372004) (lf 15973843176) (lf 15973843176))) (node (node (lf 10403094675) (lf 6198790635077291409424) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 7527082316872943042590) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9003002017000365523092) (lf 87970057535496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 129749620342832) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 1008918476381323280) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487979) (lf 1144030864859627560) (lf 33539064487979) (lf 33539064487979)) (node (lf 761885) (lf 1044913185855242254) (lf 761885) (lf 761885)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 7822320290746845429784) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 7822347328837284118582) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241481) (lf 130852622024752) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603750411) (lf 954870334661230632) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637904994347) (lf 918834384642424860) (lf 34637904994347) (lf 34637904994347)) (node (lf 8191291231262545068174) (lf 107762877620292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958517) (lf 91263626248230) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 819734300642738192) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987412501) (lf 7822320294045380313118) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 8560036922513145774088) (lf 1728663) (lf 1728663)) (node (lf 3473689) (lf 8707746011679214305340) (lf 3473689) (lf 3473689))) (node (node (lf 8191075032088930599054) (lf 927825091356753944) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548349) (lf 1008906383632285740) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 87970862727188) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 1368227) (lf 6862945483724127797272) (lf 1368227) (lf 1368227)) (node (lf 1432179320012783646) (lf 1008905284254859310) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1990851) (lf 801722101693562900) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454791) (lf 900827138058944536) (lf 92918464454791) (lf 92918464454791)) (node (lf 25841543503883) (lf 918821190502694940) (lf 25841543503883) (lf 25841543503883)) (node (lf 128107668906121) (lf 1008919579651063880) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 1098992669026058320) (lf 15906726093) (lf 15906726093))) (node (node (lf 7600842263877932630150) (lf 123157517459510) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 123159530078236) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206733) (lf 116011093688368) (lf 15101206733) (lf 15101206733)) (node (lf 1693418338862825560) (lf 1044928579018031146) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 12282159251) (lf 6862963493724590800912) (lf 12282159251) (lf 12282159251)) (node (lf 134702859460757) (lf 7379481348182792060968) (lf 134702859460757) (lf 134702859460757)) (node (lf 778333) (lf 936823494652968968) (lf 778333) (lf 778333)) (lf 3326245))) (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 7379481339386699038744) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 7600878312461798129716) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 846766900637040676) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 107214866432028) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 810742494416699420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 950349690455752712) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 9002776810074652622884) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992841) (lf 123158994116684) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215841098488869093392) (lf 7379472335485979164702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327135043605) (lf 639585918038163464) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678942) (lf 97860696031280) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805780617) (lf 1144013271062708240) (lf 10805780617) (lf 10805780617)) (node (lf 1107986125593821334) (lf 1144014372184965160) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 1062937482520002574) (lf 2056403) (lf 2056403)) (lf 3326257))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 7527091320773662916632) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217785703672605851654) (lf 7822347327737772490804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 882798996190953514) (lf 16577798375) (lf 16577798375))) (node (node (lf 94567664795780) (lf 927848736225869854) (lf 94567664795780) (lf 94567664795780)) (node (lf 11611234469) (lf 123156979630108) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 1004406080526581774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15839592656) (lf 8707709969688055742500) (lf 15839592656) (lf 15839592656))) (node (node (lf 7748434236364146507923) (lf 6862873421732043227152) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 1144013272002232350) (lf 133603213598867) (lf 133603213598867)) (node (lf 729111) (lf 1098966279136378888) (lf 729111) (lf 729111)) (node (lf 3326217) (lf 846774590641766450) (lf 3326217) (lf 3326217))) (node (node (lf 1279072875734867994) (lf 1008922874427899920) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 103916399648939) (lf 7527055302971760164908) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135106764) (lf 7674692289463813898254) (lf 123160135106764) (lf 123160135106764)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 89619861569552) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128485) (lf 7822338305145354944536) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933166948361) (lf 1144030865799151670) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 1062947379332612146) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87420906365067) (lf 123158389948460) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941189316623) (lf 139650190983196) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 134151156957267) (lf 1712209) (lf 1712209)) (node (lf 134706416615636) (lf 9002812839971183280166) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117110136283269) (lf 954842291477118992) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 1008918477320847390) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 765686707604766728) (lf 2023575) (lf 2023575)) (node (lf 3391773) (lf 9002947960054632546364) (lf 3391773) (lf 3391773))) (node (node (lf 999886538786652302) (lf 6198817661073102192664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094124077) (lf 1008908582655574060) (lf 4094124077) (lf 4094124077)) (node (lf 876645) (lf 1098966279941685268) (lf 876645) (lf 876645)) (lf 3408201)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 1008898685708599320) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 1008908582789791790) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 8560136008302017871892) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 123156242300952) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532267570048622626) (lf 139648580173852) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8560262138234951729288) (lf 139653010751560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 747687701318516772) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 918841538850160698) (lf 1187857) (lf 1187857)) (node (lf 96218677297294) (lf 6420223629252828135454) (lf 96218677297294) (lf 96218677297294)) (node (lf 123709085524113) (lf 127558314950704) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114816747) (lf 801734196321468458) (lf 17114816747) (lf 17114816747))) (node (node (lf 1253401) (lf 1008900884195016720) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 6715425583125804515368) (lf 34638307680295) (lf 34638307680295)) (node (lf 679963) (lf 8560226073697495678984) (lf 679963) (lf 679963)) (lf 3260711))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1008901984243531800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 7600896326860307644468) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1098968479770247204) (lf 15906676933) (lf 15906676933))) (node (node (lf 1400971) (lf 116559171977244) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 918828887084204060) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285802504266) (lf 122604673695752) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140203773452463) (lf 936838887815643172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026940553) (lf 139651802751054) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1008900885134540830) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 666607514862911496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3162371) (lf 882808885621522480) (lf 3162371) (lf 3162371))) (node (node (lf 2080612379) (lf 7527109330774125920272) (lf 2080612379) (lf 2080612379)) (node (lf 12282306713) (lf 7822320299542938452008) (lf 12282306713) (lf 12282306713)) (node (lf 2056347) (lf 738668408375377934) (lf 2056347) (lf 2056347)) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 7379535382582227583000) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503843527) (lf 1144030865664933940) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1071950180540858410) (lf 16577781927) (lf 16577781927))) (node (node (lf 112161729888388) (lf 774711505823563816) (lf 112161729888388) (lf 112161729888388)) (node (lf 15906218155) (lf 900818886352863260) (lf 15906218155) (lf 15906218155)) (node (lf 100948774286038799349235726) (lf 122606285127700) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846332147) (lf 1098968476817014820) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496389) (lf 7822104113566684741648) (lf 15944596496389) (lf 15944596496389)) (node (lf 8929061900174174208146) (lf 1008906382692761630) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 6936714436824497684488) (lf 974871) (lf 974871)) (node (lf 3440913) (lf 1062947375842574386) (lf 3440913) (lf 3440913))) (node (node (lf 10551960965571011592206) (lf 756688302966538264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138001394393259) (lf 1144009974406823980) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 9002857862773317533710) (lf 1827023) (lf 1827023)) (lf 3277119))) (node (node (node (lf 13745036271623) (lf 878304191582781456) (lf 13745036271623) (lf 13745036271623)) (node (lf 92919941079177) (lf 1008919576429838360) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 1144024268997722170) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 1044938478381236284) (lf 7449960491) (lf 7449960491))) (node (node (lf 96216999387271) (lf 139649655005230) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026184060943) (lf 954865381221548060) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388905489) (lf 950362886474530852) (lf 44535388905489) (lf 44535388905489)) (node (lf 1103514964915290292) (lf 8560136018197622521894) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 6346391609265000529936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170917) (lf 1008922875367424030) (lf 12148170917) (lf 12148170917)) (node (lf 729173) (lf 936823494652854280) (lf 729173) (lf 729173)) (node (lf 3522845) (lf 8781713131959281877052) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954577) (lf 6715326495137909162008) (lf 123705863954577) (lf 123705863954577)) (node (lf 4094074909) (lf 1144024268058198060) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 6936714443421567451156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375437)))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 6862963498122637312024) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 1008918478394589230) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9002893894868871446548) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261177481) (lf 92369915805724) (lf 110512261177481) (lf 110512261177481)) (node (lf 96218878664843) (lf 819747494782369820) (lf 96218878664843) (lf 96218878664843)) (node (lf 5302231115) (lf 1144030867275546700) (lf 5302231115) (lf 5302231115)) (node (lf 13503516619794991923246) (lf 9002758795676143108132) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 44533509398537) (lf 123158390063162) (lf 44533509398537) (lf 44533509398537)) (node (lf 130853629116558) (lf 7600815249972386922526) (lf 130853629116558) (lf 130853629116558)) (node (lf 696403) (lf 1062965523153518652) (lf 696403) (lf 696403)) (node (lf 1144052310303654074) (lf 7674692304856976687146) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 10330573011789929414664) (lf 1008901983706660880) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578646) (lf 1008905283852206120) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827037) (lf 9003074032256896827400) (lf 1827037) (lf 1827037)) (lf 3195179))) (node (node (node (lf 4630814725) (lf 3244397) (lf 4630814725) (lf 4630814725)) (node (lf 30239724216359) (lf 7379508360984463310872) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 7527172400960118521908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 91270203031590) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 15033983004) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 139649519812636) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980293) (lf 950373879711924232) (lf 13758980293) (lf 13758980293)) (node (lf 16040960209) (lf 6936777502612443775012) (lf 16040960209) (lf 16040960209))) (node (node (lf 1204243) (lf 17047486627) (lf 1204243) (lf 1204243)) (node (lf 63225610002451) (lf 1008901984646184990) (lf 63225610002451) (lf 63225610002451)) (node (lf 9003002018649834406084) (lf 9002677715489687502856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 1071960072789655600) (lf 3293443) (lf 3293443))) (node (node (lf 10671579275) (lf 7822320286348798918672) (lf 10671579275) (lf 10671579275)) (node (lf 100067639099544) (lf 1008918477991936040) (lf 100067639099544) (lf 100067639099544)) (node (lf 761941) (lf 6936741461720796839950) (lf 761941) (lf 761941)) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (node (lf 1384489) (lf 1008908581313396760) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1008916279908171830) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 107762877497392) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 43431850270727) (lf 878301994170105896) (lf 43431850270727) (lf 43431850270727)) (node (lf 15906349229) (lf 123157382332444) (lf 15906349229) (lf 15906349229)) (node (lf 131405666967755) (lf 103364831109180) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 6567806593440074252326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 756683904920027152) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 7600896314765679738910) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777863) (lf 747672308155727880) (lf 1777863) (lf 1777863)) (node (lf 3277077) (lf 1071960072789671996) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572064459407374) (lf 819738698689249304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126003273486450858) (lf 1008905284120641580) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 123709890896033) (lf 9002947934765865107470) (lf 123709890896033) (lf 123709890896033)) (lf 3195205))) (node (node (node (lf 40134926016521) (lf 123158389719056) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 139653010358296) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 1144027567532654650) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 107762877497406) (lf 16040943819) (lf 16040943819))) (node (node (lf 113811198713999) (lf 927848737702264884) (lf 113811198713999) (lf 113811198713999)) (node (lf 34637770743823) (lf 123158724673564) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085573321) (lf 1062972118612672548) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986896951) (lf 1044926379994890278) (lf 7986896951) (lf 7986896951))) (node (node (lf 2080579607) (lf 7822131135164449013776) (lf 2080579607) (lf 2080579607)) (node (lf 12685058213) (lf 6641602578033813061672) (lf 12685058213) (lf 12685058213)) (node (lf 729113) (lf 7674647250169005228040) (lf 729113) (lf 729113)) (node (lf 3473695) (lf 8707800059272789360708) (lf 3473695) (lf 3473695))) (node (node (lf 15100813465) (lf 7600770210677578252312) (lf 15100813465) (lf 15100813465)) (node (lf 103916399665325) (lf 1008919577772015660) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876163) (lf 765693303735009300) (lf 1876163) (lf 1876163)) (lf 3359055))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 352291) (lf 6420223625954293252120) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 7527082325669036064814) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 1062930883168043028) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869320014209030) (lf 878288798956634136) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 819741997224149020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 1008918480139419720) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930564993069) (lf 134151156957246) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 113811198828687) (lf 123157382455348) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049777679) (lf 954876376337989660) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448465) (lf 122606955397162) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280365750) (lf 846770192460939306) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671562903) (lf 1144006673992843280) (lf 10671562903) (lf 10671562903)) (node (lf 16443154581) (lf 7822194198753371848744) (lf 16443154581) (lf 16443154581)) (node (lf 15101272217) (lf 8707709954294892953608) (lf 15101272217) (lf 15101272217)) (lf 3227941))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 1008900884731887640) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 139653010538542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 765702107344224292) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793297612932) (lf 100066497314844) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129205167055019) (lf 123156576927772) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197963) (lf 139653010849876) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 7674611236765148987428) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 123158725681224) (lf 9731956873) (lf 9731956873)) (node (lf 26941055115281) (lf 6641602572536254922782) (lf 26941055115281) (lf 26941055115281)) (node (lf 1990867) (lf 720654014831771656) (lf 1990867) (lf 1990867)) (node (lf 892989) (lf 1062942977796063274) (lf 892989) (lf 892989))) (node (node (lf 10805780629) (lf 7600869285471334072336) (lf 10805780629) (lf 10805780629)) (node (lf 16577388723) (lf 7600878305864728363048) (lf 16577388723) (lf 16577388723)) (node (lf 1827019) (lf 87970460188686) (lf 1827019) (lf 1827019)) (lf 3178801))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 1144013271599579160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302198343) (lf 7822338320538517733428) (lf 5302198343) (lf 5302198343)) (node (lf 7986864231) (lf 93469226172458) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758505093) (lf 878304192522305566) (lf 13758505093) (lf 13758505093)) (node (lf 59927477723173) (lf 918829986595848220) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832738501) (lf 122605076348942) (lf 14832738501) (lf 14832738501)) (node (lf 130857723298000) (lf 7231970443788607258660) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013707411) (lf 6346364587667236257808) (lf 12013707411) (lf 12013707411)) (node (lf 102816485367955) (lf 7600869293167915466782) (lf 102816485367955) (lf 102816485367955)) (node (lf 729171) (lf 882793497022201864) (lf 729171) (lf 729171)) (node (lf 3178761) (lf 130849266188336) (lf 3178761) (lf 3178761))) (node (node (lf 1279055281468424212) (lf 1144026465202438160) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 34638576115755) (lf 139653010489384) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 6936777490517815869454) (lf 15101305045) (lf 15101305045)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 1008916277894905880) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 1008919578443104310) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 134151156957232) (lf 15638241449) (lf 15638241449))) (node (node (lf 25840603750407) (lf 123156577935400) (lf 25840603750407) (lf 25840603750407)) (node (lf 26941189349391) (lf 927841584031383580) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 107762877718596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852433461) (lf 1044926379994775590) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 837748699420655632) (lf 117110136283283) (lf 117110136283283)) (node (lf 33538661720085) (lf 1008916278297559070) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023647) (lf 9002758780282980319240) (lf 2023647) (lf 2023647)) (node (lf 3490073) (lf 8781532987974186729532) (lf 3490073) (lf 3490073))) (node (node (lf 999887088878043286) (lf 954846689523630104) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 33539064504349) (lf 1144014372453400620) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714698912) (lf 801728704534691860) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3473749) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 7527028270378879615000) (lf 1400995) (lf 1400995)) (node (lf 1432179319744348190) (lf 1144013273075974190) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1990819) (lf 9002812830075578630164) (lf 1990819) (lf 1990819))) (node (node (lf 110511187370119) (lf 918841536568459288) (lf 110511187370119) (lf 110511187370119)) (node (lf 32438613270539) (lf 927828389891653660) (lf 32438613270539) (lf 32438613270539)) (node (lf 8560262142083443769540) (lf 1144027568472178760) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726061) (lf 1071984265401319528) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600842271574581174410) (lf 123158390030390) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971431) (lf 139652204494876) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085556881) (lf 122608163455024) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056315) (lf 1062942977795948586) (lf 2056315) (lf 2056315))) (node (node (lf 10671546503) (lf 7379472327789397770256) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 7600842277067709333544) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1071931485487349768) (lf 761883) (lf 761883)) (lf 3162407))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 7527055291976643887128) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 7822239241346715402292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 90170691403812) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 109964249595932) (lf 2885804043) (lf 2885804043)) (node (lf 8633913990596238000266) (lf 819749693805658140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 1004392885984198664) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718383) (lf 801730896981262372) (lf 17114718383) (lf 17114718383))) (node (node (lf 114908697059465) (lf 139651668533324) (lf 114908697059465) (lf 114908697059465)) (node (lf 1369121227842879504) (lf 7527046288075924013086) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 102762974726248130400632900) (lf 7674485120582419595272) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204511772894) (lf 1062947375842476080) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14563877001) (lf 7822239221555506102288) (lf 14563877001) (lf 14563877001)) (node (lf 1499317) (lf 7822257249148155150376) (lf 1499317) (lf 1499317)) (node (lf 1728667) (lf 1098966279539032078) (lf 1728667) (lf 1728667)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 7822239225953552613400) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181639) (lf 1008919578308886580) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 936842191719497770) (lf 15638257863) (lf 15638257863))) (node (node (lf 112159850840196) (lf 954870333990141982) (lf 112159850840196) (lf 112159850840196)) (node (lf 130303739125925) (lf 139649654046748) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695823) (lf 78070896115726) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8781496945983028166692) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 7379382255796850196496) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 6863008537417445982238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680007) (lf 6125057697579801018376) (lf 680007) (lf 680007)) (node (lf 3293455) (lf 8707709977384637136946) (lf 3293455) (lf 3293455))) (node (node (lf 10478164998020038606868) (lf 1144030863249014800) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 103916399648923) (lf 7600842279266732589100) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 8560136005003482988558) (lf 778319) (lf 778319)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 107212047613968) (lf 13356032135) (lf 13356032135)) (node (lf 57727112224777) (lf 1008918476918194200) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 139653010604086) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 1098976176351641650) (lf 1925227) (lf 1925227))) (node (node (lf 96216999387275) (lf 927837191689322542) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060967) (lf 900822184887795740) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 134706416615604) (lf 846767993571999782) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810731505810817156) (lf 123154966216720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11363716799950764785684) (lf 1144026466141962270) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3440925) (lf 8707908141265799938108) (lf 3440925) (lf 3440925))) (node (node (lf 88521357598865) (lf 6346391613663047041048) (lf 88521357598865) (lf 88521357598865)) (node (lf 4094124061) (lf 1144016571476688940) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 6272631656766815633428) (lf 876647) (lf 876647)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 29140078338053) (lf 1144006674529714200) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 7822320302841473335342) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 8707709960891962720276) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 123158389784600) (lf 110510650499205) (lf 110510650499205)) (node (lf 90068884478223274941366282) (lf 774711497837576220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 7822347340931912024140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1067481769849749676) (lf 6936723459416915230756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 26939175854089) (lf 927848738104918074) (lf 26939175854089) (lf 26939175854089)) (node (lf 130853629149350) (lf 6641584558137745408030) (lf 130853629149350) (lf 130853629149350)) (node (lf 14027399313) (lf 129757338239024) (lf 14027399313) (lf 14027399313)) (node (lf 17114816699) (lf 8707664936990316838954) (lf 17114816699) (lf 17114816699))) (node (node (lf 1261021641035644936) (lf 1144008873016131600) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 65425170161703) (lf 6862999535715749363752) (lf 65425170161703) (lf 65425170161703)) (node (lf 614427) (lf 8707800026287440527368) (lf 614427) (lf 614427)) (lf 3309863))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 1144009973064646680) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 7822257255745224917044) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 765703206855852070) (lf 15906676901) (lf 15906676901))) (node (node (lf 1663115) (lf 116561319460892) (lf 1663115) (lf 1663115)) (node (lf 33538393350187) (lf 927836086473162780) (lf 33538393350187) (lf 33538393350187)) (node (lf 12249124504285601153092) (lf 846751502306869256) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140203773255855) (lf 1044925280483147812) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14027071633) (lf 123159530725460) (lf 14027071633) (lf 14027071633)) (node (lf 32439284441139) (lf 1144008873955655710) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704738771093) (lf 6936642379230459625480) (lf 134704738771093) (lf 134704738771093)) (node (lf 3187075) (lf 936852081955274800) (lf 3187075) (lf 3187075))) (node (node (lf 3959660571) (lf 7822257235954015617040) (lf 3959660571) (lf 3959660571)) (node (lf 1482921) (lf 1008916278968647720) (lf 1482921) (lf 1482921)) (node (lf 9224371956932425629850) (lf 6936723447322287325198) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 7527109335172172431384) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893165191) (lf 139653010587700) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 1098971778305130538) (lf 15503777959) (lf 15503777959))) (node (node (lf 112161729937540) (lf 878296496611885096) (lf 112161729937540) (lf 112161729937540)) (node (lf 12684992677) (lf 918833285130780700) (lf 12684992677) (lf 12684992677)) (node (lf 100949364644900102929465358) (lf 122606553661476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8781713118765142343716) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 1008889889078575120) (lf 29139004497941) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 1144014371513876510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 7674584199774221926408) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3457297) (lf 882808885621538876) (lf 3457297) (lf 3457297))) (node (node (lf 10551960982613777399830) (lf 774702701744455704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 102816351084699) (lf 7379508371979579588652) (lf 102816351084699) (lf 102816351084699)) (node (lf 2089183) (lf 936826793187852302) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 13745036271621) (lf 954852740864573456) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104447402149) (lf 1144027565250953240) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 1008918479199895610) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 1062952876890751036) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431687) (lf 139651064381486) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770743847) (lf 123157785034780) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858317001) (lf 1004406082002976804) (lf 114912858317001) (lf 114912858317001)) (node (lf 134705476960436) (lf 8707709970787567370278) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 954862087049461892) (lf 6641539514444890226704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170901) (lf 1144030864188538910) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 1044909887320358920) (lf 5973385241) (lf 5973385241)) (node (lf 3359007) (lf 9003074060844199149628) (lf 3359007) (lf 3359007))) (node (node (lf 15100813471) (lf 6862900447727854010392) (lf 15100813471) (lf 15100813471)) (node (lf 4094009373) (lf 7822338316140471222316) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 8560027921910960783380) (lf 1892581) (lf 1892581)) (lf 3391821)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 7379472332187444281368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 7822347324439237607470) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 8707800032884510294036) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 107213658325020) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361732267) (lf 837761893560287260) (lf 129204361732267) (lf 129204361732267)) (node (lf 7181295691) (lf 139653010784332) (lf 7181295691) (lf 7181295691)) (node (lf 1648378493627121710) (lf 765702099828031524) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1225023080250851336) (lf 139650460311610) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1071952929991475342) (lf 7822176178857304195102) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 942163) (lf 1062952873400983612) (lf 942163) (lf 942163)) (node (lf 1007725) (lf 8560136020396645777450) (lf 1007725) (lf 1007725))) (node (node (lf 1261056275853262856) (lf 6715425569931664982032) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512780695877238806) (lf 1144013272673321000) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810643) (lf 6936642382528994508814) (lf 1810643) (lf 1810643)) (lf 3244331))) (node (node (node (lf 1122437) (lf 3309933) (lf 1122437) (lf 1122437)) (node (lf 30239724199943) (lf 7527082313574408159256) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412634141899923931268) (lf 7600959377255090946100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1044926383753330726) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624500363) (lf 756694358199435294) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 810743593928343580) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906480331) (lf 1004417075240370184) (lf 15906480331) (lf 15906480331)) (node (lf 16040927441) (lf 801730897786585124) (lf 16040927441) (lf 16040927441))) (node (node (lf 3422724115) (lf 17047486659) (lf 3422724115) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 6715425577628246376478) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117540287063797563540) (lf 765699906710355976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326211) (lf 1098981670956531760) (lf 3326211) (lf 3326211))) (node (node (lf 12550660251) (lf 1008916277358034960) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 7822347321140702724136) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 765690006139650062) (lf 6241820701) (lf 6241820701)) (lf 3359031))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 26940786663461) (lf 1144016570134511640) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 7822338321638029361206) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 114359947362352) (lf 15638257865) (lf 15638257865))) (node (node (lf 25840603766799) (lf 837761900606865448) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 139650056749084) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967695) (lf 103364831207484) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 6936741474914936373286) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 774698303697944592) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325524299827) (lf 7822257243650597011486) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023641) (lf 6936723444023752441864) (lf 2023641) (lf 2023641)) (node (lf 3375385) (lf 1098981670956548156) (lf 3375385) (lf 3375385))) (node (node (lf 88521357615247) (lf 837753097467166744) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126003273486450842) (lf 1144013272941756460) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709622460577) (lf 9003074035555431710734) (lf 123709622460577) (lf 123709622460577)) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 139651064135696) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342749833) (lf 756691601501437980) (lf 11342749833) (lf 11342749833)) (node (lf 128106595147913) (lf 1008922877246472250) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 114359947362366) (lf 16040943787) (lf 16040943787))) (node (node (lf 96217938911371) (lf 954862087988478004) (lf 96217938911371) (lf 96217938911371)) (node (lf 61027123585067) (lf 139651399090204) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448521) (lf 1004396186532397094) (lf 14027448521) (lf 14027448521)) (node (lf 17114783987) (lf 1062940778772807718) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691192343) (lf 1144001176434622480) (lf 3691192343) (lf 3691192343)) (node (lf 12685058197) (lf 6715389554328785485864) (lf 12685058197) (lf 12685058197)) (node (lf 15101272277) (lf 846751500897583112) (lf 15101272277) (lf 15101272277)) (node (lf 3490079) (lf 9002947964452679057476) (lf 3490079) (lf 3490079))) (node (node (lf 15100813457) (lf 7822131139562495524888) (lf 15100813457) (lf 15100813457)) (node (lf 12685058221) (lf 1144027566593130540) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 6936741465019331723284) (lf 1876131) (lf 1876131)) (lf 3408207))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 7600869301964008489006) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925315) (lf 1098959680723877908) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209028) (lf 810737553325326360) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 837756396002066460) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1144026468960534600) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 1098986071956291652) (lf 7315497005) (lf 7315497005))) (node (node (lf 6420178585566483398790) (lf 123158390014004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61027123585039) (lf 123159127375900) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085556937) (lf 1004406082405629994) (lf 123709085556937) (lf 123709085556937)) (node (lf 958569) (lf 93462649503786) (lf 958569) (lf 958569))) (node (node (lf 10268893319) (lf 6420241635954756255760) (lf 10268893319) (lf 10268893319)) (node (lf 103915996881045) (lf 1008900885805629480) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564270233) (lf 8781496930589865377800) (lf 14564270233) (lf 14564270233)) (lf 3260709))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 125905424130181) (lf 1144008873553002520) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681115941660810297348) (lf 7379517383576880857140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 90170691289124) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 107214597963804) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 6862972516324592599178) (lf 139649251344412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 87970057707528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 8560054952304818077732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715087) (lf 954875284275494988) (lf 10805715087) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 6715389548831227346974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 639585917098639368) (lf 1728659) (lf 1728659)) (node (lf 7852630077) (lf 9003074050948594499626) (lf 7852630077) (lf 7852630077))) (node (node (lf 10268876937) (lf 7822230214356251344912) (lf 10268876937) (lf 10268876937)) (node (lf 12282290327) (lf 7822239234749645635624) (lf 12282290327) (lf 12282290327)) (node (lf 1826971) (lf 882793497424855054) (lf 1826971) (lf 1826971)) (lf 3211569))) (node (node (node (lf 1351813) (lf 3342703) (lf 1351813) (lf 1351813)) (node (lf 88859811120682653817520134) (lf 6863008534118911098904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6912811079) (lf 1008918478797242420) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 846770199171924010) (lf 7449927719) (lf 7449927719))) (node (node (lf 13758734481) (lf 900827138461597726) (lf 13758734481) (lf 13758734481)) (node (lf 11068532865974057410602) (lf 927837185984806940) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15906480325) (lf 846754800841752590) (lf 15906480325) (lf 15906480325)) (node (lf 15973843152) (lf 7674692301558441803812) (lf 15973843152) (lf 15973843152))) (node (node (lf 12013723795) (lf 6420151563962208682000) (lf 12013723795) (lf 12013723795)) (node (lf 133603213615283) (lf 7822230222052832739358) (lf 133603213615283) (lf 133603213615283)) (node (lf 778329) (lf 936836692550746120) (lf 778329) (lf 778329)) (node (lf 3227913) (lf 134148203724848) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873654468628) (lf 7822347307946563190800) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 94905178124558541550665754) (lf 6862972516317008347180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305037) (lf 846754799432466446) (lf 15101305037) (lf 15101305037)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 734170311808974864) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 1144024266716020760) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 1144027567264219190) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 97867272798258) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43433863667727) (lf 123158389915688) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060971) (lf 954863182198259740) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125265038) (lf 122608701145156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852433461) (lf 1098969576328527910) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 900799095143366672) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325524299813) (lf 1144024267118673950) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 765686706665242632) (lf 2023623) (lf 2023623)) (node (lf 3522841) (lf 9002893916859104002108) (lf 3522841) (lf 3522841))) (node (node (lf 999887088878043278) (lf 123155503087640) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 4094124085) (lf 7600896322462261133356) (lf 4094124085) (lf 4094124085)) (node (lf 1013431976446263456) (lf 846764700808478740) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7600815246673852039192) (lf 1466531) (lf 1466531)) (node (lf 1548449) (lf 6863008546213539004462) (lf 1548449) (lf 1548449)) (node (lf 1597603) (lf 7231970434992514236436) (lf 1597603) (lf 1597603))) (node (node (lf 110512261111943) (lf 927848735823216664) (lf 110512261111943) (lf 110512261111943)) (node (lf 58827831877675) (lf 954849988058529820) (lf 58827831877675) (lf 58827831877675)) (node (lf 7969930299079227113608) (lf 1008922878185996360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676941) (lf 1099005863165591656) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 139650191876150) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 17047486492) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 5570543664) (lf 14027432081) (lf 14027432081)) (node (lf 1007675) (lf 1098971775351783466) (lf 1007675) (lf 1007675))) (node (node (lf 12282224791) (lf 7600833256674315042832) (lf 12282224791) (lf 12282224791)) (node (lf 9002857884217955877012) (lf 1008901985317273640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 1098953083654225928) (lf 778267) (lf 778267)) (lf 3211559))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 7600842268271616311320) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 1008906384169156660) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 936838893184614436) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171595) (lf 112163272884252) (lf 1171595) (lf 1171595)) (node (lf 8633913991695749628042) (lf 837764092583575580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100344827939109294114947140) (lf 1004393985495842824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040714415) (lf 846766893926055972) (lf 16040714415) (lf 16040714415))) (node (node (lf 114909770817679) (lf 954876383787122766) (lf 114909770817679) (lf 114909770817679)) (node (lf 1369121227842846736) (lf 7600833264370896437278) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 102762089264516544363790356) (lf 6051198663690790535176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204511707358) (lf 1098976173398310960) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 7969714099905612644488) (lf 1008906381753237520) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499305) (lf 1008908582387138600) (lf 1499305) (lf 1499305)) (node (lf 2056395) (lf 738668407435853838) (lf 2056395) (lf 2056395)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 1008906382290108440) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 1144027567130001460) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1044928582776586282) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648376964) (lf 123156242350110) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 12684992683) (lf 819754091852234780) (lf 12684992683) (lf 12684992683)) (node (lf 61028331806735) (lf 1071979316391034894) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 9002857874867945439268) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496403) (lf 7526956208386795044880) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061901273753084066) (lf 7527091324072197799966) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778311) (lf 6272631650169745866760) (lf 778311) (lf 778311)) (node (lf 3375377) (lf 9002857882564526833714) (lf 3375377) (lf 3375377))) (node (node (lf 1279072875734867988) (lf 139653010292752) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 138001394393267) (lf 7822203208151649861676) (lf 138001394393267) (lf 138001394393267)) (node (lf 778271) (lf 8707709957593427836942) (lf 778271) (lf 778271)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 1144026465739309080) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874249) (lf 7822320309438543102010) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 882808891795603516) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431691) (lf 123156980588590) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637904994319) (lf 918836583665713180) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523155985) (lf 1004396186398179364) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706416484532) (lf 7231970444888118886438) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 954846693886673028) (lf 139647640633360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11363716799950764670996) (lf 7822347315643144585246) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 846751500763267080) (lf 1777753) (lf 1777753)) (node (lf 3473693) (lf 8781695117560772362300) (lf 3473693) (lf 3473693))) (node (node (lf 10805829785) (lf 6420178589958019465240) (lf 10805829785) (lf 10805829785)) (node (lf 33538661785629) (lf 7822320301741961707564) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 738671705970737172) (lf 942187) (lf 942187)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3473751) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 6420241640352802766872) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 1008916279371300910) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 9002857866071852417044) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 139651064201240) (lf 110512261111941) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 783718697226534940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443753096) (lf 1144027568740614220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 747687702258040868) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 954870335869190202) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071952929991475342) (lf 6715371534432717832222) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206673) (lf 130856849883184) (lf 15101206673) (lf 15101206673)) (node (lf 16846315707) (lf 846770192595255338) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573011789929414664) (lf 6641611572038928285712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437260579116744491030) (lf 7527082322370501181480) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007643) (lf 8781587002582412951560) (lf 1007643) (lf 1007643)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 1008908583192444980) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 91270202916902) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 15032672284) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 954857684640038940) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504260) (lf 1004406080123928584) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 9372022478413690945710) (lf 1062939679261065252) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 114909770817673) (lf 123159530987604) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225878454323) (lf 6641611579735509680158) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510330671253) (lf 7674512142180183867400) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 1044938474622779440) (lf 3219847) (lf 3219847))) (node (node (lf 3959676955) (lf 1008908580776525840) (lf 3959676955) (lf 3959676955)) (node (lf 1482905) (lf 1144024267789762600) (lf 1482905) (lf 1482905)) (node (lf 1810525) (lf 747675607630135310) (lf 1810525) (lf 1810525)) (lf 3424565))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 7600896311467144855576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 1008908583326662710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 103364830920752) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 878300894658461736) (lf 1171471) (lf 1171471)) (node (lf 130304812884133) (lf 927840484519739420) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929432590) (lf 14966587440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 9003074047650059616292) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190542357) (lf 1143997877899690000) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 8560027915313891016712) (lf 1777875) (lf 1777875)) (node (lf 3358995) (lf 936852081955291196) (lf 3358995) (lf 3358995))) (node (node (lf 10551960982613777399822) (lf 783709901133414424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001260109995) (lf 7527082324569524437036) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826975) (lf 1071934784022233102) (lf 1826975) (lf 1826975)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 954870333050617872) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766217) (lf 1008922874964770840) (lf 11342766217) (lf 11342766217)) (node (lf 99135754527527676485861384) (lf 7822347331036307374138) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726059) (lf 1071960076145508412) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938927759) (lf 900827139937992756) (lf 96217938927759) (lf 96217938927759)) (node (lf 25841409253391) (lf 139650459451420) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573325) (lf 1044951123033391140) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023543) (lf 8781496947082539794470) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 6715326490739862650896) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16443154611) (lf 139653010407454) (lf 16443154611) (lf 16443154611)) (node (lf 729161) (lf 1098953083654111240) (lf 729161) (lf 729161)) (node (lf 3408159) (lf 1099005860212703294) (lf 3408159) (lf 3408159))) (node (node (lf 10805780625) (lf 7379409281792660979736) (lf 10805780625) (lf 10805780625)) (node (lf 12685107381) (lf 1008918478260371500) (lf 12685107381) (lf 12685107381)) (node (lf 1925349) (lf 8707601874500905631764) (lf 1925349) (lf 1925349)) (lf 3457357)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 7527046284777389129752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1008919577906233390) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9002947938064399990804) (lf 7315693637) (lf 7315693637))) (node (node (lf 6198790635083801870468) (lf 95668450738204) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 102815948431499) (lf 900812289282998300) (lf 102815948431499) (lf 102815948431499)) (node (lf 99740291179273090748661770) (lf 1008922878588649550) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1648378493358686254) (lf 6567806592340562624548) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1225023082331250702) (lf 139651064479802) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 26941189365801) (lf 1008898686111252510) (lf 26941189365801) (lf 26941189365801)) (node (lf 679955) (lf 1062972120223285308) (lf 679955) (lf 679955)) (node (lf 8255283261) (lf 8707709972986590625834) (lf 8255283261) (lf 8255283261))) (node (node (lf 1261056275853246472) (lf 6862999522521609830416) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503480342) (lf 6863008542915004121128) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 738678309348737038) (lf 1810635) (lf 1810635)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7600869289869380583448) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 7822320306140008218676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1062940782262845478) (lf 7449944167) (lf 7449944167))) (node (node (lf 11611021451) (lf 878294296917508126) (lf 11611021451) (lf 11611021451)) (node (lf 33538393350181) (lf 819750793317302300) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432133) (lf 1044951121154342920) (lf 14027432133) (lf 14027432133)) (node (lf 15906709713) (lf 8707664933691781955620) (lf 15906709713) (lf 15906709713))) (node (node (lf 82814444134824463330082835) (lf 684626310076760080) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031319406406334308386) (lf 6862999530218191224862) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9003002018649834406036) (lf 87970057420808) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 107756703432752) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 1144024266179149840) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 1008919577503580200) (lf 34638710399027) (lf 34638710399027)) (node (lf 761933) (lf 846754799298150414) (lf 761933) (lf 761933)) (lf 3408183))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 7527172385566955733016) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 1008918478931460150) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257833) (lf 127554087092272) (lf 15638257833) (lf 15638257833))) (node (node (lf 43432789811215) (lf 878304193193394216) (lf 43432789811215) (lf 43432789811215)) (node (lf 1433647) (lf 837769590141796380) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 10738098238) (lf 131405532717199) (lf 131405532717199)) (node (lf 64329148440629) (lf 801731996492890150) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801187861) (lf 783705503086903312) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 1008908581716049950) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 747672309095251976) (lf 1777815) (lf 1777815)) (node (lf 3408153) (lf 7674728343549600366652) (lf 3408153) (lf 3408153))) (node (node (lf 88521357582479) (lf 900803493189877784) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486385306) (lf 7600878308063751618604) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1013431976714764496) (lf 738678309751390228) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 89620398440472) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637749925) (lf 774706000279355420) (lf 15637749925) (lf 15637749925)) (node (lf 128107132035269) (lf 1144030866067587130) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 127554087092286) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 954870335466537012) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026049810447) (lf 954875276826345500) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858284177) (lf 122606686961702) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 1098969576328642598) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 6346436645261274316816) (lf 3691175955) (lf 3691175955)) (node (lf 16443220149) (lf 6862963506918730334248) (lf 16443220149) (lf 16443220149)) (node (lf 14564368585) (lf 7231970428395444469768) (lf 14564368585) (lf 14564368585)) (node (lf 3522847) (lf 9003074071839315427408) (lf 3522847) (lf 3522847))) (node (node (lf 1008894837821472912) (lf 1008893188150378520) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 103916332548268) (lf 1008922876306948140) (lf 103916332548268) (lf 103916332548268)) (node (lf 1925351) (lf 8707628896098669903892) (lf 1925351) (lf 1925351)) (lf 3440975))))) (node (node (node (node (node (lf 90119) (lf 3391829) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 1432179320012849198) (lf 7822230230848925761582) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1925283) (lf 6936777493816350752788) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432583) (lf 878301993096364056) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 900806791724777500) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035209) (lf 7822347338732888768584) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 1062963872007028816) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7600770206283894702214) (lf 927848737836482614) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 139651801792540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432137) (lf 1071979318270083114) (lf 14027432137) (lf 14027432137)) (node (lf 860249) (lf 936842186350526506) (lf 860249) (lf 860249))) (node (node (lf 10671546515) (lf 6715389541134645952528) (lf 10671546515) (lf 10671546515)) (node (lf 134702859460773) (lf 1144008874626744360) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008925627771322520) (lf 9002857859474782650376) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 6641611576436974796824) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 7527091336166825705524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 801730904363253796) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 102265520603164) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8633913991695816810658) (lf 783720896249823260) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1679437) (lf 87970057805832) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 8707628904894762926116) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940559) (lf 123158993854540) (lf 14026940559) (lf 14026940559)) (node (lf 1369121227842879528) (lf 6862963501421172195358) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 6936615357632695353352) (lf 1744981) (lf 1744981)) (node (lf 14020074998952721350716) (lf 846774590507466800) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 14563877013) (lf 1008905282241593360) (lf 14563877013) (lf 14563877013)) (node (lf 16577388711) (lf 1008906383363850280) (lf 16577388711) (lf 16577388711)) (node (lf 1728715) (lf 1044923084010487822) (lf 1728715) (lf 1728715)) (lf 3244337))) (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (node (lf 100617059377319) (lf 7379517368183718068248) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912860231) (lf 1144026467618357300) (lf 6912860231) (lf 6912860231)) (node (lf 16040927463) (lf 93469226287146) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758734469) (lf 918841536971112478) (lf 13758734469) (lf 13758734469)) (node (lf 103915460059301) (lf 954858784151683100) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906611405) (lf 950362884998135822) (lf 15906611405) (lf 15906611405)) (node (lf 15973810384) (lf 8560136017098110894116) (lf 15973810384) (lf 15973810384))) (node (node (lf 12013756563) (lf 6641512492847125954576) (lf 12013756563) (lf 12013756563)) (node (lf 133603213631667) (lf 1008905283181117470) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 1062937482117349384) (lf 729159) (lf 729159)) (node (lf 3293449) (lf 1099008059235991600) (lf 3293449) (lf 3293449))) (node (node (lf 10478164998020038606868) (lf 1144027564714082320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 94905178124558541550600218) (lf 7379481350381815316524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832804045) (lf 7231970431693979353102) (lf 14832804045) (lf 14832804045)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 13355835527) (lf 13355835527)) (node (lf 26940786647049) (lf 7600977376260437671960) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 1008922876978036790) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638012073) (lf 1044932980823097394) (lf 15638012073) (lf 15638012073))) (node (node (lf 81605370723237347941498886) (lf 123156846370860) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 123157516566556) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 114359947386960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 134705544077493) (lf 801731997298212902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136316053) (lf 927820693310242832) (lf 117110136316053) (lf 117110136316053)) (node (lf 64325524299797) (lf 7822338308443889827870) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 6936741458422261956616) (lf 1630359) (lf 1630359)) (node (lf 3375389) (lf 8707800054874742849596) (lf 3375389) (lf 3375389))) (node (node (lf 999887088878010510) (lf 139648177504280) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 33539064438813) (lf 7822257251347178405932) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 1062937482922655764) (lf 843877) (lf 843877)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7822176175558769311768) (lf 1351717) (lf 1351717)) (node (lf 1540256) (lf 1008906383766503470) (lf 1540256) (lf 1540256)) (node (lf 8929278100447367282850) (lf 7674692292762348781588) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 90067113590792198824411146) (lf 123155905757212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 1144030867007111240) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 6272640672762163413028) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574514024582) (lf 900827140340645946) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 6346436652957855711262) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 6375850032) (lf 15101206729) (lf 15101206729)) (node (lf 17114816755) (lf 6936777505910978658346) (lf 17114816755) (lf 17114816755))) (node (node (lf 12282159239) (lf 7822194185559232315408) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 1144009974138388520) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (lf 3227943))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 7822203197156533583896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 7527109350565335220276) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1062939682751217700) (lf 16443613413) (lf 16443613413))) (node (node (lf 1269899) (lf 113262784528412) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 900814488306286620) (lf 1417261) (lf 1417261)) (node (lf 12249052440094493458500) (lf 116007603929096) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140203773485231) (lf 90164114620452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 123159128334414) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227708629008) (lf 7822194193255813709854) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762974726248130400632852) (lf 6124985639985762959368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204243271902) (lf 103358254252080) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1269787) (lf 1144014370574352400) (lf 1269787) (lf 1269787)) (node (lf 1499289) (lf 1144016571208253480) (lf 1499289) (lf 1499289)) (node (lf 1663131) (lf 6936714440123032567822) (lf 1663131) (lf 1663131)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 1144014371111223320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 1008922876843819060) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 1062942981286101034) (lf 16040911015) (lf 16040911015))) (node (node (lf 112161729937546) (lf 123158389833758) (lf 112161729937546) (lf 112161729937546)) (node (lf 130304812884139) (lf 837768490630152220) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 1098956382189281294) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 1062939679261179940) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074131) (lf 7600743184681767469072) (lf 46730922074131) (lf 46730922074131)) (node (lf 8929043885775664726162) (lf 7822239229252087496734) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 738665108900970504) (lf 581655) (lf 581655)) (node (lf 3408145) (lf 882803388063399986) (lf 3408145) (lf 3408145))) (node (node (lf 1302559) (lf 711652306021744664) (lf 1302559) (lf 1302559)) (node (lf 103916399583387) (lf 1008901985585709100) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843423) (lf 8781496933888400261134) (lf 1843423) (lf 1843423)) (lf 3162431))) (node (node (node (lf 1122313) (lf 878301992559493136) (lf 1122313) (lf 1122313)) (node (lf 11342766245) (lf 7822347312344609701912) (lf 11342766245) (lf 11342766245)) (node (lf 99135754527527676485877828) (lf 1008916280176607290) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 936852087324147772) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 123158389964846) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123601455) (lf 927843783054671900) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 122606552743972) (lf 44535523123217) (lf 44535523123217)) (node (lf 1103514964915290292) (lf 7674692302657953431590) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087250813074) (lf 6198817656675055681552) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12685058227) (lf 1144027565653606430) (lf 12685058227) (lf 12685058227)) (node (lf 5973385289) (lf 74770951831560) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 9003056046445689634876) (lf 3490077) (lf 3490077))) (node (node (lf 10805829777) (lf 6641539518842936737816) (lf 10805829777) (lf 10805829777)) (node (lf 4094074925) (lf 1008916279237083180) (lf 4094074925) (lf 4094074925)) (node (lf 876611) (lf 6567779561946705330196) (lf 876611) (lf 876611)) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 6715389545532692463640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 7822338317239982850094) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1098959680723992596) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187435657) (lf 107212987154460) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816082665643) (lf 810740295393411100) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1008922878454431820) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 8560036937906308562980) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44533509398543) (lf 123157785894970) (lf 44533509398543) (lf 44533509398543)) (node (lf 130853629149326) (lf 6862945487022662680606) (lf 130853629149326) (lf 130853629149326)) (node (lf 8265082710607389065360) (lf 1062952873400885308) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846250171) (lf 7231970447087142141994) (lf 16846250171) (lf 16846250171))) (node (node (lf 1261056275853262868) (lf 7822203192758487072784) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578662) (lf 7822230227550390878248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608356753915930) (lf 9002947931467330224136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3195245) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 6862999526919656341528) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1144016572013559860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 846768000148668454) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 15033720860) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898341) (lf 123156845395996) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432139) (lf 74772361232392) (lf 14027432139) (lf 14027432139)) (node (lf 16040960233) (lf 1098968476816900132) (lf 16040960233) (lf 16040960233))) (node (node (lf 936836693155233928) (lf 139652205404244) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 63225878470707) (lf 7822203200455068467230) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470204565) (lf 8707529810309797806088) (lf 134704470204565) (lf 134704470204565)) (node (lf 3252619) (lf 1062952873400696880) (lf 3252619) (lf 3252619))) (node (node (lf 10671579283) (lf 1144016569597640720) (lf 10671579283) (lf 10671579283)) (node (lf 1384601) (lf 7822338313941447966760) (lf 1384601) (lf 1384601)) (node (lf 6241820749) (lf 765690005200125966) (lf 6241820749) (lf 6241820749)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 7822257240352062128152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1144016572147777590) (lf 1646665) (lf 1646665)) (node (lf 7047028777) (lf 10737926192) (lf 7047028777) (lf 7047028777))) (node (node (lf 43431850270731) (lf 819747502097350696) (lf 43431850270731) (lf 43431850270731)) (node (lf 15906218149) (lf 954862082686615580) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644899552838074382) (lf 122607493185586) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 765703199339659302) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074117) (lf 711647907975233552) (lf 46730922074117) (lf 46730922074117)) (node (lf 33538661834789) (lf 7527109338470707314718) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827033) (lf 6272640657369000624136) (lf 1827033) (lf 1827033)) (node (lf 3178773) (lf 1062952873400713276) (lf 3178773) (lf 3178773))) (node (node (lf 10551960982613777367054) (lf 810731499300290584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 846779546229620890) (lf 7822230229749414133804) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890961617) (lf 1098956382189109262) (lf 123709890961617) (lf 123709890961617)) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 123156242235408) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637749927) (lf 1144030863785885720) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 1008919578711539770) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846282987) (lf 1098981673909780540) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 918841538447507508) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810471) (lf 954873077803057180) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027448525) (lf 1044957720103157796) (lf 14027448525) (lf 14027448525)) (node (lf 974903) (lf 9002857875967457067046) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 6862900443329807499280) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 6420241649148895789096) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973286937) (lf 6936777487219280986120) (lf 5973286937) (lf 5973286937)) (node (lf 3440927) (lf 1099008059235991614) (lf 3440927) (lf 3440927))) (node (node (lf 123705863905425) (lf 7526983234382605828120) (lf 123705863905425) (lf 123705863905425)) (node (lf 12685107373) (lf 7822347323339725979692) (lf 12685107373) (lf 12685107373)) (node (lf 1990885) (lf 9002749779680795328532) (lf 1990885) (lf 1990885)) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 7600833261072361553944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1008922876441165870) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9003056024455457079316) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379382255801213173892) (lf 98966985670684) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 918826688060915740) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893214411) (lf 1144030867409764430) (lf 13893214411) (lf 13893214411)) (node (lf 17114718443) (lf 6936741473815424745508) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750792) (lf 954873085252239432) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 26941189365777) (lf 1144006674932367390) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 1098986069003329604) (lf 1745107) (lf 1745107)) (node (lf 958573) (lf 8781496949281563050026) (lf 958573) (lf 958573))) (node (node (lf 10268893333) (lf 7379508356586416799760) (lf 10268893333) (lf 10268893333)) (node (lf 12282388647) (lf 7379517376979811090472) (lf 12282388647) (lf 12282388647)) (node (lf 2056413) (lf 87970460073998) (lf 2056413) (lf 2056413)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 7822230218754297856024) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 1008916279773954100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274567) (lf 1071947981517602854) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758505099) (lf 810737553727979550) (lf 13758505099) (lf 13758505099)) (node (lf 59926672416805) (lf 837765192095219740) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832771277) (lf 1044957718224109576) (lf 14832771277) (lf 14832771277)) (node (lf 130857723298000) (lf 9002812838871671652388) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10134659219) (lf 5829855753602429288464) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 7379508364282998194206) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 846764700003172360) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 114354578505776) (lf 3514795) (lf 3514795))) (node (node (lf 12550627467) (lf 7822338300747308433424) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 1008922876038512680) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241755165) (lf 78069486714894) (lf 6241755165) (lf 6241755165)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 7600959361861928157208) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 1144026467752575030) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 129753110380592) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43433863553039) (lf 927848736896958504) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189349415) (lf 900819985864507420) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 10738196542) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958549) (lf 846767993437683750) (lf 958549) (lf 958549))) (node (node (lf 83418980840616371454885892) (lf 810727101253779472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64324987412517) (lf 1144016570537164830) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635)) (node (lf 3424537) (lf 8560172059089269456956) (lf 3424537) (lf 3424537))) (node (node (lf 87421577519247) (lf 918817891967795224) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126002723126591642) (lf 7822239236948668891180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8302034753247350751392) (lf 765699907515662356) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 107212584484888) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 783713199668314140) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 139653010636858) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 129753110380606) (lf 15772246187) (lf 15772246187))) (node (node (lf 96217938911367) (lf 123157382332451) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637770711055) (lf 123158993141788) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101206735) (lf 1004406082137194534) (lf 15101206735) (lf 15101206735)) (node (lf 17114783975) (lf 9002947947960004640806) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 7822176171160722800656) (lf 3691241495) (lf 3691241495)) (node (lf 12148056213) (lf 7379472340983537303592) (lf 12148056213) (lf 12148056213)) (node (lf 14564368537) (lf 7674692286165279014920) (lf 14564368537) (lf 14564368537)) (lf 3178789)) (node (node (lf 303139) (lf 1144001176971493400) (lf 303139) (lf 303139)) (node (lf 34638576148527) (lf 1144030865128063020) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990887) (lf 9002776801278559600660) (lf 1990887) (lf 1990887)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p29518 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9a3abc1bd07b51b3619a827d0d8e0cd413e8d9104de357c3208201067a09646b886cd1a56015c1748ff48d9b19ec19a827d040e02d418682a905961b2219ec33504b208946b88207055e1d5c2fa862d0c6618dc6c88d931b2e0ad46b580b105520aac16e83bb1fce35e46c482050d9a09bc6af864107220cf23abc2af040e011411a87570702365a3abc2af200635fc6b882c11b260acc6b58675040e011411a80b105560eec8088d8f20260cd4112826f04fa0dc41bf8d5f091e35e469a82011fb21b3409d833f0f561ccc3ab83f302bd404e01b837f1a69404602284c501a1403e33e85b2a01b212441c500b9fd60cb2804c5270a52363c803c417087f131421f5005882218842948426a00710346a243359fe235fc19a90018e42365a3b2c8550f551d063a087649fff105c21f4ffd80d615aa7fdcfc1106d3fc61bc8fe9840e0114169822c9fcb01941294fc190ae1e927c2c24f04a200642fe82ac907b18dc1038381045d0cd631b8207008a0e041194225907a3f9441e833504490d061e18d88866b081c1aa86371fe108966cb82251f8235e2112c27d1b2218541378d5f0c8220f412c8341044a0d54103833506660d8469a8049046a18cc31c8d931b1e10447c28d6b1f6619bc12085f10f1a215c4134f8586aa3e141a082250776081c05882aa9f8320f41a0822507760d541d682071f8120f61a08225107a35ac7f48ff9877e36227f4c2d31afd20f61a08225058e0f946bf473d8e7a20f21d8c8550f150d061008d5f04de080c1a08d6a85ab081c16a434185923f9216ac2af076108961aa8225040e0d04319822f04660b540248d7f1a6a0d9c1ac8d971fd235e21a0c2250682365c7f28d9305a61c963928d7e9fef081c026863904653f961aa8fc3840e0ec6022822c86830d541038637008a08ca112c3b1044a35e41a08fc29fbf129c41a86869f8735c413e8d9104de357c32082591f863fb41204fc384de357c1c88d888f5b3f946b847378a6e1bca39ac7370f1d0d061aa8d71040e0abc1a08fc31ad51a0e6c4873507221e341204341868209f4363434186aa02c4157826f1abe0ec41128d7904b2081c33d82a9061a34ac6c48057072208fc3c5878d0e661cd43eb87ad104e3fc413e8d9104de357c32082251af2184431986390c6e364c6c78d9708221b342f883410dc61a0c0028426876336246b882e704de357a112c355040e089469a80491fbe08d42fb83b11f013f9e15a82c11f8b3f146b543b182860d541d84fe38cde0a427efc2591ae20abc7ef8d6b04de3ecc7f382af1fc53f7e1128d35028601241aa82071fbe0ec41a54fdf855e050c02482591ae2081c14e8d891fbe1824015804f04de09f46af8d9105ce19047fac2431fdb0c9c7f5c78b10aa1e8a7efc14300920d541038f8107630ec40b5422586aa08946b58fdf058e088c6bf83671fd53f7e1aa82071fbe17d42fb86371b2e0d9c6bf83c906a200841554fdf86aa081c11a801100263f7c1a8860305553f7e1aa83c91afe0d9c6cb83ad1fdd3f561e48fd4844b0d546b882071fda08947e1c2b51b2601143198234844b0d547ef838f1fda0a141378fb304b235c41038ff50bee18cc1128fc3069e364c25380210cde0a443cb80cd0e6604443d183289feb0d547f9c2071fe3011411a4fef840e18dc369823500260d3a7f6c35504461b847f5cd971fd31b4c3754fe78f2e1ccc7f2c7a3064d3f7e14282591fbe0abc137827d1abe3ecc6c8864104821e3439a87991fc70a447f0c66f05ae364a7efc355050a09646b8820704de09f46af8fb31b221904120878d0e6a1e6402282350c66364c33782b505213f7642b87989fb7105c026863908753f6629385291b1e3f5e20b804d0c7210f27eac67505553f4e42a8796867b090419e8fd18f1a215c3d64fcf90921f6a7e6c7251b253f2e41c8fc990921e0a7e3c67f01760aaa7e2c3c91afd20a639b88290be13f0e30886331b2619bc14886870f2e215441a4fc186960d3400985f704693efe2e1857b0bbd3ef6101805705ea090a7ddc8630ee538460eb810d8aa61ddc42888128217042c00c810c9be7354c6bf83631a6935a66b48df306ce3b1a6b4c36506d238426aec0530c82090a6abcd5d1aae35941738d689abb3eec6ae82e11ab13eee17982df1add3ee605a867505593ede32786730d693ed62e785db0e5216b426f47ed908e1fb27d9cd5f1ae20b7c6b54fb18b9e147c2bd856a9aab098c12d8d549f5f173c27a849f09c112062e88f9e88ef120423b856a9f5b19f415447178e2e1c543074fab9f1a07a424ac1b900551136226844f04ad123e24a8559091d3ea620b85370c6a10fa7d3c2dd01b63e9a33bc6790cee16ca7d3c9ed01be27e27d2c85b100d3e8e0e28fa1901221443b54801893212ba39fc73f10013e762c085cf09f23e742ce85dc9f3f112c2724f9d8896173c27c84e09f371c4c39645058b9e14142e285dc9f33127c2644f979ada356c1738d7a9f2b1c4c36b83509f2719ec1564f9183363e3e3b988630eb50f660d983e3078902e61e780b905550f5e1ec85b107ad3e360c381b703d13e2e18782569f1306ec0f1458986660e6204dc09b0921151628c85450b1214ba7c3c17f03a502ce05780b30b653e1630385f5009208d27c1c20305f60efc1484f8182860d3a7bfc1ff04353b4e30e86251da5) (ReplayFast.packedGroup 6 0x1044294842480cf35c41128d530016096c6af8259073e08341348d910c9a09540328d2b00d201ac00f801b04a20b740ff8cb919760eec033834f06aa0dcc1b783751a6a35fc6cb80350c46057c15e8d6b043e0a8c3bf860f10aa189c3cb82411b25057e0ff82b101560a3c3cd88490f06087a033c5f70daa0d142b583b90b0a19a2005cd71041a08946a981ff00ce0e7c0af83bb05de0b741928d6b0562085c29b83cb04aa35fc13b836f087e0f346c882910c121b2c1a486d31b2e08643bf88550f2e20947d4800b015636541878d2a843308946a981ff197232ec10c821b06d200b401c8d350056363c059853502e50a461128d5305620b7410681ff1f020a4469a8d95006a0c3c10d8d2b0efe02ac42a8797051d14de1128d530bfe193c3268d951b2218641484217877632e465d800f003601ac0348065042e34ac36a86d3068a15ac29b8d96864b35c4033815f05de0b741128d5307921c92177c3bb073e08341128d530bd2085c127825704ee193c6c88d950c320a446b583c91afe362415e82ef0bd90a4610682251aa607fc15882e50ce20a443cd88490f06086410d8355006a3e0469a421787760e7c10682251aa6003c00c801b00ca0d3c695836f06ea35fc6cb82170efe1e0442a88570f2e1e941928d6b05c602ac7d44325844a354c15e8d8905da09041928d9302220b4406445e987760e7c1068cb9197617fc30183490daa1b4c1a282571b2e003c00c806b00d201942b58d2b0a6e35ac15483c9055e35fc6c482ed0bd914de1128d530c4607fc17182b101560a3c3cd88490f0608641b48d35034e05aa0afc067073e08340af85370bfe095c128801b07660d2a29bc20d073e0d341a9801b0766093a0afcd7100ce14dc1cf815f041a1b342f4801b06960d4c1b786031afe3f442f646cd9ae2019c29b839f02be08342fe85ff1fa20d341b785ed1afd17a66b88067073e057c10682251aa607fc12a82770d9a35ac15883cb1afe0dbc1a6834b0da6050c6cb8d35006a0da42f4400b8ce218f400543cb844a354c158839f041a085c3bf88550f2e0f2c0558d2b1f1636546c486711f051b366b880670a6e0e7c0af82251aa60c2c36687259afe0af42f646cd841a0dbc1a6860305560b3c36145ed9f66085a29bc39f02be083401080a906960dbc6bf82170efe21543cb83cb016235aa1e5c2251aa63fe47d4415f841a0b740af80190042095c2ff835282bf0b74106815f04ae006c03283531a56180c17187ac82bf0b742fe864f055a36541728d6a80cf35c46af806705ce3622033cd5f1ae208341128d5303fe32e465d815f10aa1dfc10b8d7f06de14dc21f821b005a00040018039006a363c69a8417028605ac0b981a7033e068c29a85ed0bee1b5c36a80b30ad600ac2278067087612e42d983cb03ce07022f6c143041a08946a981ff1f020d441c783bb079208fc6b5878d1fba0a3a21fc36f044a354c3118d970da610fa29bc20d044a354c15782b1057e35ac6c980b11fa910fe30886ea842f08946a981ff07c20af43928d9706ea085c6c9861f0432086c6f9802d0072050c2f68d8e842f083436986cd06ea08946a981ff197232ec317843f042e086c6f986250c323e046c78d910746105c025853708ee10f221fc62f044a354c0168039006a363c69a84170a6e10fa392c1ff0c460d9410c415f9abe35c4392815f06de0dd48008d7e8e4b1e2c1128d5303fe0e3c399823f0bce191400080571b2a34ac3928fb304351c9610682251aa60abc15e82b11afe35ac05883c9061a0a920afcd5f1ae208341128d5302be0d2c1a786d31b2e3f141128d53077607fc3928d6b07921c846bf47258f2e1e2c148828f0bd6001c1214241877608946a981ff1fc635ac1e4872482bf1e5c6af8d71041a00840098139028e05140a18d3504821e641a685f70c061b4c6cb8fd102be0aac3ac8d7f059e35e23acc2d11f99057e1128d53006a07fc1b48623043a1e1442187590f2e1e2c6b582910526001c11f8b231fc235fc16d900907d6057a7f0c2d91af31c7c6c94b23997636241df84011afe35e45914fd1844a354c15782b1055635aa3ccc2251aa61e647e2c2bd05623f123ccc3bb044a354c69a803503fe0a446b583c91be617a67d98216848308946a981431a6a00d43cb878b1abe35c40ff85e90bd6090412180070f320eec7d48d6b079235fc6f982bd043a3ece3c088570f4a0c9a7d4c1ff05620a3a3ccc1431a6a05140a380211ae208341a686d70daa1b4c3cc8d969af310340f147ad855a35aa3ccc2251aa60da41128d53006a07fc2f4821d0f02215c3d2866b19761e646b582b1051e36241df84011afe103439581e316911e6615582af064d1cce1128d5303fe0e3c1cf8d5f04b60902366c375074205141a746838afa15aa2f6c53702e50d060358254866b012c7d44225866a09bc112400b8526002c2f8433d837e06f40154225866a096419e86cd1ad6357c7d9827d1b2219041128ff50e661eb2112c22506e20d0419a827d1b220eb47f787051b2d0d063668fe11ad508966af833504fa364432086cd1f6635ac10182591af208943418798844b357c19a827d1b2219043668fb31ad60cf412c82250682080c148828f0bda001c00482431fa20cfa7fac2030f161e5c121800705253f9e431884a9fb31e6c39a8fbc8e631cc400647ab85de)) (q (ReplayFast.packedGroup 6 0x8341a5434d841a0d327c0c20d1f01079e2ea81e683c317540f041e38baa078a0f2c5d503c91cbe2e9872ea0071bec801473384161cca7e3c20b1f8d14162c085049f1b17547c65089830206b282fc4f120bd07a62ea81e8a10f07442c984d0a10b00ec04e5083826a0292840c17b073941fe3248668a0fb1744225856aa01b1f1c3ba4fa98baa3ea23edc687201a1f6a83dc5c103660fac0e350718dca41c23fbc8230fed40962e790248fd3110c40084710fd21fca83cc80708dd41de2bc86df209641d68248708a0e703a4077802aa09715e42e0904aa0e317041f88d6aa0df3fbc0c9506d8b9a05e40e95021840e4082835c14b03251fae42887ea8ee31f543b8506980f6262a7cfc6ad1f3d419e130839c8f5f21243d750658ed61d7c0c9505580f24152831c321047238d2830c6550e11417e32b8079083e11d2420c5d510811f9e3fc87e69f3f17547cf505d818600aa7cfc1031f3d14b628c852ca0b705546c7505592fa047c3f588510ea140ee2218472a06f1fe43a650198b7e07126b5c15d1ad53e1e3bb87bf07391ce600688210e713e0e0bc81969973025c5c3c513026d2e1603a819a9707052c0e34b238ba62c8a5c0c5cd080a3e1a5bec44b20312de62c28097026e02b40688047008612342b381ac8e9f1da43a74b778fda1d82406c82310191fe643187f8961f01d403c8a1a8a9300ec064419d84163e0a0c9c19d0a92064a469c5d311a52a4e28c857102ba1b8c2dd852e8a73147c29c4a018a3e32e24bec6570aea01e422184ef08e5234e355872c91a335bc770825d1d5d1e862b9903a8ee708e41ce448189f61202395c8470f4114d65c285cf206e2ddc46888d3170e1c040fc81fb03e6414c5498a0112fa2c3c395872f16fa06cc0bc85a90e1e0fac2e0905520722e045c1877310c61d9c81181c716f214d43738fc0a0b317040a990231fc2065a825c51902aa412a82bc5d5031a06ec0f450558af6160c5c190391401413e0ae85bb0dc635aa81bca93209e2df45bb83ab16f20f8c1d78a0103662e1481b90390af62e0a829c5cf164541462dd815502f2363a827cb77170a173c5918b86a09b167c2d083daa0971b7c2974d978baa365a81cc5c10af21b7c7e64fb58b9e40e22ccc5a10b323ed2817c5cf205d41267d2884ca08f023c043802aa08b06d481f50438e1a40fe1cc87bd878a1ef43e3c85b0f8d40f601d80cc8f77218c3dd50398b061782357c6af16fd40ae0c580ad00553f9e7f387ba9023218c408855296ff1bec37f860e96f7173c28785810bb91ffe42387fe96ef2dec549902b16ee40e4587817f20792dde81c8b0f0b9a06c40bf903f12fa2e142e781f914022e1c5bf875b10c61dcc7c3840508022ddc5be86ab1f352dfe2bc85cf0336065c03b815516fe2e0c28785c30bb9410603b819aa07f07ec5c2503983e62e12815ca9316f640ac587817f207240f65c285830af628048198b82a07705540cb5039970a40de2e785e10bca171428a80ce8b131bdc2c4502b95262dec8158b850b0615ec5008b83206b05ec819c5bb02aa40c636f8d8ea05f14542f1502b8baa40ac5c3502d8baa1c4c2b1872aa0572e142f0859f0b421cac2b481e2a0533c4416f8f2887b30ccc1ec4df38e2e37ca813c5230b6537ce1ed83dd068e37ca272c50309c940962e285090bb914d60a581550a6a2e0a811c15307e2071a810c62d045d3e262ea8f888ac7158c2b48f88a03f147c29a477d8faa1df23dfc8510f7d1d7e428875ea03b1b946c7501b8aa61d6c4318810a0331aa426f50178ba6078c2d8872aa02b1c44387860ea0270ff47a45011808605ac804c02101a1400e291870f0db1400617e8f388a7b147c2e3853c9ff3147c29e4539885214e27fac51f0a713fbe0e38fe18ed21d727eac1b102f2354c0e94fd19f1e065a053c5d30d561cba052c0a5001e029a358c6af0d62183a5c0c1b50b9a074c0e8840301ba2ddc3598b809f9b05546b5c5191ad53f1631486f09f831a7c351860e9f7f17547dac18d03c53ea60dc80e903c1363e2b985191b1d1f0e3ea87c29f0719d41544df38546183a6cbc18d1f1136562e6817f066610041e287c710b61dd40e94d9186660daa403c8070fd3216c3f4480990a220226c7c52f032e35e6403885b0eb935c62e9872a9ad714bc6afc80910a21dac0e3477b90461dea3b4c85b0ed1354e0e38d358ee6218c3b34d2b8b9e3efa65dc1b903c5086e01c821a9973171c214853a8ca7194c328856a96471c4c420c7010e551f761e586d30052183a1a0c2090ca60d023d6c4c701a11e6602180d08f2f0e0c375476390461d8a3c7c0b101911e2e2b3848c8f0b1d943bf47378c6a1cda3c1c20b01620b34155400583fe0cec002821e8eb31e3c42488410d2d1cce33a80b105a20aaa392cfc10f01034e3178692819f033c00880d28d9b18d437545ed8ce20bf405582928bd315642ad8fb48a6f02ac17a82928a6b170c29e443f8b6602cc25c80d0879708341ba86d3069d0c9641087dc85df0ec43bf42918bee180c349424181a2089625d84c70b650866021816a842f19243074067889e00aa005c20d044a354c0ff8cb9197635c4005825904b609a46af8d91073e193412a8019003601a4033834b06a60d541b983750bee180c36a8d351b2e3f4401a8623043e1e1c334882108ae11dc3ee8d8f02bf) (ReplayFast.packedGroup 6 0x5d4009816ea0d301d48345135836641ba80ec17b203944b65118bc5226a0554600904b164644b440751378ee241ea89acbc502aa16ec5f0903182f640c27c7cf8f218944ce008809ea2630eac82c8bd6a11b15bc8464fa383623e8a414c04501911276414849ca25f040c273512d8ee241ec5f4512b8cf60c2c154512787d610044214bc5956e07ec0f989d3178a2ad2892c4ff0d5a1b1a5e2ca7d12b644945559127155a2ae43808d710e5e167c34a86ab0d522dec5538ab3155e100c06d84ef08862f14894d0a509a9449e8298ab8a24b1b7c2dc857314fa05e44ad8d8f02b22aa48928aad224e2ae2892c179224a4312893ca7d02f2256c389872d0d562a9c88391258eee1d7c87f51238b3a1772890c6670d9143fe1d990ff0335447e05882a8a23b1ab488dc4f709c54466030908497ab05645ea4bc582f22f1288bc41b0b65445607281d0a2271aac7cd445b88b61c22888c6a909bd443e354872e978b41b40eb81b501b62f12886c6b30e5d442e2b481e8a213092c0155107880a036c0eb5105836a199620181d48cbf197c332860ea2071cec00651018c5e19cc30750ff80ea14d240bc817064a108a87ec71307b543ee06e811aa1f303740e850f7a02a35c287ac7df0f1143ce318843aa1e31bdc38450e9a1d213520e9c1b103a543be22a856aa117037484944b58a56422c25a50ed8b6e2004845852aa1d71c343e950e990061df40ea50e78dda4396372815d21c70fc470a50e18ece3eec3fc854f8a9e074286fc5ff0dd54376333850f0925436e2b89070a1b31b4437550d7815a032286ac44b09bd434e24c87d2a1a3156c2b481aca19f143436450cd808e10e2865c0470c6a10f207fc4431ad503ee07d80ff00550cfe032833e9f3313dc7cc50c98c723ffa2a7c54f09a1431e07281d8a18b10040da83a090b715ec42d50c38b02143c2f250c18ed2071285fc56509cd42f6023843aa1771d7c42450b98ad2078a239c44301ba21243f58472a16f16042f050b58b720564372852ea12f15dc36d8541083a425c23850b380de1242858c4b1215f1fd43b650ad813e42ae00d816aa1531c4c6b850a789a642963ff8778a147010c06450a1812a10bc246509f8aa61fb4239509d837607a284dc02102d511d623a8807900e14aa84cc67b055121263bb87fd1091425e2a7819a89bb19dc26e84a4a12b05ec0cd509388861342848c0410871213e0c7884e9f4717040aa8fa32095423e0bc81b103a1423620f852d095a422e3fa880aa0f316dc20f90790a59421e31a843a8de7127c26f46ed8de617dc376505f9efe1c941975055830e0522811cfc91efd3f8e3808d709fab18ac21d4fcd816203427d5c5c30af617727c5c67b05553e160268639046935ae24c84ce9abb012c21d47a182f61e826aac75f0f412df634086c090c718ac21b485b8b86178242bc03d008214ea42ac18f00c7018c2b54851809214fa427c189005521262e59086908f13bc82a48458b7635aa421c5cd1fa920fe2dd8fcc906f17547d548338ade417a415c5c120451f7610687dc904f13ec5be44e58ba2139210dc625043520961058f848a6f080429b47ad85b21eb2411c2611aa920861328d5c8fab080c7f141d58b9a075211fc201047d0cfe1048f8a840b081419f433b840a0cea121c20104850a4e1018292851f080c147429584060a52211c4110845109620884248843104421044278822109a298c5190a61087e0ff821e89a3172c268452f8a3214ba295c5190a5507662e681d883a317340e841d78b9a075a26bc5cb09ad13562e584d4899f172c26744d38b96134a10ec1ff04391f363ea87cc8f731f543dc47e190461f823b7c8230edd1d164248744902b215c40a47d990ae1f623c0c8570f01207e42b88368feb211c3fa479f908e1e7a3a9c8470ea51f8e42887e29027214442747b590a21ed23f7c85b0fdd1fce42d87f28f67216c3d947d390c6204a09ec86302791f1643187c48e771f4c39d481d8fa6211240dc7d310651f7e3e987de8eab20843aa474b90421d2a3a3c8210e8d1f4642187d08be321542f8444990aa1122398c8550e61206642a883e8f9f21543e745f1904a17c240bc82b0be1205641385f08b2f207c2cb48139036165a3f7c81d0b2d154e40a85528fcb20642a947e39026154a3f0c8170aa512763f7849c88931f8422447558fc6112239dc7e5089104f63aa813c801b1cec0064245840209121d0c17f03a717340e9414586ea1b4c0a283a1069d14e62be85c70a713e7e27d8f9e9977175465d502f83f640ba802c037200917b610185ec9fcb08247f24fb984163ee2226c20908993eb61058fac9f37174c7cd4f95841a3e527c9c20b1f2508d610382348467081c1194437882e10da21ec41708791b6629186d88173082c05c41498a4a0522117c207045d08c61038230845b081c11642558412095212bc20904ad0a9610582a48bc7173c2f145e18b9e17822efc5cf0bbd17762e785dc84a70824129425184120942127c209049d150628f85408a77147c29d453f8a3e14fa252c41b094910e620b84388877105c21d44e18ba213822f2c5cf0bc9115620c8454855b082c15642a784160a9a155c20b05550aa610582a889c7174427144df8ba2137a273c5d109cd1ca62e987288e5b174c3964351841a0d421a9c20d06a50d3e106834e8697))) (q (q (ReplayFast.packedGroup 6 0x1d7c8b38c3d0a0a310c2df81c90af2066c0378c4907d630ca624c5810e2635c42b290dc978b06f41a74a458362431488381d118a230cc60380dd1f361acc62449f182f605e459d488187ee103a285c0f503c910e62e2850a886f463421c83ad076e2f1444089f11526203c3b885bb02ba10dc52283f10366072a21bc439075a0ecc1db8bc5231a22044f886e302ba1bb4549880f0f7215c45eb84370b8a387221bd18d08720eb41db8bc5110227c45498fa5109a1b8c2b890f10caa45740ae90e3101e1ee45eb8a53218610dc528841f1c31438e549880f0f7205743718a4f17ae296a70ec5e309d242dc5288be720c2294c8748a5493e3295c52583e303661c346ca89f091032f141db8e1d110227c64fd918314ed220670e918d178a10e41db83b3075a15c4371815d1526203c7d287b9109a438c8c187131f3627c444188811ae243c42ad86fb0caa17842f286ed0b8a0fc41b690c3086e1ae47e0820f0c75438e5e28439231a05742dd86e3076e2a4c407877122ba0ecc37690e307c20fdc7028a25225a16540e54e1da31a06c45e2843922ba0edc1d983ad2186463c70e87131f3635c434a86a90d56156c2f284e920e2292c5308a6f145e05fc221840522c1463e2b8857514c1387689c90c30b9a293c53b8a6502fe14642b886e30b7605745499075100a2044221845f14e613fc3768e1ca31b2f1421c83b7075a278c4ec85190ae21b8c37b90c317ce27744ef85b7083e14ac4028fa5109a1c2432a918d139e17340bf88110886278427f86c70d52279a8c6d18313cd462e0bd81791505462637b8ae8a30f1b84871518581ea079a8c1d1750bc246062ad855d202d45fe0d8917d8af205e482c517b82f206c482c51758b42167c690d0b91ae1347e3708de8978b10e45e2815322ba0ecc2b186e108712f1621c83b3075a2f145728d1f0b3a167c2d086ed0dc2430c57b8d210882110c58184ff22f534860bd86f721862bdc5f38afd0af245d44b485150bca15642ad917b1606172c27584991a421f8c3fe8b0b099e1a543945175a1862f9c57e9175160613fc2f2855922f7137c3548b0aa2eb2bdc03b84f1093245d43fe84d101aa03740f28a8ca2eb15e48ba4d1fa1862bdc5f38afd0af2178c2f0902f20c213a42ae8969160601dc22184991a3e13443fe91758ebe425268fc0d501ba079c5464bc588720564371915d0766158e3768de888730edc1d983ad0ac614642b890c317ce10e45698acd13ae2b442db841f0dee05ec37686df0a5620147d2884d0e12195456d84371a3e2044221845f178a2b5221cc56322ba0ecc21c81550dda45d221cc5630b762f9c8618571076e0ecc1d68a3514721bdc51d841f0dda1b7c2958fa5109a1c2432a8a431d0a10de21c8fdb086e003c02082830be618c412b91798d561b025f3c5c517cd45de37b9076a2eb1b7c6f451738b0245c628885e4a13f172c221909ea2df12643f750758ae241d429751698b7605ec82d45638ac61d7c1d9916918660eb461583b7147e05ec2bc8ad7218630f48b389a5205e14542da85e50aba3e245a281b1212a01bc09b80d503a21dd43b481c907c2103a2b1c777076645a461983ad18560edc51f8ad718a21c4c7cd8d710d56158c6038b45080a45ae0d8906ca2d30ecc1db8a3f075a30ac8b5876b22d145ae3af90c3187a459c4d2902f0a2a167c8b5516d8ab635c28b4c3b315ae45a48b685b50b7e2f9c621516d836607228b5c5e50ab635c4628516987660fac56b450b8a16178a8b3c57900ee42528adc17f22b51f363e687e4a03b056480e5165894a16ca8b1c77b0f8145860729129a25207628afc6e51c2d12d62db841f096945761db83b302dd456e2008588a2b316e46c74fd182fe3f441d04d919b220daa8abc59f1ae145563338513091d454e37086df189d454615882bf057a3c728a7c2b705723cda8a6c04910a718dc11a445b8a32116c402880f1f4a20443a0884d0332118c384454582f23f44836453180963ffa22dc5190a8a14c48a681990eb61d04408885308b5453622e846b1022212c384514b8ae215e453a44858b6e14ba23cc48508f215aa8a4c64b0c9215aa8a3c5790aea298a8a2c2bf1e95450e19989aca27f18cc89f51418f86203a89fc2d7046944f60bd8196a2771bdc63451398dee293a898c6f718d544b61f786e10ae216e4297880f10121ee442e836d057e1c9a87fc80910ba1c9a6d5c0db1b5540762dc901ca1d3107c876506189fe178a0cec2d1033940c614b83dc9fbb0a7c3074d91901a1eda5f3c5090bc52f5e1f28d90978b13fc7bd4a219fba1e9250cc1b30b820fac0e44a17978a285c5fe81f3144228645ef857914422f9c5974a19944215e40f98b2f02f206c40fd905917ae2ffc597898f02f243fc3ad8fbb220e431450c4be7836205e48984a19979a444c5f34a17978a44b40fd81f3206227ac0d8894320c2285c51290530e0228646b8872f0b3e1a5435586a916f6285450f8a1b01b6100c22184ef21d141862dd86df144a1bdc2b8817f0b9a146489c87750eee3e9440987e30a56110420e913b143616042879061091544ee2208443083e287c50e84ff0d521bca89cc17f220e431450a9113143140c689681f320622f120cacfef032940c68188fa302aa2ccc8259053101e44dc593503182aa16ec7d19031164905d63b787ca82df) (ReplayFast.packedGroup 6 0x81626a84d308861264102423b89da13bc102cc4502a330fc0a6c57d14010386616817b0af2147c0cb9167029630fc0a4857d20fa1b541a640998d52314a048c3b300aa0b741d68c2d080a0ffc5a38c53186a06ec3898091081a0f6c1ee8f9b1ae215a437d81e9069e02d400d86a9021102461d983ad185a10148cc8b4680ab0eb41d98c2d120a240404880e100a901660f7907280ab015404883b3076e29041d68c2d02f61bdc2bc8903120a240412c813320e6395c66e8cdf168e02641ce8e390f8209bc13b82750ef61f847158e7d1a82075c02c80310c32087431f846301ca1cec3c4409985d60ba47408da303ae136c3bc8c4b0ffe469c24c91a280ab08ec04883ad076630b4482890120e62d1c202809907660edc52083ad185a05ec37b857900aa065c3ad8fbb0f76075c174839c80ab0ecc1db8a41075a30b42bc86f7013208ec21b8ad919be337473d811105ba05ec482890104b206c40a6815107421ddc3af87bf0fc6066c1ce839908820154230806f05d60b7c61f807f026e3a04723857d09261d0c0568f930cf6197c3b283bb0d96081211dc09905ba0ecc1db8a41075a30b40bd86f70af207bc56c8b470b9a10140d883a10eee1d7c3df819b073a0b7c1748125199636ec6e987e3016206742309121187d038e2be8492813302441d683b3185a2414480809901c310141ff8b47186a07bc8a08f892056125204cc3b3076e29041d68c2d0dee15e412c811102f6240c47f8d0d1e7e395c68781ef025e049456c8b471ade36fc0d880e301c23f441d08151029a1ddc39887e30e86118403f409187660edc52083ad185a05ec37b8579120623fc016809103de2b645a385cd080a06c47e883a1029a1ddc3af87bf03360e7411d823d013234343f18125008e04cc6df8f3d1e7e03940708467220502661d983b714820eb4616817b0dee02440f78b47080a2b640d883a10eee1efc1ce82dd05d60b7c174809888b30aa433d86750d89026600881250182375484c8dba81230244016801105ba0ecc1db8a41075a30b40bd86f70af210dc2938259018601140608047188a2f64691813701aa367404c8c3f1b4a13ac62580f708b22d1c6718d4319c210142308e1088b305ec37b857908ce116484a8ca7194a406a6d2ce2d057e0ac4743819d1c95367669e8e5b1c4a39642338625084a43d410e4d238182011c02280910022003c093851317b20b7461f8d9d0506095c3278da70bfa0aa46918da91a7a11ac72c4d239a4611ac6d24da985c60bc47284da79b4e39741788e8a9b3b09dc35e86bb1cc238fc6ce82bf1b5138fe17882e91c7d39866cf8e35060639828d3c50d1889469602180470a75468e27484d10886144c61f5073a2fa41cc24ad17d03ce07940c58494a3330ffc629902d186944fe5bf872e81d703ac078802a81130244044802aa0b7011489f4563880a375a21bc563086e0ecc8cc8c4f075a30b42dc86df02f6416c56c51a1815a04228cfc6a3233b2dfc87b46af9ae21abc396519b843a196440d8788a3330ecc2b18437076e29028cbc1ef081d465633386c6a32716b4264519183760f6a8c6c1bb03c9461e2ae85670921455622980f309c13a8615f8ea0813302648aa517d836e061c0f15163a1ea108a82ac1b720a93c3e78782b11e4d4576200817f22b606d43e0877b03b145060c38f888ac7158c21b83b713ca158c21b83ad16121b8c522817b15cd44b6549914122b5408e3718a9302ba0f8c1998d90947f196403f887d8e8e20c22b1c87d07660edc8ae8437081a28fc0ae86e30ac5347e197861f20461e9a51fc6ed14ea054c68f487d886e0edc43e8a75076645741f88a3ea1cb00ec06550e38932134a51fc1530dda1b8470a487da2ba0ecc8734437a2ba0edc1d983ad086e10340f98a3f10fa438c376912d21ca27ea896c153230d438e0d8912d0dda458c0bf90e321ba1b848b78a5707e23e6c7ad84050d5628ba8b7c1b121b5458e0d8917f21b6292a896c1b1225a45f4527512da25a1b841f886ed14ee45660ae8e14a25b05fc0d890e38af2416243eca3f075a0edc21b81f310fa2a4437090e302fe279c5228b0aa1bb456c8b190c490fb28fc1d683b3076e457421b840d03e61bb437090e310fa273c86e8a8c90fb1b84896915910fa385a8acc401080a276c88989d490fb21f443f8f5b06c60f9439183ef1da2276c7bb915913a544b60bf86e1148a22cc458912d1c2e3d6c1b183e50e460fbc7688af11eee2ad48acc2230e263e6c3398b7f1ae144b6200840515e2444c56350e395ca276486ed18b148b05648ac4a3f875a0ecc1db843703f607cc51f8acd13ae2a048c5895f15ae14646218a449c3b0a5c1eb4c438af21bdc56d85cd0d521aac56a8abb220e1ddc3af87e303361104221806f15a2160486e4a4595ae14642e68adb0e5e3e6c396855b0aca2b3c3859025187a43140da8ad315aa1dd42dc916e947f0eb41d983b7086e07ec0f98a45147e28d44f789470a3215c437b8c43148531260bf90c5220e074451b8a2701ba3e6c3598a3c988705fc62190c5220e28dc8898a26988717343bb87790fc61d4c2208c3d147a03742218a390a0a160486e8a3b00de13b408d4c3d89fe1aa426f8c2b8b5a1cb2522c3ad076610dc0f989f1206631441d98437075a07cc4f8903318562d140fd89a5148a1dd43b481b10eee)) (q (ReplayFast.packedGroup 6 0x22e48b4893485c3082c104820d05c23c4476c82e71e01312600a802301911d8e3b1826904c609b46a547638ec609ac12f8d588ec71d8c6a74c4398863c6c76382b11e69310e62182b3057a3a92621ceb3056e3c2261dc67b223d30a635485170d9130960a18352967704d42074a3b84be098c7564a35804a005c0684a01803a007c5bf49f193e2280476782c11d81280615e82bf1ead27c67578f4105863cba4cac6330461240e0f681e291ff0c2c128484589ea1772117c637045d1fce21b83b88fd300341dc47e18cf61e0a3ebc57110891ee640787b906d91f0e7548ed5056a3ada3b2c67b054d1d8e1328e908e770ffc11c8e388c93192439d8f2b05623af239dc2b505723aaa32fc02102e519267898f01057e3a72170c64905c20bcc76e46499e520b7c773463f81664694064458f9fea05ca2c5c571209d118e371907488c318cc117433f808605ca0e6c5bf0395070e327833e82a3070c2c581cc801b0544006445388a6117e396872f0dfe4052229c69f233d11262c787e2886b011c217c0ad01950e8605880ca873320c432c43498092150211ec049009a14ea110c4351fe908162fd80150c1605ac3758ff883bb095c37f864f0e5106fe1f981c8832f0f6c0df82a882a310dc0a88fab03f607cc2e1857b076e0ecc0cb814b0a7610740ee8973150227bc2bc84e916f6409427f8b3f168208145a141dd886e170c2bd8099076e0ecc1d68221035e06d40d88acf03ba2b6a11dc0b3019508861d683b3076e10dc0a881fb0b8615ec0cb814b0a76107411d8fab09d208843ba87f30692257c81284ff134208f44d143498eee1d7c3ba87f302fe1bdc2748b7b069215d40ed904109fe28f20edc7790ffe1ddc2e681da869313a4568902509fe30e461d823d8b7e200211dcfab09d215ec2e18a35159a266c2bc8b7b204a13fc6128c271852081603b85bf0fd1065e21b815103f607cc1db83b3075a065a0eec71300e20f6a0edc0dd08861f8c2c784d0832f3eac2bd85c303b608140cb8a43128e275c81281b114760774624419782fe15e40cb875b1f764314110859103622b6c4af8acf18863e6a110d0c502fe2e040e8822101ba26a44ce91131329088627f8c4d1862444c60242058dee2a044f78b7b204a13fc0bd8579167e2d045a181970b7e172c221875b0eba20443b48591038907763ba85bf2181076e2748a351676266c2bc89f116f613fc0cb8c2518521d7c22180dd1091054642d843680e315ec2e180710da63e04039413b8c5e1baa025cff500963fe204cc40d0bc102561a686d70daa35c2048c3db011b06ec0fe40738dd618d429d40719ff23fd40a1804b809605aa02dc59f0b420f72006c05b0eba1da41d9800d181210dc629890512021aac02a8f9b029630d483d8ad880b70ecc21b8901120a003460483b714820eb4616817b0af2065c0a58c5300ab1aac397872d0ab61bfc2cf853b1ff218d480a400d876601544d383b714820eb4616817b0dee15e4048809919ba337c0068c3f00ee42546a0875b04ea0a044088e571c7239f422182eb05d2117c6258e811b46136c73d400d813202441d98055134e0edc52083ad185a1bdc2bc8905120210dc006805b092a368c04a8d410226395a02dc099076610dc1db8a41075a30b42bc86f700aa0244006917d120a240402d8d4104ea02540468e571c7200ac16f80b51c8d016e22b80910132337c66e83b300aa269c1db8a41075a30b40bd86f70af20964039805b073a38e43e0826f04ee1f847158e7d0c7e18648cd405b87660edc5208055134e01c40398099086e0eb461685790dee0244006917d0afa115c66f8cdd05ba05ec4818527047a016c2538a010852052c0b58e79032e003c00884210eb604243eb88110996112202dc23700de269c05680cb1cae011408c82eb050639ec35d8e80801b15f422b8cdf19ba269c16e817b120623fc5a380db220e368c3bb810b0ebe1efc3f184cb032e066c1ce839900b6052c09d8073047a280439d800d0152041400780ca813301541db81fd081a02441d98055134e0b741d68c2d076e290421b851f0baa02640078151187e15f4217809503b60c7c5ec82210cce0a0c8c3865304ad076e1d683b3076e10dc02a8091081a02645208c2d134e054461f857d03b6112c27d90a083b7004400789a705ba312c08480df1b7d05460bd86f700ee459c3ad87610f761d4c1ce8151007635ba0a8c31f05d22f6408080c718890406278811a8133269c5208c2d02f61bdc04c84e9020213ec61f807722ce1d6c3b087bb0ea60e7409082e90235040627489a705ba1bdc5208c4b020202b4084805d02a230fc28380ca82a3172c0bd86f70af2110c03b9167196e406a080c9a701be29040bd890512023e346df8dc502d604040f4818b005602c46dd82e505be08141ce87c31005040656c81bb01fb0fac61a4099934e241448080991f1a05ac07e8c4b01be08ec6e940fd9f1a03840f488370b5e114c27040e18ace062c27084a3005502664d382dd148230b40bd86f70af2241448081dd03b6054407e8101013200ac07081490296065c3ad87bb073a465461f809f00ee35bc1758d8a81c330b40bd86f70af2147c19883990f821d8c0cd916701c201bc61f8f9b069215f4225907d0e0619242494151815a312c4d38a410212006c02e816b0476362403b81510195) (ReplayFast.packedGroup 6 0x18c416d51d98dc247628f6c57b234a421a8f5c6310c4e122a8f4c701014d17a635484ff20c217a42ee4f0b8b9a3c2a8f3c7010e513c2e24c80dd09da3c2c0e8854b23cb1fbc3ba51e3893222c28dcc6ff0e511d0e8dc8742a3c31ffc40551df89321fe43e9854b1ad5461e3549186a3bb01ec0cd50df8be6437a8edc5f90c121baa850c6010c121c0c85051d98dbe3142298c5f30a61475e00780cca3ab437463351d380ba0412507ca0f00f225428e8c10b1b3d432602690c8a39f0c8469245978fc6165a8e6c37f2397012411951c9815a04128e3c5571fe947160a18350a387093c12880690ca5421e2bd901f210e340a8e0c47f10ae10ea26ec57902f20662227c44f09b946fe33a82aaa1d743ac2f04fd588fa3f528dec14306e60d3a8ddc14307b546e61d8823e8e331b4438c46038bea180c37551b780ba02728dac5f50c061ba28d9c17921f146c6380872ea35f155c2d951ad8da642d28d5c62f0c62150280dc5cd203546a62b885751919469e86e8baca34701bc09b519f8c6608d2079c0f3026d466e05880cca33320242cb5195853a0f728c7c6370465461e28184e2a30718bc3744f8f9f1e3c5a8afc4f1229f110c785514d852e0c4a423c321108d450619080db108d104e05a83188733104c1cc51218caa2df2884c4031cf543ee12390faa20f056437184848d171a2c30751038c5630a661486c085330c6414c8316a1f71ab418c50f18d0a12c2815c4fb205543ae2ad90a8a1831adc41150b58c6e1baa7bec3d7073e0c4a7bcc287078d3d2e42b81ac9e27003c00881049e17126406e81d1214a134270dcf7d1c3614a47bc43c18cba198c80a43bf9d6a3c0478543bd877a3c8c7a883c11ead0ef61df8f1d077a3c4a1dfc3c3077e3d2a850c4190a4215aa84cc0bd018200aa844c57f02c2422284ac4eb16091f0e3e19095057e0ac479250959e8e0ae478647b98f72121283ec5f50bfa19a20a4c181029141e60c2806c9d4b3cc479984ab1e6d3a5e04b8e971d4941d6249848d0c563ffa836c05d00760282458c5190b6e1fba403c8b1116600aa237c5750b7a107c36f8085900e11ba041c08300020212815c6ad21a9406e0da90ea8117061404581aca00f1c0437d834e9fa306340f34f3f8a02177c2ac855d09c23cf62d781e09a87098c6a14a458dca29126cac1b51b293cae2df81c89e2f15e45c24f118ade41e2784c57921e13c06158914e9dc705fc883475587ee40c228ec579212904f628e813c8827104c3aa48ff8c9e23fa422c5c51089240e0c18902994f02c46534edd8af2463a76cc1ef23093b562b990b4904f174c413421b83fe086a755c1831d55340e2bd8d029d7b07cc8c14eb787164532759c1f910b53aae0f68f888d071bfc37d90151f821cb226ec51f0d0502de2d980b709b93aa637086df11f93a5e30085f91a0a19a26b0c57b0b863fd26a5c4170c1217e42bf853b1fea059c3754d058a26352a411c7631a0a208c74b82671ac13a9620b84190b0a12426f1ccb705b5026e2c284170832199c04d4d739e62371c1718f169a97105c20c80970b0a123268ec5031a2b106c20c91109a0b1d8c6b98eb304ba3b8a251cde306be3772076c0ed09461382681c5c30a7520fe2b9883e99e7037c4b84cef99de2f2c06d898c99df039406e8984998702d433d8d4a998333046818d1505fa330a676ccef19e6341415e8cec99e70acc6794cef9a1633bc15b8d02996b32d46854d138a0e029267ccd1d19f20af41618d1299f333bc1608cf89a83011c31890068d4f1a9c350860e99630eac635419d81620672410c0571a81080610088208f0b1e146584cf3856233ca74ec01501a1347668e8d0b057e33ca4cac04513293a2e05882a49d0f18b402282309d0319341284e7b836a41b267bc62d04fe00fc1184cab84f232aa65fc7470f0d32d665a826719e51e163c28cbf04ce33da3c2c2690f0939e632782549a23121c0504cb199de32c41358d109cc3193412a429985324422728c1b3207132ae326806104a90a4e33782928f0b09b4655433b86761e1410f4cfd8c9e0942675c065049d32b66568cfd196209746774cad995a096c1308caa995b32b41338cea9c8f19b43434cff99e6342c12d8cfe9a0301841294ccd80c2093a660ccc119992c66326825284bf097c58c8ceb04d2340258cc26304b633da12fccef1a22097c67e4b1196322c4271fc0e5177938b6028807e9c232c7c2028ba8963317442ea80df01b62c626eac2ef06053096106824704923094304802a9b77014c6d44d0785f202ac149424580a60912666cd0705c6333267dc05d021118f631e8658998317442ea82dd05ca0bac1788cfb19820194056810e8607015c1818da98c8a090a5c5c0b51f252c462e885d5162203745c5481b8cb2206c3ca4da78c9e3f921cbc15d22bd0e561cb85510729369605a8309055136760188f7e9b1701ac03284e09b133f2c3434d4380ae350a6a5c30d0551350e3208d4185d20ca47f582428bcf179c2f586869a471f7c3a4450b83de142a687c5691ae11a96369834e885f00ec091842e88a31a9422884de9a1b171c24f84f70d1a338e21884c899c313b487d44b58ade12d20eec06503b9337e0c681ef03cd337637b86570e11332e2bf808f02ca06b265bc0b105590106020862b090610ea653c2c9008a0342652c90b1126)))) (q (q (q (ReplayFast.packedGroup 6 0x7d404b90892132022c0b385110b82019c1f883eb100230d2033c1f5012e03142889089018202f403390990116052c0b383af01e606141db84fd0362124c0e587671f761eec3fc8237038a151c0fa8097018a422484c80f3030a144460e871b183130760fa809721120304958480187ee150a38dcc1d0932134406a8cb8892730b462e85c109260fc4857454383ea103a11bc17f080a076493a8e3e838b07d404b9089213213f406080bd00ce06140fa83af0116059c28880c5038a317462290dd110231ca0e2c1b1012e07d407983af0116052c28885bf038a1d9c3b5876d1f761eec40987f509261bdc0bf90c51702074406a9079046e0e6c198854318ee30741fb8e1c8a8707d428883af012e03cc24986f70b0a126440084b1083a124432a871f0e11124e04b858518c6200420e839c830b13f404b81f52112426407985850116059c06080bd00ce06141db92ad075e052c28880c509d204dc249848d01aa03ac032841d066a10b42a18ba7171a2e64551817f080a06c42e083f11aa607622a1c6550b9a32b422786f51ac62b9c6318c2d18ba06c42e083f109321b840e587670ed61db440987f50e1212cc2a1871b0fa5358e6b192a9159230241fb83f10dc23bdc6c382611e75358e0bf840524ea1f043bd81d903621a0c58644fd812e07d484490990b0a022c0b380c1017a019c1db92ad075e144428f80c525664abc27e84e9026e1234032833516a22d1c59c8b1d04721b847728e9904ce358a27ec097011616142898cb9091a019419a8b51168e2ce458e86e104723bfa079c4fd01e54ace0fa92b181d632e2857d0af03954abe2ea80ef238641e23c2d1c304a219343c252ad9fee08cc3168490a55702d415652a99822437460452a7837642a47cd8569198607a2691c61708d6020c6918422a54715c46274efb9d7a0582329c62d046505861d78653254e2f646168eab186a240448281ed0306078c2d885a1197600345cc8c53247a234c3478c0925460ffc7708efb06421c7c4d38efd01de058437652a7855e07b475592a587fa103a951cc2d181208e45cc52a1801a2e6294fc0b50549194e1d7800d0ca54a76292851f02e5194e03281c303da3aac0c185d504aa093c3268ed902061b1c36081e3081e16ac32985850a2e1a441fe529b830607b40f34f4b8afe05947a541618afe07b4755818319960ebc01581b702c205247fc86d306994a660da817f080207628e5c38b23954a5e0d4809ca52b2a4c0ae9293901e1dc40a8529180ba027c947c0110211442e05b910aa51b1b7c3844413854e104c155528b8cfa0aaa944c57f00e7171c039853ca50f08e418352858032094a941c381231d4a061638379045949fe02b82e9048549f632990eea4f719f4153527982a6210a93bc14102d51bc628f85230de149d637b87729e7f2c8c38082ad0cfa1ca20f8c0f71e7e07c42ce85a109c249ce2b381e0a4e31b14937c6270cd149b62c881d8a4d718a486f8668a4d311ac211428f81560a3a33fc67f055115160aa85449e7f07c479f4cdd8aea3372836c12320d9022e2c2808a88b715dc22d463f8a3e18fa102c027040930960a18c2483b713bc0ed40e1830e0382933c17b20b111d62b78474a1ef1c0487b526583f6103a931c8d30d56029c38886c50d1a2dfa85fd0bf0e5d498606e8dc8a4bf070c141525d8d1a1b2292dc97f00ee2ec290bc853242e08d292ac5250a460d3a6f9d2551be5445e330865b0c1d14862909116a4b31c0429e84310aba48cc80a511b8d52446a92bcf731e420ad479d46ef8bf21824377448b8cce122a88dc49f223510ce219853aa23b127c88e5255849a0c62929c7d9105d19960da866489e7127c27990d48ba3174422890278c1e1c5c8135251a0761a0a927c4990a9f03742a7510f8e02443a926c6551e11444624f84f72221492e330848a8ccb036c33252498a064442923c1330d91491632d848ea007400c7e0452f82aa14ba921c015004e05aa920c3e71e5548fe7fc85410afa3f6a91ec6831ae148ee018861f043948e60248172a46f20743ca5235809208b2919c20d04120ea2918c2611b7548be50180e5141948b656d8159161548ae106820b07ad48a62e8849f1a1a114438b85b322aa0cf2238c44309d611c2913c06504a94896844802a8ee705fc2028772a07718c43178ff49f0f05fc2028b8104723e1a5bbc19916ee40ea911c04302d948861bd837d1ff1487e83d8fe11f05339e6738596a43b05341c18538817319d405c521b82f23e440e851fda01a0f1a1cec51309190a160da817f1f761eec3e281d9073a0f1c06a8237050a0c521fcc3f923f9468e0cd80d5234548663739217886215022efc5c50a12177a90acadf09d62b8a909c065020948461fc8e1ca3c3107c8f080fea41f4694065520d8bd21aa427f859d0b3e137c905c5650e5103fe27580fe9a5703946eb45118a2234aa904c6ed0b5a167c86c84310c5e1322903c17914891b3629d86cd1ff1481628986c8a1c3037424c90e10391480e0a98de8a40314542f250b1a1623caa8fec29700b547868f091fca3ff107c8fec5710b6e14aa8fdc6a90d5630728fcc2c9233547de22584fd20e928b606d80dd145947be27f8faa88773f6c8f7843aa3eb19fc252508b89e2126484551f38abe1ca28f8c6e10dbe301a80fc57b203d019e20c8066a3df) (ReplayFast.packedGroup 6 0x1e6230dc2af2082388c0228e43058239141c38e530c3641ac19288311c6541e63168ff29c670964137827d1c663934320846b0cb141ae01782af2082388c0228e43058239141c38e530c36057c235827d1c99068609190d680bf017c0d0809ca0cf027c832c0190191410615f82b91c853ffe15786371fe53f6615780ce870f0e1c42944f98b0213e489190d49fa343d410d4349809a0d227c8cfbf0b6221027bcc0f51fa13c0622184ef09a93bfe24c90f09d330c7c090452d82aa14b207fc7f901fd3a5e0fd885a9c7f46948394e1d837616ca297c5bb0a5d37be0a9906502a135563598c2b985642fa670c2e10e9a3382695c03b013e337e00c80ca987b07cc42d4c0da0d6425a5e6c5750dbe43a25e5c1b109da43825e4c2e10ecd2f1e3328b219a6a2862553c0f523190a560bc8294942b40346b149cb9aaa1daa4e4c4bd0869271631b91ca937f185c934453787623f4c7de85eb0a6d135e0d880dd243510a62e38429099111263bc87ff0eee173422180e50892135a4d5c321250d007600e8023021126163708984934b2cfc20f8b44932f10042ba80dd036a076c0ec49858dbe2d12001c3c3000525fe36f85628cef0824105831489b30f0c17983911819129633b84d90949177e5e78979142a07e42ef4979979e25a60c885df142e170c4b48b7b178d25a60c885df142e3eac0fd898500ee2a9c0f98b21036215e490d84ff19dd177e5f3885b179a2f248618bc7083e177c50a857317a21b7c8ff880510161fe43f689790b3e25a42f2855b0e521a5435480ff179525a627f896892f3216c5e68bc921862f1c20f85df142a15cc2f1906112d314545e5898500ee11c22efc5830bc2160c2e18bcd0dbe15c42ef8bc91002430c27484ff178e43a45e547af8f5e45447808f028f5f3ab476482b51d3d0cee07b8cde852b01d42b98f911cf50026015833d232900162e987010ad616a46b84003800a1e6c14a800300120cea002cfc90f5e0012439c031048a0bbc7bf469985d61a623f2c4430af21f943a084fc8ac725a44d2887313961b8437690a90aca2c8c4d587131392234c61e8ebd132e2714085897901ca158a4b4c87307ea103c43989c903e625a44bc81b113962c8c85489ab0dea10dc4bf8f872226265a4d9c3f31e5521ce43989ca92a333f48dc825090e734ac43983fb139225442cf89b312d20fac75e89791fc626ac20088d3132e0ecc396897f19fa08e4775495193923af44bc8d2b10e60fec4d9844112a205e41d9897f075626ac4b484010dee43141f587771e5e1d7c3df90670a39263e37b8f8690eb110c8b0487392d227244e58ebd12f226cc386898f10ea21cc6f7858312a226fc2849263132e37de2019109201a37526f7c9c9204a26fe4c789bf136627244e58ebd12f206d41f48d2b1e561d9c7dd90c5075626aa695cdef134a26cc6fb89790dda1b844e591b123d21aa44cb89c50216100c6954e0d9fc6167c2204def9bde25e46fbc9c91d7a272a6f7c9ab136643744d24dd583660f9c7bc4d638e1a0fa47bc4d5f8e1a0fac0d983c49a0b17343fe88030fc61df49364cbf8d1a183a40bc411102d32e67ec853694c346ac2a08ff9098a15f485e4a0f861219347f249b9941e496c03d80751371283e5078a60887b18ac21e4c1d8956119c21148018b0617923cec55d074a0d9a241c35d06c238c21b3c34104aa01a42b5421f9f96087a1b2c1b11f0d0d8e241851086b7375410e40a18032004405043599caa096c71b435786b20d8c3ce836506ae382a1acc35b06b23b341b08eb886b30d641b38ebe86b737bc6f8835b1bed1e761b18e0706be38521b1c36906c60d747a6474b8032004404e471b8e3600d401c8e0c8e3737c401b8ec2891306ac24480a48c47188c1b48035043903ce01980f300fd039e05585ed01ce1d2c3ce4547886a10bc24645318b6207a20ebc0e502fe075a288c62b0cd113f62bb9040890b01748d041e1836e0782220c1f91f690b863fc8fbb0362493a0f8c50103e1072e4da9143134d033601280170199071631486ea8117006c010810880cf07d444083b71d2e0ed40e2806703ea0304045819f02e605040e5917305c22d1c0b081e085c30ed40e581f5018a019c0609173075e30b437b92a3185a05fc6278519012e16148fb8c4b0b96144c65c907501aa110408684fc839707d41db81c51d2e030483981f522e60ebc03380c50396317457f8b6918e644b464b41cb83ea0ed403381c5076e3a5c04580c50a220ebc0fa917302960b845b88c67161231ec0da915b0b7e0f8c0e5876f0f810b860fa91730b0a025c06280c102e6006c170814b23ee02f43718571090a103c7d28fe9059a21343b185310e120c4c35591308117025c2c2808b035a060484c4531821e32e2288c58503ea0ed41db9171177e2ee45518b99175a16dc0ae8a9307c606cc6af44fd985a4a6461a42e184aa14c41704493828207021cec6e522b10b861a082550c9a12420e2c06703ea025c06285850bf600540138fff076a07140b981ac838b025c2c285670739019e0fa8cb901aa019c28883b5075e240448481c5119a3aac0c18ed9046f245c476833305c10716105820d22ba245c1fb83d680cf341403341859232242c48290dd119d03ce65f821a80cf025c0fa908921320ebc04581670a2213f40338ae715b243744008af280cf)) (q (ReplayFast.packedGroup 6 0x34a23ace8708e638c4731825b04ce39046558d4888e718a4374846f8bfe19a2231d0c310b6065c29a87070cae1c145f68bf11d7a2ca40d8905114360ed48388bd2860f05741834399851209140cb85351556216c55a86df21862f9c5578ab119ba41248ff428987320a2423181f913a5118e144839908de288a144c4630732065c29a8289142e288c75e81fb0b863eac4f589430bd22dec2748509143e2c3c6708a1c8513118c12281970a6a07e41da81ed17c21bdc5ec8b31051206c47c39113179d11be0fc8ab688c70e6451281f918010e660cb82450322118c50b853508de2adc4738be111d217042bc86f7073207bc59881b11f0e2f3c889805517d2052c893439982f62adc2e088e911ce064450b853503fa26441cc8075170a2fa43ae81b307d61da48378f2b02962fd402a814d0bbe02941ff83211add11be0c88a1703f63eac2e18197048a14d42bc84e91d7a2dec27f906908de462c53e895b155e2acc32b847288df41a42bc8ebd08de261c59284d717b911be37b85791d7a14743ad87611f761fb42378971165225f4596446f83623e1c86289692226262426b8be488c706440cb82450a6a2f8c55c8c010dee15e40f981fb1666264c0d88f8700ea135c5e8846f17f50d2603a906e860f16ec2314245875e0c1c1a485df048a11d2237c6ad09fe449436284f91f5641f43138a1717ce1a4a122c3ab23d21964599846f0af209147d5850f09fe12a223ad1e914490d2618383af032e14d416e8349144a3af47f191b113d6167c354902f16f6042c6778943014a2c3c8e74349869211d416e8307032e14d42bc850109ba166482987010e5e1aa44c68be519de1be22ccc579032e14d44c9807501b6486c0d88ab88a033af45fd81f30b32418226ecb2d221e2cca23ac307075607ec40d846f165a140459986830bc511be0fd917310b60eac0cb85350fca1b7c8288aaf00f62aa40ac8ed51af213721a4c34907560c1c40d81fb22e610e442d81970a6a11bc23a481b878a0ff4932446f83f6216c1d581970a6a11bc3f2cbff205e1a0e2cf8fe288df05e48b984390dbe4144557807b0cae11bc2758ab088df110c2bc8b7708de2f5223acb2f130a2cac59485b909d6107c03d865708e90d2618383ab0cb20d240728cf28cb307cc1e292a48693132c16e83af032e14d408586590d063f8c2cf834912e201d41908b7b014a34921a4c535069226245bd8403014a262c3a6c07b1a510d262bc807509ae0d2455646f980ea0d22341c579032e14d44c9807516660d245f5465987562c8c59981970a6a264c190865910b609160bc82448cb310346de8bdb07e22ae21e2c1f31b2d0c1e1d783ab032e14d46008b23060e2f645118be913220f9403a8ab70b82054c89a4349836a486a183c7011ae216c4385859f23621a5459183af0756065c29a861b17b2288c5f48b310af247a435483e502f206d44bc8bf9080603940ec87750eee1de43e38fa50ebe1cac1e383c51daa2ff41838659045e0d2411646599b623abc6d382df1d290c1e1ae819904ba099c183461b83de3efa0cbc3ad032d17c62848faa832f0edc0cb458d8b7e2f2a0ebc3332089065e0cb81d7144a10dc2bc885b1f5607cc0fd850f09fe12a4599419783ae00341d984371d7a216c20681fb00e23eac0cb89d313d617041f8850909fe287450f8bcb1285065e2bc8197155645ec59241978af2163453e90dd155a3e6c38983d722261a7c0cb458da4ce06bc0d881b321fa2c9a28dc55b204912a65f88ab913262fec03b84d6887f06c455b41d7980223a4473800d07660eb421b8be103ae0e6404a8be9087e0ffc2ef88d30d56029c2cf83c10d82156c928443f87ca0ccc80941d7875a2f841db8a23086e003447388e918020a245988f9b222642a434a86a90bbe156c2b2868317f2198c202817b0dee15e40eb877708921d7c5f7851d085a42ca1ccc713205a06ec953840d07b90e1e2e587e48673143c7d5428997c22cc486e8be8848b2ffc5228bda840712f47ea41a1808e10fa0afc62b217904f60228387070a068208ec11d02be0ad415d9041055e395471283791fe618e472c411d82be0ad482082af1a760474712837920f2397208ecd3b02be0ad4820811d08d638941bc813d1fd1068606780c9097e00840b9816b029f15fc7fa411d9a76057c15a9041023a3fc4712411d82be410408e8033056a389409ec27b1a7904760af82b520820474320814e823b057c15a9041027a04740a7ce2504de38d209ec259027a18740af8fbd029e20bc41887d90e8e108c253825902be0ad48208e251c6a3f6413881111c5a34f20a7c2591bbd04f630e881a823b096408e861b02be0ad48208d3d055e38946cf803f0341047612c861d02be19bc15a820305120bd417b811d1a7a196441787d90846129c2558fd90262396a08ec61d0822014c6ef882d105e20c41d885f10e621f643a382450a3630744df8425010201fc0bd83390df212a42b9814f023a1d343a987f9027a134c2c683990aa5377e30e86589a77057c15a82bb1ca9186e320846b0c3a206c100415fa15e42fc724861d2082388c15783791fe209ec13e8d3b1c9a186c719882f1bbe01148354037806e057a85fd0411c4601341578639046a0de4857ce4305823912835c7d920d5425e2e38348a0d700cc2358425137e149c25381730042) (ReplayFast.packedGroup 6 0x161449d460d964a23922c2c8cf0c1217e45878aa9126a1ba436f8dd68a4307b416c81830baa005c014860d004a18042fc801f1206079c2d081af076e0ed41d781090466428412a8521081e16140d583e10cd2208c44d88e1209e235216cc025003e0b62433c017004a129c06546e3876a23022dac69523610b663de81090cb1070600b80250dc605c430485f903820b640fd9173087240bc28a885b0b4216d42f286e90aba219c43688c71d7a24aa436c1fb10da078c465486d8932172c28c870711561c3482581b323311c1e20b870690cf105c4458889111e1c1e27586df083e3dea16cc0171262009406541c18b9e0eec0b881cf036a0b640fd8a7d12621c1c43681c10b6a219c44a8179036a2c9c4378a35115521be0da886e90cf21fc44588af10cd21b6436887f1116223c464886690db1c2c43d81b510da2256456892510df0fac81c486d836a172c24c8b27116216dc3ba888d10de44248f4886c90f72254495887b164f22cc2b1891f00ee264a383c4171a0635841c18706946b457c43542d9802e216c8618be7004a18042fc8a350196145420782d90d92221e21b866890df4314443891310dd2c961d6890a961f100c20088ef23d2242a55ac239063a3b5a559cf191e0e0af47514a7d882e005c20c801f0b02122c2878a7c956307ac0c19184955b12642758aab8b7e42c2554c5c71a9529f604e848c8853141c34884288df315e437c49cb9a063adc6b0448b882e10642c0850f091524c620b8017083600942e2850909921a4406444d381be134a497c841031a14c2496c7f91e01244e0da91b2920f07bc7bc48f9939641ea43dc1b50b6e223443d48c98b7222be1f58bca911b05e478547f18b7a146420f856f20361fc440284ad0e3e14aa421c1b11fde3e0a377c57f0a7505c649788af02e2105c00b80290dde223453e884311f2476c0b586e107e245fc6b08e1511921fcc2068d96908705c4421890720a624c2421c4171086237e68183831ac1210e377888d02f640cc49642ad8b86352a0b8c91302e2241c45785c107d60ab44648401125e210c46f888c908729f442148df925e1bbe00b80250dc711040fc85830b8a480406542ad855a24ba0b3c57f02cd0ab675e893082e305c41d588f882e305c4496835523b6105c6b0892e82e300a4304835506a2244c00b86010bf2007c29386e30dde05c44838333086e237c12a82331dd23afc12d8f2c82e3244c014860906aa0d4429386ef0dc6005c3028025075e22340b881591c16385c49883c323d20ab46ff4aa78ade413a53ec41702960554681892c94531b7c3f24a2587ce0722511c3c31c9d1a761fd80928d371a6c2f5869c943f04cc067468b8d1e1a2a1c2c049070a08b230ac61508d600da24ec27b250511162218445093928765608ac3083e2b1a50dc1730fcf003c94744d1815a475c8d044718886107c24c84710fce1342501ca1b140601dc5c44a1b80ea01e451449eb9a8e1c7c6a449d38d221b122d5cd5104c23a4a1b3c1ef0baa03d4553850b1db2274c2d581b90aba15a41b385fd0c9e0aac18b49d383de03d4553850b06220c640dc8f8a90af076c862485590aa215c04e49bf8b5e13220b3c1670a7d264e2768ce093231fc4258498d85de36724c5c043201205b24c4c4ff0bc9261e0ed87e30b2243e24bcc1b1179240624b8c811100a47fa4b4c0dd09de110c0bc895ba17613f2416c5bd093213b41708bcb0fe220b24a1c1b523ca4a62474c17f2251239e2e2844090a708f442948319a1e20be7fe927c810b15bc20f84eb08860212416c72309611f960d8883e8e0f00a400b816b210d1a0e8068d5e8bd31b2488086c6807b00f485645df95260f8c0ae8d908b333f2c10d4545806626fa29ad1b10d4643da280c66124b9135603b844301be13bc08f903709a9137676f8dbd05ea3c0a231c23909b910fe11c8500873306c42b98544851305ec5c24245a2fa0d2c77341978b820fc493c4093873230041cc846301261c14474824517c2239c14491130d061ef4598870717fa41442cc83b51445024e1cc81970a6a09145f085df01262cc40bf9275080a1f043bd882d0fca10fc0ec4093832e14d41cc824508c6195c5f788e911ce195414485e91322144c3638cfd180240b4839840f01260ff41bc88228bd3065c29a8399048a2f842ef823911ce0a24190882d205a2fa42f483ff1dc120b61cc8c008f7b234c05385b121710e563de83949037094467e86510e5d1f9606a80db01ca26445fc86a9230e13942d6920a88c7118c383c399156d16665f490dd17b1118e1cc828908c630045fe88e911ce1664341c0552226103c1bd83fc8b330e641228be1032e0a242cc8bcf0a6a08e459884051c723a0473e45998732118c5fe8c01051245d48c085992442103a32cc1e703ca15a42d88d708bd30944675824f0c02003c24a459987323004144902d254914862bf85d503064a6c7a590a101f5140619984dd87fe3b9a0e0c0250052070429044a989f64352231c399048a2f848bb8a23076a118a23ac1b120e1118e37b830717b10d9637b836487330a241cc846317ce430c42d8245032e14d423a8bdf17da2fcc5ff86f71d7a2cbc0d8817f095213a428a84ff0ac6453c5fb44a990b63af459781b10bc6167c4698f870bbd11d65f390c310b61b7c06785150a6a11d474686c9236a))) (q (q (ReplayFast.packedGroup 6 0x2f2631586291fe92e2e34786c0971306341d481e9075a1c1a5c2cf49081a059a5bbc5f30b52167c0258ff5003604fc21690ee966715943974b2f974e0ccc5d64175a0f605d46af41ada08e06b2596c57b0d992ca62bf86cc964f47141d44b2585b61ebc0494b0f9ada099479a421f8c3e087c3434ab586124a7a554c1a9014911fe23f9090942b0bc419449c9939209a41338cbc939332a41368cf4932b0b9c193491d84c62472138c2711a0125c62d491f292b700fc13d9296926f0fcc0494925825246da48fc51f0a4a48e248ec64124fd245617592308de30df4378491180a2044c03f490f80864a7202bc05705fe08fa2aac555235d23f67ed89c51fe91bc631786f0820b007c012810491ef086c3718f60842f1bf410b48f3837643f2477c8f311dd23d636f91fe91e7026c90688f2884b11ac212479d8ad21e72073c2fd01cd2386459926291ab00cc69148c98ae24a323d0c0390f4123162bc913c878b16f41e240858b6e0212296c5730a59222630e8c1c8d6718944444621856a1aca297c127139112762b9852e89130a0424440378c4200da0e2c6cf03890b3e01f849c81730b3c05c48c185ae265205dc0bb23e919fe05d867e9167345404d48ad9a3a026a455c3091fca17f46d2428588020a12450c41724b119de33b8df2853319dc14c48978b96477a447c5c7242d222e2e191ec911300e42134883836a199443fc403142906fe0d881be90e3060c665907290d7290c0aa8ada900f00ec058813101911e8631291630435038e0238d41098a038c8794707861e369a371c61f1efd1ace17180ab052510ce2e38432854b17542d9856103c5079694f82a50372079222dc61f1b3910e66f38e6906ba38ba1e2c4ed1dfd0ab61868b8a83332a5c11c8acc82ef39fc7348e4f09b238f20b8c0f7231905b635981031855059e8be834b1cc9043e16e825108c5026e0cc893b02ee3e6c34a8b230c020ab40b681670362073c0b88025003e242c889810f04ae23bc07284051702368c6da877903ea08e43ff887911ca3c0404d42ad833205b40b381b102ee0ab449d90a90ab622c41aa893b21521bd43898b231216234c00688ef1f0e2392156c2d9194a2c8c49d41998c1217e40cc86eb082e0f1437441998916105c6b0816d02ce05dc0b880170c1200a40cc81f9075e0ab449b871321d60ed42d08ea911fa05cc1a78de9209a39ac1ef83b72502120a156c16d02ee059c0b88199082e0ab42b881f903621b7c8388e85083e0ed447388f6855b15c40d89071076a23d20ccc4171ac20664444889720a2247a0ccc4171ac20664156888311890ab6156888320a2222a156c4171ac2220c4924199882e358476e84eb03320ab44478b2703f6145474442ad89d643a20cccea907ea1b7c275888f164e07ec28a87211cdd059e20b88b902ce1b6c36f8d611165059e15688ab033222e44568417002e182401480250bf2007c0b381fb08723584742841f100d10e637486eb078b0e0c6814167833222b40b882ad115613ac221816d1172059c43f817910d603744ad42ad891622e20b3c8ad002e00a4012801f055a059c40383af114a1bdc0bf81c1091622aa0e0c5710a32172c221897082cf105c36d86e10dbe22840b388b28333220c45c409b8136248a0bbc1c1123207040b886090bf2122c487817703f63a5c21c8515122a2444374870682ef05b40e0817110e222a4441882d122105b60b681c10dc6246475e891c82db0f1445c88d511261b8c0b885cb002e182401485f9118224d4374816d0dbe0554825880f0e8205dc3d0890b075624141f8840d1c2905de0aa86df2096203c3a08579082e10646cb8f89121615740bb86f722ee116c0cc86552166248a460c8d5078a105c00b80291182476c458816b0a82156c8ab893a91831b8c1e288c10376105c30286010bf20fd449d87131ae20f6c2ad87dd119123063718d9703de0f1445c88d51126005c014801f10f20eac48291db02d623040a986e11246027c03b8d38878b1b8c1e288e094fb1c4c4204a3589d22f32470c6e311aa07cc42d840f07ea1fca46ac6e31d561b8c0e089191197240c2d0844090231bdc0bd881091930dcc29f438b9fea0e2c29d48c7a3b605ac2a048c58dbe2492460c57d1163105c00b802902d6476c29f48978dbe247a371c8cf0dc6232c3cbc4171ac2340c30485f90f2d1b8e37188838b8a40bc49846e3912e05c446386e31106122c46248838dbe4782245c581082e005c20c801f09151b8e20b80170832007c37188c50b02122e861848b0a1e12340fd81f901391b8e27584430d2a12642dd88b102aa05743718882916342348908f10915f07ec8b941d5836207520fbc1f70a2a200244ac17903624452433c34f07bd18360fd84388b0b1dbc83d42d98dbe24d20e0c2d9038222e40b88017004a16144338929019221e444981b308360fac81c8a19126a1dac21487eb0ebe248c4be91670c19219e4338585838222e416c88930b0a233c49d8b0f10f72c8473d486f8ed228622c2c1b307d640e449a893b03de105c30485f922ea46047fa87970a7514861438ab485b30b640e083bb117214841d783b5030914861d781f5121624ec8ba8d4b0cb20ed449a90231df50b661d7858503da0b640c185d5214215b4290486d8306079a2c2c1c110ce24a443c8171004a007c08388cf01ba) (ReplayFast.packedGroup 6 0x11541d4801b1f291626380870f0e2616a42cf85d30b0a29043808589066230242018683221116261d4800d1fca34046048c4b187e2e6420180e50e9915468d886a90d2a47a40cf810f02020fac0d985c10e1e167c2a889ef166a2d0c5a3902f16f625cc59f80df20723c045a287fb165a1da45c14551833e043c08083eb036646c435486a323d21c0438787130b52167c2e9858b0aa227f44fd8b7b0b0b15ec596882f164d15462c586e10b82054c2bc882b20de41643b585510f6a204c384836d06d609ac19883a9075a094c58e8b1b00d63ec21a4c1530691134e1438db8872b2e2c89f428587fe08e41ca419f8b3e11040cf89050b62240c5a38901021e04041f5870f0e221c4c38584d323d21aac0538c2d227e156c37a8401179e1bb48a98f5b07fa1a3c3609117078230fc5cc8cdd050a212a269c19f0b3e11042d88903168e043c08083eb0b8216b460484d302960ebc6168589134e161494c87770f7e49d495045898366354c332458581aa03948c38c4a89a7167c3878b290b3e11040cf85b1120604045a38c0908061bb48a983af185a043c1f587131eb60ff426989a700ce003461f8b9924ea3f9c66e44d3968e2f1c604419f8b3e11042d889030202043c387819f0296057459483af09a5067e080810f033e167c22085b1120616141d78b508b0b1b842cf84410b62240c46688cf0e16408c5b88bd70afe1ec43e283d907fe17a459c419f820243741d7859f0882043c08083eb0dc2067c2c2858918ce0db42cf84410e2616c448181850e1e2ca42c883b7174d16162c287b68b2309642bf859f088224242d485d3041e17a48e181a51045067e2cf844112121c4c2d88903030a16240cf8c668b130fac0d9858a833f1c3c2d4859f0ba615fc5948bc9202a067c8a444d3a3aa2dc2267c76f1e55071e008909a8203043c2f183f10b821c4c0e3815322fe16242678b5d122e0404254c71303de01648be840f001e42641fe41018e26071c8bf85c107e2054c26785ad136a134c35484a9185646c43978c6f01aa31542b28077118a44443b08c730ea60402269c1c70b820fc40a9917f099e1c4c5ae84d318aa23143ae876902a1134e8f48bd52361133e2bc87130b3e3af48178b7b241a25dc5aa8b5900ee172c277844320de064c2c885930eb620443fc8b4b0b6a133a0e3c3f10b821c4c2cf81c714b2134c8178b7b241a06c44a48a5114aa2f2c5538a530be2295a0e3c6e107e2170438985b10b3e240c2208b5d0362071c3eb8c7a838f1c4c2d889030b3e11045ae870f0afe2ca40a583af038e31522f4c7110b3e17a20e3c1b10e26246448b87110b3e071c3b38fbb170230442f4c6ab179e44fa082c419013622b408286a909cd178e389859f0bc628dc2208c348bc71c4c08785e3186630d438787130b3e3af47d58e97241a2cb459e84e90a122674618814b12f230ba2f1c713021e1b7c61a8ebd20a22cf22c4c9191d7a230a269ca591d7a27ca087c71309a62bcc08784d315b1043e2c484d321ba2b9c1d7810e8b1316c4087890309a62a3a087c10f13ca134e08787130b3e11044ed89d71d7a273c86e89d923621a548f4902f16f648344ea893d13ba27847d38f0110061df4332442983460d5a122c3ff205209120c6c3ff1709043e0878ad90b3e3af45408b7b241a40bc5688ad512d2257a087c1910e1e1c4c2cf84291d7a2bcc37083e5021e06341a68ae706662f4c3f9418d9d7a244c16e8bd8821f10a475e81910e1e1c4438985b121be178c16e84d31546043c30d8b89031a25ac7ca81e900ea004c8db92ab1fca355a087caa315e60d345738333021d134e2f182dd0e1e1bac308862f0c5218d485a871308523af457983e50e16096436486c109d21a543548b0517aa0d34573817b06661bdc1ff85891ea240fc7a78ebb1e521f042c98039057e417c39f84d28bc71c3c375862f0c5210a475e9179159110a638787130bc62a3c579817921ba2b9c5ed8b7721be1bac314871315e606d445c88b70e1e16b48f491b115921a543548403160a03940ec87750ef21f1c3ff8d63156e17a4274887521c62be42148afe96ef2f6c2f1871315e62a3c86e8ae70e0205e437088b9116e064438785d317ba47148f4853523622b242f986a908062c145bb80e50aba0eb46eb8fe507512f763898af321ba2b9c387859f0d9a15042be8af9036a22e445b80550a6a46c456484310d2a1aa42018aff160a425443a4bdb8bc61c4c5798a8f21ba2b9c370819102de1bb458481591c2e100c489d1e91591178e38989130bc62bc49038a848bc7244c376819102de167c1f286e117b62a340ac8e150fe6103421b91b10bc642dc53d86bb150e195c70f4bdb8b3e05e48178a450ac62dec9068af712d22c0a489cfab09d2167c3878b2d02963a5c38986e112262a144ab850916f648345448a87151601dc22181930eb61d743fc87b31ad62f5c34a91b11505244e2cf870f165a052c2bc8f830eb61fe47dd81791f563a5c389891303a206d44b187130b3e14245bd920d15da2bac8458aee9227167c3878b2d029615e47c1875b1f763a5c3898bdb21ba44245ef8913241a2f725efc95d23d225825eecae323d22b125edc96301ba48345774b898e022e248d84bd9a3621aa45eac7010b62186c0c68b8903d2022c7ca4bd39e9a2f46206917d2302012a5e7d03b0d82)) (q (ReplayFast.packedGroup 6 0x1eda401c50309c11fe62898b7882e7006c00781728fcf02c43c7470b81f61252120c70b04811e3e08e87b10f1e397a3ebc03b01a11ede36287b58d82144c83e47b1823a393a3c7c2b11c5d1df64298ff4857300ec3c7424185723aba0a3c013028e09023b7c635056a37d23b0d1490cd11d36010801301910ae67a082b91e09197e008865e8e7f02c43cc4711836a47f4862470b8e163b3c1588f228e170ad475046b1807e08b2341c2b91c0518d66fe8df9057e37aa21ec0470879186e206885a8be3071c93b91648bd30fdc04945e391820ecc82d4109876608c202ec05d021604240dc89030e9508ce2fb82328bbf2c8c1dc45b59c222e3a2d4c355076a00340524591868a1b622c4cb1b174a158c5d88bb7177605fc8a74587866609120e9cb1d175a2e9c0e784011546074c1da887b1421154628688e089b71a1439341d389b6161c5898a9717262e440da817f07d610042c48551088217145ca8f2b1a6a074a2c4c57b0b862e445898b9308020fac0da8441140a39ec3ba87691e5640945ca45878b0e2c5c54d81b122fe0fc450481f910b6162c5d545878b0e2a6458a917f140e160c5d481f91d662f9c90690c30bca2e945d08ba3146a2e7a2c3c6e121ba0ccc53d85df03662c6c42d81f913d216162bc926689b72e645d391a71639130e389923c8953010c61d833d089d12460458a1a889f1c4c1ef444d965e2e6221cce211c560e4471344358abe442a1cbc0b703d10e566b08d5d203d04ae186805d09b604ac05a810886db18641358f7e869b130c21a42c784e61c1a153c2b502260b8c3108a2106510a161f58e50841f1b9c7fc41d58b5a167c67141978e1e1c44358913e831f0ccc1ff8e08831b0ffc59c410f9ce61c7c73b40299b0e1c7c6c140058052067c8f480050fe50406104820b0625001600280a70ab605b404d819f0b3e08142f4402983aa1c4c387800517b20d3475e819f021e04041f581b30b1606342bc926718ce07543898101021e0fac0cf80051d7a2f64387834d031a054c37081b310561dac3da836d041e1704837806f0af2499c0cb859f005212a40c783b9135a01dc1e08c59085a15f4141844d092106365268a31066606320eac00517b2067c3f4418f8e1e063a0cbc7130e1e00145ec834d1d7a067c2cf85fb040e490c375890106ae2f443f941898fce435a002c005033e1fcc0ea8189000a067c08781010e1e1c4c0cb87e9045245fc5a8822902a60d341f583331c0e2cc40e386e125163d3437590b50c5e1eba0cbc19f000a167c01487e9000a067c0808285021d0626002819f0202043c389859f07fa0624014819703aa0a16114917f16a2054c1f581b30e221c2c199817b119a1b8437b836b207e1ecc1ff884d16723c243558655072908a64fe90dd149907562cf819f0e1e40bc2bd8b2d1f5614240e3920e805300a400b8417118d065e0cf80050fd1063e3888b7f1f821cba0c4c005033e1fca04cc333050900160cf810f02020fac387859f0e0247a4002820d0bf6081c92192330aba0814375818906ae02641cb88cc8313221445f8a2911f500163878713000a063c8f491b10d4616b4082859f0aba3f040cb86cd0dda10dc129818906a2067c087810107d61c4421c863303aa0ff420682c70b0a39a45118e7e83ab18b4319818f0ace157420782a7055e08a442781d5015a161c227871f1e6d113e38f8ef31b9a360c2278f6a8b0f361c77b8f6f1ba23cec227c1131a850a9e1538a17077a1c7c92b44398e1e1c4c002818f23d246c435185ad020a167c2ae8fc1032e1b3421b825303120d442b3819f021e04041f5871108721adc227840f196e0b6c3d78a16889f46c438785ad23d204147e080050aba1c442cf8713021e04040cf85670312063c1a881970d9a1bb421b86a304a610e488b86bb0bba1adc0d983fd081a42640528591228e27ac83889b888731bb41f5844f104615441ab83fd081a1a3c1ab82cd0872161638f8e531d060f0c7354551972e2c4c5148a04889f00ec0eac09d0146481428991ea832f00140cf8189043100168d886a323d21c040cf870f0e2600148e283a9075a094c0adc00f215500162e9859f0b521c4c387870123621aa42a88589089e161c2c2810102b6100c8d886a30d52162422780050ada47a40cf810f22f628c20adc5d30b3e16a4389870f0e0246c435485ad23d204147e085510b12113c2c385850d2a067c087819702b642d431481d52412143408581fd075a395c73e8da31c5609a491741d5821e067c0cb8a711462298c53580e509d6438c85281d482b7167c8d5861123621a8c2a088a10c7218ac370810f02020fac3898e171eb63dd4768815b07fa0abc7a28c2904d2044482f4587a3621a8c35491e90aa2162422780050ada067c08781010366167c3768587205e0eb48bd80a520e228bc4dc84030dc23632227d1b10d4647a4380819f021e040438787130b3e174c5bd844f02de1bb41cbd17f14ea0e5c2018a30889f113c2be86cd238a0ea41d682528b1346c435191e90e02067c080810f0e1e1c4c2cf85d30b122dec2c8844f0afa1b348e283a9001a094a2c8ca4107d606cc81c8c4e8b1346c435486a323d2067c080810f0b3e1624002856d0b0e40bc0068591140a289c51c8a3d2282251a2c8c00d243e05542b18c07172e036c37c40058e0216a42e98005105e) (ReplayFast.packedGroup 6 0x2c84862416188a2239c58481611d562dc40d88935123610ac64e8c8d2352328c59190a91f36444c63386f50d2a307c0bf8449080a431a0b0c45111ce114463d8ca309ca0ebc633855116e2060c48186590f7a405c2d881b703720ed40b08c1f03ba1bec39683531f26161a2a8c451075e319c86e851b876a313a272cca3126a24cc22881ed03ea2dc42b1893109ca141c4708c1f0806220c33280930ef21a4439588850d921b142a690f70cce1a5463389ab177d139665184e50a031aa4599911089cb46a4646845103ea158c0f68b711262328c58483eb193a139463391e90e02307c0858d710806220c6e2869d033d13960bf86f710ad11462728be708a213945848a75126a246c2158c9d191a328c816855116e111462288c8d0a0e24d449985011945114658484e5126a24cc651851b093e1aa488884f708a21594394859f0e1e40543298f990c561afa28dcca314ea31ec49a8933193a146c5b886590f7a307c22985f50d1a4aac2bb80c300b115de1f584570ac64a4403b8d3f13d61ec434e86ec8a37328c63d870d126625a42b180c50a1a024c470874e89cb139428d892d126a15da496c505204a156c8548c8e8aef146c2728c8d085724cc2838ca32152130c2ad85650856492a28dc4e50aee24b40f9851a8aef15dc0e7892d03f6288a496c57709ca246e65188958d523e6a2bbc57703e6139444a851b96e6146c85448958aee07ec2b184e5204a156c854891a8aef327453a84e50aee2dc40f7856319462c8c8548f9b18ce15a434a9167213a1d6c06a892c8aef2c2453a84e5194615460bc857721523e6c37a86952226307c224889489cb15440fd81f31446158c28284e5191e246c5b94a23a04a156428485050b8a127c3798a219f5e1ab478990d70d2210f248dca7712d2327a272c551204a156c28481fb0ac607cc28284e5241a029c0858a2116b6246c5b08b6d166e0fac27780df1b9128865118a2113c6295c53783eb09de4982511caf718da321c60983eb01ba100c6e24a2192d22c0c63a83eb144625a45108dc8944713bc437cbc71835154649a89331946154428385018a02114a2a8cca3161231ec3868a75191a23f4633855116e207bc2b1916710de1d722a8cc7b039e15440fe80c50125288606d8c1a94373e1c5df493181aa036c06e8c1f223a3272272c1fb0a0a171428490251262156c6b8872f0b5a1c3c00286a3087a1394329443d8d9210f4264474f9bee307a2a8ca75161224cc0e78df703fa154460f412182a21d3c09049b3886e2efa48dcb0903e62a323d8c2870f6124360d98a2491fb1c046b883ab000923c61ff8dd48ca71a2465f44e789ce026a2cbcb7322f631422a6c5070a01152e05f905c89bf0fdc95344b38966325a21ac713086912ce2598b671d7a3262259c4b314d207e47da859f0b06179464c81f7218613fc7f188d30ac632046498c5b182e15d40bf8ee30dee076a259c4b30ac610dc5db8c99205e167c57e8fe311a606c462d898f182d12ce2598c93241a3262259c17901ba2bf484787770ebe3c5c21b8bb6886b06ec2ea90a9086a3e6a258c4b117ce3262258c4970962418224bc499193e125c1dd9061218613fc64785e50ab2138426f80d5055a1ab461084b309e228642b1876703e23eec32944b387d639bc725828717fe23c41fd88fc8963171464c81b307d61c342e084b117fe165c2a6854b0fa61d9c0e444b18af206cc2e0868513661dac3b6875f0fea12c425990c3191e13c42338563033607c40bc8b728b2f171464c83eb0af223c443688fd07f6336c1d5859718d123f60c886ed18a205bc90148fb99b233a41fd86ec8b2f06cc1f5870d0b82499c0bd8c510b2e0fec66c48f18b3a47641fd81b307d61c342e0871f0e0a23c40fd81f30ac62dcc4468f2b178e05e464f876b18421d7c81584fd191d23c68618e731ce210dc647868f0d7a19a4737845109d6327a436cb0b0b4244ec7df8b7322fe0eac6284653a11e2dca1c5c6531fb60e2a381c3a70e0520be1d383a5105d194e11e88fd231e48fa272c01500460fec06444e39fa21aca19dc5d5069e0d2c92a86d71c39063e1a7835682e3011432940e1a2aa127c4f9402b81ee200c28181ef026e00ec01580e10d5205c2070c0f70a06138c27285af24e500ae07b802b01c23cf48aa417181ee07bc436850301ee07bc09b803b02d61ab419d81ef02e20d2c0f888b712022244478891b02a6063c48648cf9ca638c41588e62856f2acc47d82b7119d23ee47d8ec48e071b3c381446f8bee11ba50bc1331c5127ce007801901a126760298641147d25e66b682b71ac925ce4b9835d1e1d25de6d78ead05c63a7a4b9ce01056237ea044c0890505244e78f82f11b71200e20d8802920b1a9c18948fb95660acc75848cf9e320ac479948c78f5e230e46182b7057a390a461ce250566388a3d7ce291c8a0ac472a47578832106c26f809a877f024c161c7af05860efc15982c11d4d0efe75a82bb1d350b0e3d7915105860efa1a1c3430ead22fe20c841b0136140c45047d781621f5a450c4df19861ab433f84e0910b1b1432386c890f73a3c74882b31d2521d643a8edb05623b7a43ac2bd056e3b5a401c4191006026a429c1531be11a9e356809b0d4d213e0118e9c9057172c8f147e18042004c068476f8ede37b23dbc2e91db51e0e3c187e10e66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17e430485c882d31aac07a84e082c705a40b180fa8d5f106420d84e6832f065c35747b182ca10ca3c1c3d7178a0f723bcc30b0d691cae28f885481db022c7c6402b81da00aa38ecf8510a110b6216853e8de7082410583108d031a4404944718ade13ac23840eb813603aa2efc5cb21a507860f0802a8b931a9c20d912f013516b66358bc30472308a2cbcb55083e2d5a2c4c9a5168113d627a86f28b0f06ec818457782ba21aa2a9c6672409154635484808a6339b46f280371ced01b603690988a3736f48008f0289c31cbc39685690a6112c685485692139125e0dd83de814300ec05080ca886b12dc25f85b287b305c416d43bf85b60efa1d0ce150e3e384a082c41b02090b8665b8b24816f172405b42c590561dd214fc68f0cc61b2214ec0c3067906e617c82c482c3096c76240bb83722c2405d81b902c2232c5464161853e0a742b181b90b9a073c05d8b09161607e486183b5241a414c88990a902c22bdc56b86ed1606042c57286f50ffe15d437080dd0886333c0bf855282c30a742b181b90176058425990c31002125c57b429f83722bc414e8563037202ec14f8ae502fe1bdc5848b0b03f2430c9068af7132e2c0a14fc1b901762c247068b0a853b06e405d81f7161106e605d829d03f2200428a81610d0206e214ec0bb037215446338eab16e20ed437691531946444c85485d3183e156c2af8437080a470c5df828984723bf2122c3a105b5078e0568136837306e405d81e3119631ea0dcc0bb03c606e40f689030b423ed465141b983da1ef448181b703da0ebc0c190170df60d4c2d8865903ba1cb40dc8f931d7a319c60f83b5048a0ccc77d41e38176058425981e316b631ec0fc88010a2a13fc2b1882d18e9078e21a829d03c6058425980bb16e607e440085150ac613fc4168c9e83c702ec0fc88010a2a158c27f84e90b0617842cf90c302c212cc7f181e3021616fc1f5870d05122f1c5b08b6d169e172c24c80df07fe424c3fd87c70fde23c41ec8cc501260fec5a2429d96e202ec38683eb075e319c6ca851a85132cdc2c68c1a83c7234c0cfc3b5033d02ee05d828903c63af458541e381762a340f18af1053a158c14f8ac705c22c2a24bd08b09fe2c0a170c0db051202ec0b084b320a63e6c9068ae50d2a2c0c771849909da429a14fc0bb22262c2a14ec289017607ec2c38b0a83c702ec54681b50e1a058425985bd13c60a240f18563111a2c0c9068b0a83c702ec14481fb205e14542f2859f0ab635c458540bb851202ec0f18ebd14ed078e05d828913f60a7428781610966125c0f18563053e28bc06d8a7720a64834525810b14de10142768dd2853f02ec24b911314ed0a760b084b30512125c05d81e3096229bc9068a7683c707ec2c38a7681770a2424b80bb037607cc0f1855d0bca145438e40bb853a0a2405d90c3092e05842c385630966323c27880770aee13fc170429d851202ec28a85e50ada125c2c3840f07ea165a05dc4970e560fdc14481fb0b5a058405d84ff053e16045bd844b0b3a016c270829d1e26474c83a429f851213fc906843702c212cc2b185ad092e26e40528c8f09e235fc00583d7033a1c8c6c940bb87ee48ac04d80bb16f6143c2cf805b0e9e067414f923d0d8a221435a40bb83f6158c25982e1096607ec2b1877907ee10dc05289b9013648ac389905321523e6c4a884530bbe156c2af868f044e0b6c05d85890bba002c826477989da13c464345898b9e13a42ec86bb0b66208c0d785888e9f1a3c33086c88e57058414481fb019d1c760b084970d03103c1fb80ce8b5b16b414484ff0d5a1b14892862709f2125c0b084370cd241f4326914d0d2516b62d6856302c212cc24b911305c119960078cde85c316fc5b98c9f03620b822d6c4970512444c0b084b30b7e07ec28a840f0bca0f842b68b73036205e40e487670ed63eec3af91a3211d161e20783f5086e177a258c563132610dc4dc44978512125c75e8c7d05123af453b828902c212c425945779a563512258c1f321863af464784b1193e13ac24c85cb0e1a0fac0d985bf1e562aac3b386850e3e1f4c47d8092892f10d414481610966125c52b8c7d241a161c35f8562892f125c2b1857713f629dc416920d14dd15de1f58f2b0ece1dac7dd875f0aee2dcc2d68179105a2f1c8478f17193e308406a90fb178115de1f58f2b0ece3eec386920d0cca15dc5b691e910dd1996795876b10261d9c2df8499111a13b43328aab0d2a1a0438f91b10d8249345a7449783f640bc28a859f0bca156c24b8d7114ed1c0622184eb01ca23a224bc1fb0a2a17942b69173205e1c342df86bf16e612c464785cd02f2327c22184eb092e21b467346bf83f61a7628a85e50ab6455c817466589da225a2d6cb73218a31a22c3c4350b7e2d6c63a82e1893213b4446858d05c21c744c8457798c243145b64435836206cc5ad4289961229d40b085c9051215dc21a8ca28aef2dc40d882890aee319c8bf86f71946444c0068a1b183d15de14485519646328a272c5ad0b5e0f6a228c0051fc511260d99240851305842598b0914ea328c1448c4f000a45fc5b888410fe50a266518c7b07d606cc53a914b0756319c2248b7108a2158c795876b0ebe0a244d94451926a24cc22985f318f607bc21b840f0cb21ef45df8fe507f61e0c60f8521012511261d58c670857) (ReplayFast.packedGroup 6 0x20743d4445d85d60bc46d942ef9b9a3d8418182ef0435101e6ad84871c6e0e4e140835b8352420a000c0af1f66086c3718f5300021eac7f58da8815f3bb44d98eea80d31b1403484a7097a0e4c7568f371e723cc430f80af1e6a11ac2a240af872601a425b84bf1e72129c7568f370cda0eec0578dbd097a3cc4208861f006207fc2038edf0c8a0c0c1ad878d06aa1f6440a84270d961b742938fc51e75101e1c98a15164a01a425b84bf0726129c7568f371e7219b41dd82af0c9a02bc20384bd1e62187c01880b10e9a428c700845d0f0e0c9421390050a4e3cec3148a170e5a10dc552445da476188c1aa835d1e763c9c1cf86a488133eb43968aca880f106427340af855e3cdc3368d091a162c940588127146e3b7c3ac8fad1d1616cc05781bb1e250eee30f8d8908b50e4e03484bf096e12f425383bb080e024c1c98a2308123b1c76186171b5d102615f89cb1ed6185c7b04407897a129c15787891eda3b2c7b1846b0f410eee03484bf096e12f425387250126288c1c983bb1b5e044c17884071d26402c48a44078a1a25621ddc093097a129c01882bf13963d8402881130c4a0eec779891506b61e343c983550fb21d1c213807d0a4e06440ac816f1c250eee04982bf1436044c4ac43938126288c67c84e9164a02c4093839319e23b2451b866d1d261d6434c84cb03110e4e0498a2319f22c940588031057e346468d8d171ec2189451b8ef3122a1a643c684cb0fb2108c22e8469031224543c887d105d6035404980b10eb227c4335849b0556424c1dd87fd0812101c0bf83930fc528de55a8da514a206ec807472580d212f425382af018a1e247b88ecb08b61e043d28a251dea28dc392895984ee256251bca3716491e2615787890c3b3b24761866d0c3a1a1c39e87a90f563b023c4c2af006223dc3c487810e7a1e943d58f5714af187c723461788d6185a034c0690d812956018905e94a30c24909406980d21b12525cf671d920464018807f08ae119c0af8f60947f04640898dc8946f09dc50747958406289c3ca4a239ee20afc765406980d228dc3ca89fa8eb3191416e87591b75285e105871725151e565118093057e285a34cc0930d323dc448a82eb0f2a207434d4699857e3b2c3368698946f014c10182af144e3ab479c803111ee1dfc1d88da906023cba51acf711d92245401882ef11ed289e1578a271d9628be48a82eb1fd9289e157803111ee1dfc3c083b10f4a2454512c9951eb126964d28e9280d301a45128a17942e033a512c06913f6024c15f8a23819e286e0998e72942b04cc72a49fb943e39524e5cdbd057e37324d2cedf057e3bca034c2af139626e403487028e4b00c447b87890e7a26940898f311e6e1c9479c49a59b8e373c6e687258c4a391a381cedf1d263bcc77a8db308b61c944d24069855e080c592820b0c9a01a416e87031d5a3b247618daf142a00cc3d387450e3e244476684570c5219a2381c2dd006227ec47b87810f4a2854381862913d5285608983288e070b743268f311a163cdc6848f39043615843bf871f10323cec34d84cb0cd2026c23c81970e0527ee6e38dbd1b9e37144d9c21b0e4a1eaa034c0691d5a3b2c6d782f1152901a61578b25006201a4308862913a226cc4f540699d020e9c326825300d202c479f8a1513f619a4289898293f7044c5888d0913f528566648cc713f711e433449eb9e6e278e38f8f3a93a3373438f8dd093730abc5928a0f1371272e157827713733b7c7498ef31dea116c3c087a50f563baa4d9c11320bd09e6313820b033a0184655827900761ccc19e867684f309e45074821822e0ba441083291ff6179a31ec06104f226ca2a2c54524a618f243ec7db0a89185e0198617122221f431e49b3807604c468849ab89561e8234cc915246e1a624d2c113142918c631890bc932f25644e88077153913ae5618ac509d62b024c9c6ab09c1264663f8c6b07fe308a4b3c07b137524ce4a9807914c524c64ac89d1154225a454e492d8ede259c072895c8edf036c06e8ac48b2f165c5ad46839602107c57d454f8932153a0bbc11d02ed18d66f08ddd057e379a158c76f0c6a0ac4341454f8b9a1fbc3ba87fb0a9d246e0b592772375241e2728fc691f700ec833471d8a121b22117c2af07f908b6117871d045902be06480b1015e0f72474c4ef1b9112d634284b4912f0fdc52d48898b1a29ca315c7170c5521ce1fb919690e3162c05d486f83e6103a0bac14b02e90e5e2ea839690db35b479984671e6121ae04d80f71005215e2d08f4a90ab1d6412148519996489231fc0cf0b8e18fa408c0ed200d1e7624f86b48b7f16ec2df84b28e9f143c3a7462b9fba0f721cac57b0b863fd41ca8fdb0c560a0a39fc57b0b86469406581c7111507ae0f588708d33191434c45a784ba21ca252c5a70949109630b84248ac315843ce45c98832172224bc713092d1c56166873e86db00c41b645918e2a16421bbc377235914b62dd852c8f6300cc444459d8afe1ec2101c04704051116351869f0d52026c3074415882a11120ebc40103ad12962ce84a486cf15e440842d3920e0d9a09ec2d3027921062758bcc837f17040df47ff8b8615ec16d80b1241d0e260a683890a711f4e2bc921e8de73e144e541638d5601540b184e081eb03d43798e3e8f8f46940b541ad830607ac7d481ac8b93)) (q (ReplayFast.packedGroup 6 0x7e4229862d0d92142406787d1844e1f3e22883b88f232a944b6862386422b2a2f8cb0d15461aac564832112d50e563a780690c461ab435586a1161a08f62e7826f04fa09ec21b83b707661b2428f85c30af61bcc2878509047a088c1ca908721b217c2311c74f00d21c643c887cf0c462b223e7c26f04fa1b7409386c88f2301a43a78719008a1e44586869f0d5209bc1d9800515921b7486b91a1044628046b847918e9e09f421b83b707661b242ecc50f0a121cfa11dc5cf0bb2142411d474f8f2201a4592867b04161aac35482e11876026c5918453081e1e8467e87b715463af40fd81f914f61d3c49847b78e7a0e4c3d5c661035204bc05247a98b8e2f223d0d0a90ab610dc1d983b70cc6491c1ed90250f270ce439f43db8e2602340fe881107b51e465868b25016201a43bc8aa50f220c2c207873d072607ec01d8489204a032a3c8cb0d24ca01a45928c3b161a1de455280b10cf61e4436488850d6a1e4c06585050b8a14447cc4793801e00ec12983928f23142428784ff0ffe028432280bb07262a7c54e884115411de659280b1081e10dc0fd8fab0af6170c284920e8eb33eac21b4747841611f239ec73d04b6098c763473d9d2609a47784739854e3b6a392c1171b66096c6d744e789ce260a38cc2c918751c5e21b83b3111d11f6354847c888b1aa404d86a30d3e174c2228b7f202a148c41846e39ce2098c71b44e78052044c4e840378d761a6c273845700520c9c08c87a71eba383c7b48fcf006d1b7636e8db905be36ca36ec2e30f6d1b2e69382e31acd1a6e323862d0cd11a666d78dc306ba366a34bca3f1afe045c693441188223682343c91d1d8d19f63828ecc87ab0f5436b83528c8b19ec3278778853329fc3b7895c80d30a6479b80690c8a01a413e86c08c8b0114321d28313c5185e322885489eb13d42ac8844853301a4360862d05321b1427b8509040e026c30b41d782fe075a311ce97086d187680a91e68c2f114c586445d88ba3bd41748dce8b57167c38b867d0e32150223ec09b08a50c56864847d1f550a663608299062a04c43624315853201a413f80a1090e1b1214cc2990d8109b618a802904da3dba18ac0290e3e09b47b54299853201a46538069008a1b14093817d04fa16ac2738315152916ae362851300d218b43268668853301a402291f90532032c056831502fa1b04273827d1529158613682611de1139e12c84e70a8b4a0c01444e784b20984779849ba50611a638f8ef686ab13ec04d9116853301a40228355019e032c00c8021004a02b436082590c9a398414c82528847349c1368dca8823044c69f440b9b8a044c6bd435580d201148fc80cb015a05f41aa831715290d56137806885cb3d6c38f8f56843f359c6c186211a4d05f648982e505c6373a06ccf1b1b023dac1538dca80d301a412c80d902fa102c1aa8edf14763cd43628487043e0292205c17d01b2101a1aac17d00c200ec06c806904b2027410fc1a91ca905f606c841100d20364756821f055e2c946b6825d1dbe09ac79a82591a1619342b08d0901621b140be80c8843f102c25380d91e723ab40348d6d00623cdc336861f0126087c34380c506aa20e43628fcf097a3cc4211807912da0014396440b81b235b406c840b0823395409986c4881703645928ead00d2097476f826b1e6a0964685864d0ac2342405886c5019605f60078e61074e46c423c896d00f22bea06cc0d902fa0abc59282b9081304bc207417d82fa1b141d8c133081d05f606c8b2500d20e4c26582590c9a0abc18e832301620324204896d001e47a412a40d980d2024c1d880c5018e03640be86c50d820bc604980c504b2121c05284e7093505f612c8061013a06a420740d981260ec4062806904b22c941c984cb141e035c6a88daf02261b14283896500f625b449e819f0e59035e12c8a0f0caa129c0ff82671b0636146598d270cda187c343846905e220d441c883b0e7a13a425e8d7b0f9e20647e787a91afa1acc20880390d361a5c195842301b2035c06e86430ade1ce4205817d213d0ec659280b10a8a0ec22ccc12f1c5115162a286c489cf06a41ac43b180d20ec476582671b090ec61d886c488d3096450782671a4e35fc1788117099a1a6c234832a8997132c6a8826d1d8d132e13482671b010ec61d8806907260964592820b0d8219342738ec91aa236bc08982f106561e8c40c869b09961c7c04d8ecd0c52114c33485130a1e2732273c6c100d20e4c12c8b250162099c27380cb026634fa273c64d001e010c73082531a6647a41cf8d7707560d7456d43b180d20e4c12c8b25141e1b021c9c5ab04ce096c6ad406980d20e4c6b683b10d8a0abc4038b24880f04bc72a43b18d8a01a41c98d6d00763cdc79c866d1d5a2c9405881310196187c25384bd0d0e166479843938d8a01a41d88d8507261b021d8c069164a0ec41578407100e3542203c2af164a0afc4038d828763139c25e84a70c3a139c03482ef894e12f430b86c10a0e18f4311845d080e0bbc52b8fb3106a086c1d883031b8d188e140906c8c2f360c6be859914ad139e0348b250162139c6c28545807604c40654393890e0e4c73a44e780d2139c09981311a7d139e0348b250162139c15780cb005a00ec0238d5111ee1e043d287ab1af5139e049919b007612fe6a882bf1b05126e0d48e2888d3) (ReplayFast.packedGroup 6 0xe6362850d0f2900d60888d831aa212fc30f809320be031401c80351afa34cc19a802882bb01040408b2501620d8c180815d0d763d9c08c83bb1ead05767648031006e1b147b88203122a3d8451a878d0c4a0abc3c087d9019e428c10e84a71c260574359430186ee0c0435d840707530afc1d4430180a609840498a23060227c21bbcb250162032c06482af06ee1aec1d484079d8a3b0408c83bb85ce260c3558b8c875300c430f8d9d20be1e0408c87a5132a3d521bbc2af094e1b1410187891d963d8c7698d9d0f021e9451243638082020459280b11b06354425f861f06c6032c0168f7f0f021e944ca8d7a86c7010404084bf1b062c9425382630d7635fc4108d27061a3e5c5c640819e6e35b402980811e720c961808f2e81033ab401880810222014c79b8b250be2191c33d8f2f081e04944018dbd05fe1c7c79d86290c1e19a436984571e4e01fc1c8874286073cdc30f8f390d8a143409380d11b7a0abc4c6830281033cdc756861f0062014c01b82ef008e010c7988e011e5e0c0479c86bb1e661ec423383250fbe1e1c3a4821d02a60202180c66d0602185a177cf371d5a187c59280b10196032425382af077619ac2f5866d0b4e3ce41c786470e3e3cec31487dd1e4e0e4479742cf8062347a131cd510d8a0bbc6c24261808e289a09ac2af0191045e587826304c23602020c13500823bcc08b83631d2604bc1ac413580823b7c08b8d5b07261584026cef31c6e07d402684688083045c1bb840704c6010436481351ce101061d48377022e101c167862d19ee47341578111025e04c409182c9018a221436e80410cd20cac22b87a71f9e14c20a4c149208d0ea608b8377080e096c2cc4377822e13741bb826304c2360469f81f5009a00a21bbc4dd022e3cdc6b682651e6a39540fa89e3009b4a0c1c08377009a0ee40e2926b0dda0ea4289857d0f150d8e1678468822f0d8c08b849b9de6011424d436386c6045c27d85470d9214a43714547807e17c4743862d02e20b2416785a906e20ed42439085236e1b1400f86dd200615161888c228a53256c0d48d130cc913ee4088f3686c7045c02282f104c21512178c0450c863cda08bcb2501620d8c76f89a5072600ec065811707260bc439e411786c63b7c1c9803b1d2617c47778359035224943db9085022e36ca1b1cb250162137401d80c9055e032c51d8cff06c63b1c1788ead007617c47628e29035224943db90851b5e045e00f811708a627321b1cb25016200ec065805f1476096c6848f35091245241b18f3109f6141c0528669034a18a43d48e010a523cea27dcb25016200ec065805f1caa06a449281fd03d216844df44dd87261ff47564465875e2c8c3a58f928897193c47f825300322c8c7c94445893e362a18ac5ed1b5d08f611e8d8485f30c547af846d1af90bd617c82f4862b11942338d8085f735a47b742f985f236cc1798db885f30bfc17c8eda85eb371477582f51e2909767cd927b0e5908f66b385ed1a4d028611e80a11dea0bcc78f423d9e2a3d6417b8eea847725c42e991b10e5e156c8e140a9a0da13ec24240a186020bec76d4069808a329c06780cb1e060abc056866f197236f201bc06901421e8412e86c90a12143c28a80371e6e17c405486370a1e14247ed8f310d4613fc04d90150d5614546848d0b008a329c065823b015a02cc42d85d7143a111426e40a98d461aac79a8b2505c230ec0588b230ffe032c866800f00763cc412b8d6d0506208c2358a9c81431e8412e86c90a1213fc2878515006e3cdc79a8069062a18dc7ed8f31008a033c65380cb055e3c0c054844b05ba1a84149823d239a4a0c3cd80a11c023cec7e786151ad9112e56580450e3220540654315964a1e443228aa501421d8a12ec06904ba1aec45985f1069a01a401b87a104ba1aac35d8fab1e6e0b8438f8f3b0c521ba436790a884ff17c4331845284bb01a401b87a11e6e09fc5928ead0ef2112c18580b1154a3b7c207825d03f207ec6b6803b014a1414065427f8d763eac799827f0d36141418a8f3109562c0213fc66704fe3f5c6b68f3108ce2bea225c069006e1e8435d8fab0c8e2c943bc867b0d6a20642828581115e3e74225854690333cdc23989e290230b3c4f145298a5202ea3fec25d1ad91e86034881110321e8401b8f370be201a458686a901362a8c56486370a6a33f43fe481980d2204401b87a100d20b845868b2319fa2a8c56487fd9dbe08e457347a180d220440348b0d0f4200dc2f887fd159118de31b89e28ffb09f4364881904de1ff240cc719103209bc26e4819808a1aa404d90d70446114a40acf03015a36f417c8f2e8f4301a43d088118d562c323d0c069164a19ec2f882e1161a1aa4854809b16fe1e8420747fd8e32049c26e47e3822a36f23e8c35d1c011e46592864501624394141474f93ce01dc57d45f1840e082c59242e1964a19ec1704395926229ea01bc74f00d20e5401b85f10a2a07ec36490c30d3517c601b83950e9e01a45868aa30d562b2418e8093081e22b410381f50fa2114a1a6c62d08a500de207874f00d20e542f887910d562a944b6804525060c8c16e81f9006e1b2428785091a5609b201bc045250617c4316869b0fc647345bd8707236e0d3401b47e3808a1aec34d86970a0a1d2c065479180d20e542f8874f0f223af4082840f040e))) (q (q (ReplayFast.packedGroup 6 0x308c1908f391b7a0c14797401b8d8200045928a0f0d5e193436280370412103c00d86610a0e033c332829b1cc2183c1d78217074a148c0fe85d508f1006e5928a0f0d5e02c431e8203041241f45e189cd0102006c12583af074a07f441b9057018e0aaa00dcb250162283c5e189cd0102193433486290bee398400d8007055e0a5c1a9809100f201d404f81fd076a10a461f409fa53624ca048cb251ada035c6a840818c9a19a4314866501961704730804307560ebc1cf83a506ae07f40f485a1035e15040e480bb0ed61fac6228833187d01fe7568d6d1e6203cc798846b1e6901f63658d6c80bb1a5c0878d6c80a7283c357820908a500be32792852255001e00790648003000401780530076001c364813104f609645928e93134a02c421b80cb0a4e129c25e84e31dd9014e0008ef31dbe00bc12c8d5b00a60a0c77886c9086e149c02e81270a1a36cc653873880bb184c02280571db60ad433782a71b6602b429780cb1dda129c01987db0849014e000802f04fa356c76f82591d2601fc4d28113023236cc777852f0d7602bc77a403d83aa45b47fa4001805e000401e813105021b2201ec02f0002001c36486c104f600ec12c8b250162201c0958437076e0eb41d9800d21ca0abc2e38507097a027c01e801b0e3615041e580fb0d320ba419387a71f921cd447b8686800f0a040174001805e096400084a700a61b24141850d097a011421b83b70766017415782c902ba001a02ec0450e9a05ac4474053805e09f4029405781620b244144053805e198c32e80010be2096459280b1086e0edc1d9800d0a3e171c02b8111018a030c2868093117e1b1422c805d19f2285c33d82dd0d4e014c15589f1123601f40d083d301f60cb43d38735047e0e448a28eb880fb171c26485410da6241a02bc4370b8e149c1d983b7164a198c253825900720abc063807d00ae1aec1018263145e3d8c2718eca80af2c942f886630cba0964362867b00ae105c25c827f139a1a5c18682ad0d6a1744046840e80fb0bbc6b64057964a1b1433d8f990152026c02b89cd0d6a0c3434b40578be2114a01cc0b10192428c023854121b2180c37586d3055602442074001805e096400086c90506329c01c81110aa6049c7ed82f501020cb406c87a70f461cd47e98201043d00e66538045019e032c15780ad00ad0006017827d000100d61e08728800300bc12c8b250162000401a86bb043a0abc0608038806b0004088802f001a0ecc1db8b250162199c0af803704b21b1401a807d055e03041218261824a103a03ecb250126404461d805d0e360b74029832d0f4e1d1403e8a4b02a60ea46f840359d4a21b46414001805e2c94058866702be096433280cf0196004c00b804305261aec01a826100010a4e157802f001a0ecc1d68437164a198c32e85f104b21b1405482cf0e8e15041ab89cd0b5616841a587550526308a167d0d9038a1a9416786971ae22732167c30d055a46448e442939f2e0b9c08c8f548487154c0af811104b200e435d80a9065e1e9c7e48745009a014c525845b1b5e3b1476184ab104101360268d5081533cdc7568d6d1e663cc423389aa80731b14121803901523542121cead060635b210ec09304b2017401c89fb0d890576034815d05ce0b7c78a415d80a60c9c3d387a50e6a207c10082430bce3daa034cf371e063cd479886130cde21f202bc045000e0bd402b8f371b7a3c0c79a80690c2614dc3378fde80af015c06c40699e6e01a43208f34800f35b46c18d6705be0c9c3d387a30f4a1cd47e9881f043e0a4c05680070196090c25385e6821f1f8c79940fb9e4e1f4475640a98d76080c6c28d7d05d63ecc10d408b8822395202ec4bf1ad9013610d8d7c80830ba47f6891c805f00bc07d86c9167600bc07d86c90d8201342f8804101521aac354809b171a2604045831f0126103c229805d0352089c17a8465077102a635582e1076202a4258840f035207f207dc02f0be2043c07d86bb009a22cc1a686bb116617c4170840f0f56130a087c04101f61aac5e140fb805e1b14243835b081d01360208bc2805f00bc36483b10099020679b8d6d1e6a3cc4309846b00662672026c04d00822f0c354809b005e45e45c686c90be226040408edf1ab63bc40898db30a5e4684776866508a611ac2a68bb2810345e4040808b05be0b9c38c8f14811717c479b863708f90206354809b22f21b242f88b2505c230ec59182af08a63e5c308808105ce102c297810b011618ec1e588f281033cd47568f2f0c820bfc2d38dbd0e0a0e440458f3b07963c9a02bcfed04010136360802f808200bc6ad8edf00ae1aec777811900fe01344c0407f9dbe3bcc4d282cf1d25015e020802f1ab6126c4d2809313721c0a01acf371ada3ce402983248003360c6a884bf1b0a3e5c000402f808200d402b8081022203ec34d84570c5a47340228e8725060abc19787a700521d14029807f005e0e8207dc08100ae0104362840f025a117418c8b8c810300d431691cd00ae01042f880451d0e05c494182c906e20ed408781fd05ca41541738b8d0b9203ec188405785e200d6020808102ba044401a805300721aec32380571ece3b240188f5705ce0cb43d3874500fe115c23385111ec1015e088840f075207d40928ec11b5e0b9c19687a70e6a015c38f838f07223b341dc83751d71) (ReplayFast.packedGroup 6 0x20e00086b7006223043558bc3081e04bc014407f8bfa1a4a028c091184500c6018801d04ee01361d886c680833b2c18a8e9e8063200c00e80010062010413786b90c9e08241d683b3076e003412b810901c2114c7db404180021ae400e80310d6e193c4018111055e1a3c000819d003a09d4137825904120eb41d983b704ae114c027806b02b6308c071871b12ee35cc020807e8063000435c801d04ea09bc35b864f0ce6200c12c820905ba092412386ab06160ecc1db800d086e149c28f8b0d0062024c62182b702121a4c26282f9012604443078693094e02fc061854b009a1b4436b867d042601443d3832d1e760d7c79340519f9e10843828f64809b129c6768225028e49dc4b980e71d8637c40a988d4806310dc293800d04920b7413a826f100609640888209055e1a3c348868b0182426405e8139009a038c21d856508ae01447e4874501061b4436b80ab00623cd41b68eac80630ca43d18fd30142035c018836d1222372a06bcdaf1d823ae41e1828e815735446c3835f1aed020e157800d076609241048083067a1d52028c79b0f4e0ca479a8ead1b7a3c0c6b68f2f03fe00c4055836d00a2341c3bf85ef0e61020e123827504de09647e4874501ae1f7439b869901b2039c041836d10a5039e6a88d3306ba35da06ccec71b0200c471640d79f921b6461282fb0e0a3b341b68d86809b00cc3d383291b7a35b4028807e80673f247e7804d02260db4761803308490106312905e807f372c1718f1a807309bc00ec001007200fc35586a90082035c00e868f0d1a134200ec03f00721aa435580d700021ae4020801d11661a8c339919c81af00e400086b701b2035c01f86ab033a0bd45c68001007200fc355819d05ea23b400080d90072039c1d683b3076e003408480f3007d04262fb862f0d1a043a073c001007200fc355819d05ea23b401f803901ce0002079c6b91166114a020c4090081039e35c88b30d1e114a06cc00100721ae401f88b301cd0106130803f00721aac000819d0d6e036402082f51719039e103863308a5010612c803900021adc2f18283025e048c00080390d6e178c01f86ab033a010407940c785a2031a020c2af0081020609d8356807f0424000803f0072039c04041139d8e086c7af40e78d221adc16b80e68103000401f82d1010101067388da11caa010471b4109800200e435b88c1022d028674f8f1b0c322952040c2f50a8900fe0008081014218cc01f8109233d028604084090226000401c86b7086e0edc1d986730102035c050803b019204ac0e3814c8227000401c86b7022d028634985f70c5e2f0c1d683b3076e043c00640818002178c00080390d6e0a0c09840398102000433a80391f36104c165868f0142044c7dc809b0eae443435e855b01ae239421b83b3076e22c2050c001010219d401c8f9b0416104c34780a0806b189c01a41138416117a01cc0390d8e0004040867502260b2c31984c10d2504c606c8bc2822700e4000811309821b1a095c0192265044e0008113007204ac14186c7167604ac01c8081018e0a0a095c039022f035c5e140398072178c0004039800200e4089c2d1010100e60008081022600e415c8080818f02c481e40398002189c04080c705a202040008437076e0ecc01c8113833a103c09283188073020400086750d26171c01c40c7818e2f0a06cc1171dbe045c2b08d5a81431abc22940818002178c06c80810141043e80887e1031d03ce3d7809281cf10bc141403596fe00d2050c3130142308a06cc0d9062602845c640d9818e036409783591c510366063831300760364056906d090a13cc06540d98002031c06b86bd0626039c01d805f01b21d5c31382f513321c944b880d7018e33fc79c8dbd099a12243b0848111d6114a073c9cd18460c8476f8f0305ee3ce206ccf3302c23bba06bc73d1dbe28ec79a40c789ba0e4c76f40af862e08ea054cf391e0636f479984cd01cd027e04f8f9b2362209204fc30b089502460be851a81031cb41d9800480d306a488c402989963ab46b6826b1e69006e27080810e5900060148001003609dc1d886c8803700a4088801b00021c1c03480452506103c9238e8702e20abc16483ab06e233f416e89eb06561e8c7e980911b9a36e46e28dc307861f52048c0910c421c7c79040919e3a0ef414740698c9e2c9418588ff08960b8412986450a06362c1cf84e480530004048826f0002006c383809f0d9202443278057008a02bc138825304a2001c33282af094e12f494183af081e00a40fe8069125e02a2057c091008a000400d870704121ab4207809b015e092c1d283af106e07f2057c0010036024402b804525061aac383809f0d9239e403080070cca0abc25384bd005201a413684e681532f0c4e681130845027e048800100360b1c13986bb02e20e041d58cfd19561aac4e68697021e00a2048c0010036193c592830b05c20244364809f076e0eb41d982570cca13dc32290a907b6103a04fc30b0c9e094c225866509ee1912048c6bb04ee0c2c58c844b0cca1114322401b80021b04362864d003609cc31680910a2619a2048c6c1003618b400082730c9a1b140b883ab1cc219a4283866480371b141d886c1000209dc59286c10002283c00d8f9b236220944c988d3081e02060cf81fc80371b040008b25141e006c01bcbc3139a)) (q (ReplayFast.packedGroup 6 0x3acc3f880ba81e72b4c5768a8921ba2b82073c0d90bd1038e2ba84431a0a422a070c50f06721bb46ec40d9809e3f6205ec40d017a1a7400140d78eca0972063c07908e102f602780af87f6033a055c8d30b3e2dea045caeb07ee2aba042cfab017501ae0a5884280d3064403a899680371f344784003803607dc027800300363a5c2df80bb115e0f8436f806b010a23d420f880910ba01a405586ed0aee022a055c3e107ea0fec52d80930e1a136a034c00300363a5c05d83e1009e22bc03585bf010a23d4404885d083e1b7c0aa806901260fec376808b82de02aa034c68500d202f2042ce9701761b7c28c81fb115e299428a904b0fca17944028b650aba07c47c48c8b18e21c34045406b9d2e02ec36f851903f63214536904b0fca40bc4028b6b0b4207c47df8c9518be172c035401b8006006c02783e1138602142b18fab10b63acc28784ff03e625544de89c712f606c48bf89a907f6024c3428aac810b000c00d85c1009e270c36f840d218626f447a841f10161fd405785831002262427489c7093202148f084ad0caa1a545be40af938626f447a880f0ee2107c36f85710a4e0f844aa8155015e1bb44d4816f1c321ee421b88631c0a260c1348e1e815f0f841fa80af136d02f620f81550a5a3e840e640af83660732001c01b12da3a5c00d896d115e000c02780bb0dda1a0c8ec81f702de279c91680aba19a3862001c01b009e0f841fa83fb12da22bc74b800301761b7c58080930d0a2bd457d870d21fe23d200dc61b003502a627f8c4c8143311c536917f16d502464b48afa80370f8400d858303f202ec2f285710142024405588cb0ae213fc0548841189a11d45b740ab8176013c623847511962daa054d0c309fe2d942c68c8a8143006c05d81f90b0617940278b01218613fc57d8841160d02461da801b8122044402783e1003616fc05d80830142290c2c581b3112e033a050c3e101061b7c1fa83fb01261a1452d870d03661c9c267885e803702ec04880a113ce2b6c00d840d086e202c8618aa50fda20cc57d40a18b6e0f841fa83fb15ea2ae436f870d0d0a1c9c42c885f1f761fdc40683c511ea2c1c57d84f91f3a430c35680d503e62b2c8828a90813f103486140918122013c25983e1010629b2048c04f1601022e0d985de81070554949904a80ff17340bf86f7021a431203ec4430aea17340bf86f7130e2122035c44306cd01a62ca872680c305ec018405d800a3f8c3f9405383e62f9a027c40d17cd01060bd86f7070d000e2dc80028073205c2954037890639ac1b48e26806745f4385403182aa23e200fc6f72101007686e8c5e803715e488340038b7a12ca000c001003a006c00f840f025201a2000c01d0036007c3838065081e00047f28ceb163246c4363812d0756308c4e68bc321be0c840184001803a006c00f840f0e0e0824000830911820494019824d23d23df41d383af073e0e944e68bc3005232d43138669000635b47818f2f1e4e01d41e18a5a80071af43ab8125139a0e3c056832301261a44345852308ee032c02180030232099c76240039aa236146b38d7b01ce35f46bb86250ce2000a019c01b003a007c00088c100ca08249138e610be618040148197178500c679a87051e75007e0188039003e007400d8065000202b413b83ad076600340e182570d8e17fc26090df0196004c021818e8063006c00e812704ee0eb40e186c6803f007413a801f003a091c12c83b304ee09bc1db800d086e006c00e840f061e000436384c1143e000400d801d06120c3c36384c1015a149c20782dd055e00c42be852f0196483c01980130086016c3d3834b064e03ea018c4c10a2e040c0fe401f84c2006e00e801b0082007c680864f199a00c48d88036803f007413a801b803e006c0208001009e01740ce88c10d7a02440148b8c809f00040188041003e013c00d801d1332027c048403f8be601fa00fc01b008200c400e82090002193c67e8253003e1adc02986b900ba260401486330a69006e02080310002067401f80911332308c00d808a807f0104000819d0062007432786b70d7201744cc807d007e0eb412b806b01c6123c6b9846b1375014e4e686b900b901363ec87a4807f00fc79a4041809a0104018801d0002020c030908500a61b1c26080c7062d020e0268041003a0004460802917861aac8898733015d014e1d78e78809b007413a801d006208240008053139a017435c84c1009a0c5a029c6ab11a61abc397845f0b3e10dc028c55b179d013616880ce8083000435b86af0d7a0104313801d006201344e6805d04f20c5a026c053015d010613b801c8063020c02680410106200c018801d0412000432686271d02187404180010082013e0ce80508083020c0268083100600c400e820900021934313804123d240547308729001e006437d868b0ca60342020c0010c4e007404188030412010412583170cea1ccc1688693053a19da020c03117860004313801d0c9a19a435e865505ba020c40188c1022208241a08e611956013c09b8cb5008207d458689f30d12131426384bb0ca612342ad856d0afa02ec2dd83170e66409c1dc81af0b22072436d876b107e204c89c870880830abc16880a906561e8c7e9823d04ce0102041c803000200c4460801d0412193c35b808319fa34041298029178614d4347868d13e5) (ReplayFast.packedGroup 6 0xcdc03f81571f4a20ac3f78415088e00e202ec1b510fe442201ec003006a0fd45798003006a0fd40e7896b1172220c56491e900d62b9c05d83b308020a540e9403587f6024c01e805d07f60fd40018a59006a27f40f781691f2219640f283b3146229346758521142100d61fa800314b21c340d988ad07c2033c518828708060f1c3e487cb0f7e1dec01a83ab149900d644888ad24ea4a6450880d501ca29c428186a9230e1b1c36284a10069033e001889107ea29648f4806b032e293405d83b306fa0de420086df14223b447a28269057e3dd43138f76817b0ffc782406b8d560404028405581f2355201ec05d007a015400183f5122e1a1445683e1010602ec0288c1100d62d740f780afa2ea4604910406b83623cac3b3876d1f761e7c8b5908f05da06e2028c6ab11a6029c0cb859f00a1015601e805d0e1a06cc34284a70b820f8422490390ee202ec43087270e0a103445683fb07ea0ecc1d5837b06de0de402a80d70f1e213c4f98453049e189c71d8e4d1cfa136473340558d56040402a403d80ba0fd4001806b18e6000c1fa8917007a143405788ad07f60fd406b845307660eac1b785f30d1a09440bb403d8a1a000c1fa8917115a0f840f7845316ba00f40d89039017501ae38681b300060f8481c80bb00d602f428680af115a00f41d983ab08a6238c48482090e7623b205ec50d115a000c0f780af007a114c4768df7119900f62e3868d08621b9c01e40af91c21aac080406b83660f8481c80bb0e1a01ac0018927115a02bc60c8df716d201648ba918108a60df411040af915a0dec02a406b8006249c3868579115a17041f081ef16d237dc60c806b00a9017602e83fb094e033a02ec3fb00ba024a03ec57d08590176001805d12a601740018a6b07ea000c52c8a190ed61fac0018891112614042298a710a9a298c4be83b31421017602e807d00060fd44da81b310ee21e41f090390176171c22986e708620dec2a0409f8b8e486203ec00313810176057805d07ea000c1f0808301760e2403e809f1232245c22985c71a1a1b9c2188c771fea25a48c08b5c813f000c1fa83e1010602ec1c4807d14321dac3af9167017a13a4277809f07561aa463140bd94321dc4430876d0ea61dac3af87eb0e1a01dc1f080830176171c2e083fb07ea303408d872701aa047488d820b01ae0dec04d805480fb248c4908c6f036628643b38fbb08a6171c68686e7086232247fa91b323022d8a02ec00303fa0fec1fa83e10b82020c05d83890b8e017403b807d1232245c22981631a1a1b9c2188c1118ee150418f84ef0296048203ec077121a1dac3b6875f0ea6459c03e84e909de027c35591fb0eca0a1c18f88fb1ac9027e45986c523621cbc346868912122dfa03ece99023603544c9892f181d0176491892118de114c0b18d0d182a035c6448287063e037c0c48db6809f1bd46b8401b9fc22312001c07d03f2430c02e8eb30176000c0fb80bd000a234c7f18ebd241a013c1f0801b0362027c2c5810b0dda02ec36f80e11346266c06c899e81c316346d58c04813f06c42b8858b036231046138c03134230e40bf86f701ca076c0e8401b80ba01f475980bb009e000c90680bd1d7a07e4861880109d215c400d8985013e0384549880b0fea16fc1f0858b0b2606cc04984af07ee165a070cb430b1243b204fc05d00fa3acc05d8003017a00147f18ebd0036013c5958b41169a0fdc8118b5680fb000c05e809e8037006c001805d009e0f8403e80e1055e039c0d8920d01e602ec2c58a29147a21042c68a39115e251a04fc0051fc6027c07140e180ba000c00d82af009e0f8407080e71d7a27bc94a80fa81c3064404180fa80fb0384001805d003600144698fe3241a013c1f08109021e3acc0fc81f70176430c400857109d201f423a8c4080fb06c42c58c03184e268461c80e500f9043e0d8800511a63f8c9068a6714562924072840502fe04360ec87750ed206fa084c191145203ee05d80f39d2e1e4a070c0031d7a013c15780e113ee039e0fb80ce81c3000c00d80051fc60384071c61b017503860c8809f8a4e1fca00dc05d01c202ec00d800307c2027c04180e3076a483435f86df01ce253c52f84f10969039e420858d1295038e05d80831d7a48341da808b93f221044fa401b80ba038405d851907ea000c906804f0ae2022c07185cd01ce03cc38680fb205e07dc457859f14ce29747f188d30886292451586f702fe006a07dc3b5129903ce52981f71361039e157804f0222033a071c0031d7a013c1da89f681c30abc0278fab143e216a045c0031d7a017402783e10dbe412c0aa87e5101e44dc5ab405d811602f400181f700b9036637b817f0381017674b805c811702f400180051d7a3f8c073808b12c6257c4ab90dd12c1022e02780bd00063af40028fe301ce03cc1f0920d11a6042c07d810901160364496915c81b30ccc00288d3241a3af45458a7f0dc2126427680df01c22a1c84987fb0f663e941b591ff0296222c05d408b817a000c75e80e7009e00147f180f3241a234c07d81090dee042c06c8a8515de2afc496817f0dc213b420280e101c6022a084ca81159e2b542e681b5125a16f43868499111a250c4eb851902073acc05d40fb800a234c75e920d02163f8c5418acd15ba2b8c2de86e1036a24b4386849909da223407089d915be)))) (q (q (q (ReplayFast.packedGroup 6 0x255451980db064204c404580f51d0233ac6e08d2504d636b207ac1310a4e220403681f9077200240458823013a11cc4aa83f701ea0c8451940f591a2031c5018079080a291a063cd6d0e4235d2045c08b03f204c43a590e4813b0fdc9158b7b0916196c33085a1209a0d14315408b8a0a142434885c5087a1b1444286790f39002e4e48cae801301b444081f902620ee41fb922b0e2642a43968951001205742ad86f50dfe1bec0058105241a4094229869f0d16089c12287ff2446439402380bb0116027405e8fa3206a2c5205ec9e9141620b4506408b8b7e042c3b18823222e11cc35d80bd0116055403a8d2d1a62096c697408b818e022c4fb40c783621b7c464884d0ed207243918e1b1b3204546ed40bd817a3e8c8bb8974817b253c4a688411295002e44090a90df61bfc37a85650ab601b40fc813107721c4c0ae83f700122544396922b020a483481284530d3e1a2c11387ff048a02ec91190e5008e002c1ca850f0919002e411911708e61aec0848331018e02f48c5857300ea066c005875b09d61eec0bb921515c1031e4ab896112ba1b7c03e40bd939e277c4ee89e1125a031a04ec9411f4625ba031c6d52379017e010882304be017c031809c816f0a5c8a683110d5a041a03ec405051101b61fb806d030e02f403e80b7030e01b47558131077203d405d8a79206a31aa05ec3ab02f902de0c3807d00da0fdc0be83ab1d5629e46118131077216b405e8c6b02f63aac098887314f22f0c4e6832100ea40cc6ac8ca30b521d2c90e90e480fb01b403e8b0d016e2dd453c917f02f2314c81980f5194502de1fb806d161a0ed40be407d80da04c41fb81871786000403e83ab016e2dd20c3c06d161905f603e8000816f06c4635898f184501f61f88c52804333343c2401986fe0e041b8904d1ff10026012800880230124411400980320044010800880db0fdc91587130ba604c403e80bb00da3aac0dd88f30b0e29f41dc837506e21cb4854887309621a542af86f501aa02dc23e86a90d2215340be8655030e284483b8aa2830f061c83b8a3112a629c44238a62830f2794564896b160a2be419084d482fb1b2425e863a82ef08e41cd406da22604c4036807d017615c4098817717322c7423a8aa282ef2c8c38983f721521bec3c186f50262254403e87f30176103c0d4915302ee0b243b141778ae21c2442587bb02d20c1c5a38c090ee630b20b4cae7151e49d4564406d876a0eac036407d826205a47558a7d077221cc03e41699646444c0bb83b507ee48ac098810508a6103c85485f70d1e07d40d19289025241348038013048a4a0c0b4417782620ee4036d11300d904c60bb84371d2e170c09883b707660eb41fb8071187a0f5c14b817d12da279c5748a9115963b8c3bb8b7b0ebe1d3c28e417782620edc21b8b0d02ee0edc1d980898e2602220becebd02ed0226025808882630edc00683b3086e0fdc098857b0b863a5c5bd90250e7d05de1fb922b222604142298177053e1a3c1118e970a121ffa0bbc10508a6103c14f813303f905a62bf8ff7029e14fc826816504663e02036c01f0e2604144a890a92456057420785690aca07f4092812f00d903d600f829724220fe41ba837306e23fe42a082db0afa03d2004d22b0011058e0ce84c882c3007c000401d803a311a0abc1570001057e091845282bb007c1a1415787da024a0a6ccbb19f6079a077c1ed0306079c07789030b621cb4354809b036e42620a3cbc9104504e60f580ba8067215c0194049938a3fdc024858e82630fc4000408991a60222096c0051fc61fa2076c0ed0ab6171c095c7c70253156c37d86cc81d3001446940899fc635c439686fb0d5203b41a7849709be23ca025c1ef22fa001445688d322ea3f8c6b8865923020ee43f986fb01d207740258205216a0714044402b8a0604a42b38187005504a607b8fa903c1048e00f85f5044e1a3c6f1412187e6054203ec01f245623cc8548f9b06ea0dcc2ad847d0a7a14fc347807d220501760f78ed900ba142a08ec9370001046e1f5800080d304440344119a38211fa08bc01f045d044e001886e821f168c252402f861600ba084c01f071903ee00f83fc81eb131431840f3803e243a073c021028d038e132899c81c321d443d40d78c52221a067c5c3165902f6675824f03164272057c3f3000100d60018b0c803f000c01a83f518fe007c5ba8b0d075610ac635407f8af2477200fc3b5006a000c58683fb1802007c4e685c107ea31fc53c8285121a02ec3b5876d0ebe1fd403f80af1922459c65840af806a000c1c48f9f19360f14650407f800600d41fd8c01161a17041fa8c7f121a1d9c3e2870d184623c4658401f876a00d400183fb07ea01fc6118b0d18fe1c346008a79075631ac4c888f10f921efc00f83b30b5901fe1d982d2806b0ed401a405d8b42157407a403d9fde231200dc01b20f500e628689d2806b0fec0498003006a22dc45c8039151e114c1fd83f5007a07bc02c8169015e08ac1be81e501761b7c467403d800600d401c8a8f07ea0fec4b5840d00062bcc3de8f91159207945738287063e02f201cc0350006279401a83f500062bcc01e8035000622d445b8579115a1c340da81790b9a0f8402e8ac923d2029c0358055032e2b9c37a80bb160a18442008711218a40fc28c86df0b72363c146828b0eea) (ReplayFast.packedGroup 6 0x28686e8a8e813b28441d78ba680672794014c3b715450076514897a802302ac01980110006173c12c80090b8200741d583af0152031c0d983eb013a01d4837814b02aa02ec2bd85c31f56033c68186fd1fee1cac25e8028813b0eac06383eb02260ebc001809d13fe15ec7d5902509fe222405040c7875e0eac06c40a992aa044c063401d8066170405580110006002400e80a901fa06cc1f58113020201d4837814b02aa02ec2bd85c31f56237c80f820f070212f408c802980521ffa080c3b5149e10ac4ff40fd815200240088033015600741da811314b601d462b8b5f0af205fc26b903318f247bc05d40a98012004401980ab136e044c4d7842b12f5007612c83b903f203f408088e71d66200408980bb0dda00745a990231691007628c84e90e1a0fac0d985c10006007473b854f0dca02a2080ceb3022602ec61b916f16bd03f60fc8003136e0fac75986ed12fe39da014c6bd0051031e063897a81b3000c06c885b003230da06cc1f314b6032e61b917f16bd02ae00888fd0196096400180aa819703640088ebd00060024082812308a6008c00a82070416032c34882da81eb000c20740d984b2004406bc0d7077101464ed8963150a014405d85c31f562dec27f8aeb12d22bba028c9db15ba40745674033806603641d583b50022000c004886f15ea014454840d980660044004811301b225b457a8adb13ce2a440bc86f9148a037405d91ef160d03661d78af515b6462438683e515d2075c54840d7800607e420740338022000c12c80330157103c0fc87cf00930eac001920d0156234c35580a701361c3c080845f0ab61bfc035868b044e409436082db048a035c021801307aa0422019c0330012004406c8ebd0246041407a81070092114a07ac3ab04b2041c07e823907fe0572019c0090022036445481230065036675e80030b9e096422883b903f2160c47384411d66166c05d86ed23864834861811501b21b7c07a41158262047a07acee51e7604541f2819881b32b745428aed15de2bac36f80d880a325b457489e702fe3e3a024c32110d100ce453845280230024024801107560ebc07a40118092004412c800900a200cc08dc01f023631fa019c3b90116103463f893b18d624e462990dd20462dd405d81830066240a028c04900220024028801f076a000420781fd02da026c034c3eb0e42296462a916900d602ea028c0e90021012658688b7117225ac0088259014e065c46986ab00a21bec2fa868f000a1b1436080bb003e0ed431483550dbe00044f285a900d21c8c6cc4011801200441d583af009203d622889cd18fe06cc62980f514f1012600883ab08a22c32008c00902fa05dc206801f04b20ee40248c1111de308c4768c0f1812408c0028453255202ec4a8872d1ae22ce42bf86a90ad245f48ba814d02522f2400840498092061c4e6404984b20ee400289510e5a35c4354855b0ad2026c0c589ad1212318c190845301be47448be865922ea05348688049028e12420c5c09520c626d40e5846283134aa459c417d801205dc0458123000205f44e68c23030f0c846358259047226440ae417d87d6245c48c845282ef09644b58ae71592036c11c832102bb3b844128cfd19d63c147a182fd1b7d04c60988321157e2aec86e8a7e8263255c4b190dd12bd047e4b083211579045655f83e51575041e477889d08a503f645288a308a5036e5738ac907fe2bca05ecaf307ca2b6205bcae715922bcc21f8ad88117002c000406d951e2b9c57990dd15b1002e1f880fc8013002c004400f8e0e4302004c06d02260fdc004829707ae01b4098808b07563df41a3839f07ee0a5c18880ad24561a9c05b868f001e0f6438e80ca813b290c00c89e68117022c1fb8009052e0f5c915806d02620ee41a2837105b6027405686910d1e199448281071cc2449204ec3170d1e1a9a045c3f700120a5c02d844100d90026004806d03e62202004c00900170fdc932806c801301b4098800907560ebc829800b14262a9458f917f1735002e004808b013a02f406d806d20a60eac5a4806d075e0eac1fb800b0031036e03681b100ea414c1d580f51816036c2bc921a81eb17041f88348817b0274045800900da414c4bd80bd001601b2063d17f135102f605d897f20a10276045800900da414c1d5896d1522027405d8fab09d22b2c0bc80750642036c08f87510ebe3c5a04ec179148a2b6a045c3f700da00241d583af20a6279c00580191485002e1d785cf0262147c2bd85c31f5640945bd84ff014a20bc0054019817605bc873400b82620fdc2e18fab0716017c3ff400980da22040fc81310012002c2da8019017615ec2e18fab204a2dec27f83950116260c58f817922d61ddc3af84fd1769022e05e894080332a945098399163d002e036888103f204c41dc85cf07ee002c05d851f0af6170c7d58019238640945bd87ff014a017e35e882280170024036888103f204c41dc83f701ea002c1bf838106e241341eb8b7b0596029408a8075018e055469987231a6d002e07a806d1102002429381f902620ee4045811500ea002c04e815503261d747d2904a8017094467e8e81049e1944363800b001e176c02f409d87ee208c04e8473018f188c063411592da3e8c4bd40f580da22040fc813107720fdc07a837105920f5a07ac06d110207e400489ff0a4e)) (q (ReplayFast.packedGroup 6 0x17a038c017034a0522036c2590012012c058819d18761ed422c406b801203ec0fb80090126000401ec3f3007901a600f800322a501868c682a503be3e2202ec0090126009e206878e8047002407d4015802a01740018900802b018402e860b002a008c2fd83b7086e1bac01387ad24862982030c06100ba00240498207041208340348211081a10e2034c05d0006238a030c05d0006242402e83af081a000c00480fb1b2e224445b917f1199009e00480930416081c0138015041a19243e1836102d60ac202ec0610012024c02e806787de0002030c0090126181c1058207002a008c2fd82c300c21a4a02ec0090126181c10582070bf6017416186930c1a047444f405d8012312202cc59f232500961db824e802f026c20d8419002e24ec00492492222033200bc797002e1b7c05d401780ba016404d8017004a4834004892b00c31834064405d80b2000c30485f90dd2026c20d86050832129c27f800901261a4c45086851e4a3dcc1598f4680b30024049809b0836106449a82d91276209c88888b3124624a427484b480ab0ac432483610f8501461688fcc809f15bc0bd815500ee0652025c2cd223d012618e8eaf1d360bcc748403d87de0fa456740398a1a1b243318ff280673e143be402b8b8e053a00dc0f901d5006614c876f01be2a2a008cc2d168e1014604400b8e260cf41ee40098012004400c8437075a0ecc00683b71d2e00e42e0800b003607bc015804b0136017463f8a79036644c4635833302f62644821401b8016061401e81b30452054c2bc884316a20ccc37b817b0e1a00cc81f806b003500f65ae917f14b100e674b806d00962c3200cc011003200c60fd80f4803300440048019006200e443589390182016201cc11b006731fc6298b7522fe437453c83af18d500c60048019002200c45d683eb006605845d68451173223944718ba70772408c09c403391fa074a018c0110062007c8cb803107560ed400f8009003200041f5891900d231545ae8365182100c622880050032004401881ef0772019c0c181e701ee026c0198c2d121231640f586570176013c183403380222ac400480ef046e2402018c00511a6001400883b90062019c6168c590dc215d432b80c51ae21cb462e86f50d2a1aa43848c6301fe212a018c0050012006400580110772019c4a88d710e5a00c40d9801b0e1a1a5406286a9031202645a38c3f188a1c04625403198de30d45ae8c110cae1b8420282391df2071403e401b8802063200cc0110036007c8cb8b0d00360eac00481d3003e006400080110e1a1c8445c8ae7151e06d4018805500d61aac58280bb00722bfc16290c480632a3c5738ac902d21f043dd877b10964a6466e80d501ca2be42a88b0480372c343e78b0d00120ebc014801100362ac448185a10b5e06dc40d833b016d006e00483af00d900660048af2802300cc00884371f560edc00683b3075a006c01e8009012a315c42d81f3149e054c3e98b528023006c008804900320eac5d44019802200cc01e801b009200640188fab03221762018c049007a00cc0088009003600c41f58019032202ec0b781551452000c3768e150226261200cc019076a0eac5034019800600647598a12803302a400c83af1751012601e8009002200cc00d803103663af447e8b1511b2235c1f58049140e28a405d857b0b860ee42bc921f029602f2024c3b51d6621c45c84031973a23f45d7401b8066006c21b8fab076e00341d9838f007a000c0048071012a00c40d983e306663d24200885b03e616144ff403194b630f4065401b807a00cc0088049003600c41da80510176170c2bd85e103e610ac58f405180c2284a018c38f0772040c8118b9a8037012401e803300223af4050817b00a202ac45d88bd0062006c05d814b0af6170c05ec20f08a502ae024842b007902860198ebd007a01240088051076a10ac4f4405180660e3c06b4049802200245d78009002200cc01e8ebd162e06c4028819111ba236c1c780490771014650483b51d662e4c86d80ba807b00cc01e8051076e0eb400484371f560ecc04a8ae880a300cc01e84371f560edc00683b3075a0024028809510b607cc86e8a90812b170c28f85cf1d7a00146b8872d0252071c24985b3096e043a028caf51d7a014201ec011007a2a6447e8aa4807b00440198009153600f455280330022226444d8009009301240af403d952e437453d8ebd154900ce0088033007a02540508009075a31540d9800d07c6054c4858909076617048bf906f16a231ac000806f000a114c206872d0cc6088c92f865881432e9c1d584511785025601e801115460eb4573403d80660044004809501420ecc00681530036054c00585c122fe00f463f800116ba06bc002840d1a4102860bd838f175a074c1f5803101760284000801f081a11340b340a191ca0ffc5e1806b17190256019801100122a8c21b83b3001a064457980a1066605ec5868af30e1a02f437b851f11720e3c002806b012a35c439680db0ad21aa47a4903f01da10340d79175072d00ce0088033013902a650283af1721027604e83ad076e2932019c011001200cc0548437076600341db800b14b243744fe800114f21034002918122fa45d40958d70815300cc1c781d314222eb40f68183076a2e64226902301762f0c0749175202e2e3409483ff02e9) (ReplayFast.packedGroup 6 0xc03c8865129e238400490a91d7a042c023894507e6252449f80e509a501e60048019204a160c2ad920d1d7a029c03f89ed13f2037c03c407fa04a156c0538583241a28b403cd20d0c1a3af4812855b014e042c2848fab017617145bd800307e61b7c6e890cb0149006630690250b06156c03c893d001242a4053801913b6220c4ea407980f2006630690250ab617145bd920d0a12000c00490a91d7a029c5438957150a2a2c085801907d223a203cc60d204a15b42ad85c516f648342848179010a42a405385b90dbe24b403c80a5083a14ac402880f1f761d040e881b5153601fc57540a5a04a18342ad85090012036403d80591ae101ee346801680f314243ac403d80f202a454b89d70012171428480031f5617742828adb0dda02ec2ad8ad10c1a42a436f807b014a00f46c340a98b8a40bc284808500f2002405485c50006149c0b787f311fa2f9c5bd8aa907de03f40ac89e681fb37c46998211132d01e600485c50a12000c3068b7b1f5605bc37680bb00f20fb41ce4079814a0fcc07e8155128e281451c86df00f2361a07ec6df1c2902a628482d50d0205c436440478b8a142405481630162011c09a40fb86a60422038c011000601c207cc01f1ffd032e13d80ca81ef01dc7ec40f181e21c52055c3d1015503c605c873307a20892075c5330dd900de01b84a31bd102266698cd106ba335a008c01f00060044075808914823aac01140ef82aa12747d081208113064400880eb003e000c629801f0112008a008c003003e314c01181cf0006007c0048b231f36444c56c8c2d0d52004460481b102fe312c072810c81db1a343d490ce81d7007c0018b4680cf019c0044077855e01da074c2af1079024e157829080730abc01c4033855e00ca004c009012500fe157803e81cf0abc2a440db855e1f5a06cc2af1891001e157800681af0abc91a40d3855e1c5a068c2af2145033e157898a819b0abc31f40cb855e1ac2064c2af0fc1031e157884e818b0abc4f940c3855e1d32060c2af237d02fe1578384817b0abc81040b7855e034a059c2af1f0902b61578ff281570abc94540a9855e19fa050c2af111d0276157919e81370abc6614099855e435a04bc2af08c102561579010811f0abc3cc408b855e08d2043c2af046101f6157869280ef428c079865f0b8e02ca033c3b3086e003415786f300cd01ae0188bc2804f002404980270012024c206806b0fce01b2035c06b003e000c0078c5300e32c340a98a7880d7007c007800901261034035406d80123e6c889869f055101ae8088634802f005c2294065802e409a02fc01720e5012600b8494805f005c5bf4029802e183a009c0170a1a171c28f9228801f0edc00b8013005e14341da8015001e15fc229868d0f521b22007c029002e07dc007801301760ed400a802f0a1a064404e8b990dee0c1c32a925d08a500a60fb800f005100be0fb800f1785004e1da801303ee003c0fa819100121fe405d8aa3013a2ee45d98b99204621045e18bad112a2ef2009c01703ea00243fc857f03ee003c1da83af002a00bc00990f3052207ac09d81d30a7e053c8de859f0b4201441ef4013802e15fc1da8015075e07dc00781f50026023c0b281ad21a201240e9402f802e15fc00483b5045a00540fb81f50126017c16180b10fae27cc068879910a2011c8d2802f0a7e0514826405f8afe00241da822d03ea017c00480930fce034202fc00901f607dc00781f5011e05948688049a1522f0a017c00f01162a8a005c017001500961598d4c801f0ebc1da801704b207d400a806b1d5600bc00785d3222642a4389840f1fe2017c0128049010e0cf422790070abe07dc004809301ce00441204049802e07d4035800f222642a47cd805f001209642078ff10df6156c00a84531036012202fc5690026023c665833f21a1009600b800903ea0964035800f22263e6c2078ff121521bec2ad801508a6206c01780250093208c86886bb237a078c25480d10f5205ca012c0170012024c0fa82592226103c7f88211009242a437d855f0e26174c00a8087067a113c80381a5012e005412c800901261f840738071251249ac8f887c2801f07dc007801b8012314c0ab8b0c801f017c01781f704b207d40048093001e1fe43f0801b00ca11bc1a7806d0c9200940568799056249ac3e1836118a5009602f8009012600bc12c800f003607dc012406d807e49ba032c1f500121fe40fb82590126208c8368025862201da00dc00913e639e412a8e61004a00fc09386c2801f09640fa850d00da04dc007870700ca3984363400f83ea143403681370186017c017801503ee0964004809300ee0c4c00d800f21121bb403487c280ef314c6118211009101b6035805f005e005412c81f5010e025c836802500e201b400480930d6e1e3a038c017017e411c29280c3010e0cf4286800904be01c436483cd01cd01b612c80970a1a1b1c93880170a1a09640178087012e41b401286c70622005405f9047030214940fb85f320fe192c0d5856b1982308a012c0251cf20c5a02fc25900123f0a017c54300d60f441e483cf002a09640fa800900da0a8415180711fe201dc09b850d13e6017c01788230d760c62017c02f1cc21b0202fc25900be00fc12a4077802e096409388ab01e20c343638cad0d8a189c34982250a4a152a02fc25908c2))) (q (q (ReplayFast.packedGroup 6 0x25c01d809c800b002400f800300261b240598007017e0edc002813c800f000c07c801f016600a47f880ad008a10dc1d685f7009e150406480230b3e1684433400580720252001c40d005200243c7800b081a001c002801f006a00840018191006e1fcc26084c70976298490480610045000e005800500060f8401084c5098e004405d8a2916e900460088007000a000c29d856d22f62dd2010c009081a001c002800314f20edc0178bc2800f103401e8009004e001400f8003001600c402180f3098a012409a81c700560edc1d781a7000e00cc5e180211959012601e800b098201240a58027000a04dc06a800f00060f845868b7514f2054469a908e806300f40058009028216c42d2801f006201da024c009003e0054021840d00be012201ec02900b9009e01381a500de0014008800307c2012a013c0290012103401e840d001200a43c7801f004e1bb42e3806f000a004400183e1098a1bbc025ca791bde2c32020c74b01cd009e0048027000a01a40258071035614f4020404b801200a4158800b0b8e298201ec00b0f1d009e2068029119e0022002c009003e0054002807b0015001600f80051ae21bec2ad802308a200f42e980290022009c06180cd200e1bb402a4027803e003c01380730fe500f6014801f000a35c4011803d089e06f4018801f000a174c07b4041801e3f6201dc00b212e10da01bcd97004500ce00f86f100f100a600480290172002c058819d0976131c26280410156155401b8033000e14ea019c029001612ec26380b9016202ac02080370de216cc00f905b002200cc2068088806f002c25d84c70aaa131400f905b1fea01d4019c03301a100be00882111c4a004410880030646273400780711bb900a6011802901f2007c30186ed07a202c4025840d000e00bc09a8fd90b3a10cc2ad8635215201c2017c01f004e171c01781291ae100be00780710c6900a61e4802f005202d404d840d006e049c36240378022034401b4029805e0f24008803b016200a41e883cf003e010c04780f301a2003c0ad816f0b8e14e4206807d026e10d410191c680fb0a040514029881a00bc0144075802200ee2068036805f3fc4017801f001202cc21b85410b8e329a017c40d003e002400980cb07a20f3c06b891f086e015c360809b026e1c5421a8557005d00a600483c900221b24014803b006d014621b82d4809b0144026403f807e0022035c01b06fe027a01fc3f307d200fa026d257009a3d1a028d25705820acc792404d85763c32024c0990091011e499807512cd00ae0e3802b0cbd01061e480c0807f0194579403b8fce0342019c00f02dd00c60078218805f171c019401384fa02f2003c00901f20e0c376840d000e147c29390df0e6e03ac008801505ba008c0ad81c70086086404a80d1027e050c253811101da004c28686eb21b21b3c017803101e215ac36286c908aa0c3423d8b868063334c66a8ce5042a0844109832d009a109a003c3830dda008c0b290df0012003c1d783b701a2001c04c82a104aa0c42017c14107bd00b67cd8d710ce600ba014c50d004d006e022801a801b0024041800c8037002404583b3010d002e004800b00763f6409780db001e011c06285e30102028c86188c30001002e00480c7008e03147ec803f01260204005862f00fa19d48c1813b1d2e0eac1ba825500360024049800b1fb218bc03e867502760eac8c18e9700d5002e0408009007e3f6400780c7008e0324062800b019e086402183731d2e0eac028825500360f5c0048001161a0f9c63f401b8bc6465c1eb81d31046189c00b400b81020024049803f1fb2178c08880c7008e032406280410062006c1d582550052038403f8f9b0016005c00086b70d7200b4308802518860adc23680e280ff00247ec803100d700247ec85e3008e00fc062808104aa0384635806b118e08e4411812518461adc18d4029801200fc0628081075609547ec80310126178c0638675016201b4014862700fd006e018800f0772114400d408380020fb458640818012024c2f18fd9001e011c06483b3001a0eb404a834f0101010602083ab01f50106031835106ad009602082bd004901fe4118bc2804b00946a74047808e103400f80091fb2003c04a80c9022e024c82d8011000601fc1a78b23075a01c45e182111bb901fe206801f00123f64007809520b600dc0084047803e180c02340798c5e04ec86c82250125019607a8019001207ec7ec406380ca018c088805280cb0194004406380c600c4007812d18a5019600880af15b1018e4d3805380323f64004404f81a60022023c0b7001100f61d18062803b4914247866100c9006600485c5205e011c01e80190a1225b4042805307e60072023c03d00321714306844112a901064bc8d4e807b014c282803d0222142424f85c51f56177427a8559144100f602080190b8a14242ee8583001202141f9803d010627fa01ec5090b8a17742c1803d0012010400c8047036206fc06e87671f7646cc0e8817f149d010600c85c50a123eac2ee85050176160c28c803d0082011c04889e680832a2c54389cf00822a0a023c0470032171463284410079011e00c85c50a122c1c2e081b1001211045bd808507e629cc0278c8a807b0eb41d5803c803314247d580190176011c00486df01dd011e00c860d204a160c2ad920d0a12) (ReplayFast.packedGroup 3 0xac25d84c5005a00340088041011a00dc012801d008d0046005801900220022003c003000e0022008c3b50021005600180268023005403d8010806f0fcc551400380a6081c0018633002f005c01c4003806e002407480530012015c0018721000900e60098008805b1c4c016401380262c32001c00300990036001800c804b000c01240378006019a01ac003123500ce00184e48063000c915402f800633b2015c00300b500a6001904c804f000c1df402380060f5a010c003081d00060018000803f000c26083be8027000c057401180c6000c0414001807e0002003c003118d001600080038006001400480f9003e)) (q (ReplayFast.packedGroup 2 0x4002806b06e2329c0114007800a178c001806500020084099800700360dc431c8029004600cc2648ca6800f149c0028051001100160328005004e02c4000806d00710016005800100621a3400b400380a600040018009016201b40094003802a002c00c80010d1a1a240018009000a001c00f802f0062) (q (ReplayFast.packedGroup 1 0x2c05682d50bee0eb40018ca701920d3c01140038012001400580b3000e02ec2f1800300ca00040108133008a003c02c80350141002e00380bb00ca) (ReplayFast.packedGroup 0 0x1403280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29518 : (runProg 6 (evenMask 217) (s29518,get4 s29518 0) p29518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h70 h78 h88 h92 h95 h96 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have good : Claims4 f s29518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4937,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R (R Z5502 u48 48) u63 63),Z1584,Z1584⟩,⟨(R u113 Z2513 113),(R Z7229 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z165,Z4054,Z165,Z165⟩,⟨(R u92 Z1035 92),(R Z5060 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1877,Z5790,Z1877,Z1877⟩,⟨Z2734,(R (R Z7374 u16 16) u95 95),Z2734,Z2734⟩⟩,⟨⟨Z344,(R Z4450 u48 48),Z344,Z344⟩,⟨Z1166,(R (R Z5171 u63 63) u78 78),Z1166,Z1166⟩,⟨Z2084,Z6384,Z2084,Z2084⟩,⟨(R u107 Z3044 107),(R Z7567 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4794 u48 48),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1348 92),Z5320,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2273 107),Z6851,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z4960,Z921,Z921⟩,⟨Z1753,(R Z5576 u63 63),Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z7293 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z190,(R Z4140 u78 78),Z190,Z190⟩,⟨Z1082,(R Z5081 u78 78),Z1082,Z1082⟩,⟨(R u109 Z1930 109),(R (R Z5846 u48 48) u63 63),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2817 120),(R Z7415 u95 95),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4602 u48 48),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1207,Z5208,Z1207,Z1207⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6665,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 (R u62 Z3171 62) 64),Z7603,(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u92 Z599 92),Z4830,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1389 92),Z5355,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2317 109),(R Z7059 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z958,(R Z4986 u48 48),Z958,Z958⟩,⟨Z1784,Z5625,Z1784,Z1784⟩,⟨(R u49 Z2579 49),(R Z7318 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z285 70),Z4204,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1110,(R Z5106 u78 78),Z1110,Z1110⟩,⟨(R u70 Z1985 70),Z6120,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7453 u95 95),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4735,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,Z5239,Z1280,Z1280⟩,⟨Z2206,(R (R Z6771 u16 16) u95 95),Z2206,Z2206⟩,⟨Z3339,(R (R Z7663 u88 88) u95 95),Z3339,Z3339⟩⟩,⟨⟨(R Z665 u78 78),(R Z4878 u48 48),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1471,(R Z5407 u63 63),Z1471,Z1471⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7113 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5023,Z995,Z995⟩,⟨Z1844,Z5687,Z1844,Z1844⟩,⟨(R u120 Z2666 120),(R (R Z7340 u16 16) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z314,Z4292,Z314,Z314⟩,⟨Z1150,(R Z5130 u78 78),Z1150,Z1150⟩,⟨Z2044,(R Z6265 u16 16),Z2044,Z2044⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7504 u88 88) u95 95),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z489,(R Z4756 u78 78),Z489,Z489⟩,⟨Z1317,Z5279,Z1317,Z1317⟩,⟨(R u107 Z2234 107),Z6801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3436,Z7778,Z3436,Z3436⟩⟩,⟨⟨Z772,(R Z4914 u78 78),Z772,Z772⟩,⟨Z1519,(R Z5449 u48 48),Z1519,Z1519⟩,⟨(R Z2484 u128 128),(R (R Z7176 u16 16) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4941,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1596 u32 32) u63 63),(R Z5516 u48 48),(R (R Z1596 u32 32) u63 63),(R (R Z1596 u32 32) u63 63)⟩,⟨(R u113 Z2518 113),(R Z7240 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z173,Z4088,Z173,Z173⟩,⟨Z1045,(R Z5065 u78 78),Z1045,Z1045⟩,⟨Z1883,(R Z5797 u48 48),Z1883,Z1883⟩,⟨(R u120 Z2763 120),(R Z7386 u16 16),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z349,(R Z4494 u48 48),Z349,Z349⟩,⟨Z1186,(R (R Z5178 u48 48) u78 78),Z1186,Z1186⟩,⟨(R u120 Z2089 120),(R Z6458 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R Z7573 u88 88),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R u107 Z554 107),Z4802,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1352,Z5331,Z1352,Z1352⟩,⟨(R u45 Z2297 45),(R Z6857 u95 95),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4970,Z928,Z928⟩,⟨Z1768,Z5591,Z1768,Z1768⟩,⟨(R u113 Z2550 113),(R Z7298 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,(R Z4148 u78 78),Z194,Z194⟩,⟨Z1091,(R Z5089 u78 78),Z1091,Z1091⟩,⟨Z1949,Z5970,Z1949,Z1949⟩,⟨(R u120 Z2821 120),Z7421,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z384,(R Z4632 u48 48),Z384,Z384⟩,⟨(R Z1224 u56 56),Z5213,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2175,(R Z6740 u95 95),Z2175,Z2175⟩,⟨(R Z3258 u128 128),(R (R Z7635 u88 88) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4837 u63 63),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1412 u95 95),(R Z5362 u63 63),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2323 109),(R Z7064 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,Z4994,Z968,Z968⟩,⟨Z1807,Z5632,Z1807,Z1807⟩,⟨(R u113 Z2603 113),(R Z7325 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z4228,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u70 Z1127 70),(R (R Z5110 u48 48) u78 78),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1990,Z6136,Z1990,Z1990⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7457,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,Z4740,Z455,Z455⟩,⟨Z1299,(R Z5246 u63 63),Z1299,Z1299⟩,⟨(R u43 Z2214 43),(R Z6777 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3359,(R Z7697 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R Z4889 u48 48),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1497,Z5423,Z1497,Z1497⟩,⟨(R (R Z2381 u78 78) u126 126),Z7139,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1002,Z5030,Z1002,Z1002⟩,⟨Z1852,(R Z5697 u63 63),Z1852,Z1852⟩,⟨(R Z2678 u124 124),(R Z7349 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z328,(R Z4352 u48 48),Z328,Z328⟩,⟨Z1154,(R (R Z5137 u63 63) u78 78),Z1154,Z1154⟩,⟨Z2049,(R Z6285 u16 16),Z2049,Z2049⟩,⟨(R (R Z2993 u124 124) u126 126),Z7520,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z505,(R Z4762 u78 78),Z505,Z505⟩,⟨Z1327,(R Z5287 u48 48),Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R Z6810 u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3452,Z7785,Z3452,Z3452⟩⟩,⟨⟨(R Z776 u95 95),Z4921,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u62 Z1528 62),(R Z5459 u48 48),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2491 49),(R Z7186 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R Z4947 u48 48),Z894,Z894⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5537 u48 48),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2522,Z7260,Z2522,Z2522⟩⟩,⟨⟨Z179,(R Z4102 u48 48),Z179,Z179⟩,⟨Z1064,(R (R Z5072 u63 63) u78 78),Z1064,Z1064⟩,⟨Z1887,(R (R Z5810 u48 48) u63 63),Z1887,Z1887⟩,⟨(R u120 Z2776 120),(R Z7399 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z353,Z4524,Z353,Z353⟩,⟨(R (R Z1195 u88 88) u95 95),Z5194,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2093,(R Z6476 u88 88),Z2093,Z2093⟩,⟨(R u109 Z3145 109),(R Z7580 u95 95),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z565,(R Z4808 u48 48),Z565,Z565⟩,⟨Z1371,Z5340,Z1371,Z1371⟩,⟨(R u45 Z2308 45),Z6869,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z4974 u48 48),Z932,Z932⟩,⟨Z1774,Z5601,Z1774,Z1774⟩,⟨(R u113 Z2554 113),(R Z7305 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4166 u78 78),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1096,(R Z5094 u78 78),Z1096,Z1096⟩,⟨(R Z1967 u6 6),(R Z5984 u88 88),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2831,(R Z7428 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u70 Z392 70),(R Z4672 u63 63),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1254,(R Z5217 u48 48),Z1254,Z1254⟩,⟨Z2179,(R Z6752 u88 88),Z2179,Z2179⟩,⟨Z3317,(R Z7653 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u45 Z622 45),Z4851,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u92 Z1447 92),Z5384,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2327 109),(R Z7074 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,Z5003,Z984,Z984⟩,⟨(R u107 Z1827 107),(R Z5642 u63 63),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z7329 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z4254,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u70 Z1131 70),(R Z5118 u78 78),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2018,(R Z6172 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R Z7466 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z470,Z4745,Z470,Z470⟩,⟨Z1305,(R Z5253 u48 48),Z1305,Z1305⟩,⟨(R u43 Z2224 43),Z6784,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3394,(R Z7708 u95 95),Z3394,Z3394⟩⟩,⟨⟨(R Z746 u16 16),(R Z4905 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1501,(R Z5430 u63 63),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7143,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3610⟩⟩,⟨⟨⟨Z146,Z4008,Z146,Z146⟩,⟨Z1018,(R Z5037 u48 48),Z1018,Z1018⟩,⟨Z1859,(R Z5724 u63 63),Z1859,Z1859⟩,⟨(R u49 Z2694 49),(R Z7365 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z332,(R Z4418 u63 63),Z332,Z332⟩,⟨Z1158,(R Z5142 u78 78),Z1158,Z1158⟩,⟨Z2062,Z6314,Z2062,Z2062⟩,⟨(R Z2997 u126 126),Z7534,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z509,Z4769,Z509,Z509⟩,⟨(R u92 Z1335 92),(R Z5298 u48 48),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6823 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3458,Z7791,Z3458,Z3458⟩⟩,⟨⟨Z812,Z4925,Z812,Z812⟩,⟨(R u62 Z1538 62),(R Z5480 u63 63),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u49 Z2505 49),Z7193,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,Z4955,Z905,Z905⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5561 u48 48),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2526 49),Z7276,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z186,(R Z4126 u78 78),Z186,Z186⟩,⟨Z1071,(R Z5076 u78 78),Z1071,Z1071⟩,⟨(R u45 Z1892 45),(R Z5827 u63 63),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2810 u56 56),Z7409,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z372,(R Z4536 u48 48),Z372,Z372⟩,⟨(R (R Z1199 u88 88) u95 95),Z5201,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6586,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3153 u126 126),Z7599,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4821 u48 48),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1383 u28 28),(R Z5347 u48 48),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2313 109),Z6879,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3813,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z4982,Z941,Z941⟩,⟨Z1779,Z5617,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R (R Z7312 u16 16) u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4172 u48 48) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R (R Z5101 u63 63) u78 78),Z1102,Z1102⟩,⟨(R u70 Z1976 70),Z6006,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2869 120),Z7435,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z406,(R (R Z4706 u48 48) u63 63),Z406,Z406⟩,⟨Z1270,(R Z5230 u48 48),Z1270,Z1270⟩,⟨Z2202,Z6762,Z2202,Z2202⟩,⟨Z3325,(R Z7657 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u109 Z659 109),Z4870,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z5392 u48 48),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7098,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z989,(R Z5007 u48 48),Z989,Z989⟩,⟨Z1838,(R Z5675 u48 48),Z1838,Z1838⟩,⟨(R Z2651 u56 56),(R (R Z7336 u16 16) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z307,Z4268,Z307,Z307⟩,⟨(R u70 Z1141 70),(R (R Z5122 u48 48) u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z2025,(R Z6257 u16 16),Z2025,Z2025⟩,⟨Z2942,Z7490,Z2942,Z2942⟩⟩,⟨⟨Z475,(R Z4752 u78 78),Z475,Z475⟩,⟨Z1313,Z5261,Z1313,Z1313⟩,⟨(R u107 Z2228 107),(R Z6794 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3417,(R Z7773 u95 95),Z3417,Z3417⟩⟩,⟨⟨Z750,(R Z4909 u78 78),Z750,Z750⟩,⟨(R Z1514 u95 95),(R Z5438 u48 48),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2476,Z7161,Z2476,Z2476⟩,Z3633⟩⟩,⟨⟨⟨Z160,(R Z4032 u48 48),Z160,Z160⟩,⟨Z1025,(R (R Z5050 u48 48) u63 63),Z1025,Z1025⟩,⟨Z1869,(R Z5737 u63 63),Z1869,Z1869⟩,⟨(R u113 Z2719 113),(R (R Z7370 u16 16) u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z336,Z4444,Z336,Z336⟩,⟨Z1162,(R (R Z5160 u48 48) u78 78),Z1162,Z1162⟩,⟨Z2080,Z6336,Z2080,Z2080⟩,⟨(R u43 Z3015 43),(R Z7541 u95 95),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4778,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1344 92),Z5314,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6833,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3464,Z7819,Z3464,Z3464⟩⟩,⟨⟨(R u96 Z822 96),Z4930,(R u96 Z822 96),(R u96 Z822 96)⟩,⟨Z1550,(R Z5489 u48 48),Z1550,Z1550⟩,⟨(R u113 Z2509 113),(R Z7215 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4938,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,Z5513,Z1586,Z1586⟩,⟨(R u113 Z2515 113),(R Z7234 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z166,Z4056,Z166,Z166⟩,⟨(R Z1038 u88 88),(R Z5061 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R Z5791 u48 48),Z1879,Z1879⟩,⟨Z2744,(R (R Z7375 u16 16) u95 95),Z2744,Z2744⟩⟩,⟨⟨Z346,(R Z4451 u48 48),Z346,Z346⟩,⟨Z1167,(R Z5172 u78 78),Z1167,Z1167⟩,⟨(R u120 Z2085 120),(R Z6404 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R Z3047 u124 124),(R Z7569 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4798 u63 63),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1349 92),Z5321,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2275 107),Z6852,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z4961 u48 48),Z922,Z922⟩,⟨Z1754,(R (R Z5580 u48 48) u63 63),Z1754,Z1754⟩,⟨(R u49 Z2531 49),(R Z7294 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z191,(R Z4142 u78 78),Z191,Z191⟩,⟨Z1083,(R (R Z5083 u48 48) u78 78),Z1083,Z1083⟩,⟨(R u109 Z1931 109),(R (R Z5856 u48 48) u63 63),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2818 120),Z7417,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u70 Z380 70),(R Z4604 u48 48),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1213,Z5209,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z7608 u95 95),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u92 Z603 92),Z4831,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1390 92),Z5356,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2319 109),(R (R Z7060 u16 16) u95 95),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z959,(R Z4990 u63 63),Z959,Z959⟩,⟨(R u43 Z1789 43),Z5626,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2586 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u70 Z286 70),Z4212,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1113,(R Z5107 u78 78),Z1113,Z1113⟩,⟨(R u70 Z1987 70),(R Z6124 u88 88),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7454,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4736,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1286,Z5240,Z1286,Z1286⟩,⟨(R u43 Z2210 43),(R Z6772 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3351,(R (R Z7664 u88 88) u95 95),Z3351,Z3351⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R Z4882 u63 63),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨Z1477,(R (R Z5411 u48 48) u63 63),Z1477,Z1477⟩,⟨(R u109 Z2356 109),Z7119,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R Z5024 u48 48),Z996,Z996⟩,⟨Z1847,(R Z5688 u48 48),Z1847,Z1847⟩,⟨(R u120 Z2667 120),(R (R Z7341 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z317,(R Z4294 u48 48),Z317,Z317⟩,⟨Z1151,(R Z5131 u78 78),Z1151,Z1151⟩,⟨Z2046,(R Z6267 u16 16),Z2046,Z2046⟩,⟨(R u60 Z2962 60),(R Z7507 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z495,(R Z4757 u78 78),Z495,Z495⟩,⟨Z1324,(R Z5280 u48 48),Z1324,Z1324⟩,⟨(R u107 Z2236 107),Z6804,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3437,Z7779,Z3437,Z3437⟩⟩,⟨⟨(R Z773 u95 95),(R Z4915 u78 78),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1525,(R Z5453 u63 63),Z1525,Z1525⟩,⟨(R Z2485 u128 128),(R Z7177 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3712,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4944,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1597 u32 32) u63 63),(R Z5520 u63 63),(R (R Z1597 u32 32) u63 63),(R (R Z1597 u32 32) u63 63)⟩,⟨(R u113 Z2519 113),Z7246,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z176,Z4092,Z176,Z176⟩,⟨Z1050,(R Z5066 u78 78),Z1050,Z1050⟩,⟨Z1884,(R Z5801 u63 63),Z1884,Z1884⟩,⟨(R u120 Z2764 120),(R Z7389 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z350,(R Z4496 u48 48),Z350,Z350⟩,⟨Z1187,(R (R Z5182 u63 63) u78 78),Z1187,Z1187⟩,⟨Z2090,(R Z6460 u88 88),Z2090,Z2090⟩,⟨Z3105,(R Z7574 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z556 107),Z4804,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1353,Z5333,Z1353,Z1353⟩,⟨(R u45 Z2301 45),(R Z6860 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z929,Z4971,Z929,Z929⟩,⟨Z1769,Z5592,Z1769,Z1769⟩,⟨(R u113 Z2551 113),(R (R Z7299 u16 16) u95 95),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4156 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1093,(R Z5090 u78 78),Z1093,Z1093⟩,⟨Z1955,Z5972,Z1955,Z1955⟩,⟨(R u120 Z2822 120),(R Z7423 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z386,(R Z4648 u63 63),Z386,Z386⟩,⟨(R (R Z1225 u32 32) u56 56),Z5214,(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2176,Z6742,Z2176,Z2176⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7639 u88 88),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u92 Z611 92),Z4843,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5367,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u109 Z2324 109),(R Z7066 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z979,Z4996,Z979,Z979⟩,⟨(R u107 Z1815 107),(R Z5633 u48 48),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7326 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z4232,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1128,(R (R Z5114 u63 63) u78 78),Z1128,Z1128⟩,⟨Z1996,(R Z6137 u95 95),Z1996,Z1996⟩,⟨Z2893,Z7458,Z2893,Z2893⟩⟩,⟨⟨Z459,Z4742,Z459,Z459⟩,⟨Z1301,Z5247,Z1301,Z1301⟩,⟨(R u43 Z2216 43),Z6779,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3388,Z7701,Z3388,Z3388⟩⟩,⟨⟨(R Z696 u6 6),(R Z4893 u63 63),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1498,Z5424,Z1498,Z1498⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7140,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R Z5031 u48 48),Z1005,Z1005⟩,⟨Z1853,(R (R Z5701 u48 48) u63 63),Z1853,Z1853⟩,⟨Z2681,(R Z7351 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z329,Z4394,Z329,Z329⟩,⟨Z1155,(R Z5139 u78 78),Z1155,Z1155⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7531 u95 95),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4763 u48 48) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1330 u28 28),(R Z5291 u63 63),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3454,Z7787,Z3454,Z3454⟩⟩,⟨⟨Z808,Z4922,Z808,Z808⟩,⟨(R u62 Z1529 62),(R Z5463 u63 63),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u49 Z2495 49),Z7189,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R Z4951 u63 63),Z900,Z900⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5553,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2523 49),Z7261,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,(R Z4104 u48 48),Z180,Z180⟩,⟨Z1065,(R Z5073 u78 78),Z1065,Z1065⟩,⟨Z1888,Z5817,Z1888,Z1888⟩,⟨(R Z2785 u126 126),Z7402,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z359,Z4528,Z359,Z359⟩,⟨(R (R Z1196 u88 88) u95 95),Z5195,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u120 Z2094 120),(R Z6480 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u109 Z3147 109),Z7584,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4812 u63 63),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1378,Z5341,Z1378,Z1378⟩,⟨(R u45 Z2310 45),Z6870,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R Z4978 u63 63),Z933,Z933⟩,⟨Z1775,Z5602,Z1775,Z1775⟩,⟨(R u113 Z2555 113),(R Z7307 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4168 u78 78),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1097,(R Z5095 u78 78),Z1097,Z1097⟩,⟨(R Z1968 u6 6),Z5993,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2833,(R Z7429 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u70 Z394 70),(R Z4674 u48 48),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1255,(R Z5221 u63 63),Z1255,Z1255⟩,⟨Z2197,Z6755,Z2197,Z2197⟩,⟨Z3318,(R Z7654 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u45 Z628 45),Z4853,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u96 (R u92 Z1450 92) 96),(R Z5385 u48 48),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2328 109),Z7086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,Z5004,Z985,Z985⟩,⟨(R u107 Z1828 107),(R (R Z5646 u48 48) u63 63),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z7330 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z4256,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u70 Z1138 70),(R Z5119 u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2020,(R Z6236 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2928 113),Z7483,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,(R Z4746 u48 48),Z471,Z471⟩,⟨Z1306,(R Z5257 u63 63),Z1306,Z1306⟩,⟨(R u43 Z2225 43),Z6787,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3395,(R Z7769 u95 95),Z3395,Z3395⟩⟩,⟨⟨(R Z747 u16 16),(R Z4906 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,Z5434,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7146 u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3613⟩⟩,⟨⟨⟨Z152,Z4026,Z152,Z152⟩,⟨Z1019,(R Z5041 u63 63),Z1019,Z1019⟩,⟨Z1862,(R Z5727 u48 48),Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R Z7366 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z333,(R Z4420 u63 63),Z333,Z333⟩,⟨Z1159,(R (R Z5143 u48 48) u78 78),Z1159,Z1159⟩,⟨Z2076,Z6316,Z2076,Z2076⟩,⟨(R (R Z2998 u124 124) u126 126),Z7535,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4771,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1336 92),(R Z5302 u63 63),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2246 43),(R Z6824 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3460,Z7792,Z3460,Z3460⟩⟩,⟨⟨(R u96 Z813 96),Z4926,(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R u62 Z1539 62),Z5482,(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u113 Z2506 113),Z7197,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,Z4957,Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5566,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2527 49),Z7279,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z187,(R Z4128 u78 78),Z187,Z187⟩,⟨Z1072,(R Z5077 u78 78),Z1072,Z1072⟩,⟨(R u45 Z1904 45),(R (R Z5831 u48 48) u63 63),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2811 u56 56) u63 63),(R Z7411 u88 88),(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R Z4550 u63 63),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1200 u95 95),Z5202,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6587,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z7600,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4826,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1384 u28 28),(R Z5351 u63 63),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2314 109),Z7044,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3816,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z4983,Z953,Z953⟩,⟨Z1780,Z5618,Z1780,Z1780⟩,⟨Z2574,(R Z7315 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z239 65),Z4190,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1104,(R Z5102 u78 78),Z1104,Z1104⟩,⟨(R u70 Z1979 70),Z6008,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2872 120),(R Z7436 u95 95),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4708 u48 48) u63 63),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1275,Z5235,Z1275,Z1275⟩,⟨Z2203,(R Z6766 u16 16),Z2203,Z2203⟩,⟨Z3327,(R Z7658 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u109 Z660 109),(R Z4871 u48 48),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,Z5397,Z1466,Z1466⟩,⟨(R u45 Z2336 45),(R Z7099 u95 95),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R Z5011 u63 63),Z990,Z990⟩,⟨Z1840,Z5681,Z1840,Z1840⟩,⟨(R u120 Z2660 120),(R (R Z7337 u16 16) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z308,Z4270,Z308,Z308⟩,⟨(R Z1143 u88 88),(R (R Z5126 u63 63) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2032,(R Z6259 u16 16),Z2032,Z2032⟩,⟨Z2946,Z7492,Z2946,Z2946⟩⟩,⟨⟨Z476,(R Z4753 u78 78),Z476,Z476⟩,⟨Z1314,Z5262,Z1314,Z1314⟩,⟨(R u107 Z2229 107),Z6797,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3432,(R Z7774 u95 95),Z3432,Z3432⟩⟩,⟨⟨Z752,(R Z4910 u78 78),Z752,Z752⟩,⟨(R Z1515 u95 95),(R Z5442 u63 63),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2479,Z7168,Z2479,Z2479⟩,Z3635⟩⟩,⟨⟨⟨Z161,(R Z4048 u63 63),Z161,Z161⟩,⟨(R u92 Z1029 92),(R Z5057 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1873,(R Z5738 u48 48),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R (R Z7371 u16 16) u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z340,Z4446,Z340,Z340⟩,⟨Z1163,(R (R Z5164 u63 63) u78 78),Z1163,Z1163⟩,⟨(R u120 Z2081 120),Z6352,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3037 107),(R Z7542 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4783 u63 63),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1345 92),Z5315,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2269 107),(R Z6848 u95 95),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3465,Z7821,Z3465,Z3465⟩⟩,⟨⟨(R u96 Z823 96),Z4931,(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1556 96),(R Z5493 u63 63),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u113 Z2510 113),Z7218,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,Z5514,Z1589,Z1589⟩,⟨(R u113 Z2516 113),(R Z7236 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z167,Z4070,Z167,Z167⟩,⟨Z1042,(R Z5062 u78 78),Z1042,Z1042⟩,⟨Z1880,(R Z5795 u63 63),Z1880,Z1880⟩,⟨(R u62 Z2754 62),(R Z7381 u16 16),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z347,(R Z4452 u48 48),Z347,Z347⟩,⟨Z1168,(R (R Z5173 u48 48) u78 78),Z1168,Z1168⟩,⟨Z2086,Z6416,Z2086,Z2086⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7570 u88 88) u95 95),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4799,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1350,(R Z5322 u48 48),Z1350,Z1350⟩,⟨(R u107 Z2277 107),Z6853,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z925,(R Z4965 u63 63),Z925,Z925⟩,⟨Z1755,Z5589,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,(R Z4144 u78 78),Z192,Z192⟩,⟨Z1089,(R (R Z5087 u63 63) u78 78),Z1089,Z1089⟩,⟨Z1939,(R Z5965 u16 16),Z1939,Z1939⟩,⟨(R u120 Z2819 120),Z7418,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u70 Z381 70),Z4628,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1222 u32 32),Z5210,(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u62 Z3176 62),Z7628,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u92 Z605 92),Z4832,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1394 92),Z5357,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2321 109),(R Z7061 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3825,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,Z4991,Z960,Z960⟩,⟨(R u43 Z1792 43),(R Z5627 u48 48),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R Z7323 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z289 70),Z4220,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R Z1119 u6 6),(R Z5108 u78 78),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1988 70),Z6133,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7455,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4737,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1287,Z5241,Z1287,Z1287⟩,⟨(R u43 Z2211 43),(R Z6773 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3353,(R (R Z7665 u88 88) u95 95),Z3353,Z3353⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4883,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1489,Z5420,Z1489,Z1489⟩,⟨(R u109 Z2357 109),(R Z7137 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,(R Z5028 u63 63),Z999,Z999⟩,⟨Z1849,(R Z5692 u63 63),Z1849,Z1849⟩,⟨Z2670,(R (R Z7345 u16 16) u95 95),Z2670,Z2670⟩⟩,⟨⟨Z320,(R Z4296 u48 48),Z320,Z320⟩,⟨Z1152,(R Z5132 u78 78),Z1152,Z1152⟩,⟨Z2047,(R Z6268 u16 16),Z2047,Z2047⟩,⟨(R u62 Z2965 62),(R Z7510 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z500,(R Z4759 u78 78),Z500,Z500⟩,⟨Z1325,(R Z5284 u63 63),Z1325,Z1325⟩,⟨(R u107 Z2238 107),(R Z6806 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3439,Z7780,Z3439,Z3439⟩⟩,⟨⟨(R Z774 u95 95),(R (R Z4916 u48 48) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u62 Z1526 62),Z5457,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R Z2486 u128 128),(R Z7179 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4945,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u92 Z1663 92) 96),Z5521,(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨(R u113 Z2520 113),Z7258,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z177,Z4096,Z177,Z177⟩,⟨Z1051,(R Z5067 u78 78),Z1051,Z1051⟩,⟨Z1885,(R Z5802 u48 48),Z1885,Z1885⟩,⟨(R u120 Z2772 120),(R Z7390 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z351,(R Z4510 u63 63),Z351,Z351⟩,⟨Z1190,(R (R (R Z5186 u48 48) u63 63) u78 78),Z1190,Z1190⟩,⟨(R u120 Z2091 120),(R (R Z6461 u88 88) u95 95),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7576 u88 88),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4806,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1358,(R Z5335 u48 48),Z1358,Z1358⟩,⟨(R u45 Z2305 45),(R Z6861 u95 95),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3500⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z930,Z4972,Z930,Z930⟩,⟨Z1771,(R Z5593 u48 48),Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z7301 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4160 u78 78),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1094,(R Z5091 u78 78),Z1094,Z1094⟩,⟨Z1964,Z5976,Z1964,Z1964⟩,⟨(R u120 Z2823 120),(R Z7425 u88 88),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨Z388,Z4652,Z388,Z388⟩,⟨(R (R Z1226 u32 32) u56 56),Z5215,(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨Z2177,Z6749,Z2177,Z2177⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7641 u88 88),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z613,(R Z4844 u48 48),Z613,Z613⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z5368 u48 48),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2325 109),(R Z7070 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z4997 u48 48),Z980,Z980⟩,⟨(R u107 Z1818 107),(R Z5637 u63 63),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R Z7327 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 Z296 70),(R Z4234 u48 48),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u70 Z1129 70),(R Z5115 u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z2006,Z6160,Z2006,Z2006⟩,⟨(R u49 Z2902 49),Z7459,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z460,Z4743,Z460,Z460⟩,⟨Z1302,Z5250,Z1302,Z1302⟩,⟨(R u43 Z2219 43),Z6780,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z3392,Z7703,Z3392,Z3392⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (R Z4897 u48 48) u63 63),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1499,Z5425,Z1499,Z1499⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7141,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,⟨Z1008,(R Z5035 u63 63),Z1008,Z1008⟩,⟨Z1856,Z5719,Z1856,Z1856⟩,⟨(R u49 Z2682 49),(R Z7363 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z330,(R Z4402 u48 48),Z330,Z330⟩,⟨Z1156,(R Z5140 u78 78),Z1156,Z1156⟩,⟨Z2053,Z6300,Z2053,Z2053⟩,⟨(R (R Z2995 u124 124) u126 126),Z7532,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4767 u63 63) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1333 u28 28),Z5292,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R Z6820 u88 88),Z2242,Z2242⟩,⟨Z3455,Z7788,Z3455,Z3455⟩⟩,⟨⟨(R u96 Z809 96),Z4923,(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1536,Z5475,Z1536,Z1536⟩,⟨(R u49 Z2499 49),(R Z7190 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3721,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z4952,Z901,Z901⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5554 u48 48),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2524 49),Z7263,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,(R Z4120 u63 63),Z183,Z183⟩,⟨Z1067,(R Z5074 u78 78),Z1067,Z1067⟩,⟨Z1889,(R Z5822 u63 63),Z1889,Z1889⟩,⟨Z2787,(R Z7403 u95 95),Z2787,Z2787⟩⟩,⟨⟨Z360,Z4532,Z360,Z360⟩,⟨(R Z1197 u88 88),Z5196,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2095 120),(R Z6484 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u109 Z3150 109),(R Z7597 u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4813,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1381 u28 28),Z5344,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2311 45),Z6871,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨Z1777,(R Z5603 u48 48),Z1777,Z1777⟩,⟨(R u113 Z2556 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4169 u48 48) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,(R Z5096 u78 78),Z1099,Z1099⟩,⟨(R Z1969 u6 6),Z5996,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2839,(R Z7430 u88 88),Z2839,Z2839⟩⟩,⟨⟨Z397,(R Z4676 u48 48),Z397,Z397⟩,⟨Z1261,Z5222,Z1261,Z1261⟩,⟨Z2199,Z6758,Z2199,Z2199⟩,⟨Z3320,(R Z7655 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u45 Z634 45),(R Z4854 u48 48),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 (R u92 Z1451 92) 96),(R Z5389 u63 63),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2329,(R Z7087 u95 95),Z2329,Z2329⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z5005,Z986,Z986⟩,⟨Z1833,(R Z5658 u48 48),Z1833,Z1833⟩,⟨Z2628,(R (R Z7334 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z300,Z4264,Z300,Z300⟩,⟨Z1139,(R Z5120 u78 78),Z1139,Z1139⟩,⟨Z2021,(R (R Z6248 u16 16) u88 88),Z2021,Z2021⟩,⟨(R u113 Z2934 113),Z7484,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z472,(R Z4750 u63 63),Z472,Z472⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u107 Z2226 107),Z6788,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3401,(R Z7770 u95 95),Z3401,Z3401⟩⟩,⟨⟨(R Z748 u16 16),(R Z4907 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,Z5435,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7149 u95 95),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3620⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,⟨(R u92 Z1023 92),(R Z5042 u48 48),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1863,Z5732,Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z7367 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z334,Z4436,Z334,Z334⟩,⟨Z1160,(R (R Z5147 u63 63) u78 78),Z1160,Z1160⟩,⟨Z2077,Z6330,Z2077,Z2077⟩,⟨Z2999,Z7536,Z2999,Z2999⟩⟩,⟨⟨(R Z511 u78 78),Z4772,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1337 92),(R (R Z5306 u48 48) u63 63),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6827 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3462,(R Z7810 u95 95),Z3462,Z3462⟩⟩,⟨⟨(R u96 Z820 96),Z4928,(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u96 Z1546 96),(R Z5483 u48 48),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2507 113),Z7198,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z4958,Z907,Z907⟩,⟨Z1731,(R Z5567 u48 48),Z1731,Z1731⟩,⟨(R u49 Z2528 49),Z7281,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z188,(R Z4134 u78 78),Z188,Z188⟩,⟨Z1076,(R Z5079 u78 78),Z1076,Z1076⟩,⟨Z1913,(R Z5838 u48 48),Z1913,Z1913⟩,⟨(R (R Z2812 u56 56) u63 63),Z7412,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4552 u63 63),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1202,(R Z5203 u48 48),Z1202,Z1202⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6588,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u62 Z3167 62),Z7601,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4827,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5352,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),(R Z7053 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z954,Z4984,Z954,Z954⟩,⟨Z1781,Z5619,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7316 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z276 70),Z4192,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1106,(R Z5103 u78 78),Z1106,Z1106⟩,⟨(R u70 Z1982 70),Z6010,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2878 120),Z7440,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z429,(R Z4733 u78 78),Z429,Z429⟩,⟨Z1276,Z5236,Z1276,Z1276⟩,⟨Z2204,(R (R Z6767 u16 16) u88 88),Z2204,Z2204⟩,⟨Z3328,(R (R Z7660 u88 88) u95 95),Z3328,Z3328⟩⟩,⟨⟨(R u109 Z663 109),(R Z4875 u63 63),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,(R Z5398 u48 48),Z1467,Z1467⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7109 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5021,Z992,Z992⟩,⟨Z1841,(R Z5682 u48 48),Z1841,Z1841⟩,⟨(R u120 Z2661 120),(R (R Z7338 u16 16) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z309,Z4272,Z309,Z309⟩,⟨Z1148,(R Z5127 u78 78),Z1148,Z1148⟩,⟨Z2038,(R (R Z6261 u16 16) u95 95),Z2038,Z2038⟩,⟨Z2956,(R Z7501 u88 88),Z2956,Z2956⟩⟩,⟨⟨Z478,(R Z4754 u78 78),Z478,Z478⟩,⟨Z1315,(R Z5263 u48 48),Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z6798 u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3433,Z7776,Z3433,Z3433⟩⟩,⟨⟨Z755,(R Z4912 u78 78),Z755,Z755⟩,⟨(R Z1516 u95 95),Z5447,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R Z2482 u128 128),(R Z7173 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3639⟩⟩,⟨⟨⟨Z162,(R Z4050 u78 78),Z162,Z162⟩,⟨(R u92 Z1030 92),(R Z5058 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1875,(R Z5742 u63 63),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R (R Z7372 u16 16) u95 95),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,Z4448,Z341,Z341⟩,⟨Z1164,(R Z5166 u78 78),Z1164,Z1164⟩,⟨Z2082,(R Z6356 u88 88),Z2082,Z2082⟩,⟨(R u107 Z3041 107),(R Z7544 u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z528 43),Z4784,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1346 92),Z5316,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2270 107),Z6849,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3467,Z7838,Z3467,Z3467⟩⟩,⟨⟨(R Z825 u78 78),(R Z4932 u48 48),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5494 u48 48),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u113 Z2511 113),Z7223,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1594 u32 32) u63 63),Z5515,(R (R Z1594 u32 32) u63 63),(R (R Z1594 u32 32) u63 63)⟩,⟨(R u113 Z2517 113),Z7239,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z172,Z4076,Z172,Z172⟩,⟨Z1044,(R Z5064 u78 78),Z1044,Z1044⟩,⟨Z1882,Z5796,Z1882,Z1882⟩,⟨(R Z2757 u56 56),(R Z7384 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z348,Z4488,Z348,Z348⟩,⟨Z1173,(R (R Z5177 u63 63) u78 78),Z1173,Z1173⟩,⟨(R u120 Z2087 120),Z6440,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z7572 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4801,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1351,(R Z5326 u63 63),Z1351,Z1351⟩,⟨(R Z2294 u124 124),Z6854,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z927,Z4966,Z927,Z927⟩,⟨Z1756,Z5590,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z7296 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,(R Z4146 u78 78),Z193,Z193⟩,⟨Z1090,(R Z5088 u78 78),Z1090,Z1090⟩,⟨Z1943,(R Z5967 u16 16),Z1943,Z1943⟩,⟨(R u120 Z2820 120),Z7419,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u70 Z383 70),(R Z4630 u48 48),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1223 u32 32) u56 56),Z5211,(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2155,Z6739,Z2155,Z2155⟩,⟨(R u62 Z3183 62),(R Z7634 u88 88),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4833 u48 48),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1395 92),(R Z5358 u48 48),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2322 109),(R Z7063 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3830,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z967,Z4993,Z967,Z967⟩,⟨(R u43 Z1801 43),(R Z5631 u63 63),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2602 113),(R (R Z7324 u16 16) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z292 70),Z4224,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1126,(R Z5109 u78 78),Z1126,Z1126⟩,⟨(R u70 Z1989 70),Z6134,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7456,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4738,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1293,(R Z5242 u48 48),Z1293,Z1293⟩,⟨(R u43 Z2212 43),(R Z6775 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3357,(R Z7683 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z694 u16 16),(R Z4888 u63 63),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1490,Z5422,Z1490,Z1490⟩,⟨(R u109 Z2360 109),Z7138,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1001,Z5029,Z1001,Z1001⟩,⟨Z1850,(R Z5693 u48 48),Z1850,Z1850⟩,⟨(R u120 Z2673 120),(R Z7348 u16 16),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z323,(R Z4350 u48 48),Z323,Z323⟩,⟨Z1153,(R (R Z5133 u48 48) u78 78),Z1153,Z1153⟩,⟨Z2048,(R Z6269 u16 16),Z2048,Z2048⟩,⟨Z2992,(R Z7514 u95 95),Z2992,Z2992⟩⟩,⟨⟨Z501,(R Z4761 u78 78),Z501,Z501⟩,⟨Z1326,Z5286,Z1326,Z1326⟩,⟨(R u107 Z2239 107),Z6809,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3451,Z7783,Z3451,Z3451⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z4920 u63 63) u78 78),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1527,Z5458,Z1527,Z1527⟩,⟨(R u49 Z2490 49),(R Z7184 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4946,Z883,Z883⟩,⟨(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R Z5527 u48 48),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1675 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2521 113),Z7259,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z178,Z4100,Z178,Z178⟩,⟨Z1063,(R (R Z5068 u48 48) u78 78),Z1063,Z1063⟩,⟨Z1886,(R Z5806 u63 63),Z1886,Z1886⟩,⟨(R u120 Z2773 120),Z7398,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z352,Z4520,Z352,Z352⟩,⟨Z1193,Z5193,Z1193,Z1193⟩,⟨(R u120 Z2092 120),(R (R Z6463 u88 88) u95 95),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u109 Z3143 109),Z7579,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z558 107),Z4807,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1360,(R Z5339 u63 63),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z6863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,Z4973,Z931,Z931⟩,⟨Z1772,Z5600,Z1772,Z1772⟩,⟨(R u113 Z2553 113),(R Z7303 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4164 u78 78),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1095,(R Z5093 u78 78),Z1095,Z1095⟩,⟨(R Z1965 u6 6),(R Z5982 u88 88),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2828,(R (R Z7426 u88 88) u95 95),Z2828,Z2828⟩⟩,⟨⟨(R u70 Z390 70),(R Z4656 u48 48),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R Z1227 u32 32) u56 56),Z5216,(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2178,Z6750,Z2178,Z2178⟩,⟨(R (R Z3262 u95 95) u128 128),(R (R Z7652 u88 88) u95 95),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨Z618,(R Z4848 u63 63),Z618,Z618⟩,⟨(R u96 (R u92 Z1445 92) 96),(R Z5372 u63 63),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 Z2326 109),Z7073,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z983,(R Z5001 u63 63),Z983,Z983⟩,⟨(R u107 Z1819 107),(R Z5638 u48 48),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z7328 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R Z4236 u48 48),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1130,(R Z5116 u78 78),Z1130,Z1130⟩,⟨Z2017,Z6161,Z2017,Z2017⟩,⟨(R u113 Z2921 113),(R Z7464 u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z463,Z4744,Z463,Z463⟩,⟨Z1304,Z5252,Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R Z6781 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3393,(R Z7705 u95 95),Z3393,Z3393⟩⟩,⟨⟨Z724,(R Z4904 u78 78),Z724,Z724⟩,⟨Z1500,(R Z5426 u48 48),Z1500,Z1500⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7142,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3606⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨(R u92 Z1017 92),Z5036,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1858,(R Z5720 u48 48),Z1858,Z1858⟩,⟨(R u49 Z2688 49),(R Z7364 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,(R Z4404 u48 48),Z331,Z331⟩,⟨Z1157,(R Z5141 u78 78),Z1157,Z1157⟩,⟨Z2056,(R Z6304 u88 88),Z2056,Z2056⟩,⟨(R Z2996 u124 124),Z7533,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z508 u78 78),Z4768,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1334 92),(R Z5297 u63 63),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2244 43),(R (R Z6821 u88 88) u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3456,Z7789,Z3456,Z3456⟩⟩,⟨⟨(R u96 Z811 96),Z4924,(R u96 Z811 96),(R u96 Z811 96)⟩,⟨(R u62 Z1537 62),(R Z5476 u48 48),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u49 Z2500 49),Z7191,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z4954,Z904,Z904⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5560,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7270 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z185,(R Z4124 u78 78),Z185,Z185⟩,⟨Z1070,(R Z5075 u78 78),Z1070,Z1070⟩,⟨Z1890,(R Z5823 u48 48),Z1890,Z1890⟩,⟨(R (R Z2809 u56 56) u63 63),Z7406,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z363,(R Z4534 u48 48),Z363,Z363⟩,⟨(R (R Z1198 u88 88) u95 95),Z5197,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2097,Z6585,Z2097,Z2097⟩,⟨(R u109 Z3151 109),Z7598,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4820,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),Z5346,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2312 45),Z6872,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3811,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨Z1778,(R Z5607 u63 63),Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z7311 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4170 u48 48) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1100,(R (R Z5097 u48 48) u78 78),Z1100,Z1100⟩,⟨(R u70 Z1973 70),(R Z5997 u95 95),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2867 120),(R Z7432 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4692 u63 63),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1267,Z5229,Z1267,Z1267⟩,⟨Z2201,Z6760,Z2201,Z2201⟩,⟨Z3322,(R Z7656 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u109 Z657 109),(R Z4858 u63 63),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5391,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u45 Z2334 45),(R Z7095 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,Z5006,Z988,Z988⟩,⟨Z1837,(R Z5662 u63 63),Z1837,Z1837⟩,⟨(R u60 Z2648 60),(R (R (R Z7335 u16 16) u88 88) u95 95),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z304,Z4266,Z304,Z304⟩,⟨(R u70 Z1140 70),(R Z5121 u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2022,(R Z6252 u16 16),Z2022,Z2022⟩,⟨(R u113 Z2937 113),(R Z7489 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z474,(R Z4751 u78 78),Z474,Z474⟩,⟨Z1312,Z5260,Z1312,Z1312⟩,⟨(R u107 Z2227 107),Z6793,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3412,(R Z7772 u95 95),Z3412,Z3412⟩⟩,⟨⟨(R Z749 u16 16),(R Z4908 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1513 u95 95),Z5437,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨Z2472,(R Z7150 u95 95),Z2472,Z2472⟩,Z3632⟩⟩,⟨⟨⟨Z159,(R Z4030 u48 48),Z159,Z159⟩,⟨(R u92 Z1024 92),(R Z5046 u63 63),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1866,(R Z5733 u48 48),Z1866,Z1866⟩,⟨(R u113 Z2718 113),(R Z7368 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z4440,Z335,Z335⟩,⟨Z1161,(R Z5159 u78 78),Z1161,Z1161⟩,⟨(R u120 Z2078 120),Z6332,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7537,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨Z1342,Z5313,Z1342,Z1342⟩,⟨(R u43 Z2251 43),Z6830,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3463,(R Z7813 u95 95),Z3463,Z3463⟩⟩,⟨⟨Z821,Z4929,Z821,Z821⟩,⟨(R u96 Z1547 96),Z5488,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2508 113),Z7200,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z4959,Z908,Z908⟩,⟨Z1742,(R Z5572 u48 48),Z1742,Z1742⟩,⟨(R u49 Z2529 49),Z7285,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z189,(R Z4138 u78 78),Z189,Z189⟩,⟨Z1077,(R Z5080 u78 78),Z1077,Z1077⟩,⟨(R u109 Z1918 109),(R Z5842 u63 63),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2815 120),Z7414,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4600,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1204,(R Z5207 u63 63),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6647,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7602,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u92 Z594 92),Z4829,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1388 92),Z5354,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2316 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z957,Z4985,Z957,Z957⟩,⟨Z1782,(R Z5620 u48 48),Z1782,Z1782⟩,⟨(R u49 Z2578 49),(R Z7317 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 Z277 70),Z4202,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1108,(R Z5104 u78 78),Z1108,Z1108⟩,⟨(R u70 Z1984 70),Z6012,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7442,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4734,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1279,Z5238,Z1279,Z1279⟩,⟨Z2205,(R Z6770 u16 16),Z2205,Z2205⟩,⟨Z3337,(R (R Z7661 u88 88) u95 95),Z3337,Z3337⟩⟩,⟨⟨(R u109 Z664 109),Z4877,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,(R Z5403 u48 48),Z1468,Z1468⟩,⟨(R u45 Z2338 45),(R (R Z7110 u88 88) u95 95),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,Z5022,Z993,Z993⟩,⟨Z1843,(R Z5686 u63 63),Z1843,Z1843⟩,⟨Z2664,(R (R Z7339 u16 16) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z310,Z4288,Z310,Z310⟩,⟨Z1149,(R Z5129 u78 78),Z1149,Z1149⟩,⟨Z2043,(R (R Z6263 u16 16) u95 95),Z2043,Z2043⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7503 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z484,(R Z4755 u78 78),Z484,Z484⟩,⟨Z1316,(R Z5267 u63 63),Z1316,Z1316⟩,⟨(R u107 Z2233 107),Z6800,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3434,Z7777,Z3434,Z3434⟩⟩,⟨⟨Z761,(R Z4913 u78 78),Z761,Z761⟩,⟨(R Z1518 u95 95),Z5448,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨Z2483,(R Z7175 u16 16),Z2483,Z2483⟩,Z3641⟩⟩,⟨⟨⟨Z164,(R Z4052 u78 78),Z164,Z164⟩,⟨Z1031,(R Z5059 u78 78),Z1031,Z1031⟩,⟨Z1876,(R (R Z5746 u48 48) u63 63),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R (R Z7373 u16 16) u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z343,(R Z4449 u48 48),Z343,Z343⟩,⟨Z1165,(R (R Z5167 u48 48) u78 78),Z1165,Z1165⟩,⟨(R u120 Z2083 120),Z6368,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u107 Z3042 107),Z7555,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4793,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1347 92),Z5318,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2272 107),Z6850,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4936 u63 63),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R Z5498 u63 63),Z1583,Z1583⟩,⟨(R u113 Z2512 113),Z7225,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29518 ok29518)
