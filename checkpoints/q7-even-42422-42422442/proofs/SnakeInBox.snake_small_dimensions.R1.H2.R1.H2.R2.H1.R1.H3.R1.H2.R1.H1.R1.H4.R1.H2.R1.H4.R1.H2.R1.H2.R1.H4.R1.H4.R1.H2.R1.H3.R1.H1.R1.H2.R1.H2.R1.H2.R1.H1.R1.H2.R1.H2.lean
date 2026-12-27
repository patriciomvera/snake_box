import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s24997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144046259834699888) (lf 90117) (lf 90117)) (node (lf 101717107957911) (lf 136353669906516) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777875) (lf 792714907807285262) (lf 1777875) (lf 1777875)) (lf 16712130803)) (node (node (lf 909820593553129611) (lf 100059182383134) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 12685107373) (lf 116011094638652) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517712) (lf 6567806593440074252326) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3252619)) (node (node (lf 1810581) (lf 11543511084) (lf 1810581) (lf 1810581)) (node (lf 15503777927) (lf 792727002032717832) (lf 15503777927) (lf 15503777927)) (node (lf 136904835915977) (lf 846774598292176946) (lf 136904835915977) (lf 136904835915977)) (lf 3408201)) (node (node (lf 128655344107691) (lf 7600959380553625829434) (lf 128655344107691) (lf 128655344107691)) (node (lf 100949364644900102929465414) (lf 828753594659684364) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 1153055656971763762) (lf 140203773485263) (lf 140203773485263)) (lf 1597464))) (node (node (node (lf 1409359877) (lf 1116985074618007576) (lf 1409359877) (lf 1409359877)) (node (lf 35737953558553) (lf 140752454746120) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510288981) (lf 8707709957593427836942) (lf 6510288981) (lf 6510288981)) (lf 136905775554793)) (node (node (lf 11879440521) (lf 116553870213150) (lf 11879440521) (lf 11879440521)) (node (lf 34638576082975) (lf 950362887816708152) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990891) (lf 8707691956389057855526) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 125355869667460) (lf 524334) (lf 125355869667460) (lf 125355869667460)) (node (lf 110514274869385) (lf 1071953477465128968) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052578913616040) (lf 1098979475960266808) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761)) (node (node (lf 15906349229) (lf 954873077803057216) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412365) (lf 103365904662540) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107241) (lf 1153051259327840312) (lf 132507192107241) (lf 132507192107241)) (lf 13087637548))) (node (node (node (lf 10134560903) (lf 900822184887795736) (lf 10134560903) (lf 10134560903)) (node (lf 136351858475176) (lf 134154579509260) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007691) (lf 8560054943508725055508) (lf 1007691) (lf 1007691)) (lf 8523833403)) (node (node (lf 1220629) (lf 92363272077352) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 140751649931332) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 936845490925469738) (lf 15906676933) (lf 15906676933)) (lf 3227943)) (node (node (lf 1035927981128999046) (lf 837769590544482358) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15772262603) (lf 1153024867827154952) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 140750240481342) (lf 62129722466349) (lf 62129722466349)) (lf 3342703)) (node (node (lf 131953275011240) (lf 786496) (lf 131953275011240) (lf 131953275011240)) (node (lf 16174948559) (lf 846777889042399244) (lf 16174948559) (lf 16174948559)) (node (lf 141303419314385) (lf 1153049060572987452) (lf 141303419314385) (lf 141303419314385)) (lf 109964249595968))) (node (node (node (lf 11342520455) (lf 954876376337989656) (lf 11342520455) (lf 11342520455)) (node (lf 105015911276715) (lf 1062965521677123622) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056347) (lf 7010591491709087449108) (lf 2056347) (lf 2056347)) (lf 141304358887615)) (node (node (lf 10330573011789929414664) (lf 7822320299542938452008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111478853765) (lf 1044909887320064008) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 8707709972986590625834) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 12416524425) (lf 109963377180726) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 1153051256106614792) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994218401956012) (lf 1071986465498316908) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3383707)) (node (node (lf 4094107699) (lf 113263388508236) (lf 4094107699) (lf 4094107699)) (node (lf 134704738771141) (lf 936856480001851404) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 9003074065242245660740) (lf 16846315699) (lf 16846315699)) (lf 927853686511222860)))) (node (node (node (node (lf 1138821) (lf 3087253528) (lf 1138821) (lf 1138821)) (node (lf 105015642841255) (lf 17046683744) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 792727002435371022) (lf 1777815) (lf 1777815)) (lf 17114783987)) (node (node (lf 1207006484530044938) (lf 376862) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 35738356244527) (lf 122609506582608) (lf 35738356244527) (lf 35738356244527)) (node (lf 843877) (lf 8707628905994274553894) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 954863182198259758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 8560054936911655288840) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388457) (lf 1044932981896839218) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 1417261) (lf 7600977394952135344186) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 140748628738060) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796814) (lf 9002866893062316474424) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 13086752798))) (node (node (node (lf 4630683653) (lf 4295344152) (lf 4630683653) (lf 4630683653)) (node (lf 4362543145) (lf 14161412108) (lf 4362543145) (lf 4362543145)) (node (lf 8120967257) (lf 1153029266276384782) (lf 8120967257) (lf 8120967257)) (lf 141303956283577)) (node (node (lf 1450121) (lf 13422362654) (lf 1450121) (lf 1450121)) (node (lf 69823216672799) (lf 140751649833016) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1153024869840420902) (lf 1876069) (lf 1876069)) (lf 3408153)) (node (node (lf 30239724216359) (lf 13422362670) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502109321) (lf 6936804508817045258248) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 936852088397889596) (lf 7449960491) (lf 7449960491)) (lf 3162467)) (node (node (lf 61026049810471) (lf 927853678659469376) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 127555160834060) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363561) (lf 9002866895261339729980) (lf 141303419363561) (lf 141303419363561)) (lf 112163272884270))) (node (node (node (lf 11208351879) (lf 109955995140120) (lf 11208351879) (lf 11208351879)) (node (lf 34638710399019) (lf 950350790772703252) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810643) (lf 801737500627714068) (lf 1810643) (lf 1810643)) (lf 16846315707)) (node (node (lf 5704458261) (lf 837761893963087912) (lf 5704458261) (lf 5704458261)) (node (lf 1663171) (lf 1062977069569114216) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 140749300908074) (lf 1876165) (lf 1876165)) (lf 3195179)) (node (node (lf 57728185999399) (lf 102266795671606) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772246155) (lf 1153025967338799112) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1071964475265761348) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506545)) (node (node (lf 7717969971) (lf 7822338331533634011208) (lf 7717969971) (lf 7717969971)) (node (lf 16174948553) (lf 1044936275599491084) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014928) (lf 1153052359107919932) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 136352529055808))) (node (node (node (lf 13490004101) (lf 786456) (lf 13490004101) (lf 13490004101)) (node (lf 7010609527555859234970) (lf 950357389318963242) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321741) (lf 8707709960891962720276) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 1269787) (lf 1116985074618466344) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 140746615259144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 8707746001783609655338) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 1400875) (lf 8855392018564662329398) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 747678904554258444) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574799) (lf 140753461706862) (lf 69826572574799) (lf 69826572574799)) (lf 3539327)) (node (node (lf 7852236851) (lf 136353133035596) (lf 7852236851) (lf 7852236851)) (node (lf 9003002018649834406084) (lf 140750642249740) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131093) (lf 1153049061915164752) (lf 8121131093) (lf 8121131093)) (lf 13691805772)))) (node (node (node (node (lf 1204359) (lf 112155286552600) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651925142) (lf 122604673400840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827015) (lf 882802293517877262) (lf 1827015) (lf 1827015)) (lf 16577781943)) (node (node (lf 43432789794827) (lf 12214255646) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356211743) (lf 130856045117550) (lf 35738356211743) (lf 35738356211743)) (node (lf 106994141370981130044981282) (lf 846773498109460518) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 319523) (lf 102258876825646) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 801737499822407688) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 140749435174962) (lf 136905372803241) (lf 136905372803241)) (lf 3342673)) (node (node (lf 59927477723149) (lf 116560715481146) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532684431) (lf 882798990016725004) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 9002893914660080746552) (lf 1974385) (lf 1974385)) (lf 131954482479134))) (node (node (node (lf 1220741) (lf 100059853537304) (lf 1220741) (lf 1220741)) (node (lf 8120639529) (lf 116011093688332) (lf 8120639529) (lf 8120639529)) (node (lf 14564368585) (lf 1153035863346249742) (lf 14564368585) (lf 14564368585)) (lf 141303956185273)) (node (node (lf 114361021612168) (lf 13825064990) (lf 114361021612168) (lf 114361021612168)) (node (lf 17047216314) (lf 1098994320172548156) (lf 17047216314) (lf 17047216314)) (node (lf 7852630117) (lf 1153049059096592422) (lf 7852630117) (lf 7852630117)) (lf 3359007)) (node (node (lf 88859811120682653817520134) (lf 13825065006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 8707691939896383438856) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1098981674983522364) (lf 15906726059) (lf 15906726059)) (lf 3211625)) (node (node (lf 61027123585063) (lf 1144026463994478656) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192777) (lf 17181310988) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363505) (lf 8707746011679214305340) (lf 141303419363505) (lf 141303419363505)) (lf 139651063988270))) (node (node (node (lf 7305658333200028598407) (lf 6442975256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 94905178124558541550600218) (lf 950367283447365652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827019) (lf 882802293920530452) (lf 1827019) (lf 1827019)) (lf 14093884496544902529118)) (node (node (lf 2080579607) (lf 927833887450071080) (lf 2080579607) (lf 2080579607)) (node (lf 42336097181701) (lf 140753327874156) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449927719) (lf 9002812842170206535722) (lf 7449927719) (lf 7449927719)) (lf 3457325)) (node (node (lf 12416524455) (lf 927841584031465526) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1062963873080770640) (lf 130307900154029) (lf 130307900154029)) (lf 3424633)) (node (node (lf 133603213631667) (lf 8855392028460266979400) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728707) (lf 882808885621522444) (lf 1728707) (lf 1728707)) (node (lf 9445818464106941382832) (lf 1153029269497610302) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 139651063988288))) (node (node (node (lf 1006739467) (lf 17046683672) (lf 1006739467) (lf 1006739467)) (node (lf 9224218816401005428890) (lf 950373881993625642) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810637) (lf 8707745989688981749780) (lf 1810637) (lf 1810637)) (lf 141304358969585)) (node (node (lf 1269907) (lf 102266124582956) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 1152999579059339272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108807751488355205487820872) (lf 1153035865225297962) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3506497)) (node (node (lf 90067113590792198824411146) (lf 9372026953419035902006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472298815690) (lf 846758097832804364) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438291535) (lf 1153022671622438962) (lf 69826438291535) (lf 69826438291535)) (lf 13086605336)) (node (node (lf 7852204053) (lf 1117005965339394126) (lf 7852204053) (lf 7852204053)) (node (lf 729159) (lf 140751447654412) (lf 729159) (lf 729159)) (node (lf 136355885498580) (lf 1153052362060709992) (lf 136355885498580) (lf 136355885498580)) (lf 1080980471888609364)))) (node (node (node (node (lf 1597587) (lf 245784) (lf 1597587) (lf 1597587)) (node (lf 4362543159) (lf 122607358771208) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 1071953477867782158) (lf 1630359) (lf 1630359)) (lf 13872496543863466033208)) (node (node (lf 13892706443) (lf 12482723870) (lf 13892706443) (lf 13892706443)) (node (lf 69823350956063) (lf 950362887414054962) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 1062946280223637542) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 15369347241) (lf 12482723886) (lf 15369347241) (lf 15369347241)) (node (lf 99135754527527676485877768) (lf 882802293115224072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 936849889374634040) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163)) (node (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125265038) (lf 1098971775351734284) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 1153035866164822072) (lf 62129722695761) (lf 62129722695761)) (lf 900827139132686376))) (node (node (node (lf 1006706695) (lf 100062001020952) (lf 1006706695) (lf 1006706695)) (node (lf 66524279021593) (lf 116012436029452) (lf 66524279021593) (lf 66524279021593)) (node (lf 761939) (lf 792727002838024212) (lf 761939) (lf 761939)) (lf 9445854497302812229816)) (node (node (lf 12013707411) (lf 139646433230878) (lf 12013707411) (lf 12013707411)) (node (lf 1441187619047702584) (lf 950373883738456132) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 828759099868381226) (lf 16443580645) (lf 16443580645)) (lf 3490079)) (node (node (lf 127005875298439) (lf 139646433230894) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 7231970428395444469768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 1044939578966605886) (lf 16846250155) (lf 16846250155)) (lf 3178861)) (node (node (lf 11879686313) (lf 1117005965339246656) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595533) (lf 1062947375842476044) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 8781587031169715273788) (lf 132507057856689) (lf 132507057856689)) (lf 900827140340645946))) (node (node (node (lf 40134926082057) (lf 954873077803057176) (lf 40134926082057) (lf 40134926082057)) (node (lf 103916399648923) (lf 140752454844436) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 1098975076034707476) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718)) (node (node (lf 12282159239) (lf 11274813480) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943859833552900) (lf 801715503818178568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 8560118005998136262698) (lf 15638257831) (lf 15638257831)) (lf 3391797)) (node (node (lf 128104984289447) (lf 12214337590) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 1153035862943596552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1062977067220303976) (lf 130307497500845) (lf 130307497500845)) (lf 3187075)) (node (node (lf 133053390700723) (lf 1144024264971386952) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135043605) (lf 1098981670956531724) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 8707800059272789360708) (lf 16846332147) (lf 16846332147)) (lf 109964249792584))) (node (node (node (lf 11476787339) (lf 92365419511838) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026797) (lf 1098994318964588586) (lf 35738222026797) (lf 35738222026797)) (node (lf 778271) (lf 9003074038853966594068) (lf 778271) (lf 778271)) (lf 17249009904)) (node (node (lf 12550627467) (lf 9150503889449974857772) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 1153002877594271752) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 9003074050948594499626) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195205)) (node (node (lf 102815948431499) (lf 102261024358458) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523106831) (lf 1098959680723648524) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192090831) (lf 8707746006181656166450) (lf 132507192090831) (lf 132507192090831)) (lf 112163272884248)) (node (node (lf 31339772796967) (lf 136353267253326) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 1099008059235991564) (lf 974919) (lf 974919)) (lf 8523817079) (lf 786499))))) (node (node (node (node (node (lf 90119) (lf 16644595832) (lf 90119) (lf 90119)) (node (lf 135802102669491) (lf 139652204838996) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827033) (lf 792724803412082702) (lf 1827033) (lf 1827033)) (lf 17114800375)) (node (node (lf 1206988890263601156) (lf 102258474074142) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12685099180) (lf 122608164405308) (lf 12685099180) (lf 12685099180)) (node (lf 1585320401457348696) (lf 6789167522324991524902) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260675)) (node (node (lf 1810621) (lf 139649520484396) (lf 1810621) (lf 1810621)) (node (lf 8486430125394151096454) (lf 6789167505832317108232) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 855781797546934322) (lf 136904835915945) (lf 136904835915945)) (lf 3424585)) (node (node (lf 128654404575370) (lf 8855337977568157040698) (lf 128654404575370) (lf 128654404575370)) (node (lf 100948774286038799349235726) (lf 936839987327189004) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452495) (lf 7010609525898806263864) (lf 140203773452495) (lf 140203773452495)) (lf 139651063988248))) (node (node (node (lf 4630585349) (lf 11274616856) (lf 4630585349) (lf 4630585349)) (node (lf 66524816023607) (lf 116008409006092) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385289) (lf 1153024868229808142) (lf 5973385289) (lf 5973385289)) (lf 141303956300009)) (node (node (lf 1450127) (lf 6442975262) (lf 1450127) (lf 1450127)) (node (lf 69823216705583) (lf 950367285863284792) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925315) (lf 7231970444888118886438) (lf 1925315) (lf 1925315)) (lf 3211535)) (node (node (lf 15302197380) (lf 139646432968750) (lf 15302197380) (lf 15302197380)) (node (lf 128107132035269) (lf 140749300629512) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 140749837828152) (lf 1925227) (lf 1925227)) (lf 3490145)) (node (node (lf 1062952877965025450) (lf 109957605818432) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 62127843434573) (lf 104465416306700) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419363565) (lf 1153052358839484472) (lf 141303419363565) (lf 141303419363565)) (lf 107214866432046))) (node (node (node (lf 11208302727) (lf 918836583665713176) (lf 11208302727) (lf 11208302727)) (node (lf 16644513960) (lf 17181597708) (lf 16644513960) (lf 16644513960)) (node (lf 614427) (lf 8707628896098669903892) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 46730922074131) (lf 11274666024) (lf 46730922074131) (lf 46730922074131)) (node (lf 565315) (lf 1062965524495695952) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 1044931881982558250) (lf 1941733) (lf 1941733)) (lf 3309863)) (node (node (lf 126456052375686) (lf 7379535399074901999670) (lf 126456052375686) (lf 126456052375686)) (node (lf 13758980235) (lf 7231979435594699227144) (lf 13758980235) (lf 13758980235)) (node (lf 13429734148749317144652) (lf 936856486444400708) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375473)) (node (node (lf 1466419) (lf 16107044928) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 855785088431357964) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419314353) (lf 8781713131959281877052) (lf 141303419314353) (lf 141303419314353)) (lf 112163272884288))) (node (node (node (lf 13490004103) (lf 113256140750872) (lf 13490004103) (lf 13490004103)) (node (lf 138001528610995) (lf 140752454991910) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956932425629850) (lf 7231952420594004721684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578824383)) (node (node (lf 10330573028832560988180) (lf 113260972589096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 1062924286097981448) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1153024870108856362) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 15637881001) (lf 112162400469046) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1153052355618258952) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 1099008063262589036) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3408255)) (node (node (lf 3825623061) (lf 116561923440716) (lf 3825623061) (lf 3825623061)) (node (lf 119311307415701) (lf 1044942872669356044) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 1153051260133146692) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163273048140)))) (node (node (node (node (lf 1204357) (lf 102258473943064) (lf 1204357) (lf 1204357)) (node (lf 105015642841239) (lf 136355548954736) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 6789167509130851991566) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 9887797121270128132100) (lf 139646432821278) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35738356244511) (lf 127557510234216) (lf 35738356244511) (lf 35738356244511)) (node (lf 876645) (lf 8781415882289246978086) (lf 876645) (lf 876645)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 100062001020974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 8707628889501600137224) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899593) (lf 1062947380406353970) (lf 136904835899593) (lf 136904835899593)) (lf 3457359)) (node (node (lf 33538124898317) (lf 8855355991966666555450) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967755) (lf 96768432095244) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374734) (lf 1153025970560024632) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 109964249595934))) (node (node (node (lf 10000343173) (lf 376856) (lf 10000343173) (lf 10000343173)) (node (lf 4362543129) (lf 14966718476) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 8560226076996030562318) (lf 6510288921) (lf 6510288921)) (lf 136905641238745)) (node (node (lf 1712265) (lf 112156629106718) (lf 1712265) (lf 1712265)) (node (lf 69823216607263) (lf 950367286131720252) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 8707745999584586399782) (lf 7315726437) (lf 7315726437)) (lf 3424537)) (node (node (lf 88858040197222780681601030) (lf 112156629106734) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595131529) (lf 7231952413996934955016) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1044938479454978108) (lf 16040960235) (lf 16040960235)) (lf 3195235)) (node (node (lf 34637770743823) (lf 112156629106752) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750395977) (lf 129754184122380) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074449) (lf 1153025970828460092) (lf 132507192074449) (lf 132507192074449)) (lf 131954482479150))) (node (node (node (lf 13355835527) (lf 112155286831128) (lf 13355835527) (lf 13355835527)) (node (lf 33539064487979) (lf 950352989795991572) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810635) (lf 828759098391986196) (lf 1810635) (lf 1810635)) (lf 16846250171)) (node (node (lf 14295408787) (lf 7822257249148155150376) (lf 14295408787) (lf 14295408787)) (node (lf 1613893) (lf 1062977070374420584) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6789203553321033809962) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 57727112241161) (lf 9371783759039157452854) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634004080183119200394) (lf 7674728314962298044424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148748914294828) (lf 1098986073030033476) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3252619)) (node (node (lf 3959840787) (lf 112163608428616) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118984) (lf 1062950674377408524) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9445818464107210014896) (lf 1153055657642852412) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 524323))) (node (node (node (lf 13490266249) (lf 16107044888) (lf 13490266249) (lf 13490266249)) (node (lf 9224227824150620029098) (lf 950360687853895722) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 1153024868632461332) (lf 6241820749) (lf 6241820749)) (lf 9445881521099197104318)) (node (node (lf 2080595987) (lf 11275075624) (lf 2080595987) (lf 2080595987)) (node (lf 7822338331541218279556) (lf 792711608869699592) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642281) (lf 1153029268155433002) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 32438747504683) (lf 116560447045686) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132676) (lf 96766955520012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 140753864360052) (lf 69826572574767) (lf 69826572574767)) (lf 107213658325027)) (node (node (lf 7852154901) (lf 139651667968076) (lf 7852154901) (lf 7852154901)) (node (lf 8117540287063797563540) (lf 1044949469739221004) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 1153051260938453072) (lf 136905641320661) (lf 136905641320661)) (lf 1144026468625399884)))) (node (node (node (node (lf 1597575) (lf 116553869934616) (lf 1597575) (lf 1597575)) (node (lf 9076626847213796245654) (lf 950340894362599432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 936845489046421518) (lf 2023647) (lf 2023647)) (lf 9372063017957968363702)) (node (node (lf 43432789794823) (lf 1144014369366392862) (lf 43432789794823) (lf 43432789794823)) (node (lf 69823350956087) (lf 134154580000884) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892581) (lf 882802295128490022) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 352291) (lf 900822184887795758) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 828759097586679816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 846777896827060280) (lf 132506789159081) (lf 132506789159081)) (lf 3375445)) (node (node (lf 1351139265865949196) (lf 12483035194) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8781650092566125297862) (lf 936842186350477324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 1153029269094957112) (lf 62129856946281) (lf 62129856946281)) (lf 136352529055774))) (node (node (node (lf 13221666949) (lf 900819985864507416) (lf 13221666949) (lf 13221666949)) (node (lf 8120639513) (lf 116011227922444) (lf 8120639513) (lf 8120639513)) (node (lf 16711885013) (lf 1153049057485979662) (lf 16711885013) (lf 16711885013)) (lf 141303956054201)) (node (node (lf 1204243) (lf 116554675683358) (lf 1204243) (lf 1204243)) (node (lf 17047216310) (lf 140751649865788) (lf 17047216310) (lf 17047216310)) (node (lf 7315693637) (lf 8781713119864653971494) (lf 7315693637) (lf 7315693637)) (lf 3408159)) (node (node (lf 100616656707719) (lf 14227767342) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560226109437932765320) (lf 8781478916191355863048) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 140750106263612) (lf 16846282987) (lf 16846282987)) (lf 3228009)) (node (node (lf 61026049777679) (lf 954876376337989696) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632502292552) (lf 828760191729549324) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507191877809) (lf 1153029269363392572) (lf 132507191877809) (lf 132507191877809)) (lf 918841538581725238))) (node (node (node (lf 1122313) (lf 136347495432216) (lf 1122313) (lf 1122313)) (node (lf 105016045559987) (lf 1044951121959649300) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056415) (lf 936845489449074708) (lf 2056415) (lf 2056415)) (lf 14093884496544902398014)) (node (node (lf 3691192343) (lf 954855485616947240) (lf 3691192343) (lf 3691192343)) (node (lf 97926090784102505085681668) (lf 140753864646772) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040927463) (lf 1153019372550635562) (lf 16040927463) (lf 16040927463)) (lf 3359023)) (node (node (lf 11342766217) (lf 954863182198341686) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162573) (lf 8707800026287440527368) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 1071971072335528016) (lf 132507057823949) (lf 132507057823949)) (lf 3449251)) (node (node (lf 133602945163411) (lf 116561655005256) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990867) (lf 936852081955274764) (lf 1990867) (lf 1990867)) (node (lf 9445818463007429755056) (lf 8560226103384309628990) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 918844288233209928))) (node (node (node (lf 2885787659) (lf 837761893560287262) (lf 2885787659) (lf 2885787659)) (node (lf 9224227823600260169882) (lf 1044951123436044330) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1153029266679037972) (lf 794719) (lf 794719)) (lf 17249059064)) (node (node (lf 1269899) (lf 11543248940) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 792714907404632072) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 8707908131370195288106) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881)) (node (node (lf 90068884478223274941366282) (lf 136351656640566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464516) (lf 882786895388639244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438094895) (lf 8707709977384637136946) (lf 69826438094895) (lf 69826438094895)) (lf 107214866432024)) (node (node (lf 7852236821) (lf 13825212494) (lf 7852236821) (lf 7852236821)) (node (lf 974937) (lf 1062977062656868364) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 1153055660864077932) (lf 134706416615636) (lf 134706416615636)) (lf 131954482479200)))) (node (node (node (node (lf 873778601320824964) (lf 819747494782369816) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 3825655849) (lf 950357387037261832) (lf 3825655849) (lf 3825655849)) (node (lf 2023575) (lf 1098975075632054286) (lf 2023575) (lf 2023575)) (lf 13872496543862660726840)) (node (node (lf 13892706439) (lf 1144016568389681182) (lf 13892706439) (lf 13892706439)) (node (lf 34638576148527) (lf 950367285460631602) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 1071953479478394918) (lf 1925351) (lf 1925351)) (lf 3195149)) (node (node (lf 15369347205) (lf 1144016568389681198) (lf 15369347205) (lf 15369347205)) (node (lf 99135754527527676485861384) (lf 936845488643768328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 1044936280431722552) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457)) (node (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092016033906830) (lf 140748897206284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171728) (lf 8707908139066776682552) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 918841537642201128))) (node (node (node (lf 2617319431) (lf 1080963973643681816) (lf 2617319431) (lf 2617319431)) (node (lf 136901614297257) (lf 127557509644300) (lf 136901614297257) (lf 136901614297257)) (node (lf 761931) (lf 6567806583544469602324) (lf 761931) (lf 761931)) (lf 9187586568371679461560)) (node (node (lf 12013723795) (lf 16107044894) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028284) (lf 1044957722250641476) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 846773498377895978) (lf 15638241477) (lf 15638241477)) (lf 3522847)) (node (node (lf 100066833784966) (lf 16107044910) (lf 100066833784966) (lf 100066833784966)) (node (lf 1663051) (lf 7674692286165279014920) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1062953977476120638) (lf 15772246187) (lf 15772246187)) (lf 3244397)) (node (node (lf 132503030833321) (lf 13825065024) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448525) (lf 1071954575231434764) (lf 14027448525) (lf 14027448525)) (node (lf 141303419347153) (lf 1153035866433257532) (lf 141303419347153) (lf 141303419347153)) (lf 918841538850160698))) (node (node (node (lf 9740205143286557491204) (lf 109957605818392) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001394393267) (lf 950352991003951142) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728667) (lf 140749300727828) (lf 1728667) (lf 1728667)) (lf 141304358985975)) (node (node (lf 100065692762246) (lf 1144006672785080360) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111747322053) (lf 828737101985054728) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8707691958588081111082) (lf 16577847527) (lf 16577847527)) (lf 3359031)) (node (node (lf 12416589993) (lf 1144014369366474806) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 8707908112678497615880) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1080994218402152652) (lf 1071984266475061352) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3219847)) (node (node (lf 133053122240658) (lf 136352864600136) (lf 133053122240658) (lf 133053122240658)) (node (lf 102762974726248130400632900) (lf 140750105313292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1153035866970128452) (lf 16443662515) (lf 16443662515)) (lf 1080973874818842696))) (node (node (node (lf 13624270987) (lf 11274616862) (lf 13624270987) (lf 13624270987)) (node (lf 4094124077) (lf 140752455024682) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 1153051256911921172) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 1269909) (lf 112161729380396) (lf 1269909) (lf 1269909)) (node (lf 13490512007) (lf 792724803009429512) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205353373736) (lf 1153051258388316202) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227973)) (node (node (lf 129205167038635) (lf 12482773050) (lf 129205167038635) (lf 129205167038635)) (node (lf 61028331806735) (lf 140747420631052) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735783) (lf 1153035865762168882) (lf 140203907735783) (lf 140203907735783)) (lf 13087014936)) (node (node (lf 93696104730989123407855638) (lf 139651802185806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 581655) (lf 140753326931980) (lf 581655) (lf 581655)) (lf 8121147447) (lf 1597536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 17047249022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015777091751) (lf 16107044960) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777863) (lf 7674593210272011567118) (lf 1777863) (lf 1777863)) (lf 16712130791)) (node (node (lf 1207006482449645572) (lf 4295344158) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564735) (lf 116011631509572) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 7231889380094826070054) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3285391)) (node (node (lf 120958896783508) (lf 837769590141796398) (lf 120958896783508) (lf 120958896783508)) (node (lf 1646665) (lf 7231889363602151653384) (lf 1646665) (lf 1646665)) (node (lf 128108608430249) (lf 882803395311206450) (lf 128108608430249) (lf 128108608430249)) (lf 3457353)) (node (node (lf 1053944578930204810) (lf 109963645616186) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100949364644900102929465358) (lf 1062940778772611084) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762366017742) (lf 8707709980683172020280) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 13086605342))) (node (node (node (lf 1409392645) (lf 819749693805658136) (lf 1409392645) (lf 1409392645)) (node (lf 31339772715033) (lf 116009617113100) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 7674701296663068655630) (lf 5973385241) (lf 5973385241)) (lf 141303956283625)) (node (node (lf 1712271) (lf 524318) (lf 1712271) (lf 1712271)) (node (lf 69823216705567) (lf 1044951124375568440) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990851) (lf 8707709970787567370278) (lf 1990851) (lf 1990851)) (lf 3326223)) (node (node (lf 15302230148) (lf 927851479636181038) (lf 15302230148) (lf 15302230148)) (node (lf 114912455598217) (lf 7674647250169005228040) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 855787295105073212) (lf 7449976939) (lf 7449976939)) (lf 3514795)) (node (node (lf 34637770743847) (lf 1080973869248479296) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412361) (lf 107763951239180) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107217) (lf 1153055657374416952) (lf 132507192107217) (lf 132507192107217)) (lf 13086752814))) (node (node (node (lf 13355786375) (lf 954865381221548056) (lf 13355786375) (lf 13355786375)) (node (lf 1531963) (lf 17181696012) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 9002776801278559600660) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 1677893637) (lf 819747495453573160) (lf 1677893637) (lf 1677893637)) (node (lf 1614019) (lf 140751447679056) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1062946280492073002) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 1384489) (lf 7822257256844736544822) (lf 1384489) (lf 1384489)) (node (lf 15772278987) (lf 7674701293364533772296) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 1044942877501489220) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3457393)) (node (node (lf 3959873587) (lf 16643981376) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 882806686598234124) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 9003074060844199149628) (lf 132506789224625) (lf 132506789224625)) (lf 13087014976))) (node (node (node (lf 110512261111943) (lf 13825064984) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015911211163) (lf 116010289283114) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 8707691946493453205524) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 10330573028832560988168) (lf 116559507521576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 1071931485486940168) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 1153025969620500522) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309885)) (node (node (lf 15637749897) (lf 8855364996966898057270) (lf 15637749897) (lf 15637749897)) (node (lf 130306155323589) (lf 96766552817676) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994217999302828) (lf 140753327489132) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3473791)) (node (node (lf 7852204083) (lf 13690994764) (lf 7852204083) (lf 7852204083)) (node (lf 134704738771093) (lf 1062957271447273484) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1153052359644790852) (lf 2007157) (lf 2007157)) (lf 1080976073842098252)))) (node (node (node (node (lf 1597573) (lf 4295213080) (lf 1597573) (lf 1597573)) (node (lf 7010591510958326464662) (lf 139654083887216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023635) (lf 828759097989333006) (lf 2023635) (lf 2023635)) (lf 17114783975)) (node (node (lf 1207006484530044932) (lf 837769590141796382) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 69823350956091) (lf 127558315540584) (lf 69823350956091) (lf 69823350956091)) (node (lf 876647) (lf 1153014974235623462) (lf 876647) (lf 876647)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 12214255662) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 8781415865796572561416) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899561) (lf 1071954579661111346) (lf 136904835899561) (lf 136904835899561)) (lf 3490127)) (node (node (lf 59927477723179) (lf 112162668904506) (lf 59927477723179) (lf 59927477723179)) (node (lf 113813078204559) (lf 801734195516096524) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144046262788341966) (lf 7674728341350577111096) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 112163272884254))) (node (node (node (lf 1122437) (lf 139646432821272) (lf 1122437) (lf 1122437)) (node (lf 8120705081) (lf 116010422517772) (lf 8120705081) (lf 8120705081)) (node (lf 5973286937) (lf 8707800029585975410702) (lf 5973286937) (lf 5973286937)) (lf 136905641238713)) (node (node (lf 14027202697) (lf 13690830878) (lf 14027202697) (lf 14027202697)) (node (lf 140200551866551) (lf 1062965523153518652) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852597349) (lf 1153029267886997542) (lf 7852597349) (lf 7852597349)) (lf 3490073)) (node (node (lf 88859811120685952419553314) (lf 1117004865827602478) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 7674674271766769500168) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846266603) (lf 1062952877964492860) (lf 16846266603) (lf 16846266603)) (lf 3309923)) (node (node (lf 61026049810447) (lf 1117004865827602496) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 130853695766540) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 7674728343549600366652) (lf 132507192074417) (lf 132507192074417)) (lf 136352529055790))) (node (node (node (lf 11208417415) (lf 113254932676632) (lf 11208417415) (lf 11208417415)) (node (lf 34638576115755) (lf 116010289102868) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 846773496901500948) (lf 2056413) (lf 2056413)) (lf 1144052310303654074)) (node (node (lf 14295408773) (lf 102265856147496) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 1099008065611399276) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 8560090984400371990570) (lf 7449944167) (lf 7449944167)) (lf 3309867)) (node (node (lf 57728185999369) (lf 900819985864589366) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 8707745983091911983112) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 140750643134532) (lf 132507057873101) (lf 132507057873101)) (lf 3375481)) (node (node (lf 92487031319406406267060242) (lf 7822347338732888768584) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 696403) (lf 1098979471933243404) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 7674728344649111994430) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 548928))) (node (node (node (lf 900812293645844612) (lf 16643981336) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9224227824150620029082) (lf 950362886877184042) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 9002866873271107174420) (lf 14832804045) (lf 14832804045)) (lf 9445881518900173848766)) (node (node (lf 2080595979) (lf 11543101484) (lf 2080595979) (lf 2080595979)) (node (lf 8412634141899923931268) (lf 6789041405042750504968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 8560226092389193351210) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 25841543503883) (lf 12214599734) (lf 25841543503883) (lf 25841543503883)) (node (lf 990906280989769924) (lf 801722100888010764) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856700463) (lf 7231952437086679138354) (lf 62129856700463) (lf 62129856700463)) (lf 13086605347)) (node (node (lf 4094107669) (lf 8855392031758801862734) (lf 4094107669) (lf 4094107669)) (node (lf 9003002018649834406036) (lf 1062963868517138444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 1153055658985029712) (lf 136905641205973) (lf 136905641205973)) (lf 13826023502)))) (node (node (node (node (lf 1204363) (lf 6442696728) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651826838) (lf 950352988990685192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 1044931880103510030) (lf 1826967) (lf 1826967)) (lf 2039929)) (node (node (lf 43433863667727) (lf 102258876825630) (lf 43433863667727) (lf 43433863667727)) (node (lf 35738356146207) (lf 17181597872) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925349) (lf 936845490657034278) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 417827) (lf 927843783054671918) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 846773496096194568) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835670185) (lf 855785096081817656) (lf 136904835670185) (lf 136904835670185)) (lf 3391829)) (node (node (lf 11879686315) (lf 131953878499386) (lf 11879686315) (lf 11879686315)) (node (lf 8191291231262545068174) (lf 1044928579017981964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 8560226100085774745656) (lf 62129856946257) (lf 62129856946257)) (lf 1597470))) (node (node (node (lf 1613957) (lf 918834384642424856) (lf 1613957) (lf 1613957)) (node (lf 35737953443865) (lf 122608297689100) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885001) (lf 6936723450620822208532) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812360920)) (node (node (lf 3422724115) (lf 14227767326) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047702584) (lf 140752455172156) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852564549) (lf 1153051258119880742) (lf 7852564549) (lf 7852564549)) (lf 3440927)) (node (node (lf 127005875314855) (lf 136347495694382) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 9002839845076273135624) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 882809992380973118) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 61027123585039) (lf 113256140750912) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396716465226540220488) (lf 882803388063301644) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419347177) (lf 8560226102284798001212) (lf 141303419347177) (lf 141303419347177)) (lf 13087719478))) (node (node (node (lf 40133852209159) (lf 524312) (lf 40133852209159) (lf 40133852209159)) (node (lf 105016045559979) (lf 1062965520469164052) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826971) (lf 1044931880506163220) (lf 1826971) (lf 1826971)) (lf 14093884496544365527102)) (node (node (lf 3691241495) (lf 92365419708456) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 666607512983797768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 6936804527508742930474) (lf 16577798375) (lf 16577798375)) (lf 3227955)) (node (node (lf 15637749927) (lf 1080963973643763766) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 8781587002582412951560) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1098992670099800144) (lf 132507057823917) (lf 132507057823917)) (lf 3506553)) (node (node (lf 133603213598867) (lf 1117002666804510792) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728659) (lf 1044938474622779404) (lf 1728659) (lf 1728659)) (node (lf 1990771) (lf 8707800055974254477374) (lf 1990771) (lf 1990771)) (lf 927851487487967304))) (node (node (node (lf 2885804043) (lf 92363272028190) (lf 2885804043) (lf 2885804043)) (node (lf 1548349) (lf 1044957720505810986) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1153035863748902932) (lf 778319) (lf 778319)) (lf 17249059056)) (node (node (lf 1532059) (lf 7527172396562072010796) (lf 1532059) (lf 1532059)) (node (lf 5302198343) (lf 7674512142180183867400) (lf 5302198343) (lf 5302198343)) (node (lf 108807456308923179341512744) (lf 9003056036550084984874) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 90068884532266470469812234) (lf 139650191573046) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062970472298815684) (lf 1044916484389896204) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 110620845065368920025317422) (lf 1153024870645727282) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 13086752792)) (node (node (lf 1387172460931514418) (lf 1144027563506270286) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 729111) (lf 1099005860212703244) (lf 729111) (lf 729111)) (lf 136355885383892) (lf 136352529055840)))) (node (node (node (node (lf 1089541) (lf 92363272028184) (lf 1089541) (lf 1089541)) (node (lf 3825655833) (lf 950360685572194312) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002143725928598) (lf 140749300678670) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496542763149099064)) (node (node (lf 113259295359110) (lf 112155286831134) (lf 113259295359110) (lf 113259295359110)) (node (lf 34638576148511) (lf 1044951123972915250) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 1098975077242667046) (lf 1990887) (lf 1990887)) (lf 3244301)) (node (node (lf 11544100996) (lf 112155286831150) (lf 11544100996) (lf 11544100996)) (node (lf 114912455614661) (lf 1044931879700856840) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 1062950678941237304) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225)) (node (node (lf 12685025453) (lf 918844280247222336) (lf 12685025453) (lf 12685025453)) (node (lf 1712209) (lf 97868346441740) (lf 1712209) (lf 1712209)) (node (lf 1657386792662138960) (lf 1153049060304551992) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 13087604776))) (node (node (node (lf 2617368583) (lf 1116992771199516696) (lf 2617368583) (lf 2617368583)) (node (lf 12416630952) (lf 127558314950668) (lf 12416630952) (lf 12416630952)) (node (lf 1007709) (lf 6789167512429386874900) (lf 1007709) (lf 1007709)) (lf 9445854497302006923448)) (node (node (lf 12013756563) (lf 16643981342) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028280) (lf 1062965523690389572) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908965) (lf 855780697632653354) (lf 1908965) (lf 1908965)) (lf 3162407)) (node (node (lf 126456052383911) (lf 16643981358) (lf 126456052383911) (lf 126456052383911)) (node (lf 5302231115) (lf 8560136001704948105224) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1071961176730878014) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309933)) (node (node (lf 16174686381) (lf 116554675683392) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595529) (lf 1098976173398310924) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347121) (lf 8707908141265799938108) (lf 141303419347121) (lf 141303419347121)) (lf 1080971125435793466))) (node (node (node (lf 9740205152082650513412) (lf 13422362648) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916399583387) (lf 950362886608748582) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 8707664924895688933396) (lf 2056395) (lf 2056395)) (lf 141304358985967)) (node (node (lf 31337759285257) (lf 7527172394363048755240) (lf 31337759285257) (lf 31337759285257)) (node (lf 125907840344261) (lf 882780298318807048) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 9002839863767970807850) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 11879653513) (lf 7527172402059630149686) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082885) (lf 8781713103371979554824) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152620) (lf 1099005864239333480) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3416479)) (node (node (lf 133053390676114) (lf 139651399532616) (lf 133053390676114) (lf 133053390676114)) (node (lf 102762089264516544363790356) (lf 936853181466918924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 8707908145663846449220) (lf 16846348531) (lf 16846348531)) (lf 13423370312))) (node (node (node (lf 11476885643) (lf 1144006672784883742) (lf 11476885643) (lf 11476885643)) (node (lf 4362575917) (lf 116010423550002) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 1153055654958497812) (lf 2089183) (lf 2089183)) (lf 3187075)) (node (node (lf 1548443) (lf 113261241024556) (lf 1548443) (lf 1548443)) (node (lf 15503843527) (lf 7674593206973476683784) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803303) (lf 1153055656434892842) (lf 136905372803303) (lf 136905372803303)) (lf 3293509)) (node (node (lf 129204227498123) (lf 1144016568389730362) (lf 129204227498123) (lf 129204227498123)) (node (lf 61028197556239) (lf 96768163627020) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058063) (lf 9003074055346641010738) (lf 132507192058063) (lf 132507192058063)) (lf 131954482479128)) (node (node (lf 105015777091763) (lf 14227865684) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 1099009158747635724) (lf 974871) (lf 974871)) (lf 8523800691) (lf 139651063988320))))) (node (node (node (node (node (lf 1106053) (lf 92361661333528) (lf 1106053) (lf 1106053)) (node (lf 105015777091735) (lf 16643981408) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023641) (lf 8707610878401625505806) (lf 2023641) (lf 2023641)) (lf 16712130743)) (node (node (lf 9887797121270128132100) (lf 6442827806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 35738356244535) (lf 116012436815952) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 7674611237864660615206) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293443)) (node (node (lf 10551960965571011592206) (lf 100059853537326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874311) (lf 7674611221371986198536) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 936846590839750706) (lf 136905372803301) (lf 136905372803301)) (lf 3391821)) (node (node (lf 128655344099466) (lf 9371846811632964010042) (lf 128655344099466) (lf 128655344099466)) (node (lf 100949364644900102929432590) (lf 1098969576328445964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788374758) (lf 1153024871048380472) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 107214866432030))) (node (node (node (lf 4630618117) (lf 11543085080) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136281) (lf 116009885581324) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 8707718964792682594318) (lf 6510288969) (lf 6510288969)) (lf 141303956283609)) (node (node (lf 14027202703) (lf 139646432968734) (lf 14027202703) (lf 14027202703)) (node (lf 34638307647519) (lf 1062965522885083192) (lf 34638307647519) (lf 34638307647519)) (node (lf 1089999768121016514) (lf 9002857875967457067046) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375385)) (node (node (lf 1368103) (lf 109957605818414) (lf 1368103) (lf 1368103)) (node (lf 128107668906181) (lf 8707664918298619166728) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 882808892869345340) (lf 7315742763) (lf 7315742763)) (lf 3539297)) (node (node (lf 25841409253391) (lf 13422362688) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 114361021104140) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107185) (lf 8707718990081450033212) (lf 132507192107185) (lf 132507192107185)) (lf 109964249595950))) (node (node (node (lf 10134610055) (lf 12482723864) (lf 10134610055) (lf 10134610055)) (node (lf 34638710399027) (lf 122607358820366) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827037) (lf 1153014973027663892) (lf 1827037) (lf 1827037)) (lf 17114816699)) (node (node (lf 46730922074117) (lf 9150404808059149271080) (lf 46730922074117) (lf 46730922074117)) (node (lf 1630403) (lf 140752455336016) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 1098975077511102506) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 31338833174537) (lf 8855274924974350483510) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 8560145008904202862600) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749316948012) (lf 1062957276011003972) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3482023)) (node (node (lf 3691405331) (lf 17046683712) (lf 3691405331) (lf 3691405331)) (node (lf 16174948557) (lf 936849882931986444) (lf 16174948557) (lf 16174948557)) (node (lf 141303419117745) (lf 1153051259596275772) (lf 141303419117745) (lf 141303419117745)) (lf 131954482479168))) (node (node (node (lf 11342520453) (lf 14227767320) (lf 11342520453) (lf 11342520453)) (node (lf 138001528610987) (lf 122607359049770) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510321749) (lf 1153022669609173012) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)) (node (node (lf 10330573028832560971784) (lf 9371900844932887904296) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125907840311429) (lf 1098953083653816328) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 7674728333653995716650) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 8560118009301034123400) (lf 113261912113206) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960662733) (lf 855761998686830604) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 1099009162774216814) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 4094058517) (lf 131955086458956) (lf 4094058517) (lf 4094058517)) (node (lf 134704470204565) (lf 1098986069003108364) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131123) (lf 8707908152260916215888) (lf 8121131123) (lf 8121131123)) (lf 1117004870861127756)))) (node (node (node (node (lf 1138823) (lf 109955994861592) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925158) (lf 116007603634184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728663) (lf 846773496498847758) (lf 1728663) (lf 1728663)) (lf 17114783927)) (node (node (lf 1171471) (lf 100059853537310) (lf 1171471) (lf 1171471)) (node (lf 35738356211759) (lf 129756533489772) (lf 35738356211759) (lf 35738356211759)) (node (lf 942187) (lf 828759099599945766) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 86441664369572064459407374) (lf 1144014369366392878) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 1153014972222357512) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803273) (lf 1098976177425383474) (lf 136905372803273) (lf 136905372803273)) (lf 3211601)) (node (node (lf 59926403964941) (lf 8855364999165921312826) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532717199) (lf 828755793682972684) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144045712696983758) (lf 8707746009480191049784) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 13087014942))) (node (node (node (lf 13221568645) (lf 837769590141796376) (lf 13221568645) (lf 13221568645)) (node (lf 3825541145) (lf 116010825220108) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 8781587005880947834894) (lf 8120901657) (lf 8120901657)) (lf 141303956185305)) (node (node (lf 1712305) (lf 113256140750878) (lf 1712305) (lf 1712305)) (node (lf 12819316918) (lf 1062972120223285308) (lf 12819316918) (lf 12819316918)) (node (lf 7047258181) (lf 8707800042780114944038) (lf 7047258181) (lf 7047258181)) (lf 3522841)) (node (node (lf 88859811084653856798556166) (lf 13690830894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 8560117987306438590472) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726091) (lf 1071960077219250236) (lf 15906726091) (lf 15906726091)) (lf 3178857)) (node (node (lf 34637770711055) (lf 13690830912) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 134152230699020) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 8560172059089269456956) (lf 141303419363537) (lf 141303419363537)) (lf 1597486))) (node (node (node (lf 13356032135) (lf 116553870213144) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 950360686377500692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810587) (lf 855780696156258324) (lf 1810587) (lf 1810587)) (lf 2089087)) (node (node (lf 116558232961156) (lf 918826688061112360) (lf 116558232961156) (lf 116558232961156)) (node (lf 55530505183301) (lf 140753327775852) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 8707664936990316838954) (lf 7047274535) (lf 7047274535)) (lf 3326251)) (node (node (lf 11879653543) (lf 918834384642506806) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162629) (lf 1153029265873731592) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1044949474571255888) (lf 132507057873069) (lf 132507057873069)) (lf 3408249)) (node (node (lf 102816619585683) (lf 113263120072776) (lf 102816619585683) (lf 102816619585683)) (node (lf 1745107) (lf 140749836845068) (lf 1745107) (lf 1745107)) (node (lf 9445818464107209818288) (lf 8560172060188781084734) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1597504))) (node (node (node (lf 1138699) (lf 1144050653250650136) (lf 1138699) (lf 1138699)) (node (lf 9224227824150619963546) (lf 950367284923760682) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810645) (lf 1153025968144105492) (lf 1810645) (lf 1810645)) (lf 9408965512754617893054)) (node (node (lf 3959676955) (lf 100067101294636) (lf 3959676955) (lf 3959676955)) (node (lf 8412670170696942895236) (lf 7674485120582419595272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500509225) (lf 8707800044979138199594) (lf 66527500509225) (lf 66527500509225)) (lf 3473729)) (node (node (lf 58827026571307) (lf 131953610063926) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062963875027697860) (lf 828743699054886924) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438324303) (lf 8707691962986127622194) (lf 69826438324303) (lf 69826438324303)) (lf 13086474264)) (node (node (lf 7852236857) (lf 116562057658446) (lf 7852236857) (lf 7852236857)) (node (lf 9003002017000365523092) (lf 1098992666072973324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136355885498596) (lf 1153051262549065832) (lf 136355885498596) (lf 136355885498596)) (lf 116561319559252)))) (node (node (node (node (lf 1597579) (lf 136347495153688) (lf 1597579) (lf 1597579)) (node (lf 1515577) (lf 116010289004552) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 1062946278613024782) (lf 2023623) (lf 2023623)) (lf 66528306077753)) (node (node (lf 9961593105863866925062) (lf 954865381221548062) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 69823350956079) (lf 17181696176) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990885) (lf 1044931881714122790) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 11611218053) (lf 954865381221548078) (lf 11611218053) (lf 11611218053)) (node (lf 99135754491495030974873608) (lf 855780695350951944) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 9150666052579048063176) (lf 882806693846089784) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359063)) (node (node (lf 130304007577771) (lf 9372026955618059157562) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125297806) (lf 1062942977795899404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 8707800052675719594040) (lf 62129856913489) (lf 62129856913489)) (lf 139651063988254))) (node (node (node (lf 1105927) (lf 954863182198259736) (lf 1105927) (lf 1105927)) (node (lf 66524816023577) (lf 116011630624780) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006204616) (lf 1153012774004375572) (lf 136354006204616) (lf 136354006204616)) (lf 9445854497302812360888)) (node (node (lf 10134659219) (lf 786462) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702584) (lf 140752455188542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906709733) (lf 801737502104109098) (lf 15906709733) (lf 15906709733)) (lf 3473695)) (node (node (lf 127004935774343) (lf 786478) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 1153022668803866632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 936853187909517374) (lf 16040943787) (lf 16040943787)) (lf 3342697)) (node (node (lf 11142328850567594852390) (lf 1080977167783411776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912858317001) (lf 1044932977064558604) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856721) (lf 8707800054874742849596) (lf 132507057856721) (lf 132507057856721)) (lf 107214866481210))) (node (node (node (lf 40133852209157) (lf 918844280247222296) (lf 40133852209157) (lf 40133852209157)) (node (lf 103916399648939) (lf 140751649538068) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 1062946279015677972) (lf 1728715) (lf 1728715)) (lf 14093884494345342271550)) (node (node (lf 12282159251) (lf 1116985074618204200) (lf 12282159251) (lf 12282159251)) (node (lf 97926681115941660810297348) (lf 96766150148104) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 7231952432688632627242) (lf 15638257863) (lf 15638257863)) (lf 3277107)) (node (node (lf 97318121824393) (lf 1116992771199598646) (lf 97318121824393) (lf 97318121824393)) (node (lf 59929625468941) (lf 9002947931467330224136) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057627309) (lf 140751448440912) (lf 132507057627309) (lf 132507057627309)) (lf 3539321)) (node (node (lf 102266796662930) (lf 13422559304) (lf 102266796662930) (lf 102266796662930)) (node (lf 1744981) (lf 1062952873400696844) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1153035866567475262) (lf 16577896691) (lf 16577896691)) (lf 954873085252239432))) (node (node (node (lf 10403045515) (lf 954855485616750622) (lf 10403045515) (lf 10403045515)) (node (lf 4362575931) (lf 1062965521945559082) (lf 4362575931) (lf 4362575931)) (node (lf 1040479) (lf 1153049057888632852) (lf 1040479) (lf 1040479)) (lf 141304291852528)) (node (node (lf 12550627475) (lf 109962706092076) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 8707529810309797806088) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 1153049059365027882) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 90068884532267569981440010) (lf 954865381221597242) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1062930883167813644) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 1153025970157371442) (lf 140203907735787) (lf 140203907735787)) (lf 109964249595928)) (node (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 778263) (lf 1071986461069115404) (lf 778263) (lf 778263)) (lf 2023543) (lf 786467)))) (node (node (node (node (lf 872488965) (lf 954855485616750616) (lf 872488965) (lf 872488965)) (node (lf 8120639543) (lf 1062965519663857672) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 7231952417295469838350) (lf 1777753) (lf 1777753)) (lf 141303956300021)) (node (node (lf 1171593) (lf 113254932676638) (lf 1171593) (lf 1171593)) (node (lf 69823216705591) (lf 1062965522482430002) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 140749300875302) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 15302230184) (lf 6442975278) (lf 15302230184) (lf 15302230184)) (node (lf 128106595147973) (lf 1062946278210371592) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579047833768) (lf 1071957878195994680) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993)) (node (node (lf 15906250925) (lf 927851479636181056) (lf 15906250925) (lf 15906250925)) (node (lf 44535523156041) (lf 101166881374220) (lf 44535523156041) (lf 44535523156041)) (node (lf 1657386792527921232) (lf 9003074058645175894072) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 1144021519011135528))) (node (node (node (lf 9597689991) (lf 12214255640) (lf 9597689991) (lf 9597689991)) (node (lf 16644513974) (lf 129756532932620) (lf 16644513974) (lf 16644513974)) (node (lf 761883) (lf 7231889370199221420052) (lf 761883) (lf 761883)) (lf 9445854496202495295672)) (node (node (lf 7748434236364146507923) (lf 17046683678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223011896) (lf 1098994320709419076) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 882802295396925482) (lf 16443613413) (lf 16443613413)) (lf 3211559)) (node (node (lf 126455112851590) (lf 17046683694) (lf 126455112851590) (lf 126455112851590)) (node (lf 13893214411) (lf 8707709954294892953608) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1098982774495150142) (lf 1941613) (lf 1941613)) (lf 3342701)) (node (node (lf 16174686377) (lf 14227767360) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 140749434142732) (lf 14027448521) (lf 14027448521)) (node (lf 132507057660081) (lf 8781695117560772362300) (lf 132507057660081) (lf 132507057660081)) (lf 1116999922454822970))) (node (node (node (lf 79791760605869319544422404) (lf 13690830872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 138001394393259) (lf 950367284655325222) (lf 138001394393259) (lf 138001394393259)) (node (lf 1663131) (lf 1153019371074240532) (lf 1663131) (lf 1663131)) (lf 141304358985919)) (node (node (lf 10330428896601853558792) (lf 7600959370658021179432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 112713432342661) (lf 936823494652559368) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 7674692304856976687146) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 15637815465) (lf 8855337975369133785142) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323595) (lf 9003074032256896827400) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 140753059053672) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359103)) (node (node (lf 1089973376620322962) (lf 9150512914241415659596) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 102762974726248130400632852) (lf 140750239547404) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8781713136357328388164) (lf 16577880243) (lf 16577880243)) (lf 1144024269602144328))) (node (node (node (lf 13624500363) (lf 11543085086) (lf 13624500363) (lf 13624500363)) (node (lf 1423172670715281452) (lf 116010826203192) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 12986944728738600517712) (lf 792727004045983782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227907)) (node (node (lf 1548437) (lf 116559775957036) (lf 1548437) (lf 1548437)) (node (lf 13893165191) (lf 1153012773199069192) (lf 13893165191) (lf 13893165191)) (node (lf 132506789404841) (lf 828760199782662194) (lf 132506789404841) (lf 132506789404841)) (lf 3342661)) (node (node (lf 102266125508746) (lf 7527172404258653405242) (lf 102266125508746) (lf 102266125508746)) (node (lf 61028197523471) (lf 801731996492808204) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 1153051258925187122) (lf 140203907735759) (lf 140203907735759)) (lf 136352529055768)) (node (node (lf 101717107957927) (lf 131955623329876) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 140753863868428) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523800631) (lf 16107724912))))))
set_option maxRecDepth 524288 in
private def p24997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7e23b875e9d7f120c38d87610ebf1ac43af8ebe9d8310941e68ec09dbb37f415c8edb8e463b6639286f09daf1d843af4ed588ee17fc14986529da703940f680e09da311dc2ff82a90ca53b3e21584829d9b194c765c75f0ec21ba415c4715884a0f3423387149d9313ec1ef4ec388f20a2c07781088e2b032476147018e2a1d743804ec7838a093a762c3cd08423b0e1ef84fb1bf93b061ef80e30d531c543ae86a89d7f04241fe865289fb180c23e84fd094e19142bb86669d7b0f3c2f68533094d3aee39286b89d731c8c39287549d6f0ae475ac6b10ec21ba2759c4330c713ac6218846f07d53abe23682db07d51af611b842f01c9138e02e86bd0eb21a3a270c4e309c21072756c6470c1e19a2713c4e31c4d3aae25080bd03b91ab63aa87250d593a062628e8080fb01f42314ea9886a1072753c4a10ab93a9629481ad00ea05ca751c4d902b2390a750c04708393a7e26985869d3b01d40d3817283bf08240ef4e9b8c0e10d428a863a9d33013c09f4e9780f2060a16cc2c306aa0b6234fc6cd0e321a7c0414e958bb6076a37ec7190df93a4e24b81da9d23149c2a44e8f89aa129a746c2fb00353a2e16183d905ad3a2600881da83bf126c25081430022077a743c07101053a162c8855a9d0710c420e4e8187ce17d2713c04f028118fe0198e268c6f18dc203863e8e671d2c3994e7f8a56157207bc0f901ee006a34dc75b0d3539f63b0874c9cf71b2c3408e329cf312842c3467b8cf6001273bc4c30ab939d616184b507b20b621b4c36906c2118a357c0e50d1b1a343574e7388ba0dc2738c4bd024539be261812285e30b141784e43809204fa71ec4c7023d1cfe34c80828d131a2439f4e358eb21af25abc07306aa38d40ba4b55806a132409146c189a6189428c46818d021b02096c12d16352d160188b25898e04921c8c2c700960e4426e830295fb156c57ac52d0a5e118a09cc4a7003604e4253801b0c2223e606c82148daf131c2ed81250016076a33ec5db0bdd05de31285ee825b19f47218b2d11f22bd40f18e3d03da07c45aa8b25160e2cec5ab8145029e057c2ed8113098e2bf45a88125099e002c72481db15be091412981f7168a1b5c09681771c971afc364c75b0d91391e0a78e470242124c24a8e4a9c8f001c004813f0936060a5aac67d1c822d2c08f8e4702392bbe298818282ef01cc0bb85230a52149c5aa8b530b4e157236bc1a515de2c1a342c6850dad39b607a826c95df06c40d78aee9cd71b1c34c4e69858a00d426482ec9ccf0b1401a84c905dd399629881849cc712f408f46c78eb21b1a47cc67d006223e45a98e5d8986049247ccadf0cfa23e471e8b069c9704fc007818291f3063c29f80310cfa390c5968125023a125c25e84c9098e053c5a88b4b16ae0d5430b81ef16760dbc47c81e5164a02e46fa81dd0c0e094c31d8375881208521b7c37508960dba33ec19f033a06545a98b3b15be2c1c725867d16961324091815b165a397457a8e631cca397c7304e6587ce07bc5ab4e61858a39841784e63817207845924e61803611c41a183709cbf00440674e5d965a07b459d4e5b9c46041272cc5491caf022c72ac73d1ca71c6434f4e518862393e23783ec9c9b1a7437dc74b0df519f656f8027033e2d4c1aa84b30586067459d8195160e392c0398527022606240dc8123092e131c5ab85490e721cec33e86810d8e1bec0ba82d9048a092c1ec8b251c762bd2725c0730a4e044c0c4800b003a00d40188b4b15ea0b0c259835501161a6434e867d0d021b1c37d817505b2091412583d9164a2d5c724c5db03b9390e0ad8e411696390c08f8e4780622bd456f801d00120b0c24a84a90986131c5a98b5706aa0f6416c86fb0d021a740c18b071c8b01cc0c7808a9c87056c08e4e41806a13240904e3f8a7601fc0c24e3d9c7a2bd471f8b2d02b6047c08e8495098e00245ab818503d607cc5928257167538fe0f681e303e22cec5928b5704ae131c2ed81dd0016049271ec031023a04940ad8497098e2cb45ab81ef03ca2cec59282571c7702e40ee4aef95de2d5471cc0791c6f14dc0c14e358a8a1b1c3ac87388acb094c0eb81d90016125c09245618ac212542b24e33822600f40d3812e9c631d843584e2f81e203d40ee4e2d8076133c0974e1f81e61c1603f84628a431d1c382451f8a42124c28f432788f6387a18fc327063e107251ac5370b1128ce5198a35083938ae68d85991a39161629985848c27107423185dd094e19143094e2984e20ce63258649094d0cce19c84050665389e16283e7098a0bc2712c4c9024914ce29a853308c5388e07880f3003513ee38e84f98eba1c52244c4fb091213e2386c47d083a196c231468b8d161c321fbc3fd07ee194a710c47b05ee0cfc1db83949c3f0bdc1cc4e1d8c8e19aa70dc33f06d538663238e178bc2077270acafb1626052458e458d8a6e061a2c5c58d0936162a709c6b10ec21a9a708c60f0561383e3298e0d8d721c943b3470f82fe060c07a85390a76118a12ec25d00fa0612135c6f90eb61c3a134c26b08c209a2705c0090305382626685290ae9381e1168277057138160e281fa9c0710bc11386189c030a446fd4dff8b2e16546de4dfd88e610842338482907b20f4115821d12ad20f64298219107937ee06a81089bf310ac23f4df7806204926fac0b903b5) (q (ReplayFast.packedGroup 6 0xdc27c8c6010bc53e3e22f83709d3b0bd474e4f8d88ce10841d582cd1e913e2e04d801a9f1300cc1774f8785de13041b84e1b8772386a7c2c2ad0cdd3e0e33886030c793e0630186669eff07442f1450d8a1a129a7bec4c905e13dee38587209ef30e8474e4f77853a03bc7a04f758ad20e1c1c283fb0886041a702c29d1c093dce26985888e9f1d3c1e64f718bc237d2771c31b06320f647714f6f859603041f54f6d87f603927b5c45d06e53da609a861109c93d9e303863c9ecb145428682ec9e7703bc79d4f638c8e19a27b0c6690cce0a142b3810d070a3d7e38586b69ebb08cc07183fd0c313d6e20b863c9eb30d04253465181ce3b5c1c084410ca137ee22284768deb38c476b86f51bf53d5e1a2857907253d562fc8476871f14cc1c7834a9ea70bdc1ca4f5186860db27a7c2f507051a0e27986830e613d3625f855c8ea303643a84f4b9d76043227dc4fb07b53cd603584350a2a3cd27a4c3dd09f21c7424046ab88d60b3435583dc8d171a2c3a44f4788560f7a7a2c33f072517d62b683868be317d424b85f09e77190414e8e0e9e6f0cf41c14f29890213ec1e64f058a66162275ec6870e5523e609988f88c3b1ca475e861d059617941f74ef981a23cea712c0351c493ae675c83de8c3b13a430e4ec59c621c6c1ef4ebd8e061ca4274831307f2186a74ec33d070139862f483cc8d531aa41ee4e2d86be118a5abc4bb05d11d8633f869c8ebb181c31d475b844a3ca23acc0d9008b011420e475385c63bb23a8c0d700351d2e0198e608e8f17ac75e447588ea3cda3a0c4b316ad11ce2398ef88d6311cc35844fd8ce213f239bc4671d891cb623d8f048ca7044474e42d989660b62243c14b1c59042e23c810a8257044409543df88e6121a0e6c115039904be088812e82e7044c0b94171822605c20bac11302e90b5616182d485af0b0c16b42d385860b4a1c1c47507050f361e683de87b70f341ed448588e6121223bc4770ca5043e23c810e820f11e4083410d88f2043232ac4770ca9194623b86508cb311dc32c438988ea0e221c3c475070d0e0623a8380870b11d41c2467f8e9619fa349c74b0d251a0e3ad86828df31d6c37c46d18e8e1b42394c7530ea11c1e3ae87068db31d7436c46df8ec21b7a369c7610da51b9e37387408e331b9c39b47118dce1c4237fc6e70dfd1a5638c869489231d64248467b8eb219ea248c72909211cae39684908d071cac24840058d06001233fc67f00093c5e2fc864101de3c5a7a1c4cf02630444098447f88e611fa0bbc4b902ed3d0606a810988f2042279fc42b090311cc24043e9886211b41f4465788ee195a701c5fb1c05380623c8e009d630f3c7584e75805239d2752c1131d493a6e11d8e9a9e7b137c51a4e1d88fa3872174c2c505d10bbe16282ee8bc70f4c2f140bf87aa02fa1f7c3cf07dd0fae1e783ea86970b241a542eb858a0baa176c2c505d90e5623d839486070b1c181439788f60e5a1c9c47b07250e6623d8398873711ec1cd466f88fa19ba333c47d0ccd19ae23e866a8cd311f4334466d88fa19b2723c1951c8d3cee06480e29e730b3418a4f37820e110c1c14f3585ee0efc19b4f2981a637e6215847301ca3bfc6fc4ecf867e0dc2357c6af0e4d3b060648ec08e4b1b84359472387b22a4a380c4bd0a351aae380831289df11cc76787230e3e1c943a987550d5608e6217823900b213bc794448388e6120a799c47901a20422793c3a51e4d1c0e3a987029e633bfc06f4f2f885a0392796c6ab0ea61bb415c4f299e52039236ac74b0da93afe75f8f2b87ea0fcc70743dd879a0f72790cf21057d3b062f48ec09d9311e47644f2987fa186a793c2f506313c9630186389e470b341894687800a1c643434f0388f23c0a756c0d101c537ee23c82a91bf51c2623e8eac81cf1d8438440df81ce0fd406f4ed98c6a3b6427e4f2181c63bf437643e9879e0fa2757c3cf1d5d3c7e39386f3057d1d163a387449e3b0a5c15e4e15992e053470a4327877a0c9a75bc4791d6d3c6e14580d11e330ae475a8ec29e2f0a94707c4771c1d083e217820e8e9f1d3c30c4ecd88ee3b3278ac419082e0842356c33f08c5083e07186ad0c310836106841b041d383e70781089d5b0ab47564ec982123ad415e474f89f21d3a728c3cf1ca11b863ae86e08e2f1c5c0fd46db8ec21b6a73ec3cd08ce37f42f48ec88e2f39f436d43ff8ec21c5c1ff4f138c1218342534f119db60af2727c3cf1c9d1bd62228ed08de71bd43794f0f8eca1c2e3a3870a9c0b17ec10f8e049e1b13a430d447f884e0ec423f4f0b87a6118a784c4d90a353c1e1ea83cf019d3c161e083989dc70fec07046b18dd21bc43b087250d621c8c77181089e073b3c068872702121aee37a86ba9e03038c77fc71f1dfb1d4c3554efb8c0a1804253475f8ec21d7a75bceb702113be637486f10ec21c943588723021210fc2414ed583d21d8436d81fa9d970a4c7658ed49def034c14e8ef69dbf3b7c3584ef7885611cc0778e1302113bd63228643094d3b661e986430bc51ae635c8ed905750fb61e7846d07d93bce1e783ec87d30b6c1f44ef188e20eec19f836c9ddf12dc2ae4eed879e0fa2775c7250e453ba605c81d69c27384c0714ee781a23b0a772c647050513f628384fc9dc70fd42414ee18aee15ec2534ebf88ee3afa76fc7610e35) (ReplayFast.packedGroup 6 0x3b4614c8eb7088a3b32709c0d301c6384c35384451dae3b4287fc2791e3543ee11b86e921f60ae2760c46b1d8143f606580cd003543ee11b842f0e9a1a9c30c81f3216d43e614c90f79eaa111479950f59c623b5c08584451ea943ce2a08994a1e30d546a1450989fe142477a50ef8bd226fa876c2c707a21072875c5410b352f3e6c98da106aa2f3a874cbaf07b22daa873cd47031e32fa872c40d07a607741094d319a4e34c41ec8c4ca1170a2c84550e3866e0cc425d82f0a1c333c46bd824b1b75437e3ca801a9ea70efc7a950dd8c1e18240ed474f885e03243a74fe188d63f82845c287051a224a1c7c44b071d1aae21186aa8abf14c42af429f85260a7a83cc2ab211525f64be90788d8312e43604f2988ce3ca2829c53120a53e4e2388f92a163131485850db80823fc2817c02d205d431603c817e9e9311c47a842d9804e0b622efc5df094212742c485e10cdd1d8e21084671e911b8e12786e30dc23aec3b190c4a01b0e641cb82ff201919ae23f83b10e421d142cf460d8c1a182477a8ee10cd53a0e1e78e82a1b30e9417a8380a1af0f3c2378463071f01ec1c750d5867a4132869c39b07951e863d087e90a821ffa868c2c5059211c41e3836ca19f10cc7ed50cd88e20b141648372a1970f141b650c98b0e0e6a863c15d0241431607790c3854a430623b87e187fa0422132c26508c51f563f083a107561f523f0c7e1074a1f4a85fc3c105920b1c7de4fcf858a0b1c7e750bd886642ee23783eaa17310cc1f5455f832e157a85bc237202942d604c8347072942ce3388f80a1630f9c177450d8a061432781c43d088a3c0a857c3651cd142b60038009013942ae3d784a69f5713640a784bd1f5542960bf818100124292854c5e3094d14f629e84a6890f04442434f0d8bfe3c32853c4730579429624a8120a1473c7c6fe50a189b204f284fc0ef1e6542762888674a13712f40b29099805a048284bc49b0abd41d683a88a6a12b0a944a0414180860502849c52702e525f6836897d05560a8c44a497d88fa229c150897ca12315a449849f78ae627da844c4df02791b9672986e4a0db41b4844508f855625f2846c5250a89422e14c82a9120d422623e908912360a64441508988fa0a2c146888a9c130dec704507b89b241ea843c04302754216021908389b204fa79dc5ff1e75420618283caa0ff109c4d0507d85320a4c146888ca0f704fc00984a691b70a9446d487d851a21f214fc2a9053e225283cc47d122222141528922a0ef0ac410850638076418a83ac29d12f9055e0ab804320e7137c09f5071835601d40b9506f88fa0ac2836c47d052e0a54144889aa0d700ec098506988f611f42c55067899a13d2832c03d0366418e268812ea0c31644824505f8aa2129a725ce331c963a9282ec53720b93efe2108fbea0bb137c2c748d591aa23441d088cea0b713d438c86c4a0b3137c7215057886a01b282ac02705aa393404250538986066c2b150518a62065c74b469780ba1bfc34b504f8ae61952826c2f5074a0e0a825c56d07520e12824c52b0ab5411e2be82fd07250dae236833f0772154c171836aa08b0cac25d802f05dd410e25b84bf0c69410621383de8ca3109c17a83a50ae60f7c328871aa07f11c4082503d805e12ec19582ec9073087c1198838a0771d143905039860a145a81bc18f1b6d40d61258ce4a0670ec41d587e49e53108479450318a6e0602817c15d023940b62618df6a057130c08f5029870a409e21d8480a04b030480550238cd619b43068ef4a04311a4240501f88d20ebc240501d80620fba80dc031006a0faa80cc49f0946162280bc4950b113f6e2378eec9fab0b6c7f94f0d9fb61bd637a84829d7310a41d88eb91e193abe21883e91d5e17940608fd4a02b10bc0714fd58bf63f52809c4bf0bdd40462f784c507d5403e2708142a01b0d1c00d500b88623aba804c1830a6e14c42e74f7184de3dc413450079e2619b2802c06700c2006a801c42b0905400617f809b07293fce0358ff29fff3b7c79f47258e4a093a7fec83f038a211a7fdc4f500ba3fe634a87349fef0cf41c24f778afe21927a0c5e5041d38167028f411eed3b5676a86a69ebf1ca430d4e0581aa38127a0cebb0db9043e7af810e9c2703547098f409feb19143374ff38a260f241994ff1816e036a7f7cd31175e062c6634e5f800e397a7f6c009002a033a7f5c0d11c263cca7f4c43d09053f9e26b84d508393f9623383cc9fc7034c071474f8bd211ac3a74fe1859a0f727efc42f0e523bf430d83fd01c53f762ed8df49fb710fc21e8e0e9fb305ec2534fd79dfa038a7eac0d3041d3f4e14880d51fa311cc15c4fb181ea3ec2170c2e1019a3ac27e7c4350a1e0cba7e6c3c701613f2e03c801a9cef14c473b4f5f9ebe0e1a769c0e11da603940f1824e824f049c0b34fc981923f1e10e80e28deb1bd438d4fc583f61b6c3534fc387720e5a7e0c2c908c53efe23384809f7b15fc1c94fbb9c1a195a7dcc4d31de93ede77a86669f6b14ec03f81829d7f03bc15286411d7d3ece25f852b094d3ec6323826c9f5f145431e4fad88e2118a7d5c121000e04fa7d4c5830b02129a79dc0d51e753e9e2b6859a9f4b12742f74fa3898a0ba27d0c34306e53e7e77584829f3b17642f74f9b8c8e19ba7ccc21f0c313e5e20b83369f2b0bdc1c94f93878e))) (q (q (ReplayFast.packedGroup 6 0x89c4ac51299eba25aa7e1c33f1f853d5e1e7847b067e0ee48238f568d5b11ec35643eb85ca0faa7a0d129107d0ede19f83b7232d1ae680583e901823d0230ec42909d246e41d8871f0d7218727aac8711eaa211a8ecc47108be0dca8ebc41700a1459e37c8730824f139c09350278d6e38c4385871b204e0e0a240c47b208e3c2a1c2c6670cd2159c1429029021610fc22184811ef60e127abc36b22cd386e1dc833f208e11ec17b8f571e16154c16e8e1a9e17129c19c8f0aa3ab10fc240519788e2465a8e9c0e723a31c6c79f51cf81de042c08382a101a220aa814c6b71c621c2c38d9028a04b40947564fbd87823ef238bc71706d947360e780be936f0ec44db51cb89d219aa8e4c3a9133d471e17e841c8c1b18343344f5d88ce03242f48f5c936f0e944db51c5846608c440e51c3823a2d5480e4f858c1e3e12858c033216147060998050a37f441c21751bd84f20aea8ddc6f11dd641028dbc3b1236d46e61d883dea36f1c6c8204feb9fd63ab421f91049c0f03bc1458e06a36b0bd4820871b01ce3de27afcf9f0de1381e13b8e071d6e3d7c376484580620472421c845108546ce06a8291021946c68ae91af9db637f2482c2911209252e14c894aa35b40ec2ce474d8e4e1bcc8bc46dd845a10a41488fd30e9a07a436e44eb89d616728d5c031224514862908720a353130425f8eec8d170e9c17a80950d15469e72f809c8d1715b434551a586e2468e260855ca34338c48cfd09f054224827fbc5f9055611da4f6c3a1012a3fda4e8c60f055a3b847cd498f9dea118a4c1c49b0ab926064c083b1074a263a4c0c9810752260a4e6c9cd07620e944f649cd93a20ea44e6519d88be3e4a65ccb9f031e32e22fac2f50be9466e238845f1c460b941b65199878a465e16d836c9d43012c75051958b8619e28c9c0d101aa20fa7e2c9851f8a26328c8c37b10c93e1e7c3836ca16b0eec85a4fdf878e0dba4a2c4990035241614a8904928725148058fdf1285461619f83bb06e13f7e1d8861c8d7303047ef41098d72042274ec39f1d3943e621482990bf2034487c8f030e364614707518f84ee264a8c6c40b08c5462e16d84311d1b3a340318330a3130b6c8058f4916cd461e11b8feaa2bf08dc78d4e018d620aea5b3c2e122be43f236ec5fb01aa07ec36e8eeb1d7638023aac96312d60fa44b0474d96ce1d343aa8e311dd638067009185887e120a8c1c2832303155c1b851758e1245d433c517f852a0a44486468b8b3a1a2c1c34ec9852a3b228bec43f1d6d3d7e1fe8f5ea2f70a5448c51798516381a79bc3a11e6d45de2d18f9a844710a41118fd2a12b0aa484a516da2da118a8bac6730b5e45ce30782ad1f35438e17b83bf21c545c6340869ca2df09d406a8ed0905b0a64416516d8c8e443c137916b8a760d2a8b4ceb50219459e19c8462905b0a5441646ef846e083a368c6d10ddd459614081048403080420e5163865e3a361638e8ca2bb09f415f515b852a0af287bc1790345405607f8e4e9f8b0b344c84ed5846e4402701c60f0ccd248e15089228e0b1c143874b678bf6088c30c4939896e145a485c4870076138a41cc44d22b91d3e14c89388e2f117c082442f8e2e21a2107c29101a210bc10782b88e2f2d9c41c874f22b5083e2fd80d1041e07cc0f48fc52029083e2fd80d11c061c5c107474f81ea27043a780d1121627f44b6846f0bf610bc15c8275020a030476a901492170a54148890a96cf2d9c4344c27860213925b3c9c121f6456c30a8b670cf21c245044939852a24e25b3c9c122b643ec3a780f5184e27f4504893708fa0ab430787090c8e3e6c2d185af0afe27cc04a8b66984f0a5449b4c259c623b5c87b4b67869a435c6138c2506a62d9a76aced5041d10be2fd842f0dd21bb436d87291dfa07ec70181eb01c5440e1d18095220545860798462a24315fc890515d88c204128add15d22b5247e150891e9f4b124c7d2515f8ea245328aec22d046621428adc869132644044e0515988ae0e6a8abc14305fa137c1cd513d892644f2864c49f058e128c16490c88e2f079c38b5155842a083430581dca2a73b5c32b4f7d806a3df2422c2cd108945460188122a29f01fc0c3514d85f63a0a8a5ce3f08c504e60e78138a29336ac0f38d769ae3079c6b851479a26079c67f5145880e10241095143899237da8a0c0f50c8e09ba89fc4c10a5e156a89ec49b0ab544ee01880cea273101c2048210841f03441075137892a12842f75135a256404a899c19f0ac144c6106821501ae0772897c49d027d44b62ed9112a257125c250855aa2533814423502187424082709c2a91c253e2e04c8f8aa24f05e41375125826a059a891c4c7024544861e08396a21711bc728ce512215447e2378462a0234044727511d8756217288dc46f07dd4466150909ea22f163c2e84f55854a3d5288ac54f094d0dd620383749eab17e47aa84770c82211a7aec42909061c7c3948efd1eb93e662fd8f9889f70eac16684fb0901444e26385eea22308cc756510f88fa191c382826e8e9f08cc3a7510d844e3ab2885ce6907dd442613d816b04a111de7818476a20f11a480151059dfe400a845c4691bf1252e148828b129541f683e908b11353b062b691030d16166a3a7c74f07fa3b02881c56d1fed440613b8f1aa1f703442fc829921f643e67188ed721f1) (ReplayFast.packedGroup 6 0x211c39386f30e3e3bf438d80e70852034411b80e50572014c14a80b112262454047904c91e30f3c23e84710e120ab47c2882f0b461c141b7827305c607444e84379878e183c238810501d203d41bc8837050a23c413e88470213034408448f7878e460a41dc343010120de2ab837106de0d048a781a303762d52412c5570c1e191c8ba8f7f06de13244e846b98c1e11f42388709055a191c8ba8f9b04de168c382868d88ae0dc2328c33f0772460a1edc42907b518761e88fc08c37062c6644619a01621722fccec912310dae4328095105509e623e886704a20f3c19f836b208e263a128c86710ca402c1d2885c82d743441e3828b01de10a422f8f930aae17e43598e310dc21ba438d848307be10f40b58dfd0c3105ae13c8251057205ac11b882a8c33117c47f900b233623dc80083a511f917e6077909f021620ac0478095224221921dbc0e90d190de622f84611f2619bc2d18668860f089c1bc8307076e21c47ae8618876f43e42fc82990c3221ac6fe843922a61c6a183c61b10e2186c1bc822708e210a411b865107be28341d4861d13f60edc1834651844e08dc068861b06f211c438d871f0e4e38c477e86f31d8639f4060900b0ca203d40828275057d19464cb861d130d186e1bc8227085243e42fc829910d610e432b87671dd60f7c8dc83a9060e0edc43244398ad620aa1bcc227087237f41bc861990ce43e45014379844e11c430c83790d4e186c438899b046e39f487f8f1b0182240c13a91288c370de437490f922f2211a30cc42908720f7c86883c7044e083c23880f50c3221c47ab80d1046e27ec1d2830705b6402c17091970d723d2487e875108a217dc8a6461988e203d4214843907be434411390f9106e0e94412830687b717a41ed44398c361c6c1138379087220ec76b90f90bf20a6487a8657011e159c7e188650ca220aa21cc471044e0f1c183861b0e4e1bcc38f871b21a203d421c86191077280c7ae88708c333b5c87c85f9053243d432b8e1b232110e607a86150ce6089c1078471085210e413a80ff0c3231d450180c910e1186e38d90d1044e11c430d837901ea209418383a5106e43e47ab89fa906f3d5c43248259faa0fa417091228c37185433987270de61c7c38d83c7044e083c238842906f203d421c82750c32254c4384619853211e611682b888733bf43948dbb020a030473e88710bf20a6411686191bae36640f481fd1af50de676b8e311eaa034487c8ec313350c1e4ee90f910b9089e1838429044e37f41078379137e183c23e83ff87be0e743e789c3231220921bcc20f060e10a411383df1bfa26fc868860f08fa0e741e79189134e0e944dd8ef1067e411c1b5900105ca3e4c77a8e2306d10c1e11383070852271c4e185f9237220da183c429044e120c21c843f07be37f423890d1060e03fc07e8855137e271c068900b1e2e0de44bd4307a1a210a442a89bf138e034411985f91e2e0c1c4bd430989ba162213dc27b12f508e62bf8678844f083c18483ff0e3e3bf4394871b01ce38c423884290f9e21547ae823301a208e44df80e50c3a236402989c3037e0f1c11380b112f6023c07a86471f0a041c7ab8567088643644dd43ff8e3e3bf421489a710aa3d741199025137d0c264e385f910761c7c77e87290e3610a430a847910aa19cc06882331d72039430d89c306120c441e38ac507fd20ee2fc8837934e21541198f5d01a21ae44df47558e12191c1568f850b4609b42bd857706de074417184a6844f467c42a420f8eaa1b743aa820f044e37f44df820f08521d5411383df075246e44d383b7109a08cc757422788521c7c3948efd106e089c214883b0182443442a483ba016269a41bc5fb043e3ae2107c20f138520968dc89a68eab10a441280c112b21d54484871d0e3e13e477e8e7d106e119c7304755841e209407f80fb0182256441d80cb07ae08b4238834d085220fc87c861d1fd646743aa8975050a3a547d8483b845a03042388429107625a44a190fb1cfa3fac1e780cb12e23bf4142847d0c8e1c7c7d8846307be3a5419f83e912ca0e944af4825841e11c44a6882508e220bc116919d1e81250e41d9101128d20be07a9164904b11c44a6822d0c2a08fc4b788250c2a19e42f88e051b492096214900b237a0f5c238871f0e4e250c379882f104a03d4346482592a62094116915c92a708dc15f494d92aa20c41198f5d12a6402c30e894ca37b46e44b049098852120c6fe843f106e034411b8ec9121139f606890b692871c9c379871b1c620a2c8de909f104920be214882f046e250a4b4c4291cfa25a2702c5e912d50f6e23383da920b0a2c482420f841e20fc36e8854844f43bc7cc420f844e08cc702820f233b44044a44e0592b238144bd5129820a155c8ce4227a1a20344238842901ea089c2fd823312b245fc3abc4731fd60ae4377c0c10d1b09d4082422781ea11c421482270dde08cc89480c1020a09d47e98f5d137d089e07a80d108e210a411986b9044e120c1ef843f08720c1c13a8379044625847ab83a512cd0de64d38f57074a26ea183c0d10d7203d42388479020a030475686a70d1a38c41ff8757020e186c7ab8379060e273a113c0f5046611c4214871f0e523bf430c82270bca03041f7810505ca0b8c14081248ddf10a41138efd0e3e37f44df86ef12d5089e06890b71d5a)) (q (ReplayFast.packedGroup 6 0xcec04a810d1ec238c41d2871b10ba37f421a8867131e094247ec0f50856244c4e288fd0c0619c44df87091ec603244ac8285043a3faa489c0f504561d5c14a917f0e1219c449e48fd8c8e11f430e89c5216619c4219857b0e1223f221cc47107763bc419f8581234904e609c8e3704e50ffe06a809522d20ae2087c3ff12ca21c448983ff12ca0a64087886b10ce10e46fe871b0fc338c476b86550cae11143f0410f87fe25940b5886d0866043c2138619131f032c066878110ba0f1416d8f491d1a43f2087c16b07fe2594489886d08e20a644cb8971086619d4435898f0c0e20ac8ad810f042e219431c83e71de125c607a810504ea0aea489c3ff12ca21c41ff89651226219c21083ff12ca244c23889710182219c6fe871d09f2119c14c83c7132e0f74165836f0aae209c13e82ba92e30a6407a810504ea219c21089970575250e26385f292270ffc1e3896508e205ac48980cd019621b42198943084e2174287919905b60d0c8b1494388660a641e3898f0c0e250c2ab836f16aa0f9c4b8499785321ba437884731dae3bac7f483f6931f20fc8c98f0c922711c4417891310d9261e10c8eca92e314444b4c23b0c75259623880f504561d5c14c8295127d1d5e21580d10ead0ffe1ff885492bf13b4335494d9cde068a4a1c0cd168a25323aac16b10d90ffe3aa894312be03fc060842b138e19d4154895907fe26fc23c871d0e3e13e477e8fe51d5a07bc0f289531ae90ffe30389c3018210ac068843307fe1c6c38f8efd1d5a085c31c83e712423bc408389ba87ff270c1ef83ff23720e742289197134d257e0b589c492ab12f46fb4953817244ea4a6d0cf05c604924a3ceff01c1250e4e38755085603d4238816b055220bc08289c50cea25643038913137e11e4064871d0e3e13e477e8fe51d5a17940f28217045e18dc31c8c5f11b20554204891584a60852489d0b907da0b945924909897e17ca083c0e71c6202540838443209523c60e881388eab034407a8471078e43444e3892105563c0c3aa88f11375240e1ea83d303b51d9623e86470c3a0dc41b684c11e15043e2b580950752043c3b287670e163aec7ba410f8caa195c22283fd07f2043a377c7590dde10ac11082911fd523f63a388fb8ce2180c79286350a2208f247bc6710e111ae604a86b88eab1d5482748f19de20cfc1c8848109823e4a412cf4921f91d6621582211fa51d563b380951e9519463538efd1c621c7c32843839ef60e0a3a6c2fd07291ca61d480950ada40a408646f58dea26dc4d246f58762472236ec2ab0ad63c0c32a87670d7b3bac75d8651a00610fc79942a98856034415485ff0dea3c0c21f8e0e87db10cc1f645798a1e0cca23ccdfd137d0f6e155904e8723192c2bc8390876f0344086439188f60cfc1dc918d1e890de6119821f10610b9e76d83de84f3106410a42379b260c3c6ce420f812215c475e416b82d60b9c060820f04f210a411b848308d2217c1168378846f1d341c8420f85ce03040b5820f0852185436e823710be20fc23484830e361c9c07386f3076e21c4323860f055a19bc38485670cf220ac4f68f76876f08b414c82bc846f10a40688237216e3fac77e82950e3e1942107c0c10852083c38f8efd10aa10a488842e782d610a413c82e7076e217c42384690e9a120a1dbc23706f246fc38d87270e9a38c43798f5d1322246423782951e660edc15c4379a2022632173c27902d610a4173885f105611a411684830e4e1bcc8ad42e78852185406883790c8e0b9c38491751f0a19e42d8857f08f20f6c37884731dd60a54328d107125d11e61bc864705ce3e142b380d108f246fc38d871f1c62039c77e86bd00a63d74328882f016211bc04789330d730a54086465191da27b447e447991f63d74417846f13c50f6e11b915c85cf08dc06886dd085245fc173890c86f343e411b80d1085224fc183c29505cf11cc8ad427982d610a430a820f0e361c7c71886db01ce3b5c3948efd135e215449080d11fee271c88c897b04663ab413c89590bf63e6415381eb03f509e632387091f0a19e42b3857f13da26ea113c2a11281083e2418469135d05ae10783070c1e11f41138471085218540b580c101fe03ec13c839101de0a2c8c3874d10561e042418dfd07be45e421e8379073a1ba48c486df05ce442441b882684f31c248ba867921a209e21c8c429108e08dc8bd8fea84f31ae43aa85f1104905ae183822704f205ac3a68dfd05ce402c1bcced510cd0b9e214822d2202381c43584e910b905ae122847102d6041413a865122be21944159179012a1ba471891ce84f30c1c113847104f211742308647020a09d447b837905ce37f44c843798852402c17383df132a0ec44c242e7845a1c9c379917b057109e610783070c1e089c23884290c2a09e433c87090cd20a1448c82e701d210fc082848304ea1c9c379847885cf08b442380d11d9109e61838227041e11c421483c721a20de413a80fd05ce120c6fe83df087e09e406882371d6e0a5448c88f112650b9e1bc83c70c2a1c7427c89030be20b9c141855706de0b2c1ed899085cf43441e3860f08fa11c438482ad1f0a20bc7bf85b10b463e4c1b7845706861c1413981cf13a20b7417384370ea2006c3ac841d072202c2481c37904ea43441e3847d08e20f3c805846306760cfc4788283037a) (ReplayFast.packedGroup 6 0x3c22863c02d218d44a600f83511bc9449e25085f29ff313dc7fc805ea243131c0c48433024a11bc80d5111a26e158a244d16709114436250856287c337dc59285f31d720f8480d4e1784b6385a80ec2990fc13ebe04791b28e2710d4303823b1f5d108e38984229fab00d480e4fd388823f4a76cc6031db138168dd82bc8e271c4c0738e9c9be30aac0854535a35e09dc7ea434b8a6a0d2a6f2c4af1c09000e26885290352000a246ce350d8e38cc246865296c72d8c6f8830f1bc92c1e673830f160d3f0e2b58fc322b544260b5842ea20312dc2ad45c99f82172287fcdc919c606a4654509d9d66427431d4f319e62120a87cc277113143d62938073011639ac0b950d987a60772861c8bd0bd222d2482c905218622341448880a1870a1c1478882a16f34e469e85931a753936726808aa0fb0c3c82a4ea986aa41524c1c49313050a764888885053a241a184c41d0a660c22382c0f504ce1c126ffc709087640c43334dbf8a3614643038ea89b7336e46ff8db50b2636da6dccdb91b7e16646e1506d8b5a3f02826c15f1cc5412e07b9126a08f0084256830f07b20b5c822d16709ed097e07a825f0e093d560ad8f54a0530674817502584ae07727fbc3af09093fa624984d91fcb17cc31d4fe38c0237d27f0c15921051b8e32080ef054a1b8a7ebcf5f05753e7e1f98f9e939b10ac24187270de627327eac28d05713f4e1fc83889f871f8437443ff851e0ffa7e0c4fd0c8642ca7ccc28905753c6613b8f18932f1ba44cb86b11dae37ee1f98dfa9f0b109c1d8859f0e923bac8dc497d92fa1ca438d42e7845610ac17382b8816f02dc0674f7f8aa6129a47cc6470c1e09bc47c80f69cf739ec3294f7b8c0619b27bbc6610b153dd626c8e428a7b0f441e9845708b214f27b0c52720e13d6e24d851a9eab067408f4f4b80e6149c0ba4f418aae0dba097c5952119000e097800302e53cae1108fe29e4b025478dc0d502190b861e282e120160b6c7a480cb231643f278bc1fd03ad18865a0830f1b6517be25c86210bdd2536004807912993c3e73781a3023925164a281229e1b357c2cb8d569e03176c0ec43b988e20cfc1dc91809dff00e4771c01f00b93b5625584cf0622166427a4ecb895e121c16a86f90d7d3b26323847d22d93b161fa83fb06313b0e29c81849d7710a41ef4eb98be642e42f74eaf805a39c2746c62904853986116883c887714e40c043818e861d240738eeb090a0f7c21d83f1070138de1e783d30be5386e14782bc8cb3183c3374443821a042c1fd83fd088611141c48f0f0cb1383e32386669c0f007c25583551c0b0c3c16a4d9384c216325b3c19b1cb92b160eb81d9002212740a149cd84560ae24dbc5311d2d269606c8210931f03bc145810a87ef0a641fb42b584320ad24bec0ef0c823cac1ef43f79dae38c41fb4971821a042c1fa91d4870f1adc814870b07e20e1a3a9c5ed08661d4a4b2cec5213d252e11591009227252c83e438f88be0e3a487c60b1efd23fe1b0913e8847108c7f048fda0da25f2360c5a90d8114ee29d914e91df10b4771474182261d023b2d1a306d91d7e2ed85f28eaf10147ad472981de3b5c718864121851bbe822802f05de131431d461d85321d7a1fbc10b021a11141fb46198b8216d41b744798aae0f0c1b8447581ea0a0481f443985220a5448743858a020be419742e5812a0e1209cc22b043a2562087c71b204e039c23a4107820e043c09c82e5055a219c6fe87270de6215421c80ff12a63ec221cc47112e20a5441542e58272041c42a919310ce20fc2108291043211cc128d15b1055041e09c825108e203d4087864708fa1874068842b05ca0ab47c28439018203fc7d8826f0172074429b80cf005600cc77881070456038c77e871f1bfa0f7c1ce89cd06de0ccc25b84d3094d10e63238f85085611c44178439020e11e46fe83df13fe0ea44f74479845610ac38f87271dfa1bcc75680c922ba23fa083c0d108f2270c08389ba85cb10ac06880f50c320304172822b0dde038c77e871f1bfa25aa172c0d105c9186606880f5105e0b9411586ef12d646c447742e5885626fc23c895901921c7c10e8fd68273094423880f5021e191c23e861d079e118c19d834306820cfc17286190c1e0ab43848f850ace04e45b3886b10ca217486c84271ef646e230cc16b021e0944172885510da10cc30c864708e203d423e83cf08c60cfc4358865107e464c4c78291084e1ca4415461981ea11c4082861904ea20fc37ac42707db08647e942e5821e191c23880f508fa0f3c231833f06820d0c128861d0dea08ac3778757050a1d9430787091f0a04e407f80cd1f6209bc3a881d11e7a085433c84330c523bb420e82e309ba129a09cc0f508e220bc33c83ed217217b42f5862905ca04e23b2c22b0856191c23880f508fa0f3c231833f0eca03fc7d885df1be91d96238882f201623bc4b0896f22ba3b6c8dc46f588560344087864708e203d423e83cf08c60cfc1a182510c3a1d9406080ff019a032c00d88fd0ea2183c1568f85229a09bc79e86f5042a0f7c10b8f0091fb030421589c3137625641d4821d1e020f7a3b2c64708e203d423e83cf08c60cfc80589c31376269c8dc81078e36041c4904251821e191c07a847102d60f1c47e886d10aa180c85986710af615fc2bb870910ca1d94415919322fe)))) (q (q (ReplayFast.packedGroup 6 0x32e468e4981898e18ea4bec5b10ce9243e1aa8ab891db12fc71b480186a62af23fac3cf223d0fde1fb871a8fdb05ac4e047d582d62292332c4170cca0e4a3e8c7d117d2376c1a98de28fa31f446f5835117f51f461a7835517e11ef65e387bd17951f261578e0305611f1e23883708f7b0d3c5e247bb88b6112408247b980e62f6a268ce11055d099e3038603056509961338264807b00f40d9807109a11ede3058e8e8f6b43a45d247b385323f0a3d8c30f16a51eae18782d68f530a644cb429d920a0a723d3c0231d951e96145897c8f470664852479f8c1e37fa170d0cb05c113ee23484fa8e830f543a04683831e1a0a3ccc19b1ced1e5623487fa8f0f14ac8b4478583fa45923bfc4b51d1517be2eb85ee8eeb432402b438f88ae0e3a3b9c02d1c3501fe03f916a8ea711b43a94771a17e015a3b6c3a31d811dae2158fea81f303e48874741881e4392341c5270e81193e21391b88c3b10ac7564571845a47122b7c299212911de249849d0c0a140c1f5d1910be50e1e324890e85e3037402f425988e211bc17840bd84b202f4724438188da0faa1bfc5951b4505260a48e15191e05260a48b130296346a0a4c149028e2c721bec495224d0b965b78b7903ca2db2167cb7d175a06cc5b242c1993235840d98c16841f0c14181410b812a0a5408540578ff6473c02b40938ae60a5c32b405780ae1fea048c42b11da3b6c80f405787021dfc02b879501221ea43f687e5075246f43dd856d0ee640643f580950c0645cc7cd87b3050a083a048c0570f2a46f43f684690742024c04884850e36039c88187a281231dfc02b809301221e5430187ed074240648b98f9b050a1ebc3da80950ada083e1c38f24812702443f683a108d21e548de87bd0f8e121438d8e3120321eac8b98095236625ba048c7ed07421e5404888010ee61eaa048c7ed074211a43ca8091090a1c6c07391030f61024625284990946127c3f683a10f91015e1c0877f237a1fb47e787d50c9e0b9402b87870f7e1e143cb40578fda46f43bf83811f9e1f5432782e50eea1efc7e7859105821dc421580d10f4a02440a2876b0ee615c42b782991e060f7c35e86510e361c7438f876707ee1874383870308ee024c1bf837d087e03ac2fe87a70eda1ea48df868300ae0c4c167820e8ed71fac810871b1c621ae43d8409181a202443f587df0f3e11a402c82351bf10246068842b05821dcc2b8856f05323c0c1ef86bd0ca21c6c38e871f0ece0fdc30e87070e0611dc049809106fe0df421f80eb0bfa1edc3cd87990ed61a0c8df80571d7a0b3c18947b7846a039402c87a68f4b1f443b987a48ee31efc3c187730ee11dd67e787bb0f72109c810871b01ce435404a87a285cb3f3c3fa87751302109c8da87b705c926067e787bf0fbe1dcc3d347759f9e1dd2327cfcf0faa46f43f685670fea193c3bac78d236a1e2a327cfcf0eea1f4c21387d50fda128c24f82e50c9e163a172c7eb0c06191c3d4867105c91f06820901d0e351dd67e787d50fda159c7e78981058a11a423790b9018227b43e0916d0ee927b623489ed0e361c7c0738efd1d3a3de43bb83f104563ab24f6cf3f0f0126062c8898101ce1c6c8108fbf084e47224c0c5671f9e3a744f687a68feb1eec3dc87e7884e3a740738d0c8f931dcc85547bf8c0619c470747b78ee61ea23c2c5730f091a0e34184af09560d623d6c43506691dce04a857305560e1c2214381870246f43db8381237a1dcc86890cb0f722604820871b0f5a03443c347ad9c6246f43f687870d721e8a1c0c7ad070115a604a8df087031fb416282c921a24334238853f06da041c1ce87970f2215a41c0859a8f2711b485c477f8f261dfc8de87bf020e1fd23d6c64708fa0b241e880f51f591dfe3f387ed0fea1dfc21590210f921e4c38d80d11c621ae43d651cf82d61e527a0c3c71e8113ee21084faa3931fc47e787d6a04f0bd41d29026a1970b1416484712195343638d9020996734bc1258d0c980f32cc657837b180d46f63e791bd0f013f3e1e48fcea3870e941ef51bf85ea0e9479380e5062a12bc11a8682a37b252c3ca51bb846a0afa757c1651d5d46c622c845308393c9e2138f26a35f406c7385115833a38f2373c55522291b3e37386cea34b181c307867689a3149426851a3895a0c3c745519f898e1d7a7e3c195218d386e0b091229203034c7e348f3833e4132476c2211c351c16382827090ff181c288823b0c79209e480887f104e23cc47684738856034414a84730456456a8cec0d308560f7c173871b0e3e1b6c77e81fb03ce3caa8cdc761010546662198e4e9df308ac77c5197a0362c921ffc21907fd3ece2e98fb30ba1464e2198f66a1db18240ec4de58046379206dc0130032036c8765191886618f28c6c2a71e493ee63018f7b1f7219a2797c0591e5d462e6488c0f034e32ea8c3c2052111460601580cea2ff00cc1754f5788da3d5a28ec49d0a3945e671e91c288470324211516da3a63a728b4c4b70b4215728b2c25303b113c6257830b0b2e0b548b384f08d4b14ac2d38f4c8aeb133427a872f1c6a06a424344d18b2a13441bd80970aea1b9c3525163822601d401c867aa0b7052c267830f004612cc76584870a82416a8afc18902393a2e0148e8aa2a70624712514f8076133c0a58130a29b0624016811ca27f06248174f0982b2) (q (ReplayFast.packedGroup 6 0x20d27a7c10b012a3d3c35b51279fb209ba2e4c6710b91403670a900c997712ac65d47ab895e1eaa704c5971c113b560a58ed48a530d54294438f88a20e3a88fc57b0aee15fc02b84a6a22308ac8ce44e3803e138a7f4c49d1fd123e615688f88aeb052c2ba45c99c2a172276cc6711db1097e140825e87c3131c1f044bf897e4442704c1ad1c113d3e3858f4ea033109c80c510f88f618448e34f4f867a3d3a792c2c705923c92874c6ad1e09439616d836ea1b3252c4cd50d581b204cc10950d184561872866c9c91111432e02b83c11c29432621384829e9f0e7c7a750bf852e2222449c96d1e76264a149c89305260a3c4454e01852a3802755cfbf104d27de4fb893a8a673aac29950ab8afe42ca854c573126d4276303843304764272852c3cf23522bf284bc39500ad0e161e28384a12b2bd42ae48178456205a848c2951fad423614b828d11053c8e1d58f22a0f3095412b8210a09f181430086e6910f0a5c14c888691030a5c4404fd3846a3c72049c2970ae6024c7e9904e91030a4c83c88809eb3411c1b7837105ba3d6274cc4e11d31224e44982971101417e2bf8326a08f156482f45f5874e17d2336c6790cd9243e4878c0ea05f1dc4157860c89e313342785027843220fa80cc095204e042a7fdc49d094216227fcc3111d1d3cb61d7859c9e5708847968f2a9da303447684feb8aae17327e1c541104d3efe2a089fe9f5b117422f826c94cb165c695460d94ca18327cfc43b1f013e1e6c38c6b101607c47248dca9eff113422e836c8beb02542fa4f798a9a3dfa4c0c4bd13013db65aa8f409e63012c04e4f258736015a3f0c6030cdd15ae155856b0fc11c9607782a10e4a4462770cd4d061e2c8a15fc22b057d3b3603f82648adb3b344fd856d127d3b362b590909d9700b47374ec18756410275ccbdb1b8e063c671481d831e2cc240dc81d0456086440d481d918a087440e4cff86a61ef262fc1eb19fd20862b8822b045220825fcc42b1e61147624b851c90172fe40f0880a97f335d40f68c5e97732fe40f58bb89d3f063c68581eb1ac53a767018c389d1f00ec2678ffa9d17101420384e48c3734cc30d8bb098b30b2462c4e798896113c0404e7799862ea40c58d2a9c37349c5d2818b197d385616382c90726015a689cd13173e064468e4e118a6e163a680ce0b0241337600491229087210c4204cd18b9e134c2e94c59858e316402b4c4d981a01c45cf4c49989a31246254c4da28e312662481ed03c63402624cc4d03c23122541ca831456062c5334ccb8c16006c0e985e298b30f041ca4c45805a397261ecc4918b207946254c3b987630f466e81eb199530ee61d8c4503c6334261dc1f103ca30ea701cb6b031e315a6ffc1f11a7d37e68cb8eec8b4314ac2d08e9e9be3055473149a581ea09ba106c20d09be26926d1c6430bae19ba6c9c49d1cf1269609e813f0c1e2692482c0311c76125c091429d8c0619a214dc46d08663bb212ec64704e5089e12a825d22950606482829d03020a6c15388948303089c44740f9830203e40c146b181de0a2c35882b88f0b176c3c24d0d885a1c0c77e8f6d062932ee2c9908c8a5312cc01382d482e714a40d481729973124c84b490b829606a428bc01f12150c7e25d831f083a145c648c43305dd2f1e6c990a894f311b43564a7788661072539c46d1d9d29c625e815f0a3529be21a833094db00ec24383110042138a535c4c3034237da126cdab049a35d2534c5991b41299632186451dc2401a126c24d19c5289e8d58a2694b704d410a4a4ba352156a25cc4bb09723bb2405c1e318d5202640582891011289e5aa84c71d7128560188e7093930a541448898921f32440d98d2e8ecb1d942b0481f87aa4362400c641051a0ae47668f9f0de1185e30b890f15851cbe52a8acd07b22af2347c151230d185e1a8880085e30f4c1e7894280bf017c532413182c639c202fc3d307aa017c0ce8a6d0262056c53582f103ba078453442f1978e2854098814f14b600ec0af8a7300be0514513801f033e29dc0ce845b08b20f4c1e783d504e2076c0fb8f430d7e1b0c37c86951c0e017453783051ccd04c602f819d08b611641e983d502620bc40ee81db03fa09ba178c05f033a29b453481e703d2292c8d58a788263017c0ce8a6d14d604c40f78a788263017c0ce845b089246ac082405f80be38f45e38a1500be2d145258021028a053c0ad815f14b629ac539803b099e3894537830f05e21a3c71a813103ee07e436b8a6880bf2f1c53c881f108a05140a7815b02be296c5358a73095a185c8a18a73099e285401d8a6f00460c3c27b872f0e6a38d434a8131043a017a40fc45b0892207c53589c914e612f47aa81049393292c40f8a6b02b6390453783d9081610045e384e7066a2854537830f08ae0f3c22480af144e29c41b683511391207e5e38a15149600841e780dd103e05140a7815f14b629cc01d84cf095a185c8238a6f1cce0c147fc481f978e285406e83cf1c8229bc1ec881f028e053452d8fab14e52f1e8178bc708b611240ce810497d316ec2ad43b580660ed25e3c3cf07aa46025bcc63123291e9e18787a696df14ac2c44b6d87a60f5412981dc876b115c1e784491f0e0baa135c2d504d60ed255cc46d06e127b64f68ab9171606345d04ab98322063c65d49ed975633140c58d2c932f) (ReplayFast.packedGroup 6 0x11c48c2468f8c061a3a39cc4c904b10cae249832a8e67132401a81230376049237ec0070df91c3e3878daf06222ce2387c30b061a2cf237fc571104208bc429468f8cce383c21d46218f7e3e7a2d9c3cf14ed16b629b8f728b573aac4f1454380e2150a16ac35505a915d6315841c8a8b39a45398e6687d701fc7668810865b11dc31b432b9cbe04fa192c079013906c611d8f66811b1d44109408980e216ca000c089000202320aec40d08b2199a0abc6470c8a3bd48038135055d04be2728fb6815b329c65183d91869025e31b8f810c06190c1f540038d8e000a045c30505d90216699808b010a067c2d384c31cfd02166998097069a371c0978dc109562f6c042814502ae2d040568dbb06de16642648e411f8e45440c4854519c502b66998157015a2d020abc085028a025c699808b1b8e04bc6e08bdb069a007c0a5814d1952361c82c8e470d1e308c6718dab031e39147358f60810b025c699808b1b8e04bc6e080851682055c0ae8ca9099e02b41b784c91c823f1c0c48ce30a4e39ec0d841598a4e063c73d40859b8e04bc6e08bdb0956007c0ac8ca9010a36ec2cc8ff8810b04bc6e081591952133c04b8d330116371c5ed801f069a2acc55a8325184601c42a180851b661a741ae83630d02121c71981af19c636ac0ca826520610c960538d3282b334cc0458dc7025e37045ed814f20b2391c6118ce300ea150c2d5412f9b8e022c69980970b5a134c5ed812f14e20c94699808b028a12f41698ce309a616b45388305012e0d3400f8e450d3a1bec29485aa825f025c699808b025e32a45ed84d30b5a371c25e815f14e20b4c6718159064b2d04196832b06dd056604b834d0076007c0ac869d1c890b4e0ca85371a01056618286931dc504be04584d31a6616b45598ab502b2422409f804f009a12f46df408b9a66025c1a68dc901160c945a0812f1b8215d4654814b17b60b4c00f85b31846414487f888120c516ce00f88dc8aeb04bc6e08d3301160c940cf8097069a053c7208bdb1b66188416985b2825f34cc479808b9a66022c89f808b031237246e3812f105905ce1888574825f2d046e38d33012e0d347238ca902e637042558593029604bc5ed801f0e1e1bfc47a470f803e052c2368e67060a3a3a37fcd3315662ad43874173a09a34ca097cb41025e36ca045cdc91b8e34cc04b834d1172370465d87390e761b1c37d808b16821bfc654873319c61ee40b9473382ba3f1c0ca84c70992372c6d98e75108a31aa37fce4719c63a940d8c0a11845022e6e48097069a32ec39e8e530e761bec39987391c6a34cc5598ab51bca36cc0458ca902963b5424390651b7643fc0d88c2306ba0d8c0ca86ff1b55022e6998097069a391c6718bdb00e6007c04548b99b8e22e46998bdb1b92025c1a6801f1972057c0ca8e629973338c039808b0d321b1c752909318463a8c87f478783121e1a622c189188923d6611807111bb4194440d171010916ae5aa8db2865b0cb42d546ff84ca4312097c6211bca459c097467b864639a22d5c5ab0cf51bf6249813e825f164c83340979a6604bc6d98097033e389204bc12f1b66025c37e806b16a91516039852718d615140128e568dfb371c699812f1b66454c5a086ff1b76220437e470f832a01e43874881825e36cc264803517b6007c04b83051d0e1a743498eff028a048a37fc12f1b662f6c04b84c9006a2d0400f830506a6023434e8693024605140a78ee3007632a2097cd330dfe04bc6e383258986067c863412f8dfe025c1828bdb064a04bc6dd913f09660b5403886fd814e308a097c12f0312063c863909b19c612546e08e97184601c42af412f8a521bf439e84b305aa04bc03980711b92338c61181951c710b560138e4d05a91bfe69980970dfe22042df91329103067c44046ff97b6009c04b83051b8e0d5429486ff0d4202340c480af11030b2c82683328e030d4482a46a38312397233dc4d302ca1c0204bc0971a65157e185867a8a4b062484d409781522f6c5a080970a4a371c2dc85bf05a637042af8dba8cf70d442d9c4af20a914962c88b410cf636ec2e285b30a4a37222a1c4ab06aa41f2292cdc11682220429284ab06aa381c37e873d0a8519ee1a9919d037a06fc47a88dd031e338c7238ca9029641346e04097812e46d22b0c1890ac1025e5ed91a905a6025c6e08b410abf19ec00f80850d3a1bec894888085a701cc038918119c5025e5a0801f096e157c7848ce3195201cc01d82d31b760f2c05383771846069c04b86a30d363a1c0c48cb914e10b4e169867b86a22202169cb41096e3c24654803b0abe338c0398113003e021434e86990df61a4c4408b4105860c34169867b05aa016c06184b518d6372c0cf8b44a3532d045ed91a9236b02bc6dd51a99b8e0d4c4e5919d861a2202192c35306aa36ec1928db2910339a46d9482d99c6063c5ed4817845a205a21cc82d10310a4e44084390525465e2128ef8a3230ae480e86e8a3034144611516d895e15d28b5c6211b81204603e8186901f204440982cd101d45a645482cd1169436686c88709f8728147e189e49d4f125c75351658a7219328a5c1891089443624b910c9f770aac2b485731f75451e435854110bd450e4e191278a8226ba52dc339224d22e67578b40910f184452d48358e9e221c45c431385e60c4a419c833059a))) (q (q (ReplayFast.packedGroup 6 0x1f74276879c824f004c70a80a71e49036e21a8f530142438a009c7cf00260fdc06d877d07ee1fcc2158e990fca1e5413a84830e4e1bcc15f40db8f5e004c74c87fb0fd209d43ca80db08fe1c9c37982bf0f2a036c213827521221dba06dc3af0f2a121413a87270e421bcc3a28019057e1dda00cc057086a0efc7518e610ace139c79640178c523472009c01307ee3a6425184990ab5004e25180170306068c0c38e9907ee1ebc1f48603024e085c00987c30fc61de43c6842b19c5004e02b847b058a003400c80170026251411d80db0c661aa2093c3f703060fa430181a302d2127c7cd85670f9e03d402b847b07a20b241fb83e90c8e118c23287f50f5e3a640068019002e004c4a28ef90fd2015c79a83f70ece1dc41d784850e361c843698745036e049c79647718fb21dec3c7846b0fdd1d9e3ed877d0fe211ac3c841b7801a006400b8013036e0a5486f449f893e004c0c183f707d20ab40a1805708f6180c06d80f50592191c0d1826107a2118c080800d0032005c4a28ef902ce18bc40580848307128c00b81828d7b2c7c32ac30f1a8d0fde35e87810caa0fdc3d78c59011e3a643e287890f860aac3ca83ab1ffe0eda35ec771100919567e787dc87ef1dc47e786550fb21e2c3ef83f70eed19563b886550f06195435e8e990ef11af632a87fb2196159c1d587c10edd195632a87fb001a006400b801307ee437a32ac7af18b2023c3b887fd0f2e3a6414a83b70fd638c43ca83ab23a10fde21582990d7a3c0c3b386550ace3854792839d011e0fdc1ef491186162d1a44dc05708f6189c30f80da8307060c44ac9ed0346209a441cd8918da07b46d446858d0a220c48d829912211a163428295211d1a1644d829711290f6e1458684850f0a1c0e282b90dd21bc436f8eeb07b6120a382c64701ea11f43828fb097f303045fc4f39847e059a786c46f0e8e393a2bcc3c90af1383638f8dbf9dfa034c7e44c258f520a6415c498787563ce24bcc42108ce120c38f8efd232d1a9e10c8f188c83190413b8986888730943538e7c87b710fc21e824e847308e433942f587b63834221410f85ea0e9421380d1021e4102190c3210652107248fc979123e228a6b0cf0d1ad1165e2cb8d4f1ab216546ad45979b7e16642cb8d609b7f36fc6a849ad913a05ac4d64f3b831630e41ec8cbe9e130d041b84ef98156027c4a790049dab06446b24e259c4a3f7a766c18f199137e67128df89d8f01643574ebb878e3faa1c2c46d07093ad62f583868ad715ac8db4eab8016006405c808c9d47015c1df8e149d330b1477880569d2f140c8924e8f8a06059a16ac4b305a935c67c3880b901635c2744c119022e23c2743d0f70ea1031e06380c30cfd39ce739903e9cf705ac4484e738aae1ee2735c49d0a0618147f24d719ae2319a560cad315820f6452b4c7d83da31f2730c2c7058a0cba0eac33901ee006c13681d514b522e61e190e4829322e40a448939412224c45b4e5d88d2119c4f14cdd834633740c34d77a06a35da72bc45f089e0db2719c0bb03b504f67898f62827704f409d849d1d11382e45b89e5085e281a704d1050c39372e00b800f0012412a4a3c4bd20f51abe21580d10d5e400a3bac42b01a2251c80143e98eea02946e5438585b60fa41c283c50bd63d62703d1ad0905372e24f84a30b0e38526e0c47f076213b48d64dbf8b26354a6d7c4070c12404253cc3cf14f10b8e1718fde82e7165c0b946ff828a1bfa380c30d0e010cb6281832c86f339841bc4dab803e3a1a192c0470649361e06c91c0870b10d41c24bc78a6e2f1a6a5c14b1d1d34063028fe88a67207c2994ccb894a332a28bc14b0a2d29b60a58a6c88ef11dc7d249f78ada27dc5064cbb853232ea671c0d1060d337e1d289a88f530a643d442a3851a0a8a65dc2bb0f531ba43d48e311dae10fc21e90c099730ebc42f4ca798ae351c1ec8d629947108483f46218ce240c43104c35886618d25ecc9bf1bfa468438d4b7188e243a24e4cf1f1d7524664e489188d532ec43548d6496af35341a88bb0969f03bc76346379f462d5c31b4a4395822b3c1aa8a4288d710b42354a7d969e2ba41aa8b608d530d546a6446b88d6032416686a91df1244e115829923210a7e489829e92b7293453e81eb15252216212888491b70a6484648c9938e25ec4528f3b12b108ce11989b8907b04e442a456f843a25421bcc3791079061671f818506e612547c442a590ea236c464429f853e41d44ad42a3854a0a8a14fc56f053e223a59dd15b1d6a1ae2342c28911150a0e24d849d0c9907d60c48282800b00e42f280050d0a07340fa488581923c82151c2a311092ce66a58355175d207656d881d16052ad620c8e9894e301ec04e470f8e1e29c2559c19b136d0e7e1cf83ab0742267a3d5c0230f5529de2028417208529ce05d81d694e336d459d830f1b59268e01681228e2f11c438b494f858e0b2484b48f596e22f441ec8bd88ccb0e4c33282fd1f6d0e7e4d1839f136904be789812e8e7b055425e86cfa1421364841804f0e79152e3678e088a8f06240c1448b8a8e122c2a548f38836475a244c30f0912379246eccdf206e2f4a022c041008922e60169122910300ec771411d823e047424a8e0a908b10cc21a8e66905b11347394811889a3daa3dcc44f1f1d04a648e8129129d1cf60268dbe8e77) (ReplayFast.packedGroup 6 0x8648ae8a7907da1ba437884271c623bac37791b3090a023c1d78e2113d137ee13a821901aa0a448be4a7984ea0ad4111821922ba1bc47758485075227e2377c275056a088c4ed46a788661d1c72744c58d4e3e6a1ffc67105390ad6262893704ea28244a281f501ea0a4408183ff056a21a44f986ed1dfa465c4fe8a791c1617fe2198c5e898b17fc10c916e864313143778e37064137e62498e6a9bef454c1b94df183ea0ee24b2c42b12c9372e05f801a870303341c044f58956133c0a584f49b6b130c2ae45499caa15226d4cd3b193206946624d89898634c26bec4b31d21331e1b7836d09860d042ae4ca7998e358c0c78bae97ff32dc685818f173908361068ca68fe710041e987f2977f1f3c2d949eb8b9a173c2888672922712f42e648b990360dba3d2c4af061e352a394cbbf16f607ac5ff46f598b634440f58d6a8a9b215441f86f510b906260c482750a9a1ca45048869138222dc4f990a912251ca63d289c7114a21544dd8715020e10ac4df897b05c21ca44d3871b23851e9613a87a5103222fc4588715116a0b8445483a5217e0b9a3d2c275020e07d42ab90d905321ea415c822b10ca211c75f87a508ce0e9443388b910b9153613a854c831309d40c4854d93ca27ac456885f135e08ac612418987820cfc238873b0a9a154c8c180f5090102860c480a08b5706242d54d31831239fa671c18922191c160c4870499bb06248bc482799ba209a3f2c7e5104d1f8e3f1882698f33aec4134c6d831238923efc7df104d0e161c2882698bf06246fc447988f2209a0eac1d5104d3176739882698b3372c4134621831218824c1c189130506160c48184823b062408e468f83121a3a5e3c18921312e460c48fc2968b062475347db8fb6209a3ecc7d9104d1f5e3eb8826964b062484a4aef83122bba542cf6d104d25560c4895494df06246f842278312089a07cc18901f1296e0c48eee8ecb06243b249ed83123992373c6e7104d27460c48e62936f06244db49579e82209a1f0c18907c112fe0c484be8d4b0624352494f831241324a6c1891c791e7e0c4879e928b0624772492383123b0a21dc18908750ee61dc88269237253441348f983123ed2478c1891649229e0c48f4c906f20dc413447588ea209a417c82f104d226e0c4902c906306247d54825831240c2410c1891c71206e0c4902a90170624804480583122d12401c1891bed1ffe0c48e408ffb062471f45658312159236bc1890dad15462a8882683430684413419f833e209a08bc117104d04960c48124833b0674413419b8336209a0ccc199104d06560ca8826832f065c413417b82f6209a0bec17d104d047e0c4811e8243062409041c1831207020bfc18902fd153e2a78826837b06f441341bb8376209a2abc557104d158e0c485628ab3156441341198232209a2aac555104d046e08d88268abb06242ae41b98372209a0bcc179104d1fee3c48e4e856b09f415a47f38a1a1fc63e7863a8fdf2b5c0c58b008f6b1ed469847eb9fde1fac69847b5994e06443da47eb9e761ed2001ce350005028608e80a08fd31d4410a400d801a3c323f2c00d1d111f8e0068fd88fbf00347434385801a0e120eac00d03a904f6006813c825f00340974665801a19920abc00d02ad1f760069022811b003404647db801a296a3ecc00d209d1f5e00690468fa700347bc47cf801a3bea3e2c00d178d1836006860c8f6f00343db46e7801a1b9a3e1c00d1f711f060068fb28f5f00347c547a1801a3b623cec00d20d91e6e0068fc08f2f003447c4795801a46223c8c00d1e15120600684808f1f00347ab478d801a27423c5c00d11e1142600685088f13003487e4751801a1d42286c00d0a1903de00680f68f0700347d44747801a1d1a27ec00d09f91e060068f128efb003477a477b801a396a3bcc00d1c450ce600683388c2700343094777801a38a2253c00d094d006e006801a8ee300342f883e710491dbe6da819117d508c66ac8d2b03222ea210dc21b0462255a2efc66f0716177a3b3c81b043608a411788308a370c1428d47238546248c45346d389c2084a2b8c5711042235a353ce1d0c0619e224fc49f1879145e54287231499129667e8c4707b233aa251c46d0f26404c1f7449f83e2317a106c49f198e08341ec8c38893f063c3da4499893232dc0f18c388933380c0c781e3173911fe187851687ef265c68581e307a10fa62509137217a17ca164c2c907d235bc0f58d9e87d30b240f881e31af90f467018c42859331e462e81e518c90b1e879898c858b22ec140c541115908368738b90836f035435341a38756034c84541838dda3bf43748ed71c623ccc6fd8eac824f124c80b40db801a3f2a050d02b1129015e1408826803310ac068829104421944072400d8ff6473c006880280270a14334860f0301003600987fb001a028474c83f713c61fc43eb84270031004e74c87e9002602bc16290cf09323a641fb84a30ab6049c02b801308f612944a787d10cea197430f86291136198486b80f51c5e44c40a7820c8143004c02b82c505920b1c1df8f53014229ba006c7fb07ae0034093856700263a641fb846701b61f4c3f2903308fe3704390879b0e8a06e43d0859a81b710841fb80190ffd00360098e9900ae003416480da8033049c2b38013203e0ebc390874521d6167441381b90032)) (q (ReplayFast.packedGroup 6 0xfee855845d0ce215fc1e083839f7a172453b8664867b0cf41d08295012a1d4c086897107f60e0a45cc4691fed22ae2138f2287d312541f448a7802a3aaa445c6031b5d1e9601187a490df06f463c483f82aa251a3fcc5db094d06164f681848fbb41a45b846658cca1f7217ac0950ae60bd21c5c57d07151e561598f708f27226c44a478f80a2006a3acce6712ad154e2ab836e897f2d541b744a18ffe22e201fc03f01b51226186826a89030cfc2a9848087170bf427f8f6884e704943518912844f2014478894d22a600b41c582270eb2250c1398615028a315c2508ce30b2214441a684be84e725341398227100a454c1c58759233e250c0f1878f0c2a05146858d050942338c2c88511069a1224684478f8eb2467c478802d16211d668908226897f3154579848918a10fde54f81e314a9089e139837922a620142f890bb080611bc2638f9d226e44b471b838b04e6085c478802d0012001c89c822707ee128425f81f501ea1e3c3ac438b8716126647880090f250e2e29f8273100a126440285db22a61e82139c8f10012454c40284c707d2151c40291530f42176c2ec81f50f2a03f41c582730c5208fc15686728f43250c85e91128d87121c361869500760c3c02e472b993211fc6ac4687941e284423145d59432285c23143e195162a34231438b87c20e2c5ff8ecd07c2454c1c590e7058604544a6879502c605440a288f1005a007440283d1198a2c7c64c8d59016a01cc187803b099e12bc2ea868709c60724243816f0e551e56478800907c2265c3c9d153100a131c1f4854687c323b407e810307c2176467186ad100a454c25088f1005a1e3600480070eb302747e644a1894215845a28793121117564a6814511e200b48a9838b163e351c64c8d5900763d0c18784e2894344dc453438b91e200b456b880516d60074004894d22a62e941618bab09661d6425085d50bb62e7408a81e3016a2e7c0b1815117522df41c5803b099e151c5c5852702da3af23acc3e108de250a37fc16122990e2e3b9915315ae416c5d2428784ee0a1a1a5c38b069515c637f85708ea738c438d86b70e1640841f88f368d072b2c53a8abb0d0628f23a7cd1b0b26347a3a3ccef17260d5467346f19bfe313a377c78122ee1832376c01500220272036c30500d91bae11e8511047d1b8e1858027095e09aa36cc35109e109ae1a8826a8d4f1e0470745ff89ca1b9a2fec057055d175e187830b16590e163ec83848b67001445b442f84ea2d3a1ffc8ad08d227321fac275102e0ae2151c6850e460a8c144800511150fce47e8ab6876f22d400289be827707fc09d43a9885637f438f8dbf12b10e162eb90128703383479f42e3804e393473a42e186ce38b215ac4671c110816102823c84bb21ec00288d8844722ac00289aa8217069482d4109a286001416240eb99b2366c0c78bc8800b0014075810908ce09d414584211fad042608580051296219c4158005048a07d4116894b0212088c07580ef10da10cc15a885f070a0e0412e885d08321d4480c90b510c90ad6002827501de03ac2348e0084bb183c23e85b3086611bc1e783850ea60e0442e901910ca443c17f877d0ef21ab2085c005129603ac077828b04ea1ac475b82b908d20fd437486f11c623bac1ef839d10ce001412281f501d6252c11181090c1e11f4077882b0216217c432879507722174327886a82130424002824521b10426084800501d609d475f8c250dc611a44a581e5031221aa084c005048a0ac4075828b04ea164433a80ff18de43640848c2484470014111894b107d04260f186e281d703ac43440ed83fa1e82075c94b000903964a58868818b2454109400585c2001406280eb056a0a54072893281d7219c072c0c504ea1084233909112f220aa062c05710d208ac8ae86ed1dfa465c4fe400585c20f3c1d483ff0bfe001414282950e9e11f48b9870911ee03d4237825f0b4624d412e842f03a224ac171878c800b0b842ff83ff075200141d48868800b001413a822b05721ba471883b7021203a4705878f13e6025449b400584ea08ac15c86e91c620edc3768efd0dd61b6408480eb01da0344111843311ee1fe43fb8a0908de3b440c183f30bfa030406280e5000a3bca2ffc3a9044625b21ffc3a9044625b41d488690752153433c8709140e43ec50443a982d609d42ff822b184a034415a8285052a24fc323893d07fe24f4262805701ea24ec237847d045610ac13a915d1e421bc40608eeb0d4e0f7c1d48583126117fe3aa854d88de17fc02b43ed88664052170c847132645ec15ac275085603441158fd084470ad411180570432035414881f704ea1d641f682b907e61ba436d8ffd03f50ad610c80d505223c6411180571325088e13a82b50eb20ad410c829104ea0b8476e822285c309d410c82b5184a21c2111c74710ce07d407a822303ee11bc17086710ddd0b8615a821901aa0a440fb827510d63adc15c843f0de2153477582e1197212123a3c2b504ea1d62377c43308fa25147c088fb0af61d1a111c6ef04ea0ad411182190eb2309443746ef83ea086406a829104ea3adc21f8275056a086414882b90de23bac24282b50522086413a82b90dd238c48d9808f07da109c377822313b627e408389df231a24b24fcc3a113f1276e82f89da8ddf09d415a8223141637ec13a82b50446) (ReplayFast.packedGroup 6 0x2ee45bb411188de3372075c0eb132e05bc088881d205205b45c7818d178105b60c7819119a904460b783d3132e04440b6818f1906053c08f84931c86150c605416d9702053c08f86fd22bd04460b783d300460b0c2558111099e00ec82d81c9229e07dc1fb8b8f031a149c0d2816d17822f0c2b281c717650fde0b783d30076052c18780230d2e14a21e9c99707a6063c0c88cd7120633521e9c997178a2e3c481818d127d072636287190d7e1be41878de50a8213d20b7c99719b62f2c0c580731b0a40a4481881d1b1e0c3c00f82c3095e0f4c6cf9115028a053c650803b09c600ec2678113229e121c0fb816f0dae35bc0e3c1c703923af21e9c18b1b0a240c6c784af0bca0f4c8a5811f22be31941648493000e468c47e86f703ee38d48a7813f19410f4e18782c3022605140a78ca1099e0f2c27b85e90bce1eac37b8e35092205bc24343cb861e1cd434a8880871312bc25684ab1bc108e675787730c79087658a8ba11a5a34ac60785431a4d08560fc88548427269c13b898483f309dc42341dd8e160e22085c05b046a3b8a02fc4010816103406283cf1cce077402f845708920dcc4f181f90216084c05183cb07360f4c10a821d13021e0c33a421d83ba017c1e7845708920314733837313c6084c20581f90796028c1cd8239042b03141e78e671485084e1e7845708920dcc4f181f90b8e290a0fcc617146e28fc1a78a3883bb07e422d844903ba04120fcc19f021610342008a6b11da253c31d81e10cf22aa452b81f115a507860df897080bf0f3c0628e6700be078447681f900be07840cf840d0802042c4a788ed0c760f3c0628e670cf22b020fcc5bd1581078602f81dd9136067a02fc3cf07aa44ec3dd81e103ba042c1e780c51cce0f4c1ea840d081e06748128b6d03b6017c10a818f029e28dc511894d07b229020f0c1dd079e03147338a07233e1cba0eec10b03ba2a9c54f81e1033a0fdc0f28805159907860ee8a9f0892116c55681e100be04140858aa7032a20140f2847883c32ab454f8a3f079e03147338abd08ae11241b9845b08b2102c0b4824b04e22b3c05780a30c2e0e54561897f13120c2c1d38ac90b86262a0eec45708920f3c0628e6706e6042c22d845903ba053c723805f042609c44ad821d03f22aac54d81e1154507e672381f900bd08761e780c51cce1a1a109c19d229644540c78a1083bb087407f845708920f3c0628e6706e6116c22c81dd032a017c13882130d0f28dc5188a2d04963f12109c45908b60654138805f081a103c0858213079e031473381f9155628f455141f9804e0d5434441dd843a1034207810b0426115c22483cf018a399c1b981dd0d0e1d0440281f90f4606440f28ab08f470f3c0628e67146e258c16689608d13391435086891af90876224845b13da115c22483cf018a399c1b9821d033a1eea10ec10b081a103c10983cf018a399c4a7821d154628bc50e8a4f154a0d5418780c910ad08763d1821d12ba2384516495d83c607e452448e1879e03147338a9b14362a741aa830f10ad1e8e1e780c51cce1e8c47080c903c620cc54d48e1879e03147338a5114a6284c1aa830f12b91e8e1e780c51cce28dc51180c910651d06517819115411a1e54c81911459077652e8191144900a616180290f56458c37b410b82b60f3c0628e6712e21d040ce91152052452c4e881dd11c21e8c22d845908ae0f4c1ea840b081a103c2248401146e28443438a3b204a094c0ed81ff00be28cc0858a2491c30f3c0628e6707a60f5455e8a0f143e1cbc56481db03fe0c3c530814b11c11e8e3a0815b033a457c0048f55092a063c2a3805e83bb452c1e983d503ba1e8c5078a11031e017a4b8c81b033d256e4fc8aad031e28c2481d153033911e652081911599031606283cf1efa25c48a98457089211e40ce8b55006a13241e983d50be6276c74d8903019e256a4b8c44908b604141e780c5006a25c251eca9b14be092c0fc8948943328a45408191151d27e60c6818b147d03164fc8a07018a00b451e88f10dfe286251eca07060a0f4c1ea84490e820bc40d0819900be20bc0ee8a0b14220b545074a178102006a3a0ca070f750316200840b066a281c4fc845b081a103c2248105142e274453781630a2a29fc1bc80c50e81286653f8a4d03e22a4a50bc44908b6281c082840108160cd425e830507a60f3c1ea882f034206640ee85f300be282c50784b3142201cc7544a11944629040f58a2c941f295456681eb153d282e55f8a5103d62a6a503c3cf07aa44ea4fcc3cf07aa44ec205840113f202bc19842d580e60b524fcc45b089227b6814810493bf017c514818b1501276e33c8a9492e30f5406741158222044c08a8c80893f127c61e8d0f03c634824abd0cf019d09e6308827909c9251e188830d17c524fe6c2818f1781175e18885d71b190dd61ba875c927b23e447d8df69247248c231478f881e102c1ea878e927710142048050927336f459f814d1b0924d65f6818b19dd24b62618031024124ae4958b95032233ca495c18d03162fca03ec8f904ca01f248ac5310986158a21dc18d179505fe0c68bfa80fb23e421d807d02fd244e4c1893891fb457c08f800b1d2523ee577800916cd1d4e6998ed5176112064e8881b0b950e4676783910901199611a8f2e8b9308847884383a1561174338857f0705))))) (q (q (q (ReplayFast.packedGroup 6 0x2d745ad86d9169905ce03987011bbe32ac0b98ddc849f04b46578de70f4a376210dc40f082a097a106c1bf057d07ae25783ca82db05b42de82be82db0afc133913f22a60e3c0fa825504a60a1401185910b8e06fc88a914b0222457c10d801d0486081430a80a303d6093c139816d0f4a301a0f5c21b042e0dbc13a826b03d6063c2d9822313c63b744d741eb854a0e240f58b8d177606a4106438997fa2f9c5f78b9907a62b9a152c2a30f4a2b52135c26b16d22dfc0f58b8684d7063c2d98c8b190e13c4642416d871205b41278273061e1e941358cae84cf0afc89f805f22a607d412a8253048a008c2c885c7037e1a0c19991152296457c08f821b000e007424984a9048608f41338633040e1074181837707a20a940c78ccd188207ac67a43d184e62fcc6f3848916b50e3e330897c856f2bd440d84c3056d0b563ea89c0850f10ac14342c985aa122a15bc887094d0a965db8b7503d62fd210dc21b1876063c16442a3987e063c5b9420d841a2eda0c9c1930da20ada139cde118e207ac6bc424f96be2bdc0f58b2683b30a94002887d10e505de24e8497037a06e428c4023871e093c01180ff02ee189424f417781fa040c07f838f03b2093c25e81a100ae008c339867908fa17042d48eaf033202c41398155022e13fc284853d08c601ec24f81770bde368c04682ae84e70e3c2b88b5504e6147488982a284e719e41c782731d6217c21c7c63102c6090a16ace5500010a8e011824f093d09ce01181d903420c142898a15059206645aa8c3b04360b5427b424f833a076601184cd129e089c4aa849e80470a8c01181d9049e094c8ca86790b8216a47cd90dd001609ca127c1f503b3008c33c85a900ae0a8c0ec8243047e07f428485d483b30a8c01180570cf216a40e181d90baa0a141278819000a214c0b58850849f116400283f50dd21b7c45b800504ea273421f843d049e22620ecc65b0c86197c32281d9107e44c21c6c851000a2052011c5e9033a0a8c2f48057071e008c0ec85e10bfa1752011c2a30bd2015c31886230046190c32f86451c3244c428680112105008e2f382a308fa17a402b881f071e008c75780ff233203f4081862f0c46107431885d508c60a1428b83d100f60e3479843d180ae02c41ce85df07a200144e0896512f50f460d088a504560f42011c0bb14e6008c70c8658871f17a4151865d0cc2015c3388623071d177e42a8005103114ce117822910a90e3e23e84bd09a6207c08180fd0a66118c253864b071e3abc2ef80b08c9703f4269881f0fb9145e28b8b548bd30a8c3388108854717a415180570ce619d42838511023d0a8e15186310ce50a8e2f382a301723ba43398031120a427406742a385460ac43788d148c2f001440b45e98b8619d22f3c5db02ed0b8e3c0866e841701cc1714023841629ca010c02100462dca2eac66f0cb243b22d9c3530e8d145e28a8e668967009c25983551cb113de6c88c6303d635b2172c01f01050a3e113828e8437086c17243ef88e20dca1e8cb9f189a34846258d171a3a0b8e1aa82e286b3345c68d830f162504a609488ce85b318a433c428f932e329c0f88e9c8437086c5de81e31799086e0f881eb176508365da8b7f20b62b62084c2bf06b203fc113810322a60fbc106821b127a042210dc1f5057e0d6407f82270206454c1f7820d04ae358c62b81eb1a1508360fa9153044e329c27b90e7041a0f4410d8e9f03e2094c68e86ff07c22c7c6d484cd0e5508368a990e7044e07d4653820d031e0b6461c86f703d607c471a8cb7132e094c37f83e1197a2c0463f828f13a223f466181f7229d0a3e37f8b0122a6439c25a8027028a058c66186c3229e0f2c14790ee89ef089c6539153041a2eac5c58b6b174a3efc0f581f1173a265c12986ff07c22e8c56b8b7d034a1e9c5d484cd82c627421f0c1ff02a223f21acc2bf03ea03d407f81031b6a130c6c486a3044e206c8a9864b0a5e00b40a28359093e058c1d48af513b6282c30a83e11522175428b84cd0bcd0ea623e8675152d0d660fa80f504a6131433a8a95152e2c9215fc2bf0ac2040c8a980af198d071e0e3816e857f454c15f80af06dd0afe15f89af000a22b215fc561057e02bc27b42bf84ea0d64502886b08d210ac24187270de60afc4e14359815202bc33a89450cf21584084810303ea03d407f83590b6627021acc60308fa09d423483af117204b4561871d0e4e1c8423187070de61d1419d83590b3e166c165830f09ce159c19990b922e619bc14282bb10920ea44d044f792061f421e5c30f099e0f2c27b421b99f2185c621864d229633842f481ef0435193667c861701fe310a30bd15319d207c40f58cdb199e1bfc58585e913a223f467981f703fe468c64486f7099e052c71a906a8bd3056c66245e7861e12bc82287aa8acb35946b485951aad14a61598fdd1cd913d6296864c89c717ac2f68bbf0602129a256c2850cb20602255cd2503d2340a17ac23b0eb90aae15582f4892319c47bd4487935a26aa23cc8391cd9116645287ed138910ee44c816b1331103673d897287ef1e0433343d3862245b2116c27d04f5087e56d818b1605086e10d821f19b606445c7421f831610ea10dc93f19a907260e48229045a086446341c98436235c10f88c4838f1ca40c78df31afe07ac63d416f99a6311c0f58cfc82db) (q (ReplayFast.packedGroup 6 0x664002801f1992327c0398083000a066466481a10d3a1a6434086c70446089c7a581c50f0a3442081c05f033a00145d8400781d6002c02f81c702a2001a05ec30f19ed015e24686991b55002e02b81f5020606740b780eb020606940e385ef097a06740d0805702b20664002881f0cfa1d7c7808e49017a42f4315846f235e004400580bb08ee05543898f6503b2114c53d8a4514422b44531801f0211076620e873b0605071e0ce80051ad506960ce80051ad6015c00281a5233e44b48c98f00834b06740b7c00518b6078c6884103800a017c0b740eb80ae07d407580ff020505be0ce8d22820700140ce81f118b503ae02f819d0bca001407f81c701d607fc37a40eb838e03fc02f819d034217940ac8199000a03ac5878af915d22bfc5b081a5004a43d41a68a7d22163df2075c1c701fe017c0ce81a10bca066400280eb028a2d541058cc91762359435481a504b903ae0e3810301fe017c2f2805703320014075813102c6002c7ea8035041607640b784a503fa385c1db88cb11a6239c1468ce483b300ec0e381f701fe017c0ce85e500ae00140d2812b0d7e1a6c127872903fa385c1db81d917bd069600281a50dea07f46a0420b834206640028c8d196a30dc5c4820b195903ae0fb819d03320014075820d03fa33240d0800504461afc3648226849f01cc1724227976235946a08073034a424a111d14f1abd08360ce85e507e9071e02f838882130d3435690f5034e1bb460e40eb833a001464f405f83ea015e08480eb00ae03d40ac8199000a454c4a780ff188e2be46398c77095e2dec52c805f031e01cc63d8701098631d42df824f1649042602b810914d60df2084c0eb000a316a075c05701d6089c0758057129a083402b40eb81d6001402b81c7098603041fa825b07a62a5c54a80f502b2040c0848af50ac61ab43c641c781d6015c08481bf103503ae0608057038e0df44a78253021206fc11180ea881f2d846f18def0f4a32d2204c073003e1a7c7a541c7833200140e343f5800a1bd20acc159000a40a45d843ed8a963a920acc005205200b475783d3034205645aa83ed00e6102429383f4881301cc6f78de30abe02ac6f543f5800a12cc6a643eda05206640028cc882b340a40cc8005199240a40a98145005a0f4c0d08eaf000a357c64f8d65099e056404f8c1c87a71a8c1be43d182c2090a1e5c161134507c60f88d2286fb06640028d651d9a2ec212bc37d1abd066612b8198876f001486e8f170cd10e3e3cd85ca84af07d424c8256854b0024152438d88ce10841c0425781fe066408e8257000a083437a438980ae0abc0ce8057000a06046a0437d9aca164c6b44375806204c2173cd2914ca34ba16ace531b550afe2038f96856f198433a41eb829607aa15ac27d137d0a961be8546854714c42ae42759b4a07cc633418d91ba24d40c8818d1725088e10b80af0546015c002827516aa044425087d10446278c85189ae8547206c02b428f889a17645134267937626bc4e087e7134d04b6133812d1b9a0c3c6e9426784ce2d0c1888dce84cf0c34488421b9a720c2c69a41c390aa22944ac89c10552271a0c4c7fd124505b60c88ad68293361463481e31ae504e6660818b174d03f62da85a3184e1f4a011cc1b18220f646004005800a229410d8005020603fc07e814902da008c0e181891382041c1338e5d10aa26fc06481391c11099e0e1854d0435070e00289c10436001408180ff029205b413391990c52187c0fa81a104ea21544bd892101a210ac077911905421acc7188f030ca22594370871b085e1c94769839d220e25640e18053135e4354058873b14e20dc2133c85517b225ea10dc005054627120c4c0570476181c10d82270c760e1c24f84010806102412982b7051d001600282a301fe05b413a88b7103222f4115818900ae042433888bf11120a5c1138edd233222d20c4c005103208ac15188bd116e05240b6802304ea07d444c81a1050e224411d860704ce22ec33888bf100214d423488b5031217941394267800a08ac45b82751c56099a151c10301fe03f413a86150cf20b540028617116e206421482a3115a11a478f84828547001445b8f5d116a09d41e3900b11520a8c1c888b1074a2722151c005116e09d46f888b1074a099e13382e684e710cc4b4426b8bd617b43c4817d094d061e0c3858d1fe9097600f90f4849f11c42b0414984ba093c139816d00460524127800796aa46ac89187a1000e44ba127cb5501fe446c127826a84e7090c746821707da09ae13a826b071a09cc002885484e72294851881284d709d41db826b114a428c45b426b8192001415a89c084cf0014866416d82da067212fc8091019093e29988d9000a08ac40341738f7a0d4467f8d8e82db008c0b682bf0b7a08340b980ea8437086c83c40eb823a44548af811f01d6001c24985710ece04fc1ba4173841a0afc2e385b10b7a164401182431d1a18548a9811d227e452c250811122be047c2bc8007003a124c254813f02e6093c0968267031e097c5f0426799da321c5838d4a84bf2e0c3d28bea849f093c12a834f04be2b942788ae084bf063c58686d916110956582818f15b9093e12782a304aa278c1a9894713a50956064885f223a21a2127c34f061a272a0b9d153049e05cc5fb8be5172e2e145f983d315c505ce8a9864d02e6) (ReplayFast.packedGroup 6 0xa1485389fc83f309dc4c880c903f103a613e846f105e07e413e846f105e09dc082889904ee034407485f8894734e458b830f1a690a96402915309460a94236893c854b20148a984a3054a23c2251c04f168a128c484415d88fa05743338af50f0112962528d3e8a2f003c0048fed04dd142622f810489f736346cb83550f7913de27d81f31f19125624a8f5a800b001448742e7800a0b9a278c0050e1d133e0028716896b00144ef421d800a0872255c0051ced0636002818c8953001470d44a5800a12aa250c005150511e60028478893f00142944499800a39b224bc0050f2512360028794891700143f54489800a45aa23fc0050f6911de00289a488a7001441b40a1800a028221ec0050edd10be00287048853001444143f5800a35c21f6c005104d0f8600287de87b300148a041d5800a07521ebc00518b90f4e0028c58876f001447a439f800a3b22056c00501590e2600287da870300147d6437d800a344a1bdc005189103e600280f886c70014787424d800a0932195c00519650c0e002918a85db00143cb42e5800a36e216bc00512350b560028838857f001481f42a9800a4522146c00521c109c60028fb084df00143bd426d800a1dda134c00517a909760028bd084b700146d94253800a349a127c0051b5908c60028d2e844f00146e44223800a31aa082c00502090846002826e841b0014136420b800a2cf20ffc0051a5507f60028d2883eb00145e941f1800a2e820f1c0051629076600282708397001413441c5800a2ca20dbc0051b0506d60028bda835f00146dd41ab800a32a20d3c005168106960028d7483430014611419d800a186a0ccc0051b6a1e64296852f1506277c231416d82da2c7a0c9cd51000a34a40c88ba68317001450c417f800a08c207fc00501fe3ae20bbc34322c105c619f874c82df03cc41d41598602107402684e4829b16c47bb4149800a476481f413b9aae35341858d5e82431df433940b5800a34ca042c0050109017600286710109015e3a88210809f001444a4029860a42c2012c005029a2ab45578025097a1cf40278ca4804b001405a805717ae069459f801f02b2308401c802518d200c401481991b7a04ec0278ca5029e04840b78db102920174182817f0a8a0d8c8c2414980e205220b7c01f00e20c3c77f81498d22051e34d8082827700140ac8c21034a2cfc0148bd7033213246d8830f1dfe1a4437c9129032502d60028dc3034a2cfc5eb8159184202d4652804f0366132425e8db108fe36f205ac0051b86069459f8bd703320564610814d029e391c67081c1010f3a9416a86cc80af00140128c69006206640a68127009e32940a78122809f00140d28b3f00522f5c0cc81591842013c0ca805719c1013e002816f004b06640548005033204ec0a78e47016a36f46708bd7004a00a40ac8c2100e205345578b3f015e07046db83ed0622370c77f90730d220134027869b0df2021c894834d033a36c209dc0050332064c0028ca517ae00940148159184201c40cc813b032a3384246873e8277001465281a5167e06640ac80c1184205340e0815b02be36f45368149034e06cc0d78ce11b86369c1308824805300140cc802901522cfa014c005005236f40a280b5194a051c6c28199027605c43168177222505c60028b551b6206640ac8c2117ae01c46e284b50e02064a09dc005005236f44a78198816b001425e814d155a2abc3674029800a2f5c00f8053028a056461080710332139c0a58939194a391c670818b005204ec6b98b551b620b0c257830f016a0b5c37b86c722c6072c0b840b5800a2d546d882c3033205646108e4719c204ec6b9811317ae007c01c807107ae02d4634832b22a102d605a919a832702bc6db4029800a1ffc4a6914b1b62371463483d9005202d41f08d72831700140d681a70356370c65291871b4d05be4018c6882b300140518d2c829b001469680a3000a06840c5814d1a5a41cc6e1816f02b23f846de8db11b6e1644610837b0dc62f5a0acc00502b10536002814d02b3371c2e38d2c829b07140d08049016200140e28b3f02de36c46db830d03420124610804f031616440de81590b8616c46de83331b861cb41bd86e311be24944cf814d036a064a0cece691efa0afc741416f800a07140d0818b02de06dc6de819d1eea02c20b7c16f038f0f2473441b7800a139c0d0818b038e308482c81b70b99071e0e2818b011e06dc05841c5815202ac0e281a10086062c84185cc838b0684021818b20e506de3ff81bc8343001465281a1167e06960548198834300140c58591034236f43d28b551b6106860cc819d800a170c6e34199800a34b20c5c005037e34b20bfc005060a0c3c1768db082df001463681bd1a5905660028dc6822b0e7c4ce8cdf1355040e33888c90ce2224c338829f020622fc4cd81b712e9040e08188990c822242081c103184a04261159026820709dc4a482a9042903fe07f8cfb03222e6a07fc18b02fd03ae002875280bf0e941c0403b9672358a00ec9bd13660e844f1400b96960d545a9400796622cac1aa8ada800b03fc002805f034206746b2805f03420674003810301d6002c0848b5502b2071c891801d0f42176c0cc8115000a332462d86a91a9a327c68880731c8a0b0c01d80b50ec105660ac8005164504260ce8159000a2c8c0e38163033a))) (q (q (ReplayFast.packedGroup 6 0x3c447a341fb85ee024a0f3d1530aad034e069871b0e3e1b6c77e81fb03ce2402110c221050d0c960bd81790f150bc62eb8d9482e705cc27d425589e20634495830b062209545a6404d8b9a208402740418082013479c42d79ba20c346eb42bd83b208440e882b2856b1fbc18784a8855717c4665429d801a17c214bc435192103a61e780c51ccd038e115800d01c627f45018933052e03a445a40e3801a0a7416b82ab019208ac14b80e3116e060c15e40e3852e032421285110456119c4bc8dfd0e361c7438f8ed709f23bf41ee80e307fa195c2b382cb10de3fcc0498f8d11590a76115829d01920ad214ec9fd140624cc542829c856b0aac15a82d7941225e445f42b584560a5c15a8f1d030622da15ac9791bfa1c9c3798fd310f50aae49b897911110a7678e842b1cba3d7a147ce4907e909ee199809284eb19e40ce879901d507761558445012a0aac2b48fbb08821adc1fc81dc84d30cfc133cf950125096e1d790eb207622e2128c4890b7613c2105cb47041609245844239809e08a6261855a844717247a340939152024c4b0885d134e275c0f2c29101a9024e04981e513b9086614589648127217445489a70126252c4c24093934e275c23e8647012603d41568211139625e4115846913a63824109c46f0fea030447c882e81d33094074876a83cb084c0f289a6842722a44d389d71976094413b89a704562102103c2291e3907964eb885d03ca11bc11588a9053230943b5827d018220ba0f2c8a912f2274a049c0f5020e11c442d8093020e079450242058532110a049c3c70722273c49380d101ea11c408280c10d72025435a86b70d763bf438587691cfa2754006809313b10796083885b0456041c493810701ea216c0688471020a1ecc59d89d9139e191c77883bb076a1ab20d8c6790109035606a842b0442429a08ac5b50b6e04520d3c1fd03c60c3412941a5861e09a20c4ccb1061e32b208ac25b034e0c340d740ed84ea07bc63e40b5885207bc0f98c6080bf1de46e5405d922a0672006c67100ba180c07685110c6a06c423e81e50af615fc0c4864701ea00340ec805f064a01e404e804b05e2107202fc05f0ce202d423e860300ba017c07685110ce206c40f2857b0afe062431e8635001a191c2bb8217022a03a411c80f503b2159c2f280b11f9a0e741e4807f0fea131c0d287911e5204044f1847904250456338805d00be03b428881b10c0607942bf818908fa18d42bd800d01ea191c0ec820501623f341e4807f0fea0452102c05d00be03b428886710362180c31a81e50af615fc055806b0f8217ac08a400d81ea3f74006919e831303b40c4811900ba19c40768511036240ba0c4c05f0ce206220f2c05d0ce203b428881b10f7e0abc24841898c420672076c05d0ce2180c0c4823d01da18d40f2828f2165079602e86710c06062411e80ed0c6a1c2402f857703ca410c02f8189047a19c4384805d0c0603b431a857703ca08142d2857f08fa183471b8207083a086431a82390161086616b8f30840b1e7c0ce41e5929a0fb2076c6710c5a141c07687c28313017c02e86710c063e0c31c84fd0bb6055e50a837a822b045465189c080bf19c402e86030f3a18d402f887f129a06f204bc0f504d9017e338805d0c061e7431e815b0479017602e84350866025c0ab805f086627f443480c900ba107c33886030312264c47b8f6312da0a147954189812e017c23884010ce210cc4fe88690192088c07d843508fa09140c4409787f6017c21a8433012e159c0d2c9e513ae21a44fe842313e5025e02f805d086a10cc33887bf231e27944eb886913fa0b34064825b22fe088a02fc3fb00ba10d4219841f080219c423e805f089a11843238643012e06260c48758812f397404b84830e361c7471884f9040a0694456898d1dce217a0c4c189033a06fc4b880fe8313145c0c441a59cba0b547be80c11c76096c1e681a51f8a45a40f286b0840b3974241871b1c62219c45a8ee71321025e13b80971321017e02e843300be08144f18933116a0cf44f7421390b21f9c430420580be19c414e828500ba10d4219841f040a3f5c21f8933116a274c80c89ee840b0ad43ac405f8ce20a74142805d086a10cc20f846700be3f5c0abc27d0eb1017e338829d050a3e042b3805d086a10cc20f846700be1c2404b89cd1dba085c31b825b1086203c077885d10be20ac7a78864812f084c13b84f71319017e04b815700be272c49489cf067a22a202fc46709ee217c02f89e082af259c4b187e712c1025e23389cd1dba085c10c86371066096a02ec435086619c430180970c8e383c855856700ba1d641334115934e21544e08115137d017604b8647215623dc21a8433083e017415a8855134e270408ac9bb12b2119c02f4097812e09ec02e4097886610d41fd8759071e15542a780970b4a045424c40978ce2183420290b30f36025c097815704090e3e21a81bd08661d64338838f07f610d42b38266893310d42198f7d0ce206bc6ed8213137e0b344d744218bda17ac0bc87e30f1204dc747429f853a126414f425185321ea415e421d83220f2473480b50b8207e605580a5043903a606081ed01d209f40fc882f08ca1464433881910d2108443484830e4e1bcc1284519818220bc23280c913fa22d480187270de6456c4994479916a27f4068842b08f2) (ReplayFast.packedGroup 6 0xb3402a88ee881310c406a40dd8852102202ac05501ba2f1460f8dab00e2031c34e4499878617340f3827a844308844bd44958896142221dc43b132508de41682370aad12465aa90bb23563f6a245c7830725122602c864f076213b438f87031dfa3b14332402f805e0baa21ec0d5086210f2241c1fb077e0e6223cc2211291089e006822688cf0eec3d780b0889b0e3c13d4449871e0352222c591076213b428d8d4e888708b400444418892116c082422193260884423443f801a035221ec3bd03f60cba204c299065d0c960fd8398844308840f28898813b0f3c04e42f1852207ec04940d581aa270a14fc1fb07290986130832482170bc413d40c588ae031207cc285053d007e00f810a81b311f407c404181b2010215ec6490579063e0c78408843f087c004417788e205da139c60704e503ce07980808027004c113443788921a32010c01f00410fce83783f2860b0c1421b42e9860a0ba2177c30505dd0bae18282ea866f0c1428f4093866e024a197c32f01250cc61988092877b0ef404943238646024a16dc2db01250b7e16f8092878b0f1404943bf877e024a034c06901250c7618e8092886b144c04944318a1e024a035c06b012510be282809285bb0b7404944298a02024a212c50b01250ca6194809280c7018c04942fb8862024a17cc2fb01250a6617c8092852310d40494213a0d23c1206ac8bb140a03540838995129621aa06ac8bb0532281406a896f08fa279c43591070e361c7c7188efd1dce265432380f5055a11dc4bc90d1042627fa06ac8bb0522281406a886a81bf08ac06f42999176283443589c305322814115894b12f2194430e8c25132a27fc060827d08de20ba211c3d9023a0ab46fa43c987922d6206bc0d72399107e3c191728803164433c43ed881645621edc515012507762b981dc81bf037c38f43338b2a347a186c74f1a39080e22a81048403080c1004139827207f208ac33301260c341ed811516350f6e185831116310c36199830d0125078e0f18b20861b353c58e830d1a8905b60b68008879337a41878dda872337bc5b0830f1bc50df621e8de686f719b433b433584fa0022129c33504a50d9e0048335061a05b219acba50322351a193cbe115be2fac199837a85c346943f442d7975235641aa8d4483a7182c016801503a60f2c04640df9dfa34347b780de858f12b411342c58b6a348a154c91501d50a9605c82a50c761d747f142a58866033a12ec2a918dd08c647d819a83c30b5c5a441d989ae134c1cc40c58816031486941bd91460e841d5889f064e024a08ec0f503b103fe0de80ff0b7a170c2e38733023a02a411841bf8f62376207fc1bd03c203fc08ec1bd037e047212ac47122a63d42096c12d04f5089e11387230d0908de8a98f7e84630ccc12a8092844f236c1ed8684843b1eb404941f99a3e2e7c5898c8f011230320f1cd5b061e35220e0c2310049061e09b813303020abc56281c1009e3cf40c390b70bee28144e1886b222225ba0e0c7d716de19e46d18f90836b11f417041ab8d7a35620d3c77d0ce906965788c29061e30ca0c4c18915fd04961218124834345c400041258ae204920c2c6110da5049611b8b36823f133c7a4847106da115c228836f0cf2130c1a086750f0202748d341159a860c3c6a7409d88663a843c4403d83d235ea004d153001200f404e85bf0b720e4204ed1530012027408a403da2a604940c28025023e002425e815f05a602742e285c3036a06ac11381af007a068204ec09d00110616004818502be07042e180fe830b454c092c1150011047e00480af0012454c4188390822b02bc1c8409d82be070203bc3350125002603b802503c6454c0048093022a03ac04e8fdf043a17040d2825c813b01dc075800922a6009408f8125013a450a092c46f18be10cc33c409d8012045403b915301d6047c0128125013a07e43128678824b01dc0758025001204548a9811f073a254c075818b172219d48a38101058a10bc10c82c6823f062c02782a508e2052433c8fa1053619d40c28953085d0456004809322a6069a004d15300120e4425e81150a26047a08ac077001202c402791530722009441083ed022900268a98077079200240fc811590d613341be822b1385027623f85aa801302841df83c900ee013c012809d02c608c429b8547024e002204ec077004a0f24042804f077e02741188f3d02cd027628a867880ef049404e90af013a024c03b8250813b04941e283c90ac101de09280770b6e0f142b04077824a16dc08a84b50942158452d891306ce0eec1b2849515ea021415281550c4618bc14d8077060603ec245893280ef01dc750809c824b454c092889b099d0ff649684ce824b049408a85610b6a0672092d1530721045608a87988013002409242e18c8e03d41704115883e0ff421183c90802024c7348114884702c441085d087fb107c2dd83fc883f14c44db80b10b6e296a200c3650b6e16ec20043c38786024a200c3c30912024a1dac65d0ce908c61da823084a3078c12881fe87fb02c44db804c81f301f407c41a1814606821fdc2af09a202321fcc7e10ce90fd623e867487db07f42ca823087bb1e043394251861e094a08ac11504a10f3657d830f19250ed62c981fe87230ccc2788092871f0f24049437b861e024a17bcedf220d01960328092850f)) (q (ReplayFast.packedGroup 6 0x66c1a6837703f63d1405d8085013a198c6c9858709ea1684159894309fa09140fb8d5719922ec403980010d3a1a6435086d50d8e1c440ba83b3091e041c0e690c31b0108160358b5482bf00d4264825904de0b6c05b81cb0a2e2d540ad81af1d9e20b406a820502be0f6c098804f055628d41bc8332840b06e4100c04f146a10ea0e5c2db12a6132401a825916aa06ec2ab83b9078610d402785d308761f1c0d7882d0a6e11440b485e31d020a7414b862920ba0c840b341c784ee11620e2c1af0162182475041af82b60dc41a084a6826704cc09a80f70fc609b41048388834f0e3c049419781fe03520c8c7c9025d05c618b83f1063505a63e783dc80f3013c03c80b0814f0ab4110400795b605a40538b030b22066c59882c9014e2c0c0b4819b16622b6c1a68353000e071c596416995b6029c58181c503222c4c59880ff0f31029e0b4821f1626029c0dc81a7165e05c40d38b2f033e2cc40dc80ff014e134c29384bd15b6146c03984b316560c8c0cb41a7833e2cc407f80d50b3202bc59641718d822cda053cb33014e2cb458980ff01aa16540cf8b30814f2c4c599816901fe029c06a8aed02e22b6c03a86cd1ca6020c0008027069a2cac0cf867b1662164c5974197966a2cb40cb8b31096212f40af82d315b6087c58183530a4e152400041978f0e067a0b8caed16063a94599404382e202c40219073210a10ec27c819a82e341645598f750875025e66081fd1a0e025c1254137896e0dec28181a701e504be126809d813a072a07ec5a30b6a1f642ff40f387f219e206ec431077a0bc205dc6790cea0a44386409d9aee09241238cd28103143421783051fcd011614c831d222d00f633c815b0936124c2ae80d5007a136426f819f1ac100f607c815b0926035416d80c1007a135c26a84d31e8a02ec6ab83b1074e037445789b510c6383c4a58220807b03e41f1815b0936124c2ae80d505b60d8404e80cd079e01143bc8789007a35840cb80a301e500f606a84dd010208fc01e83b1074e27cc04c8170807b37b40d78ac7040200f2040c15b0936124c2ae80d5010237b40d781ef1b31020607e85710372059c04f819b010103f61d88d9d09da13a447481b91a45011606a80c1001e0c0407e84db20d2011420e875106f208fc6ce8b370622366207ec49b092613947a2812f0c2203741bc823f1b3103e604e80cd08da056c24d849306da0a6c7a48eed067e1e2420382fb01f204dc745820501fa15740cf823100c20d8a07ec15b093a03f42ab85a710160672102ce8b080e056c24e820501fa169c09d420581aa19e41e483b1074e27ca09bc1371cdd03e67a4878908da027477682fb080e0db419f845f1efe0a6c060815b0926134c05d80f909a6136424e80fd0aae13fc24040f98176035433c815d1aae03761d883a7115e26d44fa89f1040a218a05dc5b909210276066846d079e056c24e849b0926404c1f283e70c0a0db406e8f491efe114422f8789008a138c05d8751013a134c312815d01f20acc0f0409d87ce3d24066846d06da11440ad849d20261e241e7860507ca011404e81591cde02c435281b882b71274249815b0be611b43dc836f07ce04120adc36f02b6134c24e84bf0936143421784fb01aa124c8a9843702be058c08b833305de1ee43e38379057e11441a183e30ea23f9a0add153097e045c21b84fb01aa124c23887b9105a0dc476782bf08a20d0c280850506fe137c26d84dd08a60f8c17780cf12a60ca40ad86ed0161056e0ca815b023a45141108379051a29a46ce4453883a1d447f881b900810dfe25f843708e21ee41b8845106860afc27d843b029e3a2c1bf84528a0b13ec33c45018936124c30282970fe2056c0b0804f01621bb475080da86ff035424d84930f9e136c3088679047e0de46d0837f1b31114e019849309ca056422944fb81fe0e02229c2990f120bba00ac36f001e00541a18ab90e950e0624e849319a213ec21d911f09b61374339836f097e454c4228035086e13f4177846d06e2114c2288343083a1d441598e33070113f61488093065e058416d8df889f713fc25f43339a3a0ccc68c41ff985e30ac2c98c2c830f05540c341e9855e06042c690b682af07a4318815683d307fc6ae81e91a1102ee05d87511d2913e62618bc689e30a6404944cd852219e20ebc81f0022012c02381d70402455225ac2570b960352256c09304f60bec7be44a189a6146a248c3372072260c0dc41df848a077a23cc2f9008a024a239c19b02ca10ea081c23b0205111e21a80d48497092c1104443a2e608821e0c3c101a910ee2cb84298b9a03520e5c1cb04410f5e1e383d6844308844bd42f583f60efc198422193260bd46fe87270de6211c11091bb21f2264c17a8979108d080e223820285eb0bd44c8402f805e0eac1668d42869310cc24842f5887610cc1108145092109ae11d8e96844325ec423822b113203444668993044210b448c90a68443264c21d83db052209ac21485e505ea0884423894112f22232135c06b088606e421d83db0522211c250847904761d740b384c7026a04cc1358897122e11cc4bb40e381c60352135c46f0bd6041425383e70f1209ac13d8349014a020223cc22108f11286035844308760a44110845b08aa045c3bc82f9094211e623c89408943181c7508d8688531c5442340559f1a) (ReplayFast.packedGroup 6 0x11c4067802901f60034075819d03320954405400d819e011c006804980023d22023c5570b9d003602480cf005203542b285590002066c018808106c6000406780d50aca156454b80490052003403080b11cbe012c02380f9177e40e405d4081819e00a4018878906c6254c05b847106da0cfc22b8f7f019e2a5c014800d01d21dc4040849d0bc640e4203841700d60cc2040c081094d03a63e785030a1a0f6c7c8820f0ae900a62388105099e1ee401481e701d20002067c0cf023a454c267411d819e047424b80cf0a6209542a3411da2a60dba067c471019e013c2ab8001099e0db47a48f7f067e047408f80b0823b013c2ab80f3006219d433c85591d5e0f2c0989173023a02e474a82a4826300c4737806102a61e244a983fa8207091487c88a4819f00040cd836e817702ec06780d50aca12dc074826908e2000472b8f7f02ba27dc6b440e985460672067c435019e173c0f383fd0aad033e05986188177040c074843b001a033c05d80e908e23c1c137412182f20882081c00d00c60be424c84cd012503a603482df04f5033e201847d082219d40f3832e817711c43bc843b15ea02ec22e8f7f046e1d9400040bb8ef210ec1b4827b00d639ba04ec3c701fe0274059d15300010276238855306da0dbc2d188f9033901961e2847100ca133c1b68f7f01f6115c19f87dd024e134c13d802b00d6048a03dc22111860a8443d406580ca0f142388371105a1ee422b815b0fb9019616e8d310001015e0c88220809311c42a88f08808b03dc50b400d8ba20032020c06b016100a626084bb0875004e3f885eb094d003e176817904c20ab402b400d9ac20352000c4c9006a00040458b55001e067c0068f65086a19e454b8012801b003c0cf800120a600d426482591efa005404582fb16aa03a4006912b2092292c47f852d0082011417c80651b0e076c08e8221055e00a2022c779142d010682480d500821de457e84150822029405d8d6080830bec17c8065014a024a014c0f3025d003600780011efa132401a808b05f609645aa80e900520034728826f070a0e3c23c4029882201ac0d3400d81f6000431f800f0a9e067c8298035099209647be801501160bec5aa8029071e024c2788041082e1b9c00687f1186a0af40814041806a1324074809309e202c417c81fb003601ec231877d02420112014c08b00d5004e264803501163df412c8b5501d23d9421a913515fa03ec885400f96aa06e40278013006a132412c80011efa0054045800f01b6026c17c80291eca10bc21a83230cf228d42b280d480530294256400f899200d4000808b00262d540dc80b1071e03541df831d0cf6013c12c8f7d002a03a4014803d001e006c6c381e8801f03a4264803516aa09640008f7d01160bec00981b9009e02c433d831d077e0e3c014803d08fa003c0be8e1f04de1e048d8863f1fe209cc01f403d88fa01fc07a8265073d00a606a86750081005600880cb04dd004e00084c9006a022c102400196aa00040308029057e117c23a801500020044264803504b22d5401e809d0f8e0f140dc846705de004c8cc803e80270afc22f87c7073a0b5423a800f0092004c33c86250cea0b640c381668027013c16a8475001e004c2c68666802711d40088e4905aa004c158825c8093222c33a8048813b067c1b280b08093035447985ef029e01062c58256807b000401482bf040611d400a84c901d202943dc819b0aa200f4422803f82be06c201ec04904423a84268816903ae04ba014c0011cbe0b6c1f380150022132401a825916aa03a407d81b900c2119c01480b10096011c01e803f0aa21f3c5df83f5016500fe264803504b203a43e3815b035e08042288601063d00a65aa81b900c2004401a84671cbe0b6c1f183e701aa1324074836506ba0294014841508fa104433a80510b16055412b402980c206e4027802908c614e401f849d060210746c3809d008205641da8c34813b06e4098850d0cf20de4691403f81aa1df42c28675016640e412b40298836104c20b88f308c6361c0aa815109c214e43f88612802b00041eb8e5f05b6132401a82ef0aae2d540dd804f07720004008825901d20f8c00a803f014a0e043e38451068207142c789ea802b2d540dd800100c23f32000c4c9006a0964137800105de1e241a180150aae3e4a00ac03509920964137800105de0f8c3c480290ef22d54074809d002a066c0b7809f002a066c0b78551033e03540608099007a1f3c059867507ea05dc3be80cf0cba191c281863b042e0b9c1108277042a25644e08ef7114902ce61a81311d6500f606a8679007a084c81c8d60813b00d4264825904de0004177878900522d540748365015602cc20a841b02ee027402781791fe2033c0e3815f0109071e11d8eb282bf071c11040cf8cf219d4135877c816700d4264825904de0004177878906ca027401a84c904b209bc00082ef0f12013c0bc817d01aa032c1f1877916aa03a423380b307e605dc067858b22ca0a0c12b85dd041e0c7a067c0d50f021df41848fe704ad02ce027817902fa035433c81690cea0fd420e830902ee083c26b865f04d6060485b409d832a02940b74001878a00d4264825904de0b6c05b81cb02be067c1d480350992096413782db016e1de40e5815f033e08140588361019e02cc4a98b5501d20da4376819f0aa2)))) (q (q (ReplayFast.packedGroup 6 0x21c2105c005135e070642a88a505ee44620c9c0050756064a0d1c005084e3b041ef8193874a27820afc0050616094c0a0c4c9011504e600288ad0346206207fc0050272414c0c940bf800202fc2498119098e1d740a040bf8002082c03b829905f2083408b8143000a01dc20b863b05f21d5c14c81fb0822102c20c827b073a0fa425387f917d2176478a804f07d6113c05f801b0242057c14280ff0cc2033c0e0420d8822102c55a420b805a054c09141419c4e050403b42098cc2011a102c47d008d080e317840081ab0be403b400d801a0352067c245019d014602882208053164401442018b220ed2007c00f044100f601e8220826704cc1104007800e03520fcc245042907de2c8851a83d3164484040dd81ba035207ec0fd01a903ce2c880f283cf0354122822683b7107c11041d7884608820eac5912071074622680d4839f098411041bd837a0352026c04d01a907362c88238818b164406241cb858a03520e3c2bd044107162c8822883770e2c06a41b581aa1bbc11041b18706035206bc0d7044106be3538220834f1bac06a41a188ee08820ccc59116dd064675a8220830f1f6406a41818b2215820bec7e5044105ee3f1822082f30f84110417783aa088209ec13d044105be1e9822082db164439e41698b2242920afc24520ed05762c88afc82b70e1c11041598dce03520abc591220105461768220829f20bc1104149a2ea088209bc591227904c62c888fe825f1644899412b8b2244aa07bc0f70441049e1388220823f1c24110411d86720882084c5911469041e32382208207153c06a40ff8ce2035207cc5c101a903d62dd80d481e316bc06a40ed8b4a0352075c5a301a903a62bf80d481cb144406a40bd8afa035205dc4ff01a902e62aa80d4816f16dc06a40ad8b6a035204ec20d0441023607a822081130744110408184c6088202bc1cf0441011e2c88674808b10943e7403f99d602f4587400d82da094c075830f0b8205fa004ce370fe5001601f800d078e02bc0558009000a0f14022804706ca1e6415a4047808a05b4187915304a50116255879902fd00fe01f800d000211c405780a5015600141e380d50776011c0a483ef009e3e840188341008a14ec02b90b704e23fec093858909ba254c6fa81231b0e1e2202bc00d015e011c00083c5078e001405580a500ae0adc1c881a500f7357c6a68bb10a862c8a02bc045001a02bc023804f00020fbc1e380050156052429d82ad096a19e402b82d90c4e46ac0b384211a02397c0a14057801a0f1c02380af000a12d433c8045009e00041f783c5015602940a4853b055a114422b803101aa0d3414d8e5f016e015c1868633047a403c0a281ab03c6164c64b8b1d1752022460a4057801a02bc0238045009e00041f7853b055a042441e4047801a011c23a8045140e06d2022c00d000202ac00283c701aa0eec02283c4808f003401f8001015e02ac00283c5073a033c128403f801a0004055800507760f1c1e2839d008e015c00683c5078e0eec00280ab015e0004023803f050a0fbc027853b1e7a131202bc28501aa1e641ec822100ae247c820871b01ce24844dd85f51149015e1458289111101162c58044807f0a1400680ab000a0f1c06a83c5007e015c03d83d909da0884105805904be0a841458828807f0a140068001015e02ac00283bb078e04640b3803f0336052440883ef068214ec1718271027a3fec2c48df504d619e201fc28507b2060411d803e80f70a1402b83d900f5015e142800d00020eec1e3819b02920fbc018853b098a049c09140478b160354022c6750ada2d8a01bc0e5116d0016238800d013a00041e383bb069a12f404080ab014a00dc027837302923e84408845708a20d0429d803106ea1cf402381450b5a001449b81071111001602781f9000a07bc02285ef00a2127c1bc862507ed0146130808c808f027401b8001142a0522022cd67183606cc64e4037801a0294055809d08e20eec1e387990aa205bc01b8105008e2854238810506ea00c40b7855106be12f40aa878f036a0af424687d70f6e229c3a884d700a20112023c04706ea00c43cc84bd000228540aa8057006202e47248953003624ec7ed405784420fec0978169026d00de00683c70f320294055809d010212f4238800107760f141ce834d01f600dc19b84a10a36127423080f509ce289c717815700ad00de22a845b0e7a03c407a84610f32045c0b18779006e24ec85d80bb0cf218942818b6f028a0b1c07982af03ee033c1818933015a0edc0d0812a819f0884081821504ee25944e040bb810a0a3c076409d8a4a0024040800d078e11c404e819901ea08b204ec471127a013a040c0af0019019610d8d36805309d4014868f033901260bd8220808f134c5b7400d808e0194006845f08ae130c07f847108a20122032c47101660db2025c0a904f50126592819e8057427c1b5898e801b11c4006809d0102133c1b68f7f01f6115c3ee84d30056027c08a402b8102133c238836d067e00ac006809d08ae03ec7bf87dd09a6019402480b100963ddc09d404b8096011c2ac84cf0796066c238836d08ae3dfc3ee84df09b60cfc7fd858b08a219a410882e10cf238ec0c090db0612189c252402ba15a00ac0584081801a027402580008093003404e804900973624023c0b306dd00a66c480ea801b) (q (ReplayFast.packedGroup 6 0x30406580428033045c08c819b038e0564008c1330176059a004c02f02c200140068011017200bc033806b011603bc0cb8103003200b405580090ce6059409d4009800a003400880b9005e019c035808b01ba109c030814501de065c0818019005a023429f8053002618540c3800901ca010403d81590266132c0dd832d003a03ac07e846907563b04745841905e6104438e871f0c7637e40c287070e061e84237808106320c543c48463095e0b44037833b09e60d6c0a3873080871cdc4df40418172010408e816f02ed01060728135065a03ac13c402f9d960042016c0a70369006600981c3087e08fc00280dd002610fc2438011005a01ac1d5837901560062016c09f0156014c00980dd032e07241208019005a03ac691402d87420eac23481bd064a1abc4264019832e3462008c005005e00640068001005a027c0558013008201b40089001201a125407491ab12ae19cc3e88486808300bc00680ef032e013c090802d0156040c030811902a611cc00d80e9017a129c0bb81d3056500be00c800d01de065c0278121000200b4055801301ba007401781610232054c23981730ace1f9c426856f0466181c028402f8026037400e802f0e3e3b02017c00501ba004c00e8469084e027c0558053032e1c0c77e8041109a234444f84ef01a226e407090bd005e26ca020c7e71e4e159c2738428803b0014425889d123a26a404a810e803300340778197009e0484016809f0156014c081801301ba018c03580f70036007400c8043009a00fe002803f0252227448e89a9012a301201fc469090a1c6c718803f0082234443a918d1181013600283d501ae39c409181010876124c01e858e8083121438d8e310eb62034426918d105100fe447890712a20254609401d80d6003400080ab0026082c0028243090e15c40b94019800a014c00980dd01de235400c8487113a24744d4843f03ba26c200cc4690742213444f87750d5e030411280d712a10036009819700320034055809f005a03fc027818b11f2149421d817f0a6e057c0358bc70926131c14f8e1101b200143ff8111003a040423f400d8032004c06e8197001a02c407f804d007e111c4e8403f800a0eac1b384870ffe00d47b2400d800a0064224800d006a050200cc197003202ac07f800509f21494829802d098601ac255808b061612a200cc197000a01748a980f5015a0452009c013066a006462280128033065c00980190156027c01680ff0a4a05fc0af80410141006619a801381de03740cb8103003200fc0098065000201fc0278079016a060c25e87b7016e15c407c40b7897a045c0aa8050816b065c01f801300ca000405a407f832e00fc0098065000201fc05ac24302c6045203fc231032e03bc00c803f00260194000808d030602b40e5811f0ae2071c05d815880d3026c3c440658002027c009803f0032065c077806500d208c41e8802d1d5e39bc0a88673027501a60cb804100d239ba032c01307a200fc06e80f90026037411581b08027004c1a48013087e03740718819104621c441587a9040d004e00280190c0e065c077843f01ba00fc08180e5047601fc05c80b500a601ac00980e31032217c438886708721ea427b82ba802708ec072846f0866004c0dd81a30326037c03240b58002060a03fc197009e046408b8001024201440a98182807f00640cb80ef020602ac01f80b504d60464253819100fd02d601f834900ff00fc21f83c101c6019640c886510e20774415403f832e03bc00c80ab014a11240008103011a05243398065017203b405b8b63034a049401f84a700f7066c0e3403f828a132c09a81890462392c01f406581ba065c0778019078202ac0528449029219cc0008103009e01940ad807f0232045c09984a70176069403d840e80ff15c41218bcf01690196002807f011a3e942f884c7023a2a5c3fa4019800a00641e0819701de03740818065047e0de4096804f00fe1124213839d208202ac000808d042611f408387f501a60a1407884bd06b103c608382e301e204f2069c7270de60ae420681b101a60e342fd8a00825b02e407a80ed035e084a07cc173016b001405a4019800a00040328379047e037400c8173016b27a40b588ac803300040328379047e03740cb80b90396060c029802d024601ac20681b1003204e2032c43f05660a4c0008065015602d40d380f901ca1d9c6c540b58892065c25140658002065c21f82b3052602d40328119047a1d9c68a4065805a3abc0cb812300ca01aa05ac211025a07840d380e50c4a28543b380b5036d084e33982930566362a0c1c1970229037645b80051c1621a44e08213106a0344115893701ba038c4fe827d110903762378213032e2704504822b042a03bc04681050182060c7e982b911d609f408180dd000210b48678e130bd617b44b681bb094d037603580dc842b084c4f98a0903ba24da081c0490206013a006c197015600342244213887e08360028e0a81c3030407080530161082e148843c83631d5440c40ef81de06c410589c083cf00144f241b183ce252c0f381b101dd079e40c80ef116e082c13b821281df001444480ef03ce20ac497820d126d079e0f3828b08b106c6002885f10d22154234833d22123afc43281b110d9084e144800507fd084620481d0841f00dc4e0420d85ee3cca0d8c3c10362) (ReplayFast.packedGroup 6 0x109c02e810b02061c7c5f5856706aa1c0c1898398811f004c032811d00f20df48a981be8113004c0048011015200c403288c311d60a541158e048063004c032805d00b22d4200dc1d9026100460598013006212540088159053e027c17a827b097a052404086a8802300c4008801300ca350c166801300ca355c5d38051021e42f426180d311ca04ec4fe40118026019407f8117002600240188495200209bc23784650ef211ec16a844100ca03fc008886713fa252c11581230d5e006c06b871b00a625ac7188faf01610046004801300ca0b342358011049d01f6009806500ba353a031c1d9028100c60098031011201940fd808f00fa12f413d832f00a201ac031905680fb004c044808f017a2e941a9807d1a8d02f60098089020203ec23d834f06a228a40778baa816b07bc5d7408f96ae004a044cd5700ae130c03ec47b02ba02dc021840b01e901b62618080805f00bc0124057821e2e9a02ac0131b9a37541aa8bdc809b467c0f98d54802b00cc8068325002a04da025c277001101261cd9157080a057a017c01303ea0d5412740098012270200cc123002500260098019001100760d481b3181100360098095016900264e08009024a002405b800d023a00bc083804903ad0036009808d001a0414237801d137d0036004800d00da1304075803f046204b201fc0af0095003600980090a5614bc0ac81230e36039c006402f805e271a006c013114a248405e89ba8013004c030845902461c843a280090086053c083800d01f204ac02085670fc2110c01f804d015602bc0598084809b354456180a9031a06fc03e80350e7100fe009806101f2048c39087450082139c095856708b21854148804d007e01540578a8f163e013c5d5807d08de03b4129821d01aa07ac14c8143193101568a98056807f004c03080530152027c055806b210e00fa026c3bf0906027c178400d80260024021810702461c6c073808d009a013c090800d014a02ac4528855124202f44dd83bf00261f343e58001029e048c39087450e3e3bf4381806108b2021404482d70c621894867803b00aa26fa044c0130002139c037825103c603943fa84f7137d02160098061163e1954020400d8012010c026800d009d015e27380f6801b004c00081230e3e3bf4381871b01ce38c422c88a510aa2484068842b017a26ec00680b101c2014c24a90bd053e0e544df82f3130d003649088a50092041c22c808f01360434006828512b21f84093808900ae160c253811b01b5013600981230e36039c0308459037202bc05180a9009a2b7c45288551242236421580bd00b200a44dd404d8026048c38f87030e36039c030846908b2229442a892111b210ac05e89bb0052040c02c805d06aa05c2014c01300c211a414881fb0906024c2b3804c8013004c0308151010a00240ab80af01462d645f88c3104fe1b946d540098026018407c80091bd602bc014410f802643c46a840f7837e09ea07ac4570915006e07b801b01320d1c0908e7908c500be0178854809b139c084402f938222940878920801300bc02180af001100be08e80f9008637aa016d0bd01f603d2009c02f03ce013401680d1085608ac183801282bf035417f813c826f00cc09b415d81f60404077415b80c603520acc3bf04cd055e00480010d5105561e4827a82a302ac0a88deb01f200043e8802e82a304740cf80ab1aad02ee26080bb0102099a003c209000d053e10280068293080c00340298052001a0a3cf85000d00f61008006800b001401e414183ee001a045c005011504f6003800503d104ee2228006827312240034137800a0baa09ac00505d104ce0ff800681e703cc003413183aa001a097c56b000d04b600281cd000d031600280c5000d04ae12d800682533e9c0034125800e00140e241239172001a08fc199000d04760028181000d04460028281000d043e36e80068217370400341099c0e001a081c95f000d03f60b6800681f3001c002912681eb001c002816881e315b400340918122001a077c007000a0572076c0051ef903ae0028157000d03a6172800681cb00141a540e38c9e001a06fc68b000d03768e5800681b313ac00340d3800e001409b40bda206001a05dc131000d02e60038005025d02de002812b000d02d63b68006815b19ac00340a1800a40f2040c007000a418203fc0050c7d01ee084800680f31504003406f8b26001a036c0051d0a001a033c3a3000d01961d6800680c30ebc003405f8b36001a02ec4ed000d01462008006809b001442f40478b3a001a021c047000d01062cf8006805b0014456401983822482009c005125d004627b886880130014154819c800f004c0038009087e070a006c2a71e3500260098458800f0014004800d002603740778197000200440168041090e15c40038019089207440e58172803315c400083ab003a0064237814f142a049408581490ce501060068001002603741088349005e0074469884f045e0062017c005135d00b6002800d0002004c06e8217048608441a48019135e00767c680c910a900660028e5d11a62284763884e8023004c008823b08b100460068117023203bc008800f8c1e003a008c00d022e0464077808d0012065c00c804f003a00440bd401d801a045c08c80ef032e013c0e7812102f2004c06e815b0c16179486a801b00be))) (q (q (ReplayFast.packedGroup 6 0x2940558a8f002634ec0d5800701fa0b02004c00f001a0014004847b00060004008820d015e0294118812d098614ac1f6815d217a27f402e8c11197e06b46a44011801e003400480030002001401a8053219202b439084e704621d1402f8567002202bc05280ab025a00741a2804907990046002805321921c6c71880ad001e109c03f800d0012000c00080b7001e001405780ab1dc2130c02181db00ce07e2004c0d3005200144f9811f00a64324097871b13f638c400484430021003e0028035116e014c86487210e8a00c400780150a7e04a44584015800611ec45b8053000a432439087450002206404d887b037202ac007853f002a22d40648062801f001445b8819013621ec0dc806d1122014c86487270de6004c08b804300a2046411d800f0096019200ac46f00a6001406e8085117a10cc0164011806627cc432809312cd00160028031015e004405c800100f100460188005033e004400280af006200ac019814d007a065400081a1010200bc1248054802300140578031037200ac019801500860b5407982850022110c11e87670002022200ac1b90002285401f4011841e033c00c8edb00290016002853f005600cc00884e700821d0c3a48e311dd6006445b89f310d203440358936802300c40028011000202940558231025a14ac06284c3002e007c5158b65174a2b5c5c5815d00ea0b0c0108039022600dc5b586cb0df61a4c33f87ab0186016a00fc031002202940558005000208c4096852b002e0314261801f183a291c60c8c1115d63024028815d004e242c03982910106300c34e80bf0df618a401187aa803f00c40028011000202940558231025a14ac062852d098600ac0198071004a1a7434c86fb0d261b1c01b8cc914ce2c0465f80f302ba008401c805b05861eac1428c39003e02643fb80c6806f148c3298ea520e205d464d832b03be34f2012c0711b56020c0138b18802f330c60a8ba9163a021c6ad4011800a00ac0198d5700a208c45448a8703fa034c01880010986057404b8c53217a0132002c005005600cc018801300a20a44027800100ae0294055801703e200943128631002100965d4807700de0a6403d8bac802f0a440308b19182200e46d5869d0d263b8c00f81451a2e18c46a2815b00ee052c14c813f192500160098051004a00ac01980310026013c0218001151e35445d58d47014a02ac0258c17163e00146d581010d3a315c37d877f03da005c01d4031808a04740188024806700cc01b89f280570efc001401382ae004a004c02b0011002e0058012813704e40044099850e0022049c2230011024616b8012811f0864004408b83ca002201dc03b002502260b98012803f007c00440818e8e004a03fd091001101f6004846b002501e63e8801280db0024048801280d71ae400440698fce004a033cee7001101967cc800880c73e34009406186aa004a02ec2cd0025014e2348012808f08d4004404580f2004a01bc067002500d6032801280670184009403184fa0022014c2950011005615d8008802302d45cf4003802a028c0098003002222dc03080150906159c05481230256206439081b908561d1443d802901b222f200ac0130012000c00888b708d20184019800110320054029806b013e21ec14f823517f2125200ac0130006004445b806104f60bd40a48d568007004c0088065002a00cc001801b8002015a001c01b00220054261806d006204d408a801300fa019401982311aa62e9c6a18cc105a20b3403988770106054c34c8003192900ce08e81111aa100c601880cb019a403404c8068806311bc24a810520020e4c3bc84052035006e009801500ca12f427380111aae2e9c01986730262006c24e82fd0132026c24584950f1200c2019c01300ca355c273862f0c4a00c47ed91990066022a018c01300ca04d46a182cd06aa051c45940158026019400880150ace00c427380470e923bac76088b68063004c00a8567002200c40dc812b116d00c600a80110ace00d443d801300ca01746f38beb01520d5c018810b102900d600980650a7e02a402f87491dd63b0443c80311029005605c80a3072e0d1c1cc82ff00220054074849500261e2445a84f7116d005600980a3072e112c1cc82f3080a019400a81b911f2063200ac01309ce004403184b9116e22d47608521115500460088089002a047425b81b9006e028c03140158022028c00480130022022401a8015006e139c0328567008e1d247758ec1000e24dc14a8dd500f206e402a84bb00c5005600980090022028c1cb849501820224273803700ca0e6417986ab068e112c17f8405006a46545bc86250ff60054433822b02e500de044808f006a00448ca814907b62d5417a403580260224008803500ca01840518483006e1f4410683db16a900de25b8080806b004c0088bf1006a02e43e840358026002401a808901422d6425d84e70022028c241829f03b2159c22e8347068a1254023807f0e861d2480e8eeb0176048c6f5820d006e28240c787c3008a1f146784035811212ec01a808a8113004c00880890126019405481550026000408e80791bd5024e009808f04f60b2c0fd809305f60bc4008910901460a7c24a80c1041a280403087628113022404782f100a1023e05480108113004405180a9011e06e4044801300ca21a4411846901c6) (ReplayFast.packedGroup 3 0x23c2b380f108862432005c007126d0026415800780620004004853f001e00a40028035001a000c00d805500f2028c05480070016139c5bc80df0112005c02388648017000c002803502660c9c04a800b002e0164432400d801214fc0078029000a04f405780a50156004c0088869001a01440028625219e01f44fe401188f6001401a8053084e004427381090ace0fb407e82cf00c230440d98c92802314fc002800d8122128c037800703c500260078005001a002400a80530206005c0008010802f001401a8003003606e44714011800a04f423d8010802b0024007800d13e611ec00180010023003c0148005015e)) (q (ReplayFast.packedGroup 2 0x4022811d015a139c05980ab0355000600180ab000e0024005888901162434002809b118600340468003027a00040218051020e110c053823b013a16040b7817c800300040058053000a004c770853f0159003600580050012001c01a808f1111000e0038937000600240038005006a24c444480690116) (ReplayFast.packedGroup 0 0x3015e002c0298003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24997 : (runProg 6 (evenMask 217) (s24997,get4 s24997 0) p24997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h62 h64 h70 h72 h78 h80 h82 h87 h90 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u18 := (R u82 Z883 82)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s24997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4720,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1389,(R (R Z5860 u62 62) u126 126),Z1389,Z1389⟩,⟨(R u107 Z2226 107),(R Z7041 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z244 u70 70),(R (R Z5223 u79 79) u87 87),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u78 Z1553 78),(R Z6458 u24 24),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R Z2457 u16 16),Z7490,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3322⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z5501 u62 62) u112 112) u126 126),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u107 Z1830 107),(R Z6806 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2662,(R Z7634 u24 24),Z2662,Z2662⟩,Z3653⟩,⟨⟨(R (R Z1090 u81 81) u87 87),Z5718,(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2017,(R Z6949 u70 70),Z2017,Z2017⟩,⟨Z2827,(R Z7732 u64 64),Z2827,Z2827⟩,(R (R (R Z4116 u62 62) u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4949 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1419,(R Z6028 u64 64),Z1419,Z1419⟩,⟨(R u43 Z2243 43),Z7141,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3080⟩,⟨⟨(R u72 Z385 72),(R (R Z5271 u79 79) u96 96),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1586,Z6534,Z1586,Z1586⟩,⟨(R u113 Z2515 113),Z7527,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3380⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R (R (R (R Z5549 u62 62) u87 87) u96 96) u126 126),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1867,(R Z6826 u24 24),Z1867,Z1867⟩,⟨Z2680,(R Z7650 u24 24),Z2680,Z2680⟩,Z3761⟩,⟨⟨(R u82 Z1139 82),(R Z5755 u96 96),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2051,(R (R Z6973 u24 24) u70 70),Z2051,Z2051⟩,⟨Z2867,(R Z7765 u64 64),Z2867,Z2867⟩,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5003 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z6094 u70 70),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u45 Z2309 45),Z7222,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z459,(R (R Z5330 u87 87) u96 96),Z459,Z459⟩,⟨Z1678,(R Z6650 u64 64),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z7572 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3501⟩,⟨⟨(R Z986 u81 81),(R Z5653 u96 96),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1924 109),(R Z6855 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2750,(R (R Z7666 u24 24) u64 64),Z2750,Z2750⟩,Z3825⟩,⟨⟨(R (R Z1249 u87 87) u96 96),(R (R (R (R Z5781 u62 62) u96 96) u112 112) u126 126),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u72 Z2085 72),(R Z6992 u70 70),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2883,(R Z7790 u64 64),Z2883,Z2883⟩,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5036 u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1503,Z6386,Z1503,Z1503⟩,⟨(R u109 Z2327 109),Z7249,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3246⟩,⟨⟨(R Z587 u16 16),Z5384,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1772,(R Z6726 u70 70),Z1772,Z1772⟩,⟨(R u113 Z2616 113),Z7601,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨(R u82 Z1029 82),(R (R Z5678 u62 62) u126 126),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1975,(R Z6880 u64 64),Z1975,Z1975⟩,⟨(R Z2784 u126 126),(R Z7682 u24 24),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3881⟩,⟨⟨(R u26 Z1308 26),(R (R Z5821 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2195,(R Z7016 u70 70),Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7828,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4923 u76 76) u79 79) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1397,(R (R (R Z5868 u62 62) u112 112) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z7095 u24 24),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R (R (R Z5233 u62 62) u79 79) u87 87) u126 126),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1574,(R Z6472 u24 24),Z1574,Z1574⟩,⟨(R u49 Z2490 49),Z7497,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3328⟩,⟨⟨(R Z747 u16 16),(R Z5526 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1847,Z6813,Z1847,Z1847⟩,⟨Z2667,(R Z7638 u24 24),Z2667,Z2667⟩,Z3680⟩,⟨⟨Z1095,Z5725,Z1095,Z1095⟩,⟨Z2022,(R (R Z6958 u64 64) u70 70),Z2022,Z2022⟩,⟨(R Z2836 u87 87),Z7746,(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (R Z4216 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4969 u76 76) u87 87) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1424 26),(R (R Z6054 u24 24) u70 70),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2248 43),(R Z7157 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3091⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R (R Z5283 u62 62) u79 79) u126 126),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1591,(R Z6566 u64 64),Z1591,Z1591⟩,⟨Z2522,(R Z7538 u64 64),Z2522,Z2522⟩,Z3433⟩,⟨⟨Z941,(R (R (R Z5557 u62 62) u87 87) u126 126),Z941,Z941⟩,⟨Z1878,Z6839,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R Z7654 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3765⟩,⟨⟨Z1161,(R Z5761 u96 96),Z1161,Z1161⟩,⟨Z2057,(R (R Z6977 u24 24) u70 70),Z2057,Z2057⟩,⟨Z2871,Z7774,Z2871,Z2871⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5012 u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1468,Z6178,Z1468,Z1468⟩,⟨(R u109 Z2314 109),(R Z7227 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u26 Z475 26),(R Z5363 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6674,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7577 u24 24) u64 64),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,Z3519⟩,⟨⟨Z998,(R (R Z5661 u62 62) u126 126),Z998,Z998⟩,⟨(R u109 Z1936 109),(R Z6862 u64 64),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2759 u62 62),(R Z7670 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3831⟩,⟨⟨(R u26 Z1258 26),Z5790,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u72 Z2094 72),(R Z6996 u70 70),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2887,(R Z7795 u64 64),Z2887,Z2887⟩,(R Z4580 u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R (R Z5049 u62 62) u76 76) u112 112) u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1513,Z6406,Z1513,Z1513⟩,⟨(R u45 Z2331 45),Z7261,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩,⟨⟨Z618,(R Z5409 u112 112),Z618,Z618⟩,⟨Z1778,(R (R Z6730 u64 64) u70 70),Z1778,Z1778⟩,⟨Z2645,Z7614,Z2645,Z2645⟩,Z3614⟩,⟨⟨Z1042,Z5694,Z1042,Z1042⟩,⟨Z1986,(R Z6903 u70 70),Z1986,Z1986⟩,⟨Z2795,(R (R Z7686 u24 24) u64 64),Z2795,Z2795⟩,Z3886⟩,⟨⟨(R u26 Z1314 26),(R (R Z5835 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2202,(R (R Z7021 u64 64) u70 70),Z2202,Z2202⟩,⟨(R u26 Z2962 26),(R Z7836 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R (R Z4644 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4929 u76 76) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1409,(R Z5956 u70 70),Z1409,Z1409⟩,⟨(R u107 Z2235 107),(R Z7111 u24 24),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z315,(R (R (R Z5256 u62 62) u79 79) u126 126),Z315,Z315⟩,⟨Z1578,(R Z6482 u24 24),Z1578,Z1578⟩,⟨(R u49 Z2505 49),(R Z7503 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5532 u87 87) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,(R Z6818 u24 24),Z1856,Z1856⟩,⟨Z2672,(R (R Z7642 u24 24) u64 64),Z2672,Z2672⟩,Z3696⟩,⟨⟨Z1115,(R (R Z5741 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2041,(R Z6964 u70 70),Z2041,Z2041⟩,⟨Z2840,Z7752,Z2840,Z2840⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4992 u76 76) u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u26 Z1428 26),(R Z6066 u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2270 107),(R Z7162 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3096⟩,⟨⟨(R u72 (R Z402 u70 70) 72),(R (R (R Z5296 u62 62) u79 79) u126 126),(R u72 (R Z402 u70 70) 72),(R u72 (R Z402 u70 70) 72)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z6594,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2527 49),(R Z7560 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3460⟩,⟨⟨Z960,(R (R (R Z5570 u62 62) u87 87) u126 126),Z960,Z960⟩,⟨Z1885,Z6844,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z7658 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3794⟩,⟨⟨Z1166,(R Z5767 u96 96),Z1166,Z1166⟩,⟨Z2066,(R (R (R Z6981 u24 24) u64 64) u70 70),Z2066,Z2066⟩,⟨Z2875,Z7778,Z2875,Z2875⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5016 u76 76) u96 96) u112 112),Z139,Z139⟩,⟨Z1490,Z6206,Z1490,Z1490⟩,⟨(R u109 Z2319 109),(R Z7231 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 Z519 43),(R Z5375 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1744,(R Z6700 u64 64),Z1744,Z1744⟩,⟨(R u49 Z2588 49),Z7586,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3531⟩,⟨⟨(R u82 Z1017 82),(R Z5665 u96 96),(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,⟨Z2770,(R Z7674 u24 24),Z2770,Z2770⟩,Z3860⟩,⟨⟨Z1293,Z5803,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7002 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2891,(R Z7802 u64 64),Z2891,Z2891⟩,(R Z4588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5056 u62 62) u76 76) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1517,Z6426,Z1517,Z1517⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7274,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3295⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5462 u62 62) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1782,(R Z6747 u64 64),Z1782,Z1782⟩,⟨Z2649,(R Z7622 u64 64),Z2649,Z2649⟩,Z3618⟩,⟨⟨Z1063,Z5704,Z1063,Z1063⟩,⟨(R Z1993 u70 70),(R Z6908 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2804,(R Z7696 u64 64),Z2804,Z2804⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨(R u26 Z1323 26),(R Z5844 u112 112),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2212 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7847 u64 64),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4935 u62 62) u76 76) u79 79) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1414 26),(R Z5984 u24 24),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2239 107),(R Z7115 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u72 Z330 72),(R (R (R Z5266 u62 62) u79 79) u126 126),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1582,Z6498,Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R Z7508 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3372⟩,⟨⟨(R u82 Z922 82),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1862,(R Z6822 u24 24),Z1862,Z1862⟩,⟨Z2676,(R Z7646 u24 24),Z2676,Z2676⟩,Z3756⟩,⟨⟨(R u82 Z1126 82),(R (R Z5750 u62 62) u126 126),(R u82 Z1126 82),(R u82 Z1126 82)⟩,⟨Z2047,(R Z6969 u70 70),Z2047,Z2047⟩,⟨Z2852,(R Z7758 u64 64),Z2852,Z2852⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4997 u76 76) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1433,(R Z6078 u70 70),Z1433,Z1433⟩,⟨(R u45 Z2298 45),(R Z7215 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3101⟩,⟨⟨(R u65 Z440 65),(R (R Z5306 u79 79) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6630,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z7568 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3465⟩,⟨⟨Z982,(R (R Z5580 u87 87) u112 112),Z982,Z982⟩,⟨Z1889,Z6849,Z1889,Z1889⟩,⟨(R u113 Z2725 113),(R Z7662 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3810⟩,⟨⟨(R u72 Z1239 72),(R Z5771 u96 96),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2078,(R Z6988 u70 70),Z2078,Z2078⟩,⟨Z2879,Z7784,Z2879,Z2879⟩,Z4520⟩⟩,⟨⟨⟨Z161,(R Z5023 u76 76),Z161,Z161⟩,⟨Z1498,(R Z6232 u64 64),Z1498,Z1498⟩,⟨(R u109 Z2323 109),(R Z7236 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5380 u62 62) u96 96) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1756,(R Z6720 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z7592,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩,⟨⟨Z1022,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1022,Z1022⟩,⟨Z1964,(R Z6873 u64 64),Z1964,Z1964⟩,⟨Z2779,(R Z7678 u24 24),Z2779,Z2779⟩,Z3866⟩,⟨⟨(R (R Z1302 u81 81) u90 90),(R Z5810 u112 112),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2175,(R Z7007 u70 70),Z2175,Z2175⟩,⟨(R u113 Z2924 113),Z7819,(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5203 u79 79) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1521,Z6442,Z1521,Z1521⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7288,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨(R u109 Z664 109),Z5485,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),(R Z6763 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,Z7628,Z2653,Z2653⟩,Z3633⟩,⟨⟨Z1076,(R (R Z5712 u96 96) u112 112),Z1076,Z1076⟩,⟨Z2003,(R Z6915 u70 70),Z2003,Z2003⟩,⟨Z2816,Z7714,Z2816,Z2816⟩,(R Z4092 u76 76)⟩,⟨⟨Z1362,(R (R Z5850 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u43 Z2222 43),(R Z7032 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3005 43),(R (R (R Z4703 u62 62) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4724 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1390,(R (R Z5862 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u107 Z2227 107),(R Z7083 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5224 u79 79) u87 87),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z6460 u24 24),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7491,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3323⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5508 u62 62) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1833,Z6808,Z1833,Z1833⟩,⟨Z2663,(R Z7635 u24 24),Z2663,Z2663⟩,Z3654⟩,⟨⟨(R (R Z1091 u81 81) u87 87),Z5721,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2018,(R Z6953 u70 70),Z2018,Z2018⟩,⟨Z2830,Z7733,Z2830,Z2830⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4950 u62 62) u76 76) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1420,(R Z6034 u70 70),Z1420,Z1420⟩,⟨(R u43 Z2244 43),(R Z7144 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3083⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1587,Z6542,Z1587,Z1587⟩,⟨(R u113 Z2516 113),Z7532,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3384⟩,⟨⟨(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R Z5550 u87 87) u96 96),(R (R u82 (R Z933 u81 81) 82) u90 90),(R (R u82 (R Z933 u81 81) 82) u90 90)⟩,⟨Z1875,(R (R Z6828 u24 24) u64 64),Z1875,Z1875⟩,⟨Z2681,(R (R Z7651 u24 24) u64 64),Z2681,Z2681⟩,Z3762⟩,⟨⟨(R Z1145 u70 70),(R (R Z5756 u96 96) u112 112),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z2052,(R (R Z6974 u24 24) u70 70),Z2052,Z2052⟩,⟨Z2868,(R Z7767 u64 64),Z2868,Z2868⟩,(R Z4380 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5004 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R Z6098 u64 64) u70 70),(R (R (R Z1465 u76 76) u90 90) u96 96),(R (R (R Z1465 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2310 45),Z7223,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z463,(R (R (R Z5338 u62 62) u87 87) u126 126),Z463,Z463⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6658,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 (R u82 Z2555 82) 113),(R Z7573 u24 24),(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,Z3505⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5654,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u109 Z1925 109),Z6856,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2755 u62 62),(R Z7667 u24 24),(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3826⟩,⟨⟨Z1254,(R (R (R Z5784 u62 62) u96 96) u126 126),Z1254,Z1254⟩,⟨Z2087,(R Z6993 u70 70),Z2087,Z2087⟩,⟨Z2884,Z7791,Z2884,Z2884⟩,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5037 u76 76) u112 112),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1505,(R Z6400 u64 64),Z1505,Z1505⟩,⟨(R u109 Z2328 109),Z7250,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3252⟩,⟨⟨(R Z588 u16 16),(R (R Z5401 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1774,(R Z6727 u70 70),Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R Z7604 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3595⟩,⟨⟨(R u82 Z1030 82),(R (R Z5685 u62 62) u126 126),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1980,(R Z6882 u64 64),Z1980,Z1980⟩,⟨(R Z2785 u126 126),(R Z7683 u24 24),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3882⟩,⟨⟨(R u26 Z1310 26),(R (R Z5826 u62 62) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2196,(R Z7017 u70 70),Z2196,Z2196⟩,⟨Z2942,(R Z7829 u64 64),Z2942,Z2942⟩,(R Z4632 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4926 u76 76) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1398,(R (R Z5869 u62 62) u126 126),Z1398,Z1398⟩,⟨(R u107 Z2232 107),Z7097,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z272 u14 14),(R (R Z5234 u79 79) u87 87),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1575,(R Z6474 u24 24),Z1575,Z1575⟩,⟨(R u49 Z2491 49),Z7498,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3337⟩,⟨⟨(R Z748 u16 16),(R (R Z5527 u87 87) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,Z6814,Z1849,Z1849⟩,⟨Z2668,(R Z7639 u24 24),Z2668,Z2668⟩,Z3684⟩,⟨⟨Z1103,Z5728,Z1103,Z1103⟩,⟨Z2025,(R (R Z6959 u24 24) u70 70),Z2025,Z2025⟩,⟨(R Z2837 u87 87),(R Z7747 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z4977 u62 62) u76 76) u87 87) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z1425 26),(R (R Z6056 u24 24) u70 70),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2249 43),Z7158,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3092⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5287 u79 79) u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1592,Z6574,Z1592,Z1592⟩,⟨(R u49 Z2523 49),Z7548,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3434⟩,⟨⟨Z957,(R (R Z5561 u87 87) u112 112),Z957,Z957⟩,⟨Z1879,Z6841,Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7655 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩,⟨⟨Z1162,(R (R Z5763 u96 96) u112 112),Z1162,Z1162⟩,⟨Z2060,(R (R Z6978 u24 24) u70 70),Z2060,Z2060⟩,⟨Z2872,(R Z7775 u64 64),Z2872,Z2872⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5013 u76 76) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1471,Z6182,Z1471,Z1471⟩,⟨(R u109 Z2315 109),(R Z7228 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z492 78),Z5367,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1731,Z6676,Z1731,Z1731⟩,⟨Z2575,Z7578,Z2575,Z2575⟩,Z3521⟩,⟨⟨Z999,Z5662,Z999,Z999⟩,⟨Z1939,Z6863,Z1939,Z1939⟩,⟨(R Z2760 u62 62),(R Z7671 u24 24),(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3854⟩,⟨⟨(R u26 Z1260 26),(R (R Z5794 u62 62) u126 126),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R Z2096 u112 112),(R Z6997 u70 70),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2888,(R Z7796 u64 64),Z2888,Z2888⟩,(R (R (R Z4581 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R Z5052 u62 62) u76 76) u126 126),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1514,Z6410,Z1514,Z1514⟩,⟨(R u45 Z2334 45),(R Z7264 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3261⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5410 u62 62) u112 112) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1779,(R Z6736 u24 24),Z1779,Z1779⟩,⟨Z2646,(R Z7617 u64 64),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z1044,(R (R Z5696 u62 62) u126 126),Z1044,Z1044⟩,⟨Z1990,(R (R Z6905 u24 24) u70 70),Z1990,Z1990⟩,⟨Z2796,(R (R Z7687 u24 24) u64 64),Z2796,Z2796⟩,Z3910⟩,⟨⟨(R u26 Z1317 26),(R (R Z5837 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2203,(R Z7022 u70 70),Z2203,Z2203⟩,⟨Z2975,(R Z7839 u64 64),Z2975,Z2975⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4931 u76 76) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1410,Z5962,Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z7112 u24 24),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3047⟩,⟨⟨Z318,(R Z5257 u79 79),Z318,Z318⟩,⟨Z1579,(R Z6486 u24 24),Z1579,Z1579⟩,⟨(R u113 Z2506 113),(R Z7505 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5533 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,(R Z6819 u24 24),Z1858,Z1858⟩,⟨Z2673,(R Z7643 u24 24),Z2673,Z2673⟩,Z3707⟩,⟨⟨(R (R Z1121 u18 18) u24 24),(R (R (R Z5745 u62 62) u112 112) u126 126),(R (R Z1121 u18 18) u24 24),(R (R Z1121 u18 18) u24 24)⟩,⟨Z2043,(R Z6965 u70 70),Z2043,Z2043⟩,⟨Z2841,(R Z7753 u64 64),Z2841,Z2841⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4993 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 Z1429 26),(R Z6070 u70 70),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2271 107),(R Z7166 u64 64),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3097⟩,⟨⟨Z406,(R (R Z5298 u79 79) u112 112),Z406,Z406⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z6598 u64 64),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2528 49),Z7561,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3462⟩,⟨⟨Z970,(R (R (R Z5575 u62 62) u87 87) u126 126),Z970,Z970⟩,⟨Z1886,Z6845,Z1886,Z1886⟩,⟨(R u113 Z2718 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3795⟩,⟨⟨Z1167,(R Z5768 u96 96),Z1167,Z1167⟩,⟨(R Z2071 u8 8),(R Z6982 u70 70),(R Z2071 u8 8),(R Z2071 u8 8)⟩,⟨Z2876,(R Z7781 u64 64),Z2876,Z2876⟩,Z4484⟩⟩,⟨⟨⟨Z141,(R (R Z5018 u76 76) u96 96),Z141,Z141⟩,⟨Z1493,Z6214,Z1493,Z1493⟩,⟨(R u109 Z2320 109),(R Z7232 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 Z522 43),(R Z5376 u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1753,(R Z6710 u64 64),Z1753,Z1753⟩,⟨(R u113 Z2602 113),(R Z7587 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3536⟩,⟨⟨(R u82 Z1018 82),(R Z5666 u96 96),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1959,Z6870,Z1959,Z1959⟩,⟨Z2772,(R Z7675 u24 24),Z2772,Z2772⟩,Z3861⟩,⟨⟨Z1296,(R (R Z5805 u62 62) u126 126),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7003 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2892,Z7803,Z2892,Z2892⟩,Z4592⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5197 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1518,Z6430,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7277 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5471 u62 62) u96 96) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1784,(R Z6752 u24 24),Z1784,Z1784⟩,⟨Z2650,Z7623,Z2650,Z2650⟩,Z3619⟩,⟨⟨Z1065,(R (R Z5705 u62 62) u126 126),Z1065,Z1065⟩,⟨(R Z1994 u70 70),(R Z6910 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2807,Z7701,Z2807,Z2807⟩,(R Z4080 u76 76)⟩,⟨⟨(R u26 Z1326 26),(R (R (R Z5845 u62 62) u112 112) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2213 43),(R Z7027 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7851 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩,(R Z4696 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4940 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u26 Z1415 26),Z5986,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2240 107),(R Z7116 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u72 Z333 72),(R Z5267 u79 79),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1583,Z6506,Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R Z7509 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩,⟨⟨(R u82 Z928 82),(R Z5541 u87 87),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1863,(R Z6823 u24 24),Z1863,Z1863⟩,⟨Z2677,(R Z7647 u24 24),Z2677,Z2677⟩,Z3758⟩,⟨⟨(R u82 Z1128 82),(R (R Z5752 u62 62) u126 126),(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z2048,(R (R Z6970 u64 64) u70 70),Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),Z7759,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4998 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1448,(R Z6082 u70 70),Z1448,Z1448⟩,⟨(R u45 Z2299 45),Z7216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3102⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5308 u62 62) u79 79) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6636,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7569 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3467⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R (R Z5582 u62 62) u87 87) u126 126),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1890,Z6850,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z7663 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3813⟩,⟨⟨Z1240,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1240,Z1240⟩,⟨(R u72 Z2079 72),(R Z6989 u70 70),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2880,(R Z7786 u64 64),Z2880,Z2880⟩,Z4524⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5024 u76 76) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1499,Z6350,Z1499,Z1499⟩,⟨(R u109 Z2324 109),(R (R Z7237 u24 24) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3238⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z5381 u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1768,(R Z6721 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2612 113),Z7593,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩,⟨⟨(R u82 Z1026 82),(R Z5671 u96 96),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1967,Z6874,Z1967,Z1967⟩,⟨(R Z2781 u126 126),(R Z7679 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3868⟩,⟨⟨(R (R Z1304 u81 81) u90 90),(R (R Z5814 u62 62) u126 126),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2176,(R (R Z7008 u64 64) u70 70),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7822 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4608⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5206 u62 62) u79 79) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1524 26),(R Z6448 u64 64),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7289 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3317⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5486 u62 62) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u107 Z1819 107),(R Z6794 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2654,(R Z7629 u64 64),Z2654,Z2654⟩,Z3635⟩,⟨⟨Z1077,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1077,Z1077⟩,⟨Z2006,(R (R Z6916 u64 64) u70 70),Z2006,Z2006⟩,⟨Z2818,(R Z7722 u64 64),Z2818,Z2818⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1383,(R (R Z5852 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u43 Z2223 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3009 43),(R (R (R Z4704 u62 62) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4732 u62 62) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1391,(R (R (R Z5864 u62 62) u112 112) u126 126),Z1391,Z1391⟩,⟨(R u107 Z2228 107),Z7089,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R (R Z5225 u79 79) u87 87) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1572,(R Z6466 u24 24),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),Z7494,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3324⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5521 u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1837,Z6811,Z1837,Z1837⟩,⟨Z2664,(R Z7636 u24 24),Z2664,Z2664⟩,Z3656⟩,⟨⟨(R Z1093 u81 81),(R (R Z5723 u62 62) u126 126),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2020,(R Z6955 u70 70),Z2020,Z2020⟩,⟨Z2834,Z7737,Z2834,Z2834⟩,(R (R Z4200 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4954 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1421,(R Z6046 u70 70),Z1421,Z1421⟩,⟨(R u43 Z2246 43),Z7146,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3089⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R (R Z5275 u62 62) u79 79) u96 96) u126 126),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1588,Z6550,Z1588,Z1588⟩,⟨(R u113 Z2518 113),Z7535,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3390⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u90 90),(R Z5552 u87 87),(R (R u82 (R Z934 u81 81) 82) u90 90),(R (R u82 (R Z934 u81 81) 82) u90 90)⟩,⟨Z1876,Z6833,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R Z7652 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩,⟨⟨Z1159,(R Z5757 u96 96),Z1159,Z1159⟩,⟨Z2054,(R (R Z6975 u24 24) u70 70),Z2054,Z2054⟩,⟨Z2869,(R Z7768 u64 64),Z2869,Z2869⟩,(R (R Z4384 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5006 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1466,(R (R Z6100 u64 64) u70 70),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z7225,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u26 Z473 26),(R Z5353 u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6669 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),(R Z7574 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z989,Z5657,Z989,Z989⟩,⟨(R u109 Z1930 109),Z6857,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,(R Z7668 u24 24),Z2757,Z2757⟩,Z3829⟩,⟨⟨(R u26 Z1255 26),(R (R (R Z5786 u62 62) u96 96) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u72 Z2088 72),(R Z6994 u70 70),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2885,Z7792,Z2885,Z2885⟩,(R (R Z4572 u96 96) u112 112)⟩⟩,⟨⟨⟨Z177,(R (R (R Z5040 u62 62) u76 76) u126 126),Z177,Z177⟩,⟨Z1506,(R Z6402 u24 24),Z1506,Z1506⟩,⟨Z2329,Z7253,Z2329,Z2329⟩,Z3255⟩,⟨⟨(R Z590 u16 16),(R (R Z5406 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,(R Z6728 u70 70),Z1775,Z1775⟩,⟨Z2626,(R Z7611 u64 64),Z2626,Z2626⟩,Z3603⟩,⟨⟨(R u82 Z1031 82),Z5689,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1981,(R (R Z6889 u24 24) u70 70),Z1981,Z1981⟩,⟨(R Z2786 u126 126),(R (R Z7684 u24 24) u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3884⟩,⟨⟨(R u26 Z1311 26),(R (R (R Z5830 u62 62) u112 112) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2197,(R Z7018 u70 70),Z2197,Z2197⟩,⟨Z2946,(R Z7831 u64 64),Z2946,Z2946⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4927 u76 76) u79 79) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1407,(R (R Z5871 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u107 Z2233 107),(R Z7108 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z5247 u79 79),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1576,(R Z6476 u24 24),Z1576,Z1576⟩,⟨(R u49 Z2495 49),(R Z7500 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3339⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5530 u62 62) u87 87) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,Z6815,Z1850,Z1850⟩,⟨Z2669,(R Z7640 u24 24),Z2669,Z2669⟩,Z3686⟩,⟨⟨Z1104,(R (R Z5730 u62 62) u126 126),Z1104,Z1104⟩,⟨Z2035,(R Z6960 u70 70),Z2035,Z2035⟩,⟨(R Z2838 u87 87),Z7748,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4224 u79 79)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4978 u76 76) u87 87),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u26 Z1426 26),(R Z6058 u70 70),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2251 43),Z7159,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3093⟩,⟨⟨(R u72 Z398 72),(R (R (R Z5290 u62 62) u79 79) u126 126),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1611,Z6586,Z1611,Z1611⟩,⟨(R u49 Z2524 49),(R Z7551 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z958,(R Z5563 u87 87),Z958,Z958⟩,⟨Z1882,Z6842,Z1882,Z1882⟩,⟨(R u113 Z2712 113),(R Z7656 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3773⟩,⟨⟨Z1164,(R Z5765 u96 96),Z1164,Z1164⟩,⟨Z2061,(R (R Z6979 u24 24) u70 70),Z2061,Z2061⟩,⟨Z2873,Z7776,Z2873,Z2873⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5014 u76 76) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1477,(R Z6186 u24 24),Z1477,Z1477⟩,⟨(R u109 Z2316 109),(R Z7229 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u78 Z503 78),(R (R Z5371 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1742,Z6694,Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z7583,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3524⟩,⟨⟨Z1009,(R Z5663 u96 96),Z1009,Z1009⟩,⟨Z1943,Z6865,Z1943,Z1943⟩,⟨Z2763,(R (R Z7672 u24 24) u64 64),Z2763,Z2763⟩,Z3858⟩,⟨⟨Z1280,Z5796,Z1280,Z1280⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6999 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,Z7797,Z2889,Z2889⟩,(R (R (R Z4583 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z5054 u62 62) u76 76) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1515,Z6414,Z1515,Z1515⟩,⟨(R u109 Z2360 109),Z7270,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3262⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1780,Z6738,Z1780,Z1780⟩,⟨Z2647,Z7618,Z2647,Z2647⟩,Z3616⟩,⟨⟨Z1045,(R (R (R Z5700 u62 62) u112 112) u126 126),Z1045,Z1045⟩,⟨(R Z1991 u70 70),(R Z6906 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2797,Z7690,Z2797,Z2797⟩,(R Z3918 u87 87)⟩,⟨⟨(R u26 Z1319 26),Z5839,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2204,(R Z7023 u70 70),Z2204,Z2204⟩,⟨Z2986,(R Z7842 u64 64),Z2986,Z2986⟩,(R (R Z4668 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1411,Z5978,Z1411,Z1411⟩,⟨(R u107 Z2237 107),(R Z7113 u24 24),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3052⟩,⟨⟨Z320,(R (R Z5258 u79 79) u96 96),Z320,Z320⟩,⟨Z1580,(R (R Z6490 u24 24) u64 64),Z1580,Z1580⟩,⟨(R u113 Z2507 113),(R Z7506 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,(R Z6820 u24 24),Z1859,Z1859⟩,⟨Z2674,(R Z7644 u24 24),Z2674,Z2674⟩,Z3708⟩,⟨⟨(R u82 Z1122 82),(R (R Z5748 u62 62) u126 126),(R u82 Z1122 82),(R u82 Z1122 82)⟩,⟨Z2044,(R Z6966 u70 70),Z2044,Z2044⟩,⟨Z2843,Z7754,Z2843,Z2843⟩,(R (R (R Z4248 u62 62) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4994 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1430,(R Z6072 u70 70),Z1430,Z1430⟩,⟨(R u107 Z2276 107),Z7206,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3099⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5301 u62 62) u79 79) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6600 u64 64),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2530 49),(R Z7563 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3463⟩,⟨⟨Z971,(R (R Z5578 u87 87) u112 112),Z971,Z971⟩,⟨Z1887,Z6846,Z1887,Z1887⟩,⟨(R u113 Z2719 113),(R Z7660 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩,⟨⟨Z1168,(R (R Z5769 u96 96) u112 112),Z1168,Z1168⟩,⟨(R Z2072 u8 8),(R Z6985 u70 70),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2877,Z7782,Z2877,Z2877⟩,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨Z150,(R (R (R (R Z5019 u62 62) u76 76) u96 96) u126 126),Z150,Z150⟩,⟨Z1494,Z6218,Z1494,Z1494⟩,⟨(R u109 Z2321 109),(R Z7233 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5377 u96 96) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,(R Z6714 u70 70),Z1754,Z1754⟩,⟨(R u113 Z2603 113),Z7588,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3557⟩,⟨⟨(R u82 Z1019 82),(R Z5668 u96 96),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1962,Z6871,Z1962,Z1962⟩,⟨Z2773,(R Z7676 u24 24),Z2773,Z2773⟩,Z3863⟩,⟨⟨Z1299,(R Z5808 u112 112),Z1299,Z1299⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7004 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2893,Z7804,Z2893,Z2893⟩,Z4596⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5198 u79 79) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1519,Z6432,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7282 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5473,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u43 Z1789 43),Z6758,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2651,Z7625,Z2651,Z2651⟩,Z3620⟩,⟨⟨Z1067,(R (R Z5707 u62 62) u126 126),Z1067,Z1067⟩,⟨(R Z1995 u70 70),(R Z6912 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2810,(R Z7704 u64 64),Z2810,Z2810⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u26 (R Z1329 u18 18) 26),(R Z5846 u112 112),(R u26 (R Z1329 u18 18) 26),(R u26 (R Z1329 u18 18) 26)⟩,⟨(R u43 Z2214 43),(R Z7029 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z2998 u90 90) u126 126),(R Z4700 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4942 u76 76) u96 96),Z35,Z35⟩,⟨(R u26 Z1416 26),Z5990,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2241 107),(R (R Z7117 u24 24) u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5269 u79 79) u96 96),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1584,Z6514,Z1584,Z1584⟩,⟨(R u113 Z2512 113),(R Z7510 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R Z5543 u87 87) u96 96),(R (R u82 (R Z930 u81 81) 82) u90 90),(R (R u82 (R Z930 u81 81) 82) u90 90)⟩,⟨Z1864,(R Z6824 u24 24),Z1864,Z1864⟩,⟨Z2678,(R Z7648 u24 24),Z2678,Z2678⟩,Z3759⟩,⟨⟨(R u82 Z1132 82),(R Z5753 u96 96),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2049,(R (R Z6971 u24 24) u70 70),Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7762 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4999 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R Z6084 u70 70),(R (R (R Z1460 u76 76) u90 90) u96 96),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2300 45),Z7217,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3103⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5310 u62 62) u79 79) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6638,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7570 u24 24),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,Z3498⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R Z5584 u62 62) u87 87) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),Z6851,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R Z7664 u24 24),Z2731,Z2731⟩,Z3816⟩,⟨⟨(R u72 Z1243 72),(R (R Z5774 u96 96) u112 112),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2081,(R Z6990 u70 70),Z2081,Z2081⟩,⟨Z2881,Z7787,Z2881,Z2881⟩,Z4540⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5027 u62 62) u76 76) u126 126),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1500,Z6366,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z7244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3239⟩,⟨⟨Z579,Z5382,Z579,Z579⟩,⟨Z1769,(R Z6724 u70 70),Z1769,Z1769⟩,⟨(R u113 Z2613 113),Z7595,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨(R u82 Z1027 82),Z5672,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1970,Z6878,Z1970,Z1970⟩,⟨(R Z2782 u126 126),(R Z7680 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3875⟩,⟨⟨(R (R Z1305 u81 81) u90 90),(R (R Z5816 u62 62) u126 126),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2177,(R Z7010 u70 70),Z2177,Z2177⟩,⟨(R u113 Z2930 113),Z7823,(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R (R Z4616 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5207 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1530 26),(R Z6450 u24 24),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3318⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5492 u62 62) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u107 Z1827 107),Z6800,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2659,(R Z7632 u64 64),Z2659,Z2659⟩,Z3639⟩,⟨⟨Z1078,(R Z5716 u96 96),Z1078,Z1078⟩,⟨Z2012,(R (R Z6947 u24 24) u70 70),Z2012,Z2012⟩,⟨Z2819,Z7728,Z2819,Z2819⟩,(R Z4108 u76 76)⟩,⟨⟨Z1387,(R (R (R Z5855 u62 62) u112 112) u126 126),Z1387,Z1387⟩,⟨(R u43 Z2224 43),(R Z7034 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3011 43),(R Z4708 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4921 u76 76) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1392,(R (R (R Z5866 u62 62) u112 112) u126 126),Z1392,Z1392⟩,⟨(R u107 Z2229 107),Z7091,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5230 u79 79) u87 87) u112 112),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1573,(R Z6470 u24 24),Z1573,Z1573⟩,⟨(R (R Z2460 u16 16) u64 64),Z7495,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3325⟩,⟨⟨(R Z746 u16 16),(R (R Z5522 u87 87) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1843,Z6812,Z1843,Z1843⟩,⟨Z2665,(R Z7637 u24 24),Z2665,Z2665⟩,Z3672⟩,⟨⟨(R (R Z1094 u81 81) u87 87),Z5724,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2021,(R Z6957 u70 70),Z2021,Z2021⟩,⟨(R Z2835 u87 87),(R Z7740 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4964 u62 62) u76 76) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1423,(R Z6050 u70 70),Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z7148,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3090⟩,⟨⟨(R u72 Z389 72),(R (R Z5276 u79 79) u96 96),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1589,Z6554,Z1589,Z1589⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7537,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3432⟩,⟨⟨Z936,(R (R Z5554 u87 87) u112 112),Z936,Z936⟩,⟨Z1877,Z6835,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R Z7653 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3764⟩,⟨⟨Z1160,(R (R (R Z5759 u62 62) u96 96) u126 126),Z1160,Z1160⟩,⟨Z2055,(R (R Z6976 u24 24) u70 70),Z2055,Z2055⟩,⟨Z2870,Z7772,Z2870,Z2870⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5010 u62 62) u76 76) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1467,(R Z6124 u24 24),Z1467,Z1467⟩,⟨(R u109 Z2313 109),(R Z7226 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z474,Z5360,Z474,Z474⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z7576 u24 24),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,Z3517⟩,⟨⟨Z997,Z5659,Z997,Z997⟩,⟨(R u109 Z1931 109),Z6858,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2758 u62 62),(R Z7669 u24 24),(R Z2758 u62 62),(R Z2758 u62 62)⟩,Z3830⟩,⟨⟨(R u26 Z1257 26),(R (R (R Z5788 u62 62) u96 96) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u72 Z2091 72),(R Z6995 u70 70),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2886,(R Z7793 u64 64),Z2886,Z2886⟩,(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R (R Z5045 u62 62) u76 76) u126 126),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1507,(R Z6404 u24 24),Z1507,Z1507⟩,⟨(R u45 Z2330 45),(R Z7256 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩,⟨⟨(R Z591 u16 16),Z5407,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1776,(R Z6729 u70 70),Z1776,Z1776⟩,⟨Z2628,Z7612,Z2628,Z2628⟩,Z3613⟩,⟨⟨Z1040,(R (R Z5691 u62 62) u126 126),Z1040,Z1040⟩,⟨Z1983,(R Z6893 u70 70),Z1983,Z1983⟩,⟨Z2787,(R Z7685 u24 24),Z2787,Z2787⟩,Z3885⟩,⟨⟨(R u26 Z1313 26),(R (R Z5833 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2201,(R Z7020 u70 70),Z2201,Z2201⟩,⟨(R u26 Z2950 26),Z7833,(R u26 Z2950 26),(R u26 Z2950 26)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4928 u76 76) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1408,(R Z5954 u70 70),Z1408,Z1408⟩,⟨(R u107 Z2234 107),(R Z7109 u24 24),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z300,(R (R Z5248 u79 79) u96 96),Z300,Z300⟩,⟨Z1577,(R Z6478 u24 24),Z1577,Z1577⟩,⟨(R u49 Z2499 49),(R Z7502 u24 24),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3351⟩,⟨⟨Z750,(R Z5531 u87 87),Z750,Z750⟩,⟨Z1853,(R Z6817 u64 64),Z1853,Z1853⟩,⟨Z2671,(R Z7641 u24 24),Z2671,Z2671⟩,Z3690⟩,⟨⟨Z1105,Z5734,Z1105,Z1105⟩,⟨Z2038,(R Z6961 u70 70),Z2038,Z2038⟩,⟨(R Z2839 u87 87),Z7750,(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4991 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1427 26),(R Z6062 u70 70),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2252 43),Z7160,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3095⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z5293 u79 79) u112 112),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),Z6588,(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2525 49),Z7553,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3439⟩,⟨⟨Z959,(R (R (R Z5564 u62 62) u87 87) u126 126),Z959,Z959⟩,⟨Z1884,Z6843,Z1884,Z1884⟩,⟨(R u113 Z2713 113),(R Z7657 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3793⟩,⟨⟨Z1165,(R (R (R Z5766 u62 62) u96 96) u126 126),Z1165,Z1165⟩,⟨Z2063,(R (R Z6980 u24 24) u70 70),Z2063,Z2063⟩,⟨Z2874,Z7777,Z2874,Z2874⟩,(R (R (R Z4416 u62 62) u87 87) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5015 u76 76) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1489,Z6194,Z1489,Z1489⟩,⟨(R u109 Z2317 109),(R Z7230 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3211⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5374 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1743,(R Z6698 u64 64),Z1743,Z1743⟩,⟨(R u49 Z2579 49),Z7584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3525⟩,⟨⟨(R u82 Z1016 82),(R Z5664 u96 96),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1955,(R Z6868 u64 64),Z1955,Z1955⟩,⟨Z2764,(R Z7673 u24 24),Z2764,Z2764⟩,Z3859⟩,⟨⟨Z1292,(R (R Z5800 u62 62) u126 126),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7000 u64 64) u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2890,Z7798,Z2890,Z2890⟩,(R (R (R Z4584 u62 62) u96 96) u126 126)⟩⟩,⟨⟨⟨Z194,(R Z5055 u76 76),Z194,Z194⟩,⟨Z1516,Z6422,Z1516,Z1516⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7271 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3263⟩,⟨⟨(R u45 Z634 45),(R (R Z5452 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1781,Z6742,Z1781,Z1781⟩,⟨Z2648,Z7619,Z2648,Z2648⟩,Z3617⟩,⟨⟨Z1046,(R (R Z5703 u62 62) u126 126),Z1046,Z1046⟩,⟨(R Z1992 u70 70),(R Z6907 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2801,Z7693,Z2801,Z2801⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R u26 Z1320 26),(R (R Z5841 u62 62) u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2206,(R Z7025 u70 70),Z2206,Z2206⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7845 u64 64),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩,(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4934 u76 76) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1413,(R Z5982 u24 24),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z7114 u24 24),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3067⟩,⟨⟨(R Z323 u8 8),(R Z5262 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1581,(R (R Z6492 u24 24) u64 64),Z1581,Z1581⟩,⟨(R u113 Z2508 113),(R Z7507 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨(R u82 Z921 82),(R Z5536 u87 87),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1860,(R Z6821 u24 24),Z1860,Z1860⟩,⟨Z2675,(R Z7645 u24 24),Z2675,Z2675⟩,Z3716⟩,⟨⟨Z1125,Z5749,Z1125,Z1125⟩,⟨Z2046,(R Z6967 u70 70),Z2046,Z2046⟩,⟨Z2846,Z7755,Z2846,Z2846⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨Z88,(R Z4996 u76 76),Z88,Z88⟩,⟨Z1432,(R Z6074 u70 70),Z1432,Z1432⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7214 u64 64),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3100⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5305 u62 62) u79 79) u112 112) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z6628 u64 64),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7567 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3464⟩,⟨⟨Z972,(R (R (R (R Z5579 u62 62) u87 87) u112 112) u126 126),Z972,Z972⟩,⟨Z1888,(R Z6847 u64 64),Z1888,Z1888⟩,⟨(R u113 Z2720 113),(R Z7661 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩,⟨⟨(R Z1170 u24 24),(R Z5770 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2076,(R Z6987 u70 70),Z2076,Z2076⟩,⟨Z2878,Z7783,Z2878,Z2878⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨Z156,(R Z5021 u76 76),Z156,Z156⟩,⟨Z1497,(R Z6230 u64 64),Z1497,Z1497⟩,⟨(R u109 Z2322 109),(R Z7234 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z554 107),(R Z5379 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1755,(R (R Z6719 u24 24) u70 70),Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z7590,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3559⟩,⟨⟨Z1021,(R Z5669 u96 96),Z1021,Z1021⟩,⟨Z1963,Z6872,Z1963,Z1963⟩,⟨Z2776,(R (R Z7677 u24 24) u64 64),Z2776,Z2776⟩,Z3864⟩,⟨⟨(R (R Z1301 u81 81) u90 90),(R (R (R Z5809 u62 62) u112 112) u126 126),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2155,(R Z7005 u70 70),Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R Z7807 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4600⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5202 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1520 26),Z6434,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7286 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u109 Z663 109),(R (R Z5479 u62 62) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),Z6760,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z7626 u64 64),Z2652,Z2652⟩,Z3632⟩,⟨⟨Z1068,(R Z5711 u96 96),Z1068,Z1068⟩,⟨Z1996,(R Z6913 u70 70),Z1996,Z1996⟩,⟨Z2815,(R Z7711 u64 64),Z2815,Z2815⟩,(R Z4088 u76 76)⟩,⟨⟨Z1360,(R (R Z5848 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2221 43),(R Z7031 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2999,(R (R (R Z4701 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4946 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1417 26),Z6014,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2242,Z7130,Z2242,Z2242⟩,Z3079⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5270 u79 79) u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1585,Z6518,Z1585,Z1585⟩,⟨(R u113 Z2513 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3378⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R (R Z5546 u87 87) u96 96) u112 112),(R (R u82 (R Z931 u81 81) 82) u90 90),(R (R u82 (R Z931 u81 81) 82) u90 90)⟩,⟨Z1866,(R Z6825 u24 24),Z1866,Z1866⟩,⟨Z2679,(R Z7649 u24 24),Z2679,Z2679⟩,Z3760⟩,⟨⟨(R u82 Z1134 82),(R Z5754 u96 96),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2050,(R (R Z6972 u24 24) u70 70),Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),Z7764,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5000 u62 62) u76 76) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1462 u76 76) u90 90) u96 96),(R Z6086 u70 70),(R (R (R Z1462 u76 76) u90 90) u96 96),(R (R (R Z1462 u76 76) u90 90) u96 96)⟩,⟨(R u45 Z2301 45),Z7220,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3104⟩,⟨⟨Z455,(R (R (R Z5312 u62 62) u79 79) u126 126),Z455,Z455⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6646,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7571 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R (R Z5586 u62 62) u87 87) u126 126),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u109 Z1918 109),Z6852,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7665 u24 24),Z2734,Z2734⟩,Z3817⟩,⟨⟨(R u72 Z1246 72),(R (R (R Z5777 u62 62) u96 96) u126 126),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u72 Z2082 72),(R (R Z6991 u64 64) u70 70),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2882,Z7788,Z2882,Z2882⟩,Z4544⟩⟩,⟨⟨⟨Z165,(R (R (R Z5034 u62 62) u76 76) u126 126),Z165,Z165⟩,⟨Z1501,Z6374,Z1501,Z1501⟩,⟨(R u109 Z2326 109),(R Z7247 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3241⟩,⟨⟨(R Z586 u16 16),Z5383,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1770,(R Z6725 u70 70),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z7599,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩,⟨⟨(R u82 Z1028 82),Z5676,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1972,Z6879,Z1972,Z1972⟩,⟨Z2783,(R (R Z7681 u24 24) u64 64),Z2783,Z2783⟩,Z3880⟩,⟨⟨(R Z1306 u81 81),Z5820,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2178,(R (R Z7015 u64 64) u70 70),Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7827,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4620⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z5220 u62 62) u79 79) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z6454 u24 24),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R Z2456 u64 64),(R Z7489 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3321⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5497 u62 62) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u107 Z1828 107),(R Z6805 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2661,(R Z7633 u24 24),Z2661,Z2661⟩,Z3641⟩,⟨⟨(R (R Z1089 u81 81) u87 87),Z5717,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2015,(R Z6948 u70 70),Z2015,Z2015⟩,⟨Z2821,(R Z7729 u64 64),Z2821,Z2821⟩,(R Z4112 u76 76)⟩,⟨⟨Z1388,(R (R Z5858 u62 62) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2225 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u43 Z3018 43),(R (R Z4716 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24997 ok24997)
