import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s29638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 109961363914776) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 8265060178308352278580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 882808890990297108) (lf 1957999) (lf 1957999))) (node (node (lf 110512261243017) (lf 810737553325326360) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638464533) (lf 8855193846986918133790) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 116011094310920) (lf 1728663) (lf 1728663)) (node (lf 139104933028069) (lf 11140530214) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 810731505810817156) (lf 1008900885470511148) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 172627486720042) (lf 9150666011339979096094) (lf 172627486720042) (lf 172627486720042)) (node (lf 106994141370981130044981282) (lf 846770197561163784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 1098976173398360114) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 352291) (lf 1008916274136809539) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 9150512896649229615148) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 9395699724) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9297969744653746339864) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192781) (lf 9371810780636921724982) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 91270471270436) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7453250302387237781643) (lf 1080971123154092056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846776247694688404) (lf 113260301500446) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120901657) (lf 14966620196) (lf 8120901657) (lf 8120901657)) (node (lf 16712130803) (lf 103365501976618) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 136350717116456) (lf 8523358271) (lf 8523358271)) (node (lf 7852597349) (lf 114358336749576) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 1062953972912341048) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229469349) (lf 1117015865977405536) (lf 125906229469349) (lf 125906229469349)) (node (lf 7969930299079227113608) (lf 139650057355316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8855486620552901755048) (lf 738668407435853838) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9298023787849274884120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 9298059838636526469184) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488242360368) (lf 1062939679261065252) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671480971) (lf 900809546275553310) (lf 10671480971) (lf 10671480971)) (node (lf 855784546461073558) (lf 7084369466302363254814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 1728568) (lf 2056415) (lf 2056415)) (node (lf 136905775554793) (lf 9003074050948594499626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14563877001) (lf 1116999922052169780) (lf 14563877001) (lf 14563877001)) (node (lf 139650796011678) (lf 9371864816135868874792) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443547845) (lf 846766899294666764) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 1044949475376562256) (lf 3178765) (lf 3178765))) (node (node (lf 1035920284480454790) (lf 6715326495137909162008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8634004080183119200394) (lf 123158724870216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 7010510426915794632724) (lf 16040943787) (lf 16040943787)) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 92487031301390908245950482) (lf 8855446045267516456984) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 186924761907220) (lf 9372062987713613070400) (lf 186924761907220) (lf 186924761907220)) (node (lf 16846315699) (lf 936852087592583204) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542185) (lf 8855337962174994251806) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 6124958618387998687240) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 127555966140464) (lf 16980599019) (lf 16980599019))) (node (node (lf 12819095703) (lf 1144021519950659638) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 103363488645132) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077))) (node (node (lf 31338833158153) (lf 7600815246673852039192) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871693) (lf 136355548954736) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 1062930883168043028) (lf 139104127639725) (lf 139104127639725)) (lf 3359055)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 128654404575394) (lf 131951596797976) (lf 128654404575394) (lf 128654404575394)) (node (lf 8781650092566125297806) (lf 9371873829932193398836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666995278) (lf 104463537258516) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 2885787659) (lf 819744752580083736) (lf 2885787659) (lf 2885787659)) (node (lf 11363446580124630417428) (lf 6641602572536254922782) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 2023575) (lf 122608164110348) (lf 2023575) (lf 2023575)) (node (lf 1135043461982863588) (lf 801734195516145706) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966248267908) (lf 12080930868) (lf 98966248267908) (lf 98966248267908)) (node (lf 1414197357364789290) (lf 9372080983420424912926) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1876163) (lf 1044909887320358920) (lf 1876163) (lf 1876163)) (node (lf 1139548160517701820) (lf 8707718984583891894322) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877828) (lf 9150666019036560490540) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 1044938477039058956) (lf 136905372803301) (lf 136905372803301)) (lf 3244331))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 7527091320773662916632) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858317001) (lf 8265060179407863906358) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 846770199440212004) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9887797121270128132100) (lf 1143997876691820568) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319459988) (lf 138549069316126) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711885001) (lf 14161362986) (lf 16711885001) (lf 16711885001)) (node (lf 17114783987) (lf 11408965674) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 16643981347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309023) (lf 7084360464600666636328) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 666609713886167052) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 1044949469739221048) (lf 3162371) (lf 3162371))) (node (node (lf 8412526040113757855906) (lf 1144037463741677664) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560262142083443753096) (lf 131953610063926) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1925227) (lf 1071934784022183950) (lf 1925227) (lf 1925227)) (lf 3227961))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 9298059816646293913624) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 9298077853035035983936) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 846774597486788644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927828394254614662) (lf 927831144039825438) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1107989974220062870) (lf 9150404802561591132190) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 1728700) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933528) (lf 103366038798384) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 86871821664394) (lf 878307492667850806) (lf 86871821664394) (lf 86871821664394)) (node (lf 175926223028280) (lf 9298167911833444024360) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449944167) (lf 747674507178983436) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 15973449838) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663461) (lf 7600770210677578252312) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 113263388508236) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 91269397528596) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 9740205152083657170950) (lf 711652306357305368) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 819754100241744018) (lf 9298239960631389061144) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 729111) (lf 9371954905720602493000) (lf 729111) (lf 729111)) (node (lf 66528306159669) (lf 8707718976887310499876) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013756563) (lf 1008898681950724136) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 8265060166213724373022) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 666607515399782408) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 1062953972912341040) (lf 2072701) (lf 2072701))) (node (node (lf 12953313433) (lf 918841539252813888) (lf 12953313433) (lf 12953313433)) (node (lf 918844288368394372) (lf 9150395803058917769260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243913) (lf 1062926485121531916) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440927) (lf 9003074071839315427408) (lf 3440927) (lf 3440927))) (node (node (lf 57728186064937) (lf 9297915701458217795608) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886822541) (lf 139654620758136) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 846774596413046804) (lf 132507057823917) (lf 132507057823917)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 6715425574329711493144) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 9371954894725486215220) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192058063) (lf 127553281785876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5033517067) (lf 900809545872900120) (lf 5033517067) (lf 5033517067)) (node (lf 134702859460787) (lf 8855211861385427648542) (lf 134702859460787) (lf 134702859460787)) (node (lf 729161) (lf 14966489108) (lf 729161) (lf 729161)) (node (lf 1135043461982748852) (lf 1062942977795948586) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 2080563219) (lf 12886237248) (lf 2080563219) (lf 2080563219)) (node (lf 139100905971885) (lf 98967321215016) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892547) (lf 9127264264) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529118) (lf 134152364916786) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88253503491431971867082756) (lf 1008918473160097859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99135754527527676485861384) (lf 105565196386356) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 8707718963693170966540) (lf 136904835899561) (lf 136904835899561)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 9297978751853001097240) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573321) (lf 9298167919530025418806) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695761) (lf 93469494558756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 10940039198) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855654) (lf 7379508364282998194206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007691) (lf 14966816816) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 1062952877561839658) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691372703) (lf 8264961092519480180776) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 7010429357724455305228) (lf 6778560549) (lf 6778560549)) (node (lf 3252619) (lf 16375513144) (lf 3252619) (lf 3252619))) (node (node (lf 10846928731713944436742) (lf 1135043458626453624) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302214667) (lf 109964048269376) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 738671705970737172) (lf 7449960491) (lf 7449960491)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (node (lf 1369155862660481064) (lf 9150503878454858579992) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 8855446076609906966728) (lf 9298086860234290741312) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507124990160) (lf 97867541135396) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1171593) (lf 1008913529518686238) (lf 1171593) (lf 1171593)) (node (lf 31339772813337) (lf 7527136360068471586846) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 14966833214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 12616925232) (lf 8523849851) (lf 8523849851))) (node (node (lf 2326540) (lf 1008906383028650038) (lf 2326540) (lf 2326540)) (node (lf 12953575613) (lf 98967589650476) (lf 12953575613) (lf 12953575613)) (node (lf 7986798631) (lf 765688906225369100) (lf 7986798631) (lf 7986798631)) (node (lf 3326223) (lf 127556100358206) (lf 3326223) (lf 3326223))) (node (node (lf 26940786663433) (lf 9297870665461944008728) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 139651667968076) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 7010528441314304147476) (lf 62129722466349) (lf 62129722466349)) (lf 3424585))) (node (node (node (lf 92919001325703) (lf 878294296514854936) (lf 92919001325703) (lf 92919001325703)) (node (lf 1089971177395601554) (lf 9372080980121890029592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 9372062995410194464846) (lf 974871) (lf 974871)) (node (lf 8121131109) (lf 9003074047650059616292) (lf 8121131109) (lf 8121131109))) (node (node (lf 172051) (lf 1135014319756378152) (lf 172051) (lf 172051)) (node (lf 66524816023577) (lf 9371864810638310735902) (lf 66524816023577) (lf 66524816023577)) (node (lf 193520556818512) (lf 846766899026231304) (lf 193520556818512) (lf 193520556818512)) (node (lf 1711436586065756268) (lf 13959299120) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15101075615) (lf 1116998271643877440) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 846774595876175884) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178789) (lf 134156257230956) (lf 3178789) (lf 3178789))) (node (node (lf 128104447402149) (lf 6715389545532692463640) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 9150404814656219037748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 103364025581588) (lf 139104127590605) (lf 139104127590605)) (lf 3490133)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7600869289869380583448) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 7527136373262611120182) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017742) (lf 134150351650836) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624254603) (lf 927831143637172248) (lf 13624254603) (lf 13624254603)) (node (lf 103915996881045) (lf 100066161770526) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967257) (lf 950363985986175012) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 846774597889441834) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893331) (lf 13826023502) (lf 10268893331) (lf 10268893331)) (node (lf 138551150149804) (lf 112161460944936) (lf 138551150149804) (lf 138551150149804)) (node (lf 1990819) (lf 1044938476770623496) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 129754989428792) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517413531813) (lf 1135019269370642508) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 123157382692916) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 127552744914956) (lf 132506789159081) (lf 132506789159081)) (lf 3227955))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 846771849111306380) (lf 7600923333064909127704) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206735) (lf 7600959383852160712768) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510992464) (lf 855774093315014692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 8855247890182446678046) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810635) (lf 1728560) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164280) (lf 9002866885365735079978) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330573028832560971784) (lf 878307492533633076) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565935550622) (lf 9298023796645367906344) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638241445) (lf 81373255860236) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 12752224318) (lf 3211529) (lf 3211529))) (node (node (lf 100616656707719) (lf 6198817661073102192664) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 131954281152576) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 8707601874500905631764) (lf 16846266603) (lf 16846266603)) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 8855364980474223640600) (lf 1466419) (lf 1466419)) (node (lf 7852302357) (lf 9150666030031676768320) (lf 7852302357) (lf 7852302357)) (node (lf 7986896947) (lf 1062939679261130788) (lf 7986896947) (lf 7986896947))) (node (node (lf 14026907785) (lf 1144003926154002462) (lf 14026907785) (lf 14026907785)) (node (lf 66524816023607) (lf 9150449838557864919070) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 6124949611188743929864) (lf 794719) (lf 794719)) (node (lf 1040507) (lf 134148203675696) (lf 1040507) (lf 1040507))) (node (node (lf 1288081174635470870) (lf 1135007172595253302) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 614467) (lf 123156845821996) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 9002776796880513089548) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 134153170223166) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 12248998395249496195084) (lf 131956428636256) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104396091627) (lf 81367618945044) (lf 139104396091627) (lf 139104396091627)) (lf 3375437))) (node (node (node (lf 92919001325701) (lf 10939990040) (lf 92919001325701) (lf 92919001325701)) (node (lf 64325255864371) (lf 7084306415907579953182) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777863) (lf 9372081019704308629600) (lf 1777863) (lf 1777863)) (node (lf 112434676557187077582389300) (lf 91263223595046) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3556974613) (lf 810742501865848876) (lf 3556974613) (lf 3556974613)) (node (lf 94300641405253634983526424) (lf 8855446048566051340318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 876645) (lf 747672308692598792) (lf 876645) (lf 876645)) (node (lf 139105067180221) (lf 16375513136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1843393) (lf 1144021520621748288) (lf 1843393) (lf 1843393)) (node (lf 15503794375) (lf 9150485875051465343020) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 103363488710668) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309861)) (node (node (lf 127554691580068) (lf 9371720692151699734552) (lf 127554691580068) (lf 127554691580068)) (node (lf 1695823) (lf 9150449850652492824628) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 1062930883168108564) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424599))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 112160387203096) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 8855355988668131672116) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 1098981673104474132) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454317793297612932) (lf 810731500307120152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64325255864357) (lf 9297915704756752678942) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023647) (lf 1004384090159480844) (lf 2023647) (lf 2023647)) (node (lf 139104933028021) (lf 12617826342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 83572884127876) (lf 1008913530458210348) (lf 83572884127876) (lf 83572884127876)) (node (lf 172631513350194) (lf 9298239963929923944478) (lf 172631513350194) (lf 172631513350194)) (node (lf 1892581) (lf 74770549178376) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 11945836594) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 417827) (lf 1008916280780783688) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 855787292689154060) (lf 136904835915977) (lf 136904835915977)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 9371756720948718764056) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 8265042165009354391606) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 765702099828031524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 1116999920173121560) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574692) (lf 123155906297886) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272265) (lf 122606955462698) (lf 15101272265) (lf 15101272265)) (node (lf 17114800375) (lf 855777391849963562) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 16107044899) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 138549740404776) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258181) (lf 5460875833932270125068) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 12751192120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 99517413499013) (lf 1135030259721961507) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560226109437932765320) (lf 105565330604086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150634525732254580904) (lf 747675606690611214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763625100) (lf 9371810764144247308312) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 1098968476816900132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13892706443) (lf 900827138461597726) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161190) (lf 7379517371482252951582) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 1826872) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933528) (lf 129753781469226) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972861642219094152) (lf 1135014320561684532) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 8855364989270316662824) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 7010501415318493364236) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 13960183888) (lf 3195149) (lf 3195149))) (node (node (lf 8486322021408760414342) (lf 7084261376612771282968) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 131954818023496) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 7231871355800711905300) (lf 16846250155) (lf 16846250155)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617462112403) (lf 9150593950447406153752) (lf 100617462112403) (lf 100617462112403)) (node (lf 778329) (lf 9372081002112122585152) (lf 778329) (lf 778329)) (node (lf 9224480056519836713138) (lf 1062952877159186468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1234013787166769171) (lf 810740302842593320) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 35737953542169) (lf 9150485867354883948574) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 639585917098639368) (lf 1827023) (lf 1827023)) (node (lf 17114816755) (lf 129754989428784) (lf 17114816755) (lf 17114816755))) (node (node (lf 12819095695) (lf 900825489529700416) (lf 12819095695) (lf 12819095695)) (node (lf 5167980613) (lf 6715425585324827770924) (lf 5167980613) (lf 5167980613)) (node (lf 15503777959) (lf 855760899175481356) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 129755526299716) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999397) (lf 8264898033328603856920) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323589) (lf 138554572243056) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1098959680723877908) (lf 130307900154029) (lf 130307900154029)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 136349643374616) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 8855446060660679245876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 7674728321559367811092) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5033271307) (lf 819738699561877528) (lf 5033271307) (lf 5033271307)) (node (lf 11363716797751741530132) (lf 6715389548831227346974) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9076798002143725928598) (lf 950363984509779982) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461982863540) (lf 93462246850602) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237015) (lf 12080144436) (lf 1237015) (lf 1237015)) (node (lf 106115557138605) (lf 94569274638376) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876131) (lf 9127198728) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 104465550524466) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 99135164195684672269221896) (lf 9372026947921477763116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 1062952875548573708) (lf 132506789388489) (lf 132506789388489)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 7600878297068635340824) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 9371864823832450269238) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913489) (lf 7010528450110397169700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988683) (lf 1143997876692082712) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 139648580960286) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 14966669354) (lf 14564270233) (lf 14564270233)) (node (lf 16577880247) (lf 855787294702420010) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 8264952085320225423400) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 6567707499954620760076) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 13959299128) (lf 3187075) (lf 3187075))) (node (node (lf 8412490009117514285188) (lf 1117024662070427760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 136351656640566) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 9529917454) (lf 7449976939) (lf 7449976939)) (lf 3277113))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 9371846792941266337816) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206729) (lf 9371864829330008408128) (lf 15101206729) (lf 15101206729)) (node (lf 132507057856721) (lf 7010564478907416199204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9597722761) (lf 1008893184392323102) (lf 9597722761) (lf 9597722761)) (node (lf 9076653868811560468630) (lf 9297978755151535980574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 1540191) (lf 2056395) (lf 2056395)) (node (lf 136905708339416) (lf 855781789896425520) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 19059081228) (lf 900827140072210486) (lf 19059081228) (lf 19059081228)) (node (lf 175926223028272) (lf 9371954888128416448552) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047274567) (lf 747674507715854348) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 16376103028) (lf 3211535) (lf 3211535))) (node (node (lf 31338833174565) (lf 8264852997332330070040) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 123158993305676) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 765693303735009300) (lf 68727060930667) (lf 68727060930667)) (lf 3342661))) (node (node (node (lf 9740205152083657170948) (lf 734173610880778264) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1089971177462849698) (lf 9372026936926361485336) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 778263) (lf 9298276015816687157320) (lf 778263) (lf 778263)) (node (lf 8389566579) (lf 104464611000356) (lf 8389566579) (lf 8389566579))) (node (node (lf 7748434236364146507923) (lf 1008913530189774888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119897) (lf 8855355976573503766558) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585320401457315920) (lf 8781316786604770230280) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436586065756268) (lf 1098982770468175920) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 15100797081) (lf 927847087293972544) (lf 15100797081) (lf 15100797081)) (node (lf 8412634141899923931268) (lf 9371756731943835041836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 1098955282677366796) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 129756331606096) (lf 3473695) (lf 3473695))) (node (node (lf 57727649128457) (lf 9371702677753190219800) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306960629901) (lf 139654889193596) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091597) (lf 7010564470111323176980) (lf 139104396091597) (lf 139104396091597)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 7084360455804573614104) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 9372062981116543303732) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 9003074038853966594068) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9597722763) (lf 900827138058944536) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 9150359766565317345310) (lf 99517816152213) (lf 99517816152213)) (node (lf 991321) (lf 1004396186398179364) (lf 991321) (lf 991321)) (node (lf 2023543) (lf 1098971775351783466) (lf 2023543) (lf 2023543))) (node (node (lf 2080563207) (lf 13087801408) (lf 2080563207) (lf 2080563207)) (node (lf 105565801316524) (lf 100066832859176) (lf 105565801316524) (lf 105565801316524)) (node (lf 1990891) (lf 855787292420718600) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 104466221613112) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414894044227608610) (lf 1008918479804039244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 9002866868873060663308) (lf 128108474212521) (lf 128108474212521)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3506545) (lf 4630814725) (lf 4630814725)) (node (lf 130304812884133) (lf 9371765728147973521432) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595529) (lf 9371954895824997842998) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722695729) (lf 801730896981262372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758734477) (lf 13087522846) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 7527082316872943042590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 190223699656778) (lf 116011227922480) (lf 190223699656778) (lf 190223699656778)) (node (lf 2039929) (lf 1098981674580869162) (lf 2039929) (lf 2039929))) (node (node (lf 10330573011789929414664) (lf 17046683683) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117047) (lf 9297978760649094119464) (lf 140200686117047) (lf 140200686117047)) (node (lf 15906709733) (lf 8707529812508821061644) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 882809993186279486) (lf 3293443) (lf 3293443))) (node (node (lf 10847144912192706764834) (lf 1144050657881211000) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99740291179273090748661770) (lf 112163071557696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8255266859) (lf 6567779561946705330196) (lf 8255266859) (lf 8255266859)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 1369155863667154988) (lf 9298077831044803428376) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1728707) (lf 9371873836529263165504) (lf 1728707) (lf 1728707)) (node (lf 132507124957392) (lf 103365099323428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14026924169) (lf 1080971123556745246) (lf 14026924169) (lf 14026924169)) (node (lf 66524279136309) (lf 7600923336363444011038) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305037) (lf 14966980688) (lf 15101305037) (lf 15101305037)) (node (lf 8389615731) (lf 104457765847088) (lf 8389615731) (lf 8389615731))) (node (node (lf 19059081228) (lf 1008906378532118582) (lf 19059081228) (lf 19059081228)) (node (lf 12953567420) (lf 100067101294636) (lf 12953567420) (lf 12953567420)) (node (lf 6912794663) (lf 846770197829599244) (lf 6912794663) (lf 6912794663)) (node (lf 3391763) (lf 9003074061943710777406) (lf 3391763) (lf 3391763))) (node (node (lf 57727649128487) (lf 9371657641756916432920) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 8707628896098669903892) (lf 68726792233005) (lf 68726792233005)) (lf 3457353))) (node (node (node (lf 10268778629) (lf 774708756306296856) (lf 10268778629) (lf 10268778629)) (node (lf 1482805) (lf 92369580261406) (lf 1482805) (lf 1482805)) (node (lf 12618104422856315682838) (lf 9372026976508780085344) (lf 12618104422856315682838) (lf 12618104422856315682838)) (node (lf 8121131061) (lf 129753378816036) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677893637) (lf 11543085091) (lf 1677893637) (lf 1677893637)) (node (lf 66524279021593) (lf 8265069173412979130398) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272273) (lf 7010501413119470108680) (lf 15101272273) (lf 15101272273)) (node (lf 208915598835820) (lf 15570108464) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1581209) (lf 1116999922857476160) (lf 1581209) (lf 1581209)) (node (lf 5302198343) (lf 7600959372857044434988) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 7010564465713276665868) (lf 66527500509225) (lf 66527500509225)) (lf 3195173)) (node (node (lf 128104447402121) (lf 8264916047727113371672) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132620) (lf 9297978767246163886132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 855765297222058004) (lf 139104127590573) (lf 139104127590573)) (lf 3539285)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 8264952076524132401176) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 8265006136212335362102) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 747687701318516772) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11476787339) (lf 1008913529116033048) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460773) (lf 105563719991326) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288921) (lf 1004407181514620964) (lf 6510288921) (lf 6510288921)) (node (lf 8523800691) (lf 7010564482205951082538) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671562903) (lf 15033172003) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 113260972589096) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 12617580552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889919) (lf 134153036005432) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 95119098552453) (lf 1144026468625399884) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 131953475846196) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 129751768203276) (lf 136904835670185) (lf 136904835670185)) (lf 3309875))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674276) (lf 8265006119719660945432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16174948559) (lf 8265042170506912530496) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510992432) (lf 882795691481890852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43432789794823) (lf 878301993499017246) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802505322675) (lf 9150395795362336374814) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056413) (lf 1826864) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466033208) (lf 104465013653546) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893321) (lf 1008905279020367907) (lf 10268893321) (lf 10268893321)) (node (lf 1144019871287656606) (lf 8265042157312772997160) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443613413) (lf 6272631652368769122316) (lf 16443613413) (lf 16443613413)) (node (lf 3227913) (lf 936856487249707076) (lf 3227913) (lf 3227913))) (node (node (lf 127005875314855) (lf 6346391613663047041048) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772278987) (lf 136352327729216) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9150512885654113337368) (lf 3691421747) (lf 3691421747)) (node (lf 186924762071108) (lf 9298239982621621616704) (lf 186924762071108) (lf 186924762071108)) (node (lf 13651140118578579005490) (lf 1098968476816965668) (lf 13651140118578579005490) (lf 13651140118578579005490))) (node (node (lf 1712269) (lf 1144021518340046878) (lf 1712269) (lf 1712269)) (node (lf 31339772715033) (lf 9298023791147809767454) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 630578717843881992) (lf 778319) (lf 778319)) (node (lf 1007731) (lf 458800) (lf 1007731) (lf 1007731))) (node (node (lf 1288081174635470862) (lf 1135014320695902262) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 93467883945996) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 31339370061861) (lf 7084306412609045069848) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124497688531386380) (lf 136354475212896) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057873101) (lf 103364025516052) (lf 132507057873101) (lf 132507057873101)) (lf 3391821))) (node (node (node (lf 11342651529) (lf 10201096216) (lf 11342651529) (lf 11342651529)) (node (lf 29140480991253) (lf 7379454321087469649950) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 9372063014101892137072) (lf 2023641) (lf 2023641)) (node (lf 139104933028083) (lf 1044926379994775590) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 172037) (lf 878300894926897196) (lf 172037) (lf 172037)) (node (lf 94300641436780481776779288) (lf 9150593953745941037086) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 876647) (lf 846767998537875464) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 103366038847538) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123158188507288) (lf 918844288233209928) (lf 123158188507288) (lf 123158188507288)) (node (lf 15503843527) (lf 9371846803936382615596) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205353373736) (lf 855760899175546892) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326245)) (node (node (lf 1044928033423917192) (lf 98966247473176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535523139599) (lf 9298023803242437673012) (lf 44535523139599) (lf 44535523139599)) (node (lf 8855504637150434525356) (lf 1071938082557067284) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 129204227498123) (lf 113259898847256) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297862) (lf 9371864822732938641460) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291535) (lf 12617678868) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 878300893584719896) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 9371702681051725103134) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023623) (lf 116007872430092) (lf 2023623) (lf 2023623)) (node (lf 136905641205941) (lf 104464745218086) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966248267922) (lf 1116999921515298860) (lf 98966248267922) (lf 98966248267922)) (node (lf 172631513350186) (lf 9372026940224896368670) (lf 172631513350186) (lf 172631513350186)) (node (lf 1925349) (lf 103363220209672) (lf 1925349) (lf 1925349)) (node (lf 1139548161054703804) (lf 1098981675117740082) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9150593961442522431532) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 882808890453426188) (lf 136904835915945) (lf 136904835915945)) (lf 3162411))) (node (node (node (lf 872488965) (lf 3342697) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7084369463003828371480) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716465226540220488) (lf 9298059833138968330294) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 6567806592340562624548) (lf 1974385) (lf 1974385))) (node (node (lf 5167489035) (lf 1134996726496591896) (lf 5167489035) (lf 5167489035)) (node (lf 1098981675319574676) (lf 131951999451166) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950553) (lf 122608164356138) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 1062942977796014122) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282224791) (lf 16107044931) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 139649252048936) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258149) (lf 6124985642184786214924) (lf 7047258149) (lf 7047258149)) (node (lf 1148553160883421374) (lf 936856480001851448) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 125906229502117) (lf 1135030259721961539) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 112162400469046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150666052579047833768) (lf 747675607227482126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605737) (lf 8265042148516679974936) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206733) (lf 8855355995265201438784) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107241) (lf 11006246948) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480967) (lf 918823944785068062) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974220161174) (lf 7527091324072197799966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 116012436914256) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 134151828045866) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671579283) (lf 1144021519816441908) (lf 10671579283) (lf 10671579283)) (node (lf 35738356228145) (lf 8855446054063609479208) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 8707601870102859120652) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 15570796648) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 7379409281792660979736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 138551887888456) (lf 44535388921925) (lf 44535388921925)) (node (lf 15772246187) (lf 8707610881700160389140) (lf 15772246187) (lf 15772246187)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 107212987195422) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133602945179827) (lf 9298167903037351002136) (lf 133602945179827) (lf 133602945179827)) (node (lf 729159) (lf 8265060189303468556360) (lf 729159) (lf 729159)) (node (lf 2007157) (lf 1098981674178215972) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 878307491728326696) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 9298059819944828796958) (lf 66524816023605) (lf 66524816023605)) (node (lf 2089183) (lf 639585917635510280) (lf 2089183) (lf 2089183)) (node (lf 17114816747) (lf 1540144) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 900827140743299136) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681079912863791333380) (lf 7084360466799689891884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 882782497342357516) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007))) (node (node (lf 57727112224777) (lf 8855193843688383250456) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724033677) (lf 139654083887216) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 9932505108) (lf 139104396091621) (lf 139104396091621)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 138548666662936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 9150593965840568942644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 8560226080294565445652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2885804043) (lf 878301993096364056) (lf 2885804043) (lf 2885804043)) (node (lf 103915996995749) (lf 7379472335485979164702) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 103364025901076) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498612) (lf 103365501911082) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 2080579607) (lf 13087703092) (lf 2080579607) (lf 2080579607)) (node (lf 139101174472885) (lf 6641602578033813061672) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925351) (lf 846774595607740424) (lf 1925351) (lf 1925351)) (node (lf 1139544861982818492) (lf 114361155321906) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 927853686511222860) (lf 1351717) (lf 1351717)) (node (lf 99135754527523827993837576) (lf 9372062976718496792620) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388457) (lf 12617613324) (lf 132506789388457) (lf 132506789388457)) (lf 3326251))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 8264961083723387158552) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178595533) (lf 8265069186607118663734) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913457) (lf 8707628904894762926116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472331) (lf 1144021517937393688) (lf 13758472331) (lf 13758472331)) (node (lf 34638441930803) (lf 6715425577628246376478) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711884953) (lf 14965735472) (lf 16711884953) (lf 16711884953)) (node (lf 17114783975) (lf 882808892466692138) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 16644595832) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 9150395800859894513704) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 666609714423037964) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 15570108472) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 1135039060579942512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 138550679928886) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 12617629710) (lf 7315742795) (lf 7315742795)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381414440) (lf 8265060162915189489688) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16174948553) (lf 8265069192104676802624) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 8707664933691781955620) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171597) (lf 1008895937332641822) (lf 1171597) (lf 1171597)) (node (lf 35737953558581) (lf 9371765731446508404766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1827004) (lf 1663131) (lf 1663131)) (node (lf 136905574121688) (lf 1062947375842476080) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 19059081228) (lf 918841538581725238) (lf 19059081228) (lf 19059081228)) (node (lf 1441187619047669808) (lf 9298239969427482083368) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274535) (lf 765688905688498188) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 107764890763326) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241189) (lf 8855148807692109463576) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 136353133035596) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 765693304271880212) (lf 68727060930637) (lf 68727060930637)) (lf 3375433))) (node (node (node (lf 10268778631) (lf 711652308504789016) (lf 10268778631) (lf 10268778631)) (node (lf 8929043885775664726162) (lf 9298275989428408090648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 974919) (lf 9372081006510169096264) (lf 974919) (lf 974919)) (node (lf 8389599349) (lf 107763145932836) (lf 8389599349) (lf 8389599349))) (node (node (lf 1220629) (lf 1080956277062393896) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 9150503881753393463326) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585320401457315920) (lf 738665108900970504) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 208915598884980) (lf 12751192112) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1581215) (lf 1008913531800387648) (lf 1581215) (lf 1581215)) (node (lf 1026930679425286276) (lf 8264961094718503436332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 9395634188) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 130857453863016) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999369) (lf 94568200896536) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132676) (lf 7084369478396991160372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 9002812830075578630164) (lf 139104396091565) (lf 139104396091565)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 7379508360984463310872) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 9372080995515052818484) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485263) (lf 129752305074196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403029131) (lf 918823944382414872) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 729113) (lf 122606552743972) (lf 729113) (lf 729113)) (node (lf 8523817079) (lf 11408900138) (lf 8523817079) (lf 8523817079))) (node (node (lf 3691241495) (lf 13423370312) (lf 3691241495) (lf 3691241495)) (node (lf 138551351550132) (lf 105564391079976) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925315) (lf 882808890184990728) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 107764756545592) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274378863047984037892) (lf 1080976073842098252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 112162266251316) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 104463000387596) (lf 136905372803273) (lf 136905372803273)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 7379562404179991855128) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 9372062982216054931510) (lf 14027448521) (lf 14027448521)) (node (lf 62129722499121) (lf 90163711967268) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 112711552835717) (lf 810737553727979550) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 7600869293167915466782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 122608297689136) (lf 1827037) (lf 1827037)) (node (lf 66528306077753) (lf 12617859114) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988180) (lf 17046683715) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140200686117023) (lf 8855301938875533361192) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443580645) (lf 8781316788803793485836) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 1044939579771912254) (lf 3350935) (lf 3350935))) (node (node (lf 10847144904496058220550) (lf 1144052852273938467) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 113262583201856) (lf 13893214411) (lf 13893214411)) (node (lf 7181262891) (lf 738671706507608084) (lf 7181262891) (lf 7181262891)) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 1369155863667154984) (lf 9371864807339775852568) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1990867) (lf 8855446067257749012544) (lf 1990867) (lf 1990867)) (node (lf 132506990739664) (lf 855774093315080228) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1712271) (lf 1116999920575774750) (lf 1712271) (lf 1712271)) (node (lf 35737953558569) (lf 8265006123018195828766) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 16376389748) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 127550328602672) (lf 8389615723) (lf 8389615723))) (node (node (lf 1302559) (lf 1008913531129298998) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 7010528436916257636364) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 129755123646526) (lf 3375385) (lf 3375385))) (node (node (lf 31338833174537) (lf 92369177608216) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 136353267253326) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630956) (lf 9002776801278559600660) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162443))) (node (node (node (lf 11342520453) (lf 878296495538143256) (lf 11342520453) (lf 11342520453)) (node (lf 31339638579237) (lf 6641584558137745408030) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777875) (lf 9298276029010826690656) (lf 1777875) (lf 1777875)) (node (lf 8389566565) (lf 130852890460196) (lf 8389566565) (lf 8389566565))) (node (node (lf 3556974613) (lf 11543273516) (lf 3556974613) (lf 3556974613)) (node (lf 94298575369917379513745432) (lf 9150512888952648220702) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1013431976714764496) (lf 90169080578056) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067245805) (lf 1099008059235991600) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1843353) (lf 1135012670153392192) (lf 1843353) (lf 1843353)) (node (lf 6912811079) (lf 8265042159511796252716) (lf 6912811079) (lf 6912811079)) (node (lf 108807751488355205487820840) (lf 8707664920497642422284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227941)) (node (node (lf 128104447385737) (lf 8855211858086892765208) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 9371765743541136310324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 882786895388934164) (lf 139104127393965) (lf 139104127393965)) (lf 3359063)))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 8855247886883911794712) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 9150449851752004452406) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 747687701855387684) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476885643) (lf 1080947480969109528) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460757) (lf 109961766567966) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901705) (lf 1062972118612672548) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 8707664936990316838954) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893319) (lf 15033720928) (lf 10268893319) (lf 10268893319)) (node (lf 4362592311) (lf 123156577386536) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 8707718961494147710984) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 1540152) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 125905692598437) (lf 1008919579315667022) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 136351522422836) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 134149814779916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8855301930079440338968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085556937) (lf 8855337980866691924032) (lf 123709085556937) (lf 123709085556937)) (node (lf 111225344864161882050265136) (lf 936838887815643172) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1215988393071165446) (lf 864780749256523806) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 14161428530) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 107763548586026) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268876937) (lf 1008905279020490804) (lf 10268876937) (lf 10268876937)) (node (lf 139650863194270) (lf 8855337967672552390696) (lf 139650863194270) (lf 139650863194270)) (node (lf 15906676933) (lf 738667307924226060) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1044942878306795588) (lf 3293449) (lf 3293449))) (node (node (lf 819747502366670982) (lf 86871619387416) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893197963) (lf 138551351017536) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 90169885884436) (lf 16846282987) (lf 16846282987)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 63225610018867) (lf 9298086838244058185752) (lf 63225610018867) (lf 63225610018867)) (node (lf 186922882859028) (lf 9372026958916594040896) (lf 186922882859028) (lf 186922882859028)) (node (lf 16443662515) (lf 11006312484) (lf 16443662515) (lf 16443662515))) (node (node (lf 1712265) (lf 11274616867) (lf 1712265) (lf 1712265)) (node (lf 66524279136297) (lf 9371810767442782191646) (lf 66524279136297) (lf 66524279136297)) (node (lf 1040479) (lf 630578718380752904) (lf 1040479) (lf 1040479)) (node (lf 17114833147) (lf 107764756545584) (lf 17114833147) (lf 17114833147))) (node (node (lf 10551960982613777367054) (lf 1144014369366392867) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 136350985551916) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 801717702841729036) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8707800059272789360708) (lf 3391773) (lf 3391773))) (node (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531337228) (lf 138553498501216) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507057873069) (lf 855765297221992468) (lf 132507057873069) (lf 132507057873069)) (lf 3440973))) (node (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 7527028273677414498334) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 9372081028500401651824) (lf 1777815) (lf 1777815)) (node (lf 136905641320629) (lf 11140464678) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 434197) (lf 900814494413422636) (lf 434197) (lf 434197)) (node (lf 4228276267) (lf 9298167906335885885470) (lf 4228276267) (lf 4228276267)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 855781789896474674) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 303139) (lf 927851487487967304) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 8265060173910305767468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 1062926485121597452) (lf 136905372803303) (lf 136905372803303)) (lf 3162407)) (node (node (lf 127554691580040) (lf 100065759117336) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028331806735) (lf 8265042163909842763828) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368015970476) (lf 1098959680723943444) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 123155503644696) (lf 94569476931722) (lf 94569476931722)) (node (lf 8191291231262545068174) (lf 8855364995867386429492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573222) (lf 8707718968091217477652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1006739467) (lf 819738698689306648) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 94568603549726) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 122604942196748) (lf 1630359) (lf 1630359)) (node (lf 139104664461493) (lf 114360350015526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966046916740) (lf 12080021539) (lf 98966046916740) (lf 98966046916740)) (node (lf 172631513251882) (lf 9298275992726942973982) (lf 172631513251882) (lf 172631513251882)) (node (lf 1990885) (lf 855758700152225800) (lf 1990885) (lf 1990885)) (node (lf 1139548161054572732) (lf 12617924658) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368227) (lf 1117002671837872200) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 936852085981970444) (lf 128108608430249) (lf 128108608430249)) (lf 3195179))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 7379517368183718068248) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716473473078755400) (lf 9371846809433940754486) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 765702100364902436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167751181) (lf 1135014318682636312) (lf 5167751181) (lf 5167751181)) (node (lf 1098977826827436180) (lf 136350046027806) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272217) (lf 1099000916034355242) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 1098971775351849002) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 6715425583125804515368) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852630117) (lf 6272559594774731063308) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 13153894456) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 1135030264486920288) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8560262142083443769480) (lf 123157516910646) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052578913616040) (lf 78069084061710) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178809))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62125695672361) (lf 9150485864056349065240) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948557) (lf 9150503900445091135552) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107217) (lf 801730897383931940) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892837519) (lf 918841536971112478) (lf 13892837519) (lf 13892837519)) (node (lf 1107986125593821334) (lf 8264961087021922041886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 122609506680912) (lf 2056403) (lf 2056403)) (node (lf 136905708437720) (lf 97860293378096) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579275) (lf 864791194952532022) (lf 10671579275) (lf 10671579275)) (node (lf 1441187619047669808) (lf 9150593959243499175976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293453) (lf 15839232108) (lf 3293453) (lf 3293453))) (node (node (lf 1384489) (lf 7526983234382605828120) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 139651399532616) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 8781397857995132813332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 136352529055779) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133602945163411) (lf 9371954879332323426328) (lf 133602945163411) (lf 133602945163411)) (node (lf 974937) (lf 9150512912042392404040) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 12617809956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013707411) (lf 1008898681950502947) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 9371846796239801221150) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826975) (lf 6124985639985762959368) (lf 1826975) (lf 1826975)) (node (lf 1144052860663513322) (lf 882809985133166640) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1302681) (lf 918839888039215168) (lf 1302681) (lf 1302681)) (node (lf 1026932878649893058) (lf 8264952087519248678956) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 936825693676109836) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 127557308317776) (lf 3408159) (lf 3408159))) (node (node (lf 31339370061833) (lf 9150341748868272947224) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306155323533) (lf 138555109113976) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 801722101290909716) (lf 132507057823949) (lf 132507057823949)) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 139648178307096) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 9298167918430513791028) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 8707800032884510294036) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5033287691) (lf 878307490654584856) (lf 5033287691) (lf 5033287691)) (node (lf 103915996995733) (lf 8264916051025648255006) (lf 103915996995733) (lf 103915996995733)) (node (lf 794713) (lf 14161182740) (lf 794713) (lf 794713)) (node (lf 1135041812513980596) (lf 855777391849898026) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 139101174472877) (lf 9150359772062875484200) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990887) (lf 1044909887320424456) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 129754318340146) (lf 2089087) (lf 2089087))) (node (node (lf 29140078370853) (lf 1008918473160097827) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 100067638165556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 7231979437793722482700) (lf 136904835899593) (lf 136904835899593)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 9150404799263056248856) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448525) (lf 9150593966940080570422) (lf 14027448525) (lf 14027448525)) (node (lf 62129856716849) (lf 9002776810074652622884) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 878294296917508126) (lf 11610988677) (lf 11610988677)) (node (lf 31339772796967) (lf 7084360459103108497438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454455960) (lf 14161510448) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783927) (lf 936852087995236394) (lf 17114783927) (lf 17114783927))) (node (node (lf 48932092846089) (lf 16912769148) (lf 48932092846089) (lf 48932092846089)) (node (lf 69823216672799) (lf 9371756729744811786280) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564517) (lf 846758103201513484) (lf 7852564517) (lf 7852564517)) (node (lf 3227907) (lf 15838576696) (lf 3227907) (lf 3227907))) (node (node (lf 8412526040113556504708) (lf 1144046259834699888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181295691) (lf 139650191573046) (lf 7181295691) (lf 7181295691)) (node (lf 7315742763) (lf 6272631656766815633428) (lf 7315742763) (lf 7315742763)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333661736) (lf 8855355973274968883224) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16175079633) (lf 8855365002464456196160) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990184) (lf 9002812838871671652388) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14026924173) (lf 1008893184392585246) (lf 14026924173) (lf 14026924173)) (node (lf 31339772813353) (lf 7379562407478526738462) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056347) (lf 14161526846) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 11945787440) (lf 2056315) (lf 2056315))) (node (node (lf 2326548) (lf 1008906378532012067) (lf 2326548) (lf 2326548)) (node (lf 175926222979120) (lf 9372080988917983051816) (lf 175926222979120) (lf 175926222979120)) (node (lf 7449927719) (lf 6567806579146423091212) (lf 7449927719) (lf 7449927719)) (node (lf 3293455) (lf 114361960628286) (lf 3293455) (lf 3293455))) (node (node (lf 31339370061863) (lf 9150296712871999160344) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 138552156323916) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 846770198366470164) (lf 68727060930605) (lf 68727060930605)) (lf 3408201))) (node (node (node (lf 11342520455) (lf 878288798956634136) (lf 11342520455) (lf 11342520455)) (node (lf 1089970077883973778) (lf 9372062965723380514840) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 581655) (lf 9371954907919625748556) (lf 581655) (lf 581655)) (node (lf 68727597867061) (lf 114360215797796) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1677893651) (lf 1116999921246863400) (lf 1677893651) (lf 1677893651)) (node (lf 66524816023593) (lf 9298077834343338311710) (lf 66524816023593) (lf 66524816023593)) (node (lf 193520556818520) (lf 738665109437841416) (lf 193520556818520) (lf 193520556818520)) (node (lf 208915598884972) (lf 13153894448) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1843359) (lf 1080971125838446656) (lf 1843359) (lf 1843359)) (node (lf 1026932878448541828) (lf 9150404810258172526636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642281) (lf 801717703244398604) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 134155988795496) (lf 3522847) (lf 3522847))) (node (node (lf 92919941079177) (lf 6641602569237720039448) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 8264961099116549947444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 97866467393556) (lf 132507057627309) (lf 132507057627309)) (lf 3473749)))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 7527082313574408159256) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 7379562420672666271798) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 130851816718356) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288969) (lf 122608164306980) (lf 6510288969) (lf 6510288969)) (node (lf 8121147495) (lf 801734195918815274) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175943) (lf 13691805772) (lf 3691175943) (lf 3691175943)) (node (lf 138551351550124) (lf 109962437656616) (lf 138551351550124) (lf 138551351550124)) (node (lf 1990851) (lf 936852085713534984) (lf 1990851) (lf 1990851)) (node (lf 14093884494345342271550) (lf 114361826410552) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88255274414891845003001860) (lf 1117004870861127756) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 113261777895476) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 114358605185036) (lf 136905372803241) (lf 136905372803241)) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3178869) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884109) (lf 7527136356769936703512) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353743) (lf 9372080996614564446262) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 103365099257892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891447050372) (lf 878300893987373086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841255) (lf 8264952079822667284510) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810643) (lf 134155384815664) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 8707718980185845383210) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560988168) (lf 17047249022) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140200551833759) (lf 9150449844055423057960) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241477) (lf 9002677717688710758412) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1062953978281427006) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120682653817520134) (lf 1144052852273938499) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772262603) (lf 123158187999296) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 846766899831537684) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333661736) (lf 8265069170114444247064) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1728659) (lf 9150593972437638709312) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 1044925280483213348) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155209) (lf 1135014319085289502) (lf 1155209) (lf 1155209)) (node (lf 35737953558553) (lf 8855301933377975222302) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353229) (lf 5460866824533992112136) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 129749620293680) (lf 1024123) (lf 1024123))) (node (node (lf 1288081172555022350) (lf 1116999922186387510) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 8707628891700623392780) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 130854635290686) (lf 3408153) (lf 3408153))) (node (node (lf 57728185999399) (lf 6641584554839210524696) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531386436) (lf 139651802185806) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016382146554406048989228) (lf 93468420816916) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3244363))) (node (node (node (lf 13490004101) (lf 10200834072) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579221) (lf 6715371534432717832222) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827033) (lf 9372063005305799114848) (lf 1827033) (lf 1827033)) (node (lf 8389566517) (lf 134151425392676) (lf 8389566517) (lf 8389566517))) (node (node (lf 204821) (lf 13087637548) (lf 204821) (lf 204821)) (node (lf 94300641436780481776877608) (lf 9371873817837565493278) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 843877) (lf 747672308155727880) (lf 843877) (lf 843877)) (node (lf 139105067245757) (lf 15838576688) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15101075609) (lf 1135014321366990912) (lf 15101075609) (lf 15101075609)) (node (lf 13893181639) (lf 8855337969871575646252) (lf 13893181639) (lf 13893181639)) (node (lf 108807456308923179341512744) (lf 97865930522636) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260709)) (node (node (lf 92919873962120) (lf 9150359763266782461976) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707854109071898083468) (lf 7379562419573154644020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368016167116) (lf 936830091722686484) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 9150395792063801491480) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 9298023804341949300790) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 8560036937906308562980) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13624500363) (lf 1080947480969371672) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973286937) (lf 14161313828) (lf 5973286937) (lf 5973286937)) (node (lf 8523800631) (lf 97867943788586) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 15033172035) (lf 12282175639) (lf 12282175639)) (node (lf 4362592287) (lf 131952670539816) (lf 4362592287) (lf 4362592287)) (node (lf 7315726437) (lf 104462731952136) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 882809985133166648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517145063557) (lf 1080987068958376032) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443769540) (lf 138550545711156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063144) (lf 666610813934665742) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 9150449835259330035736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178579145) (lf 9150485886046581620800) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 1044925280483147812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1216014781350232070) (lf 878307491057238046) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 135802505322663) (lf 9371756724247253647390) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827019) (lf 14966734898) (lf 1827019) (lf 1827019)) (node (lf 13872496542763149099064) (lf 127554758180906) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14563877013) (lf 1008913530995081268) (lf 14563877013) (lf 14563877013)) (node (lf 1144019871287656606) (lf 8265060171711282511912) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906676901) (lf 738667308461096972) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 13154877508) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981128999074) (lf 6641539518842936737816) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15772246155) (lf 139650862661696) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 747678905762365460) (lf 16040943819) (lf 16040943819)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 7717969971) (lf 9371873814539030609944) (lf 7717969971) (lf 7717969971)) (node (lf 186924762071060) (lf 9298276011418640646208) (lf 186924762071060) (lf 186924762071060)) (node (lf 16577880243) (lf 882808892064038948) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358739894408) (lf 11274838056) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279136281) (lf 8265042151815214858270) (lf 66524279136281) (lf 66524279136281)) (node (lf 778271) (lf 846753704886501384) (lf 778271) (lf 778271)) (node (lf 16980599027) (lf 114361826410544) (lf 16980599027) (lf 16980599027))) (node (node (lf 10671579287) (lf 1144014369366499382) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 138550008840236) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 76969572433932) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925))) (node (node (lf 57727649128485) (lf 7527028270378879615000) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 882786895388868628) (lf 139104127639757) (lf 139104127639757)) (lf 3457357))) (node (node (node (lf 13490266249) (lf 810731499300347928) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412501) (lf 8264898036627138740254) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023635) (lf 9372081032898448162936) (lf 2023635) (lf 2023635)) (node (lf 139104664576181) (lf 1044926379994841126) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 900827139401121836) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254906411) (lf 9371954882630858309662) (lf 8254906411) (lf 8254906411)) (node (lf 843843) (lf 765686707202113544) (lf 843843) (lf 843843)) (node (lf 139104664395965) (lf 1062947375842525234) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 319523) (lf 1008916274136809507) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 8265069181109560524844) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 1071933684510556172) (lf 132506789404873) (lf 132506789404873)) (lf 3227943)) (node (node (lf 127554691563656) (lf 105563317338136) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465414) (lf 9371846808334429126708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 9932570644) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p29638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42ce3db87bf10b2203c3b2880d2166056286fd08b021a20440ac876f8f861dba3d2c8410f49437624d908b026a436e40490d990821d6286bc6a50d42146a86acf912119434e3689087864a421c84750c189ba4302851d0a30ec9434637286e30a35433e01d8101003202da84cc4550dc6198a3b6c76d21320d2a866c0c7080d432e21783b507dd43260518150a18f203c40650c589ae08b62db86450459430e0738268a183126c84e84eea17f053c85ed0430ead42ee086903502b142e63aa8134a16f043483c50b589aa1c1a825c5892095401e2aa8533200d42ce23484eea1631f0c40850af84b63c1a856c67d0d0a146a853c6a309ca19ec34086dd214d42ae07b9052a1531b5c37650a78e3e4296305860f0a35428626e90a0a1472164402505789ba415a850c4ef100a216482bc76510ae415a842c4dd2109417624a905ca13f3df484ec3492137203484cc80f0f7d425e25485950d954256402909390b2215a848c4d70bd61c22847c4dd0d3e0c94389508d89ba1a7c1978712a0b30c9c82c508b893613ba844c713210f215c42c87b70691421681c9061109a119c427880709dd420e36b84df022a096c19483030f5e213c3b38158a1031a7c1929060a0ff0ddc1d3507d9f421bb283dc84f109941e626f831f02b141de42887ed08bd41d64038f7ca0e71fc440788530dd941c61c887eb8fd641be42787cea0db1bb4835cfa11ef91fb642087eca0d30c5c3418312a0cf123c832c45f20c73e9c7be506189ba1b4481c871320bf2134427885aa0bb117c09a905b8fd6213c3ab505989ba1b4481c884d109e1d9c42d905782b211c438950558fd6213c3b3505388be41463f688410ebe053a827c5550e3d413637684ef1f433e84426504b8d4613942be851b0dca182c38f50498cf61a0428d5047901e1db2822cfa3029d410e427875ca08320344078842a07f0c8c7bf8349207b1d9442c87b6a077047c35782c4a0731b4437650379efe40d60a790338eca40c642c875a832b00cc0ca502f812e3f223bec0670efa211c39b45638ac61584245502d8b82186a815c6af0e413eb60c385631f5940a601d80b6a04f14cc2cf422d8a6617ea106c189012e08b410650058b76025c118820c9fa709347e9877296cb156c8024b638952122a586cb6516c60b5458643f78abe17041fb81c4a04b03dc4f650238b760822810c31f150d40760c5901c89e711e423d84f2a03f155430d501d81ce0a5c7e6501b811a080a80cc6a70952166c36450178136082a1efc4d11eee0f7c05b47c990061f2280ac0b707c30f841f584d0a027155c28d50118316143428981c5002a09c2807c31f063a2ab2806c7731fa6093a805c18b002600640e2850f04e1402629a85a0a00f19142d04fad80ba070a366c0431f591b16362847b0d99208641c8820a00b01640e2474390921d0a801c4d70e0d1ca63948006a0031df44238fff8f1e0932396c72d000d3ff629f85f89ff71c0437c8f769ff33f9412a436f86b60fa41b74ff7830a010414c81ae8f2f211c3cb470d8f3220e43c447058e0a12ec3864ff586b60dba7f9c05d09153fc62aa85a08bab17541278fef9fa620a2395c5af03021caa7f6c3d517293fae02c81c09fa721243c8472b81120f543954fcb830a3f2a2ffc1850bfd1cae2eb88270e563f4a7f4c8470ef9206e0c280450a8a06b23bfc8270bad1cc6398877e8e6b140439a881a9fcf093c7f2c77d108e1e3a7f1c12705913f860c285430cba06bc006826c8f0f21243c34fdf8b76082a7eec797108e1e9a7edc7850e813f660c2828d0bfd3f5e1ad80450a8a0daa7eac35b008a15141b64785908e1e121fbc01304150fc61fb84b907e11d1e40187468f8f20e43e34fd38f0a080a7e8c185008a15140d5477590721dd27e7c5c5013e08327e6c65d04dd3f2e2a1865d04de00340d748158e6220542804fc98b82082a2ffc26904d6003428381ae8bfb17f428285fe9f8f060402881b49f8b21643b24fc388e61da442087f89f83197414a868c93b30bbc16c82f113b13d9620f856d1ec93efe026854d03692c3e587857116f13ef632e85350d113eee28d86110bf53ee604d85bb041d3ede2af85b70c453ed634a86bd069a20fc42087ba89e71384279871f099610123e9c8310fa53ece4e289cd0ada273a7d8cab1157615b455c45a7802e00242a0836c8b4b169c28185a49f3f138421583b5080d0e662718f9e87270e641c9848a9f5f170430e43a98b86082a1d1c3a908f20e8a7d6c35b0a820dba7d5c5bf0b7a13427d4c4ab02853e9e403857b909e1faa2bcc57b09ee15e27d2c7ed10821d7a7d1c75d1f43213c40343d9875a0f62235c47108d61c4a214c4e306ee0ed421484069f3f0ddc2054f9d86ee138421884069f37138421e84d309e93e66330826e99ef33dc68181d71a1118862e0820e8c3f1884286861e8eab1d9442c87549f2f1abc19e4f9589be1b640ad8f938e263e463b6880f10c11f9604e820c884f0e0c1b284270f8a21243f24f8f8a9216c43044f8d8a6a16727c5c2e506913e262ef85f10a353dfe26f8f7e9f0f17842f9851a9f0b0b3418e8f8384b60aca7c0c4a105be1aea7bfc3231ef13df626c848f09dd3dee7be8f7b183a0b445fc4f7d947e28bc1668a1e9ef70b8c16b8bf09ef304540ac4f77812a02642684f7581ce09b27b9c17d0329) (ReplayFast.packedGroup 6 0x1b1a144c75516aa2c2c546828923762dec3e68b60856317948db4289951a46d43aa859516aa2c2c8c89195161a3f7c5c38b6716da0c8407e869f2326096c3d787ad109e21643dc87a30f3a0d1c15881c905112c3658582e116193f7e2ca9191232a1f345b58b7101fa40dc7bcc16715292dfe1708f1c96fb1d6442087bb06912dee16a82ed1fbe467c4f84b73a3461f3619087cc951b2c2c5aa8755151a45fc5ac4a8d951a0b54170848f0cb22dc48cf8b6a951b2a343e68b60951b0c8418e8b7b16e2125c353919f0d8e45ac5b547cd8db2196423390888eab2d5458587551ef21f3481091ba920345d41a347cd96162d543aa8f790dba11ec23b871f0c261c8418d91a70f9a45f45ac816f13da457c5b98a8d01ee136c85d47cd8dba11ec23b871f0c26180424684a716ea2e14480890316fe15cc26d837322ee2df420883ad06c60ffc3e68388a2ef1b7426b91ae9ef312347bc84a3095645f48bb84d90cb22e344fc90f7234b03dc82247638f861d8a7bccf7922fa468c88b89f722be2de28d1c9f916f6457e03090c181ee42fc0984f79891a129c8af90c08eab2d5458591a30eaa46ec7bc902196ba1b74810902b23493de68da917d1ef245de5c3911717093de68be8f7913ee2e3424d86589ef3136487b9117100e27e4421c84f0eba44da3aacb0b16aa468c8be917710863de48bf8b75151e27cc09bc49f00c2043409b875520f13de636e90211ef22de2421c84322fe43028bbcb0b16aa45dc36e902b235605bc5ac51ab9ef246945bc517796162d548d1884302de43068d58b74908745f442189f7171a0c84860484389b2126487b8659101a20244fc8b7b101e2104030857310861d648bb8136a3472d5458591a3236246e48ddd1b516b146e68108b5ca36f176428d502189b20bbc87b880d101e1efc8108348a36305ac5ac8b55234646c436e902b16162d748d2c4d921ee203440787bf234a0c745a951b1961646c48dac4d5220546c68da82ef02ce46c417784d9093243dc406880f0f7e19641a4831f152946d65c28b8d2367123c32c51b1a22e2e1a8d1c17516162d548d18b58a35f17ac8488703062646b633f86872149445e26e9116a2ff138426a917ea22f1b6488b51ab970a2e1c2b9849d05de1a5436c832123531af441d885790b2137442b8712a347468c8d3c6dd16ae3de626c849723521a4c7bc82ef21ee15cc8d04f79a3521abc26c8b6f063a46ac5498f790eca2164402918f234d46ae8d287bf101e20348c391a6a3531394390871f0636184c8d3880d101e1efc8d251a7892e136487b84ed082e2e028d2cb5d05de0d228d1d1a316f22dec24c8658a347125c8afcb610cb3136436c832109de2014403880d10b2213c40787ad10ae1d743df8303060a423c3898715029e05448af818301c219642d8808904061c34130479990721e628d0d0410d79467e353919d8d061b1a8cdc6d909ba0cac34f8712a3331b648cbc32d2143428423484671f25465635386caa3271b6419590f0a3231a0c362518f89ca184c38f87230d5e0ce28c6c4990db20cb485050cd89ce0ddc21a90cca3170b7434c86bca3130d8c1c8502b89ce0cdc815518789ce184c063871f090a102a3e6c7e10f9946160588022a30703d4339905ca30313848bfc44f09e945f617782ed13ed45ee07b905ca22b137c88a517989be0d343db87bb10b221043b2883f02b245de23886bca2eb410c3dc51738ade3bca8b8c373071d43168628704a2df12b4363516d830a0a8a8b5c66522d303f482951678d461b1a8b2c3630711458e07e814ea2a70a8c8a982a4a2c31e6c399c00710061cca86fc4df21bd457e17083489f9306247e4515d821a04d28adcf7f16a545663228704a2af137c1978f78a2ab03b422f5153808206aa3f8c80f0fe13f7e17682e113dd1f8642c87e0827306247ef4131827211a40985151892603f4339845ea29f44041a7514d89b243dc84d8f8aa29720c4417514988fa1224363514789ae17ac38151458d4a15f4361514389ae1c0a8a0c4e50d461c8289fc0ed029d44f61258b5a99ef125487c41ed9cf607b467b513ba1ee44e6406880f0f7e0d3a89bc0f7029d213635d82c38586213289ac31f021a44ce1a4903d20f144c683d87b8a25f03d487290bd026944b636c832d1f2713747c9512b88be444e88986baa1131374844512981ee446a893c6650e0944961da84d0a1eb136436890f4a24703f433990528587213c41e42c18582122416151218ec2203c429511f8dae19bc3764f939f26056288ec6af21fb139487e511b8cda117a88cc4a10cda42aa88bc6950642422288ac159207a0d32889c57b1079444634a9060a09b136424c904ca21f0c0c886c7a32217213c3d7510986c6116a3d0c8590f41441e41e86ba8feb21643fa8472a20b1aa4356851aa207138422484a309e944063e187c08fc720c43f150ff8bd6111c1f950fd8dba1c8287dc665054943e607b8134a1ab137c19790d49f071a641698f82a1ef126427750f58e26425427750f3863a0d22878c25b060543be24e856d0d7913ae24b842309d543b60638428881710ec20550eb8d4e1b1a846c6d1211943a6269844309e9439e2c490e30a35439607a814e902f1eac280882d102d438e2ec86e10e05415e29c81a8a0631b44196814f2062415a86ac6d121aa3de2870c2590589)) (q (ReplayFast.packedGroup 6 0x1374389415789be055a0aec4df02b91c5626e87148e231374388471989ba1c621ffc4db07fd065e0be8196832305f40c847b38f861eca3cfc7c30f3d1fde40787f68ec3203c3b040079072001a39dc8390e751ea641c87a88e5b212439647c590921f123b9c8490ee51ffe42488288fbf20c43ef4473908211ca3fec841107d1f5642787d481c7213c07147db909e1f6a32dc8590cb51f5e42c87d68f5b21643d647b58f6a20923f3c7b50fcd1f2e3da87ca8e9f200c3a7473d90061cf23d5c82d0f55140642385008767211c1d94729908e1ca23fdc84710551d2642387488cb720d432d4501902614023fcc8190a0112ce40084b28fef1ffc25947d78ff612ca3eac7fd096511ce3fc84728ea71fdc23943b38faa0eca397c7d70765038e3a980e2800f1cbc00351298d2a44b20dbc17f036d13ae26c84eaa1f304540acc4df02b143a624d84ed89b213b238bc4dd0e2d3e0634c8f809ef313947bc50c3895a4652858c18b21852d960c38b64a02f062480b4feb830e3faa817c189205d3ee60c48fb89f83150c7e04fcd83163f327e5c2951f953f8614a8fe0a133157c7d743a983120ea27ccc18b1f3118860c48620835f06140d741ad830a06b21b3c35b06cd0db61ad836c8cc7115433147e583121f92075c45701d506a60c281a8835706140d541a7830a069a0e1c187038507160c381c4840f062410344f589c213d20e0c187038106fe0c381be837b061c0de43c186be0f021b4c35b06d10dae1ad836a880f138c203437d86ba0df2107c189041d08260c4820884170624105440989c61022202c4e308091036271840c8e4f1394393471f89ca1c7a391c4e50e4509be0c5826e84e3062c138426d831609b2134c18b04d109ae0c5826a9eeb062c7ba472189ca1c82392c4e50e49422e36e9140a0ef0ccc88e506f8d524262802c18920093f3e0c48fce9f37128c7cd50698d8e1b148a286a121cd415e37286e30c1e412c85686c482cb139c0b2504f876a0fca810c4a91fbf16543614f798d5a413a729c6dd20552e262ab85a296f7138c1bb848a96ef0a141438e5296e7442c3b347c18cee1f02587c67722d127d63f8885291fb199436248fb89c243a243ac37307b20e2c83787da9067053c22c8388905f14e42d0480d823e050a3e0c6ed01fa41da3b2c6a30d8e1b2c33e904a8ebb1fac1c4475589b2422a32cc4a1225113be26c84ee8c7b1b5c8264289907a1ada09bcb0b16aa1d943aa813705121294254887485130a2432c86dd026e450435184e50e3e180418d87550eca2d545858b7b0f82092c1a387bd106220bc3ae84d509ea103c31e90691da118f636187030aca172431e475d96162d5409b86590eca2dec36e914106360a243aa87c104960d1c3dc884f0eba44dc4f947c196e62e0a09bc7550eca0a245aa8b0b22fa04dc4068b8309461f0209bcb550eca04dc406cb0b049645f476d475989be04340ac413796162d5414486590eca1d548be84e5170627d426a813709e91d563b286590dba0a245aa8b0b09d21d648a0831b0eaa1234254880d05aa0bb44f8902b02f5203626c87c104960d1c84d84ee8f8327d48af8b768eab1b743ac914106362dec89e8755068d1d668be875911f62e223cec41722e11d668be84d904961d641a789f70f8242c484547658cb20a245aa8b0b0f3a11ec24684ad094e12ac4068b8517060bbc2b7824b069e1edc3dd885910821d9441f86bd08e241e40b38a8e901b1b742728b0b09b223f412584ef101a203c3df883306960d3c18d82ef0e4e2de45878601151b108c32048fd97120bbc47dd13d0eb11f360c290568f3b19643e686a316aa2c2c3ce88fb04963b9247dc28916b51f365aa82890f9a23ea439c56f22f11f3658587cd05de2d723e6c4d9227a1d641a787b70f7e21644078765101a13bc234816720f22a4a3acc4d9227519661448b55161621cc5468759091a1294254865910e91d665858b55051221cc5468b7b16aa21cc5858289151a1f343ac8b8b13f22e1c12588fd068e0c7c7bc48fd8f6e21643b288fd16d6467c5b88f7f1ef305bc54a48fd8f72213c3ae90e48eb31b6419088fd16e6092c1a390890f7611c423388410eb243e44f64b7389aa138427a89f5026f05bc2258a91026e2dda47ecb8311fa27ca3e6c7cd05da46cc4fc47cd89b21f345c589f9049644e48454a8da2fa2a345c68b8b13f2092c2b784a1069e1eec420883f0eb22c3635e847121f12a368be86d90642445c5c489f711fb092c1a390890f7611c423388410eb243e2439c87311f705d45ac487396aa0a2458591b31716092c7be880d101e1efc1a5831f1ef11ebe37086df0a351d563df880f101a3df2144cb5516161d5414484ad0f5e0bb44f647af8eaa0a2424684ad16aa129458584a910ea196436e847b08ee1c7c305860f0f5e21cc47d89ed151a457c47e4a8d9616123425484ad0dba11ec23b871f13da182c30787af10e623e436284a9095a1ebc23d84752096198c147828d01ee43046da81dd1bb11f4642087d091ff03dc0a78fa508b923ee18988f890e7199482490ab10e523e68ac86c490eb2dd44f987a380c20bb4860465996e60bb432c89f885132d543aa828916161e8c36e86a309ca1c7c17086c70d0619ec34088f911f642923d1c75505121a8c8ce87a28f5f21d48af88fe8f470c4c78e479da0d2) (ReplayFast.packedGroup 6 0x202427652dd8a261a3295dc07f25754b6e34f90f48ef72dcc18141458ef60d92090c14502413e0e36b8f82a0bb03d482e52d9891e1d9c7e290430af620140a6845d07a213b296bc4d70bea1c2296ac57700ce4b4e39e8822a51b043c94652d18476485e1218097041d444e2499112a327124c891516ba42e1da286ec41f075a43748b550b981ee125485c510fa326442c42d919a9f07096c194910f1f054b3e19a8720a59b180438f52898b924a22965c10f22f54b262e486eea58f173436b86ee9f0704547c152c58a2617ea961c66f0c793e0e1948f82a5831fdc42950b9822a42e487c52bf9ab235ac10c8e92a57b125433b91d10fda214485452bb8b3211341d1484d8cde213295cc5ed04854ade1948abea56b4ad495c92b71d194ae6109821f1aa54ade10c8d60a56b38dc71482151a813566109821f1ab14ace02092b18a8606ba957c32b065a2a62956c5ed04754aae08690b90eb14aa684a84ec8aaf15642ab848aa54f123c24a849114894a962a1868ca5471f6c1ed52638a6a498a950c69f250b4a14276529f8a7e08d40d7529d821e04d294dc36308b94a664fa9038a52f431c276529589421ff486c86bd08e204d2949c00b04150f661b183d8a463025c918529197e219b45f9528f88b23d32426c84d223d4436087825b06561a7c8c9910d05651e1e3c38790a51b03d4415528b8d0e1c12929c0f524a547168da84d5088617ac8e29090a513180432750738cb21b443369072a50f1a9c84b528590ae2012941c57d0d894a063b087b09f4f3e9c8a85075a08641d293fc4d70bd60fb2084c0f71bfd0416084800d02091e7e84991b28517117c3f9879f051549f667b88430ead49ee07b882aa4f319b435d5277895216541cf50578d461c8482b8724a4eb156c0e25273a08a3df2938c44701bd49be854907b0ecd44b634a810d225949b65aa926582f24992935c4a521d549a63eb875aa4cf03dc1978828a4cb27b492d8b588e5f205439752638a661c12930c5330d8940d681a91dea4bf1b443e0525d8cda18f27fec5bb1ff9496e07b9259829e495e7d18754a4ab03dc1948828a4a70b4409a52518ffa3e028e0d1c11009493e01c8ff4a49b0d7c268524b86360d4a924c36107dd491e3098404a48b428c7be52438b221b12920c677215148fe7e291dea47b1554868523b8e421c948b386cb0dca1b8c91cc5550a6a146a91bcf7d065220147e290f8a46b1b648505233807a06ba918c505041548be29d922d8b6e146a915c59b0d9548a60ee8eda8ef71f2c3bd4eef9dde11646f246158c2e185428d522786fa122a912c3631ec53e4e07e8e048fbf04547c943d987b21f7c22d522388e21ada910c47310b9487e2a083668f670c0c3d98854a43b053c90dcfa309dd486686384eea42f1ff435d521581da050a909c485074d48461bb8404a41f410c0a7520d90a6482e86384f080e301c408e91e8a4130eb43eb52078bd6111c32a52058b2e4642901c54106d93efe1b98fbea40312b48ffc5970d9547f6247841d06c6457a8fdc5970d8947e61b6853d07e5016602c81c4a3ef15cc8c5470ba39e1c2a3bfc5010efd47d62d687d6a3e71a8c36551f1a14613b28f7c6dd23db1a8c38f448788f2121c0a151eb8b22146a8f4c4ad0285479e2cc844d074607fc02191e58a8a3fd27dec2a11f7a0aa28f1c7e3101547862098fbea3bf0ca487c51dd86361c828edc5b70bf5476608782df19ed475e2aa861ca0e30d8c838845ca3ab0cb43ac51d3807e0daa1c5c7d10715474607c867708bd473e26583f4a39b199436351558cca45528e5c2eb026a472623886baa38f121436551c589960fcc1f6803f06d904c682d8130a22745443399112a3871aac1328662a3833f148ab51bf8da246f634a8710a377006408051b98a6a3e34287868887230e443f5c7eb08b503ae09180ea9f93026c7e451b788b21ada8d9c6d923631a5438951af86ee101a8d5c7af0e0d469e34a90f4a34714ec2fc4093812602da41cc1271071465625284f482af04340ab518f8cda3df48c3cfa708b545fe37c84d0a2fb13bc8bcc8051f8a055a8bbd09509dd45ce22e857b22e3201c277516b86c611741eb87df8fbe1fba8afc45d0af6201c276475d86c61d7422e51598d2a4516368871281d7098c0754691876a1012345c6910a0e1a2a883c4950cda117c82e857b08e2441a7c9c6d906523e4a806d00d1ee545062768fa708bd048609080eaa27b157c0e2513b8dba1c8a7cac0f719ee0d8c7ca47f98e661fe287bc6af0e41439e29b836aa1bb189c1ff4b0da1b21ff42508b0c9fc706e47f150b3a1661ada85dc0450a8a06ba859c46d0711408e309901b8dba1c7a7dfc3ad07fd3eee14981f1058d1d163a280a89f2b416c22e48598a6e0d9a427c1a1033e3fd23a2c0070e8921262138652908f1a9c36448418e5a1ce241fc377073d1bae33285c90dd520e60918022906b15f487344278b6e3eea1abc357084d20c62568764905b461c8c7482b89b24372414c4df2175209626c90b29033092c8b9472b843a1caa409c32d1f29102e271840a832b14c40ca480f89b243da401c189204520060bf901a87ef06241fb47c383b23efa0adc4df02b506c60bf81b084c3060c13041b582fe06d20d9c17f0365080e0c0820286cb0d5c1b2419382fa064a200c4db080113c626c84f08e27))) (q (q (ReplayFast.packedGroup 6 0x4c0c2785395895a467a9c9c4ad08a60d743539391823e122a9c7d0e91f464392714ce2902b14e3609282c8a71706640ff52f181fa40da86ec683107f12b48b3475d85e24bc21dec1990545030e06183bd080d16e698485f70b721c7a24fc373093e0d8c07b845d0eba1fa43f090dc886710cc41f51eb8b0a47aa855c495215516f62aa85bd0a3548ee25286a324754e2684a919aa14713c4851815a992f32c464b8ca4a70f002400580c8a70b24bc498851aa623014498847c382fe1f0a9adc34309ca139c19e935a992f084c64b5383801e02da9add35b19a1392e01e8e4aa703025c103537f8a724df601e81aaa6f7156c0df53798a7207d49bbc03703554da60f99368a6eb14342fd531b842a4c6a9b9c2db21714dc62ad81c2a6df0d8c567536d86522b729b5c2b7054d1cae294872a8e1b1c3413053698ab6015c0e153678b5e080a9b2cbbf23322a6a9b1d19915514d862af81be81d703fc075535f8b56175a9aec327065e2e8a9adc4e509ce0c7c1908aaaa6b3015c0e0535780ae06f29aac78704a54d4e02b93518ab6070258dc60316354d3e06e86529f23012c03147199f221c622d9c5b30b6a4b04378402f8f261dd401747df8d3e1f7a9a6c3c308a14d2e54d832d177d48d618f9234a6930cf416251978dae465a99dc04d26754d1e0468202836f01340db53458b62080a1b7c53d007e0dba9a1c62d268315242bb533f80a24cea99ec05103694cee2a781b4a673138c27286450c3d4cde2d89314a66b16c4994533380a215340da533181361882997c80509e14cb634f848f21e94cae3da8782a653023498ad31504994c9e2af8fea805f00bc0c85325895a1b2a991c2811cc94c8625484ad01054c7e109931d80523dca98dc089262d4c660178f72a62f16c412893158f0e080a989c0510a9a4c461288fe503694c3e27b84fb0bad4c363e5873ea6170224101510d85a24432415c0f505ce20aa87cc6d7065243e43b39043221641ec0a88305043a1bc2200c373082e1002136c65d04d94c262db85f6a60f18441bd8404a5f30e6c29b803906d94a96299853b0d85495e24b841709d9478e24b84ec88cb1194237885f89da428c0ac43ff8836180c42f871108ce11b427691e307fd217e42f88610fc6431c1ff846509d9485e84e84ee9c6f358471b82251dc547c690b8208a2831644364436b807214dc1cd836aa25f16ec29f822b0bf53cde20280c901bd3bfe114803d016d3b3e06b80dd07dd3b1e10782389d573b94733821f1b190bf675582fd1aa6086c6a042fd843a0bf2755cd8b1cc608647584ea3801600640814e71801200540814e4f8c8a409a6c1cf371d5608746c14983934215b44c14e4d82921342725c53f035526764ce8e4b130a10844bd4e4b884610744ca499d933e260c20c899c9c8f123c8a042ad855a0d4a714c48f23e135ee16e8e4c9adf10ac27a4b6f8a8606a25b4d2630b3d0bf61128e28855b422c1868e47173a39c412d82fd1c8e39c4187830d211605cc1568b6905a227da156c173055a0bf47238e7120ee0c34976830f21fa1b74391908b1ade05b45b74d6f88fe1b742728d6f1af640bc74d4d6f8426085c72592f91e112dbe6b78b6e9af735cc74d822324ae1c047844d6f85a20ca44e74b6f86522aea17ece471ce241dc18692ed061e1b74391908b16de0bf47634b6f96d2096c77e8329152605c40b48b6e85fb391c83b830d25da0c3c87e86a908fe1b74391908b09ca35bc6bd8e4f02d2468417e8105254a373474bc0f7143d393e87e86dd0e460c341878d7b09ca11fc83b92ed1ade391c738908b06522b226bdd12f1d4635ec2e0820c9c8f05cc7234d7b9af6087c1118e5525f23c82723c30d20ee393c7674d6f9c8e3a5c2e0820d24ae35bc3808efea5f316dc29f92f9035d4a960828dcd04fe09ec75392a51c4d3bfe1118efe9d9f3b3c791512f8426085c10a8e551e424a7c6bd4ecf855a39c483b830d25da0c3c767912f05fa3aa2897ce971c8e2d444f684a1021e44ba723c213042e08547238eff253e35ba767c6dd23421c8a156d077061a4bb418786dd0e460ab4763d1a11d8d0ab683b830d1ce24bb477682ad1d9d4c167678edb04f209dc13a8ef91bca4acc7224ec79d8e3b4c17e8e8a9ce339c483b8179174d4c0e7d181509ce3422c83b8bab093213bc40390431ce2053c07a817320ee27f2738d077061a2e3a717ce2f1ce2085c72153019c8a351c1118e72a5ff4bfc17e8f2304ea39aa97fcea904ea38c292bcfcf0b823d563f284d09d773aec6caceed0426085c10a8e6b1eaa4a7c6ca51a18b820822726c4990ade46842774e33a4ae4392564cabb04b62b225b7c9f7170a4a345b74e259c4a38cc76682131c9938ce10b821b1c653c0600c81069c4b3a7474482211c49393e72782df05a627ea727c9fd05d62e3a6d9cf0125fe393c1428db2a5ff0a0c1408dec9e033c046f382871c8d4bf629f81a8a5f700ec08352f9801e004488252f7814e054a02cc55f00b143b687684eca5eb1954201864ea5e7144428a861ca383470427752a3a546201a978c4a102694bbe8498710a5db09ac330865f0e414bae29981faa5d34414392529f807a4a7a876c4eb0842106c50a90ed142d4b9e20d9284a1db43b450c52e5a48a056296fc37307121f4496f4047808e008a971d24521f14b861108e2aa5bf) (ReplayFast.packedGroup 6 0x1c8217ac7a705e952a62f7824282a7028c0a954a7897651aaa52c5d32932448437754a3875a4f4aa50c32921bd1f962dd87e4a7cf17241b093e6a93f17246be821d04463a2a427c07f0b32213c95d4b7396e60c1293cc49324f1527633686bb05870b0c85451f7893a47daa4dc34b22eb45d40a841978052065a8fcd1f907dd04760ff81f7023a49d241bc501106d526605381508db71ccc18283010f361b6c130549784b20c0aa4ac31f242d42de4028fc5216d524e22383f0a9231fdc3d8548fa0f651fea3f87d4a91b0964153548b876a10bc1f95159a2b2216c83d9484a9133ddc1e0434f84920d3a3b6c76d02b1521e2798613086e12e425d8405090a1c7aa42c66d21513efe2088fbea29f02cc1f8438b87162022422d14f1089520e33782e506921eec3fe9133239311a48e45481900a201c821907b02a21f5ca3fc3cd0ddd12c637784b107ad51f68908150a8f7113432a547984960d3a3e9c41f0fa551de07b89faa2d73dfc34c82d922d551d616c82e505e228427c5c31f1f151f4e1b1856d0fa551ce249845aa8e33d6ca37c53d06cd1f4e24e87d2a8db1b74a35c3390e4151a608f946781023ea2a32c6870cfe146a859c49d06c6116c35a83888c7f092431f47ef883e45923e9c45b0fde15ec3e9883d2165518e2b786b8a2b30c9c8ac546184020c12a2fc47120f14f9e9f386f2a8bb128c1bb843107412fb617582df17d9516e29e8533073d13ce309843709e613d2a2cc6af0e3d515e3ea8766a8ab084c73346bb8d320b6435d54538a661672a28c19900dd513e1d687d48efb1f0c026877ca89b2f641248b58a8972f641258b1ca893066495c544786462e9aa22c2010471510e28285e9041e08f2a20c03d281150fe17891348f671ecc854543d8abe07f2a1dc5090a22167a9dcc5170a2a0d7c9dc54398a1214442ce53b58a220d7428a835f276950de08e81c4a257124c8954397872e0e540ff91e5808a479201cc36906ce3f5c01c853703fd50d63ea885a96d33de45b45433808206b2a18c18103060c22a17c041281950b60cc82a8a857039c13741bd837a06fc02d8562813f027c10752c58a0e4b12037c06f037207daa14c185031208e2a13c3bb09a150960ff81f70ab63e32a11c259060d50860cc8242a1cf0e54873511b8926446aa0fc53f035950762dd85f6a83711ec23e82c4a1ef0ccc87b54198a0a144c344541785820b24091826ea82b505411d52dd83f24b740ff54158a0a47c2a09c2bb0572122aa08c6af0e4911de23b84d0a81f104c27651e780fe479aa06c53f035d502e2e4823ea813150c0d65407821a44a463c5251865a2f7a7c0d25110a11e9616f86990ffa1e947c082b30cca096415254058dba1c22846c84b21264232a01cfa1215150063458dfca7ff0ccc1a941a38346090a2eec5dd0a354ff619691b2a7f7126427788090ffa43648e55187883a0d8c8c384eca5bb015c0e25285883a4a12966c50525b944560c282a09f6b0b0c35c4f698d264b327aec327222a11a47da4e0f9ed2383c22c8f5ca22b0c9c88a53f98b9a1bca9fbcfc502b54fd625082f10d794fce2c0858d21a12fee336867317f54fc60cc81f6a7df082c28281ae9deb0d74229848a8c7f174431f4e93815602bc011484f909e07fa717ce2f1d2608841098ec09d273bd410d8e92a7db141428685a299af349466b81d11a514f960c58187058d4f1e23f845504de0b1a773c4591dcd3fd67988dff08b23c9a3f5c07d278e4eb235fc31f27c901ae29b8ff480d31fac1c4400180d2000403546b98d72119c35f53eb85520a8432e8270917722e445d8022a7d30c849f451af886a46ba9f4c6950cda41829f3c9f508b54f9618e832115994c4e0e993129af71a646bd5253821e494a838c49120e14f8e10a930aa63f077498f5323850a4c8a8c7c48f231d0ece1ac83b2a79b13949e653e1861a4f22847c6d1211d393e2aa8e4e9adf134c6b74eff812e3bfa9efc09b040d47462529166832b12548e8417d82fa0652330c65f0a26143c30e86610e4d457e247915ea5670a7c959519589aa46529eec6d9064246c29edc259060e080411f828d04794f6616c903ea7af03f493953d586061ec4885904710b64eaa391c76d02b5190e27584231016452c32146a98d5a1aa486890a50e454f4e26f93d18dae1f5a9e7c2a9054219743444401875a10029e6c45306ba12b4351848a87ff1b641ff53cb863a243a78acf191af20f5478a53c98d061c124a1c6730cda250a9e3c5110a12168c9d7859ea78b01ec2d05297a52e214a9dbc35f0a2a0d742888439276d4f0e1ad835f09a611141f653c186b60d7428885090946112c1cf83a100fe167a9dfc66d1edd4ef6220939ea77727d437953b98dce13429dbc61b080936ee6d98dfd04ea36ea9dac61b08194ece2678708a763228c2b688929307260c4cf53af889a4e7a9d6c35b06ba12ac1d253ab865a1c4c9d4c47102b14e9e008801d016e4e96223927ea7474e8475282211d154e86109821b1dad4e462489168931b1394229835d12fb1abc9c8497b881e49dc93f897b082610744be497b931a105c4bd527f86b60d7c93f52a388260eb495184f0a73f0d6c1ae807d09560e829cec43b27314e6e1ad835f09ae17ac1fa4d7d9abe35f410b8d50a7330d7c1ae9246a72f17b41888704a4ef0d6c1ae9276a607)) (q (ReplayFast.packedGroup 6 0x1cfe18f831d153101963e5873f00c925f6272897ca23752242685089843a388a5fdd419234514be5fd8c5f0cee2fe20cbc52f032d2d764a0867713612d6654d832917452d4e08f811b06710c8e5ac832302ea27b2421c3270da24224238913286472d644218b5d094a0c8c5a990b98d4e1b1c5b1c66521550c8e5b18b5502de2a1c16b832321712d8e0959264908704ac9328b5516c6446c5b0884316a6394c88c8b5e90870bc487988430f71446eac78b5496c72d541789135150d170e2e191a10e3d167e2d0859f0d4e2d8a4fac66d215227d488d4f1b9e961ad47a24b698dba2da25bbcdf116ee3c6aad8c4e506661abc24584c70e414a2e2f2928aab5f2c3c8b194b388d252cc3ad55ad8c92565a7eec2f91fba55eaad5c52b044a4c62ad4c6a70589569e08f82c4a0bf417c96355a581465112ad1c30f06a5568636b8302ab3f0b341a453c98bda4f228d3c499234d486690c834aab3b42a407682592b3719941534f5d85de3d72ac8c6d12b21566619294baab2f412c37191ecaaeb126c90c95748f671b5c3d955958dae096c3d95593893245dc9ee4135821e0b7c09a559185ae421aa81cf471cce086c75a51c5888617ac26a87090e0a47142659502ab1f0bc488b558d8176562e399878a8bcf179c28d438b892e0dcc1c55589882613b4ac3d5391009561612787930e624cfaac1c6a30e4956062ad8feaaaff14dc1b653478b5e4d1aab8c3cf07060d927d6c2110bf53c162f783f083873eb40e1805b091539961cd95709c933c146db8e6504fe3922782cf051bd209f47014f05850e09ec782557d8c524d7aabdc65704c113f615784fc8f1b1e0c3c681b5000a080aabcc1252a6a55de2678164aaeb0b5c8795573864e20a294ec2d7253955c629b85a2aadf112c25184f4aadb0cd4156413182621712ab5d56b050209ec781556b9bfe09d46f755699a360e1479f40e581ca05228bcd17909e1559e3468704aacb06140c381f6aac712648be556189a6440a3cbcb1d048a2d6227ecfe90f2e06dc27e8260aabf148c1c28001261a0d92a0fd41f047e069a820c4990ada13ac82086b69d0b3bb474281d303a207247a88d1f1cd6557601b955b8a7206b2aacc457020d45fe380917eaaaf3bcc35a8ef8aaab19741355433822a0ca40ae429f853e50caaa9c04b2aa30094033554f8136083a71bc7630295350671b8d40871f11a4237838eaa9b20143d690e10605215e36883270eda0d2c2388856aa9712642765549a8063df2aa3c6a50d42146c8249500aa8b184c8f75543851a089ca98826f00324fbaaa0c227040d54fe0ef93189cc7021c0544e579c6a395c0e98e1c9b6b36d413f8e5a9c6f398c71b821f1b15398e11282211ac135067318d411c6d54f62b19226a16b1b7485a45c38b860822a9dc0f510514f2618893c8aa73136c90455379c323cc41408e76aa6b1abc39355338d5e083c2e1871ea9a353444025531801a002c113820b0a2609baa97c38506c954b6115940caa571a8c900552988ce418280bc5bb202d549e09382c4aa4b03dc4145523863e056aa90c32727ed547e4a3951d823e1a9c9f2551b8b1e160c8685519900e41eca78551785c644d294dc48f08bd4046247845a8b8b124494d409f8b8a027a805c2b72016404410745b38b5e16ca8e5c4a123954c161399304872312441c84f95892a3e5243ac41110e90d5e0158356893f105424f55158ca60f8c3275513876e171aa88d40309dd543e14a950d8cba1a3a8e3c479238d4eae8498fc50db24eaaa85c3270c061c5a816c55f205954262ca86c4a753179c32a485790ae1eda38bcfc521264ea438b4d4184463502a83c6a50d9530e61af835b07e920de36886ee869b0b541a64679906e19e24edcc3913b630f261cc423187154168f581fea417482c43055038a820fb2a80c5890d892fb65f68a1305a62892793cf27070a3cb2a7fc53f033217ea2bfc58b0afe146a050c3b9014117c62f88614a49b114c92654fd9fa21514a34836ca8c70bbca3154fb8eea4c62a7cc56d0c7153de08f9348a9eb142428b868ca22b062c88a54f3876a10227d0cfa10ddd53c636b85cf0ddd53be2cc839ea24b138c892481f8f8a207aa76c33313f953ae3338734a9d31abc1998724a48f0ed42169246a9cf10ec92354e581b61952205c37b081543fe26b90fe8717105c1c5925693b7108c4ed54e3900e538682190c88c8715b4321521ba436053261cc41b1871537e18994daa2270b4c34c91129f4f3e9c7be54dda0de42928d4c6d92351536e36e9090a35b1b74a5691ad0e3d536607b845ea30704341759182a9af003c00f8100a7f70c44a16482d8dba20b2354c6a90e412ca607c867327f5276e20b8c4e85d32ca44ed82e914252ca617582f3165152eea5d8348a9ab52ec1a554d386961edca68d09327b9533e07b92aa9f1b3de4a298f8d0e05533616c82f11459010e0219202a99709241a554c78846531aa64c82506953eee0fe8fbb03ed531e40291e2a98b105c30094c2951b15b454654c386e6478c40287e123c1486690c87bea3531a548d454c189ae02cc2fa948a9c53105c71454bf85ca0bbc17889d6a97b062c0c382caa977483c3dc54b9821649169229078a96f20941a44f5d849615bc7ae54b583a24ceaa59cfc520f152c62b7824b0c8152be18d911ca95b1b748a354ab8976) (ReplayFast.packedGroup 6 0xd7c15591df0ece1dbc821886302a2423c05189a923f21a8ca5348b7915e057c437817511a122be48c93172c7e4284256801108a600841ae801d002e491446b8f7d100a424c45788d3075e236c4be908b21ba22ec18d9623116d0ebe19083ae915f0d0c0088021003a005c92b88db0db20c84389919b0d2622ec9009393272a22bc66182e1116d495e256845306ba1a8c4be946ca48b58fc8cc924529724f32850c6d72c86495c18f90a1248b491408a935b12c1495eb2180110042007400b925711b62014849919b11764d6e9ad9392ac874f3408586a3248a495c403907b21524ee6332916ea4af495c27893b9118558fe0af887ca773103c9cf531782be059c43e497b9232105c207897b24ee26226f4c25b1bd1058635181612c69252eb02894a91f7112493b486589aa12948c0415fac7e057c48c46e786421f542354679894a23ea302c44d24ed0ebe36c86030e29057eaf1867902be1acc1aa8495226e03dc3af904321b2201c94e87550c0a1b641d74605935225840929638875f136c89b875b0fae0ebc82187b90ebe1fb484987ad092a0c8438a94310e260d24302869b076119e60af86b306aa219446d86d906421254855913724d21d6c3af9043075e1eb484987ed0f720c0c38a83490cae18141d8c2e30cf1057e36b84950a2e145437486e709b644dc07b875b0ebe410c3b187ad21261f5c86c87b9100e21541d683b1253a1d54377964302be26a41908715060a0d241a58603042e0bb498b415f8dae591427386e908a61294b17894d09a6057c9dc56458d261a9c4b083210e25057e0af9634ac87231c468935b09a64932b20d1d10cca42a2b1fd63d092a44dc821880709de2482b1ed0ab2c7719948e8416182c2422a77ec25b063a3bf2b1cc6a72c6949e631488368887110c93f42c3a4f219b41615637864a4b6aaefc4992bbd50860b88e5b8dba49326ddc30b284109ee6d98dbb04ee09ec72d563589c2129477a555d83ea5572b19c68f229158c6353962f89ce049477a562d89222c3a260c4c70982122a3cec4970f3958aeb15821f04323a3ab15cd63042635529d9c4bd276517762f485dcaa1f135427a41978506065a9f7cf3f07aa36326a8c5432a1d1cbe113828d27dd0b3e90692408567096c16782b286eb0dcc1ba872e87b7136c1d687d707b534fe6af8d3f0426354284ac6d923624254407562989de119c8a2516d8b2e193a375c6c50dd6193a3e0c4950f8101de03b81aaa2a745b48a95627a34a13bab12c915082e246273ec1db1cf949d60fb927503fd588e166909eac43165c32a47e38fc63efa7c6c6dd1f19587e252919ea25704146ff512981ea44aa409c46b2252204c821910b0faa0444089814f060a023c07d85b52c1558760e58ed4a3c319fc8f0561b8db24f5233cd4d91ed214b433c56198d4e1f62b0bc00b035d50d67d1814aa3ff13bc23490788fb312948ff43db8fb20f6a8dec603286a46f2960d2c1258d534e19094d2a20f0bc4883524f894a11242ca90970d8a12149275615866e5042b09c4e9064558460c3818503f154f617894cea49f0e7cadd8541249d3fce7f9953c80d312441b1841106e601a2965c2d7259540ce0a7903302b1583e058957eac1b07cc9a9560bab16080a216c42d07e15826352857d0d95581e35286a1245f19549178652a58b42f40994cef9a0633e40e48cee9f0b1e847c2528d85a24a32801c6df20064b12b02c2d72c07043c93e4fc780563f1ab00c60b0b8d4ea62c593a88253005c01081291de957fe35184a92a361b2aafece7f03be39e291ec6a32b0648f439055fb8d46565c99254cf892a533a929c49b24a515860df93610ac21c92356c1bf26c21ab480d524d803a00840a4924cabf31ec43b09162a0e3018407b907096df4bf45b78704abef1dd40be55f5881e194aa2dd45b0ca9426e1a3909b09e113ce2798613097647b2af9c47b230157c629986450bf1439e1f290e687bf00fc1ef55ef8a6e474a032c04b005614a41c180652ae157b6025806689fb04b44eb40e181c213f2995c54d00a24caaaf5c54d265557a601283d11f8d19a6142812d13f5196e14d92b084bb1a64334825d0cb5441e07b9106abcf1d1c0544717864e1c5a235c85b0ece1b642359078abcb1d9c0ad55ddabba1712af1c0f7063e20a2804c6a7095a430c80486c6abc30b6487951e18dbe470a7b4c0f708b911ce26c91e11ed211caaefc66d20c957763f487e11f7d576e178909cabb303dc0a655d78b3656ea934c4dd226e1b649345121a24240e2aeacfc502b1574e0a795d18eb6410c84988070e26119c27755cf800e1d3405f55cd86220a92ae5c7890f520be2ae4c32702a21d6c7e290932b8f0564238914487b3127433683d8a273203c17791388fef1b5c33687f710a642a2ae2c07b028516fe2df83c0ab8711a427755c189521682adfc5370d8556f624283a08e17135c2fa870aab7712a41d355b98806187a14fc543053d54be0c5818705813f1e291952e90033fa43c28fc709f62002995c1b5265615d2adbc5330bed3f7613c8fdcab6b107427855b38d4e12b486186c70a6a5432a44d2b504722d52a0cd3cd12f104c617680f700c204c2895c67305d644aa7aacfcf0b763d5284ed09d0ea92ac61b18ab0a347115413743d787ae189c1c44b5d848a2c7a4a1c94316b91f2e3398677160d)))) (q (q (q (ReplayFast.packedGroup 6 0x64c4ce845106aa0404a1c891506b615b47ad8363122d064e48a81931226100422183d6894f180c7b643d79242135c1aa8919082e4c0c0518c390b9217d44938643049223da1aac10112590b3e20d84f110121f4440387db092e0dcc1d6836307ae530a0c9c44302021004a1c891906aa235c25389a110ce261c4d8841b23c61b5c16788071282410c83d90a90dde53c433a866b0b96241447885710ad2189c477850103321dc40c992f31ce923c61ad8f6108b2053a253c5170a12110c08084010d1250e42538983277e269a253c5170a12110c48c81011226100446b868928720d6c20d84a7131215b42788f611ede202422c89430fa238443ce8f4500be0d6c14c8f2705de07fc47844a792320404200844311ae106c25348d7930a26ac4cf89ad082e129e278866d2805110e08084011226110c0ba84a6911f0bc478e44a7911e129c49694390a2e142434488d727624efc45348d791ae15b4883898891af0bc489b8b0d0ebd223e253892d09c250e426a86dd249a40ac44748c386b64ec4449cf6f1c2211647b0488f911e4ec444682d91e59223e178894b0ada3cb2376c6d709b60eb496044a7a872114c1ae89851356127437684a7111e25f44d6949d17511bb624e801100422284178810301ee230c47f90c1132a0e0c1c284451c19110e2008927020224b428a84010a2218640809439122624640b784430c0605d4ac793b11ed9110e46d943f02ea22b2200c9130202246420084430dd91b9e45188ad27d2229a221c96509c2136c0ba88d7092205bc26a8443249a1b3c44983ad118622b4373886e92cb138446b816f09aa396a46bc17512ca25b4af188d7223205bc46a48d782de235a4b6c5170a121a241ad88971146229c481866d062e3d2a4b2c49102ea136c1d6896511861fdc45349658922228c461c36311fd224e4cb8bd12b1e225a376c401122605d444995e302de230a200c9151226040448c8921092e25944b68937092e503c20b88050fc2100405c8fbf0c02201c49688090fa215ec1b9896f0dda4f2c24b90b3242d25be49688b3092e503c40388090fa215ec20b8373216652524b6c6d92b1125a68ef90f311aa0b5c0b388a292cb245c48c81011242105c24b84ed100e410c0a880a3273624b492e893092733ad477282171e8d240e22380b31e09239672989a6916f13a40bd46ed866e55e2144c6ed20f60a22447c4e509aa1b740b5924c8c0b0d6c1ae84a3089253ba159c33720560494abb4271895248aa0cac5f527c1057e247918682030acc45b891911ca040445689a911d6105c20d898b0c0a26ba080c15f116e0acc08094e925e6181443e89212c4a23aa080c919116e0acc0af80110042040c0ca810102da223435184e5025221bc2548115065238a4449410181ee22dc159815f1232040400880210206065424a890d0042145c13880110a12414c0a786652086459c15386c5054a201c254830b21d206ac20b841b0b2e26120cac511002e226c4aa80f7032a37fc15781c51b910656010851704e237ba080c8b70566057c0088517004209cc1378101111e240c07c819512aa0b4412d8de6920709cc010851704de0044080888f111a096c07e8dee911f1a8c28b8509066641dcb1982c4832b24640af90e5271e1d7c20d90d90fda494c0ca897b175241dc4d6427b84f636cc13c827d1b69057e159815f111e22dc92d896c91cb0acc45b815f12321b6449c896d111e126c47288bf1206252434f832b25ce4b6c4b7897b11d5240e4b696310952240c4b2493f900a503a49cc8e502da22ca481c41711d703dc82284f091cb239445b8921065a437a472c2b310f911ceb158e391c5608546a143ffa416466a159c91902be22dc0b9896d11d625dc247890312ca4e7c03e93bd275e103c9d6896912de166c1d688e507fe13c4a0c8979100a2024085811f21161b7486e87a10fc211cc4a4831b127211b4159490392da24fc7e290931326240c45f4993895a58c408d89492336506249fc96d082e4cba481d1df2332252408f941891d725b44758969277a259424b8417127e1b5c2568902927f13b445f88051f8a477c4a4811f232e5062475c96d11d61b5c4b684972a72259442593af258e25ba475c4130dae12b447588bf120758c408d894928320cac95048eb875a503c9e98804916f057c457c17912251dbe4d7849f1315057e0af9317116e1dbc25288eb120622bc453888d2c72467c085888520f21d9c821916292071dbc98b88b702be05d415584a509c204a435187df115923ae3b784a509c24c5c45b815f123222bc475888d02521a8c86a88ac91d71294475889711f7134c22284f491d70eb447588a1258e4f4c42548eb863e58e40858011002e23ecb0c844f112621c404184110eda44cc0f38d20915f05d43b748638dae05440a786ef005a02240548fdb26cd1dbe98b88b7115e057c48c845306ba226c256876f120626a44be895510c6267ca9588eb05aa40fa481c6d9075a136c373476f915e264c0af88af11364c5c45b876f133e218c9ad895490c7145c18f8021055604548ef87df25e240fc138876d0ece26a449f82d50492410c83d90dd11d6240c4d38199029e42a4076959a8edf4c5c45b88af02be226c256835b06be114c1ae93af088e49fc4d3876f12aa25f49c989a9096a0fbc05195c88edf49fc4d383430022) (ReplayFast.packedGroup 6 0x58ec22d44eb873e249c2888509125a18fca8784a309d518fe496839f124e04042888509086213ae48a859d0ada0d8c1ad8f60881b1f941cfc92702020d7c28a835d0a2224844a68913073e186c4638937080a02e4063843511662454a9094c6873f2484080840d0172031c45989570202103406388b3017224844a6891312b6249c1af835d09d624b4407956301aa2014404880b08e210141cf8fc50ffa452c300891502b6108c2b690ef068a1902275c10109c643749c9890d25e2243a206c96910fa249c4a6891312422594459835f02020d74203840f0a2214242178917081a18048d7891509d6202c8a5863f11ee20147e284e308a63dfc487939312fa24b42ce81412962464c470938b121925a6493894d122624844b288b302020d7c8d78915216e13aa4b2c10106be46bc0b3887d124224548d284ea92b724c4493892102020d7c1ae895b1166031c8668407122a103c21791e312ca245a4adc94d1226249c490810106be0d744ad8915084625a448b842f080e02e418f90a292d3249c490893112b6245421191e312cb201c83d92c692b704041af895a929b2484080835f02da22cc4a6895b886a46bc9cf80b912af21f44aac49b021a45f24a6c16d116624844a69199126d25364908915124e108c0b688b302020d7c1ae894d085e101c05c9179021a05cc43e494d922a249c49084eb100a3f144a689271242245c275880720f64b1c498494daada41dc45991df121d252e39f8b58928700acaaf4941a74a46b20a2c033028924fe0128f908b97123c2e54135894204d245bc155116d24663729600920b12547b445c38d5e170a47ec5292ae123c610f953e8903115c24048ef842e4d1a472c22b1ff9065e0f081968e5f234c39748d78b6e57c246ac49529b1234e1469530918f4ed408047e5a76e0402117c22f0fc9230e11a8e4a91774e6408048ada73a04023d2c10f0f49228e83b94de91430114a7e4397872e00e2240c481278d226e05994a885d352fc1744897a4de477a352c6a50ab64c92298c0f714450516298814502f907b60b6834081d30a440748fcc83c707440e78cee83b33bbc77c41d783ae07640f681e903ce33f20ecc1d719f239e40f58e7e83af075c0ec81d103a6343a0ecc1d71a06076476a41d7839e075c0ea8d08839b078c0e68e57039e075c71f41e3912e57f40ed81e31cf5225e70e8e1b03d2387a0e6c1c9039a5872446c1a9034e21c6282929290df34b469b82791a55219e295931c8fd7051c103474580f647a205dc08701761d123f0c3292a751dbe12291388e3306647de41938a2a14240c946e7a81e3e8ca4c45cb81ee41920c9d3c30b96064a321c32f0d3e1c648ab461990fa249c9d789148c0b01f47d44569892e3efc3f0893e8a030d8c48a44a78b2e23f221ec31b02b10ebe07b929c83270d6c1af844509a60fba080c101125a24640c98499075e106c27688072086140489b887c873f12ac1ad835d073e0e84040943a875f10f449341939242064c0bb843d075e064c4509119135a190c4d7912d02e2234a1d7c43d020224640088517004214243028103075e1ba434484a70dda225c7cd94391185129e88c83af802200843028103087a040448c83af114e03dc9e09439131215b420c849f1c1a11144cc43af802200843028103087a064c08089190a2a144432186190ad2129c7cd8171112e0ebc46344a7a8721b9c07b88ad2762129a373ce111c2e15b4301898a8ad3190c1d6856927821dbc456464389aa1384a10460582ee064a2e5c0b30bf115a626d86d9237910f621e89210a02064c48c84990b964e9443e8605055a41dc18d85690eb21da47e290d9100a503c8ec894c8ad355b424c88c70ad2436ca074605a74a21f424c86051336104ca07938f100a25147e2830d0c8605b446d4643a4961d62302d3a5122e1b6424c95888b97496c92e88a68ad30044010801d002e55b483b91d9117514060b981928887463449b443d82f2064a1d7d12d1335064e1d781931226040421e84430ad24ebc2804569888615a42e593af1135172e22193af0a2e14248da86890c0a0d6c008802113b2040c7fa456985e249f488c810f12b646d44aa4501901e201c40890432202578489b888c88874ebc221887d234a203a221c35b0886139435792bb0a02128c8818ef52c5e12ec390810b063615a4438886f05de44ca2b4c2f124f91406221889b2bc6446447288d08887110c4d4958f1135110e226835b06ba128c8da83a10dce017c17890c0887b0ebc0c98913020210f40088021003a005c4078805100e20447e290432202053caf080ed226e110c44687eb02ce519c45d810b20f1110e40788072086053c076887d095601f4406443d8202064c9e0892087af12ac4be43af8326244c080891907ae268421e89ab083613c4402880710223f14849904322020ebc89b89b3114612ac4c6896912ad10f69d7925b1145100618e92e287af04040c983d711464ebc4d5862527810f5e0c984a302022464489849507ae46d44d5913701ee578c3ad875f11aa424c86c929d12ae58bc35783af13650f5e0808193123226c436b84db06b60d7c89b875b0ec61f5c42a83ad132e134c21e92c907d90d560a7876310aa42a20c9c4430802064c4ce845106aa124c080943906b60f5c4c2899f132a0d8c8c38f5b0d6a3c921ebc4430802)) (q (ReplayFast.packedGroup 6 0x22b44d682cb133a25dc36e810513131a2c33b80fd1c310b2e4d6897709760b2c88189891739131e50d925d143d0b2e4d6843129d2184c307899d059605e425742cb86661abc26384e52b623fcc1be82cb002a3e624d6c43129d21b8c852860f06661abc37286dd2b52412c7cc94170d8a005429d8d51038254144d5c0dd2c41267e7da90a8933b05cc21849659cba09dc728494d88424a5c963448d8cda4132218c9ab133a25342188977091a267ca8f89651352306a4d5c1750861269e3ad916292cb13949c98964934353c44cbd2c710c525964cb89650e3a40ea218c48d0862284c4a6963d134110c64bb848d0862269c51d89a9891e2c3a4d3c48d086238cc5db44f583760b22218c94d12ee10c4872876310aa5902218c94d0976129427a86dd062a25dc24686cf020a03f4b169163191a28d43ad8f9b08621f5c51b83ad147126864ce848d176e38cc4ff499f933a1b8c155826b0dba0c54857499d891a2e424cdc00b2375253636e8315091a14bc4a64999a29205924cbc6e30dba56cc135468f8dc61b7493589830d1d1cd639a878c932725dc36787c081f30bac07c86731bf925de36e899327ae25da4c9c99302f22f724cac1051c09264e24686dd177925e6242872492ef1b745cf448d8dba12345cf897902ce25da4bcc48d12f2403c1a183390dba0d0c18a8f38930f0b6424c921692ef25e42468b8f091a25dc16b89fa92ef12344bb831d130e263684f8a1a930f12344bb9575173125de4bc86dd06860c544bb94751e3925de4c3898d02de12ec25284f512f2123436e8343062a1b942228ee513263d24807897693271894314862d1e8e56dc7a2498d894a12ec4bc848d0d9e05bc27a9181088a10e455c8ba9180e300c4c5c4df23be0eb4a2b498792f21b741a183151ef63c724bcc98712f212345ce4989a4ba2e624c3c9790dba0d0c18a868b0cda3d2a4bcc9790dba0d0c18a8ee5068a3c724c2c31f152d25e636e8343062a3ce424686af06861b8c37284bb0e3a0cdc4b6817b094a13d421c810112f227ec484898523d60bb4588498593f644d454b49838d4612948e885350d9525f613b8e0492f7053c94095a092db1394a8e939312c925363458f4a891b12348b1876310aa4902497c01503891c6e020955a891b25b44a686dd06860c54554831f12ee1b74554831f091a3c4c16694111759123636e8aa9063e058449783430dc61b9438d833912f62f9c4b291eb141a1b2c17180f5091a4aaa4bdc2e51e3925e63659325094a05ea4bbc71d1e7125b636e8343062a1b745bf8b22929b1b741a183150dc61b94267894d0d5e049419b81652a9e031c066810112ee25b4a0f800d04de0b2c993941092db1b7435786e30dca25b24bbc239256a2d7a4b7c53f25d525b6a5e82c9058a06eca15851b12da08fc5af8d830fca0d14388496d8a7e14ec284494d8dba25b416686e304d60d0c18a894c92db1b745d649698f5a1eda4b2c6e30dca131c272811f095a430caff95fb23d6155c804495b88ae468a4abc3272b8d253612d8efa90e304147c9436986d221c41b349378dae5244182492d8a5224b2498c1ab001604e2496c6290b560f542eb492783a64cca490c00b041d245e3a3879a922b157c0e0891380261882487c45508a648e247bc2b722791dc647b87708367153c0d948f78f0a4d9a470c3d51285207e40f8576918f1cf43ca824c9177155422a84530a6648b2459c5b70c3922be01d955888ef11d423b487d8422085c6a98ff71a4d1f967718d61043a3a32388d49f1afa08547524641a93e3b5a31fc63f043e088c10a8e2c8c7f18646a282131aad186610b82211a7517de94c85178922442228ac4ab010241fa288c33928b20cf2284cb77264636dc1418e028a033e5c19c44eb8d56404a221c0e70205103669f840d1c6a0854713440d843e0864745435b86ce487cadf41618202058421d840d1242058428a85170a2214241ad8443125a49dc48a841d122e13ac9d2938486b7058445d8937081a24842fb891306b624b424c94d109d90d6e0b085170a1214542888619270a49fc48b835b24ee14047af461982c222ec49b840d124217dc489810106ba0d7c20286010da219044969277122a478c402909306421c522fbc161117624dc080835d06be1014300840d124217dc30c89310c7e24b4320c499255246fa31fc161117624dc30c89310da2103449085f702020d7c1ae8407018e22cc2028601017249dc48a91e3100a424c388847122f118662fb840d1242058493f8917088624b493b891506c6457c0b980f710f9110e206892102c204041af835d080e031c45988bb088517de080835f06ba101c06388b302c202e420689210c4a145428b85110a1213ac9c2927f122e107448a861924ee0434ab1892c89d704041af835d080e031c4598161117624dc20286010172103449086d109d624b493b8915092e13bc8be880508e24bba275c40d1242058445d893702020d7c1ae84050c0212648bb91be881b22bc0b08101290e24dc0ba816f10fa22cc1cfc0f72ae50586080839f02c2245c215835b06be134c1f7835d019a3e7a0b0c39f081a058448a440d82020d6c1af8f9d01a251720b0c92702c224c42e685090a2a0f0c2fb835b24490586206839f020213ac351919502c2422cb1a843111660c6c0858915092205641b187670af6) (ReplayFast.packedGroup 6 0x1bf43808c8f0db20d44187830d02da29d4196847304023f3c1178b73060a11dc593910b21d6216c9fe8b2c841b323c18689d7041a0cb470886e11aaa05b453a4d5583b6347677b8d07844a35b2370cc8f1c220c3470d8b1109fb078406b8d0a841b0d44187830d1b6a08348a186e11ac605cc06b90cf1a0e08840ed8d1d09fa381a683cd071bba078427e46e19bde0894774420d86a20c3c370820d043e37946aa80970751083677482250436358c1068e8e93af323c1a8830d1c22387c4eb81db03c23ba4683822501ae358a4ebc66502e642ac4eb4d639aaa358a70fc665061a0cb40b9816d215626fa70dc1db16213866774821b1d1d37961108de49bdb0c340b981049bd3002c7804d478e060c3c37c8f5507c24afa651cd471c8a085471843e18df20c3c1f04bf1861a37a43818bf1190e40146514de9915e32125f8c30f1eaa10341f0cffb17e237b41f04cc1861e330472e8edb1986084c6f48ea91c271c0437c8f549ac3256c6b04e119bd23b6a165c283050a36c46dc814b042e0b2c3ad4e0d850e37641098dcc9a6f0a046f1821f0442084c69b8e13200a3752701d5371bfb37f414182851b7937f66ff82871cb937be10f82231cd12dce5b991de9b5f36bc7694ded82da03926f4cf2f044239726e4cdc91cd237961098eb69b93085c9704db78a8648ca6daced31e42088472a4db3a56637426d7ceeb04f23b2a6c8d3051d52084c10b82151cba3cbc94f8d809b0707c43e6418d831a3a9414082751aae40747124d7d9ad20a046e5821b1bc135a69d08e8a9ac303a42684d579ba6372c1108dae991f05cc6474c9184ee3c8a647c30f068649b418681050db213741a880fd221e323c7048dff1bca32440a79193065a1d6c3af81790f5a1f5c3f68d5707564a6c70c88d50dfe1bdc53189cb145a134409280e92b51355e14182791b7a0c1c10a82171a724a7c70a4d559b2208846a14d45a602088410f8d9a9a7f1554ae0496985e6533a4abc571231106fe160855f037d23a62b19358837f06fc0e086af2a4d239e07790f6907f1a8c3fcc0ef0e411fd61b189de8eff149c3bf454b864e451434d869d0da2137482c885712ae57243b3907b0faa20dc2d6852704460f343bf4289a0be466a029c05314e5097e96384212419023e18e90f112d2567a029cb13107e34fc5a388e711d21a6419486d7022a137c249866d13ea42a414487b301f603c4425885304be3f143d693d30fea1fc4a1983050b6a023c029854b08b6148c3fc4d3fa46e2c4a44bc3cd10c520fe5898d3f107e48dc86a8b4a907f20fc33288969a7f0ca4a9289d4932f1b5c1948f7f0ece442c182907b2086265a69dc3291efe1d9c88595a104b241ec81b80ed21f642a2696c4350c39226e4818fd5113534ae5d6908b175d349e13595550cbe45ba687c009033e49d236ac6d523ea1bba684c6a722dd1d7685f875c96bb09245ae4d038c7e390474882191ad11efe1a587b70f7e424c863962899fb3fcc1634cf9a2ea0d1a646cd771ca2086474f4c39859a3bf2605c27504f239da221c10508860a8a603c3510559300e6018c071c5608746a14c07844a086c6aa4c039b2239a410c8eb697e33ddc8144987863a261a5bfc31f296d2dde25486a31fbd2ae623f8fab21ad27be8f586c493d303f48b189e79f4a17124cec4ad2339266614a94089327189c9af40318a5200c41b2498993ce278c8ca89e882c749c40b180c883cb14940f28f7292ef140c9ba491789ae0fca3bec0250ef9242658e8ba7140e0b54b0147cb976e1e1e5518b9925e22e9a347c53f04663fda19ac21711de1e1c12841298926123c24a8a6281df03bc484899d01de535c43c80f5030a062cab58dbc81df04a407789a912ed04a64ce810501de25dc0948ab9257a1b74503868f131104a64ce80ef086204a419a8a0702e21a3c8c989ce866b264c0774129933a04140778431132604a2165c7ad060d04a650386e304d61b740b887cb138203f46f48351025103be21880ef02e22e6492d8431122e1a8c07782cb066a26744bb86e5099e132c36784bb110a123c4a690ed142e201c821907b29e242a437789ef0cca172486489990952546c361499987ea3f5411e954f1331245e07782cb086205c44ce8977122e496c50f84990cda500c87649179436446460642cb886205c4165899d143a496c60540ef933a03bc4fd40f3ab860562077c2cb086225dc0bc80ef24b62ada077c6cf021a2e6c5bb94a1093625343aa917d100a201c3d6904320f6053c0a894f12152218c07980ef010e0c1c05489172af52dde0bc8b9896b30d447724b0da8fa42a2094c4a509ca1a8c91d868f02512b2637186e5214a4ba2165c43102da0b2a4d6c75b08d2575245ac9bf23be2842165c431059626744bb8105135a22d455c92bd13792ae695e908313f900ce019900c93b321e482548b5916a27eca9289b386522e3a45ac8ad0dc622d44df904b16c61b124d6c6dd0d1626b44d98aad137e2aec16f866d01ee37f24d9c9b3223249545f849b382f2131a4d6c6e304d61b7434592bd232628bc12d80fd0cee37b23e5c68b0f9626b44e789b1a22627024d6c0f51bda37f41758ac8859710c4199952f086253a430788ad06661abc37182cb024e26b421894e90dc6429419986dd06a64fcc18c85e9033a26be32a80dd03fd26b60e094168597))) (q (q (ReplayFast.packedGroup 6 0x288c074816d2a4a2afa106c20d191e0b02106c30f041a0b041868065180e0d445b8826723262e32106c2c1061e0c340328c0705961a3c2ff80fd2326458c61a875f0fda083433290ab253628cc0bb8c32841b25840c286c50f9a14e42cd85850f5e309c2e28c2b041a450a347d193061a0c3c1a8806504ce301c5f4440d823e10340a14477806e07bc0d3440d88f60b1217fc2231d110b2e16082cb05fd0f861f08215043a37821f0cd29042e34ca165c47700ca0d44187830d040e1a3c37082cb07c21034791871104ee36dc6b9468f840e0d447e587010e221dc437c868e8ee31dc47914711840e3c8c38887719d720a146e847118df21032380cff70a0e50aa347c215043a37743478ee88df31be410a8ed3050a3baa37ccf23050a3bac6c98217253e3d4a370cf231d3609e413b8db31d71081e10482070c831414b0b447782da0c34187806506a2099c196817302f211dc57d8e33139d177e57a841715c511de19689bd02f20cb45948aa288e71c4432042ff85fe05cc0b6832d058227040bc8e33158d0f86959868f1b5e085c1f0440d9bba34c410b929f1c0d0bfe20682ff05820c341a881730db205e451681510eb61d7c3d687ed020a03f41818df304f24a6a17fc6d9081a0c34160835101ea0bfc0a5440d86a20b04187830d00ca17fc16586d92bf20c121f0cf091e4209e47a942cb842a08746d786fd1dd10b061868c0705822fd4165817302da2844a928aac85ff1d6c3d68d9506090b061868c0700ca0c3c1a88267173a2e841608b99231a05b454b42c182ee05c44fd912d152d099e1338d8305823f2c0c742678d4e1b143658fcb08fa56a2117c32d2a49063e353914905910196187830d00ca063c5a8420d8bbe3e2486b8662831f063c187820d045e099c9c08ec3044238c2133c213042e39ca117c20d031e1c0437e822f0426328473b8c9f07c236f41b784591cd908be18788030dfa1c046548cab1d8a0f846eb836f08b23af2106c18f061e35141068803043f084c10f8d5a831f0194117818f081908be186835105fe3aea0c7c267031e11cc0dc8187061a019411782ff197232ec10c84771ff624340114477845e1bf417f8cb90e0232ec10c83e1007e0762133c18f08e606ec0c38351045e0bfc1878019001a00840918267058a1aac23b42678042003400c826708ef3e2405b821888e7063c0fb82ff01ae086610c8e44881b301c18682cb01d10f7e2db8645203d0bfe11786f90e020c3c370422f9dee08bc6838e44844b340c17f822521110bfe69e821b1a990b2e1958b8e845f08bc7228e9504363bda143ce191c7108be1879380831b4e8c1ef40e997ea05b495b4065861e01946038c8f16c101964cd806501d20634117840d195a38d423b8e0c845f063407482831c89063607480650df21bf4380830d0ee2256c76c8e43196e351c69b40e980ca1bf44cd80e9042606347538ca71a6e11dc6ac418d81d2087c10980650df21bf4380828705062fc411740e980ca1bf40748e03194211da074c99b19450196186877112b6062c4cd818f061e019431f818d07be0b2c17f82851c5e1bfc37b865d1f9a03a4aaa8019001a008405b80d703ee07fc0dd85350a360edc2688c9d042e324a1efce27042e396217fcd57042e36e2165c0e725f5063610993a304420a0c0c68ec080cb1dc44cd8065274635f4141901d1c5d01963b8825913360d441868e391c6a3904711821d05fe11cc0b983df00ca1bdc36f8e2f28560b2a1efc77104b2266c187830d09ae1bfc86782cb1c5d019664a8e41061a1dc44ad830f0e0640740748db107be03d406b80cd01b638ec6768da100ca38f23b8c77113360d444b292ff1c4a32f465f8c8d0e020f823b8c99b031e071c1a8830f06861ba498292ff1ca23c0c74f82831e221bf44f585af0a56175431a8f0d0ee2036c6bb477181121dc4ad5499b861e0c3410382090032144c137896502e6266a4b2d56b12ca36f24f5cf2f04ea3c3a4ebc0810b3607fa415c6d9065a1dec8ea422f861e0c3438086fd0df209ec4ad882b043e084c117900519063d52117cdcd05063752106c30f1946351464f8ca11c25063e603830d041a08bc0c78b2f02da2afc0b981791446304424d810d01ee44dc3af90d90266079c8ae418f841a301c0c7817313d603d40bc92591695063e0b9818e8ac712b433290ea831f37b4187834324da03f40c78dbc89fb158c2ab81cc845f0834603830f061a13f4117482b9bb20a0c6f144fd82e605e40b6882b09fa2a52415c9d7020a20aa4ebc18f020a03f46d8482b93d603d46ec8db1050642aa27ecb8713f22c2c086882a88e734f46af827505060a046ae8d6b203a34a2117c20d061a301c5d0420d841a3914647830d16220c341878351191e08345a8822f065a39540f38cf301ae0d4464d8c99061e350c2398e131bdd08be1868c8f041a05b40b98105137e03dc6de420d991e0c3c1868343041a584c5b39199151205a4936420d991e1b641a8830d041a1c0437e822f09fa05b453a832d13ae084c6598eeb196a0f846ee836f1dcd275e05183050f621d840a844fd841a08bc80284fd03b6084c0ee80d719fd13f611784fd198111de380830d115e0f82117c20d0df21c04187822f08ee10340ed82199d2a08646b6447788ee1b8665c8cbb1ea911de0ed821f190e32147aa422f8df2) (ReplayFast.packedGroup 6 0xd4c18d8427231a549450f4427a12a2aea205c6650a110bee33281050a12301429880a724350bde094907706a60c6c17b91692156288a17bc2f7212a2a9a17bc12922d246348558a1e857f424490385eb0dbe498cab34095842212f426484c3099e4ecc7aa92b5012a1b840a4415d800a0aac10683432516478415e815d0bda075c93642bd801e007c081911483af17ac2ec8803256a03349d38295084e102c28d41b3800a05b40bc82ab041a41dc1a181b30bda49b450385ed10064ad405181d6852b006c9c141d781922a8c3ac8767208657620d9c179055608343828665036503269288aa28023281c46a87e91f8a1d645798ae900d22b7a002c343055608340c2800525164784008815d01921c1433281790365057621d86550ca21554306851b003a0d741af820f0c7e033411f8700819305e4002801127c204a4155820d0e0a19941a9831b23c24a2c0c2816d20ee040403b9091088e481c042c5bd0ca101de03b9095141e23543f4857b1f8a201c3ac8af7281e2bc203bc08500ee31c452d8af523aa03dc96c408594a205745764077a81e201c2bd88d502461b64537401185560834002835306364784945818502da05e483b83430bda17ac2ec926d0022146c010812900ee199414a80c9010a06cc0eb82bd0dce42ac52d42bda15629420ebd095215629543738a5e836742ac503415d91aa41543ac412389b6513a064c6b10aca4de432585810ab64dfc16380df021602e409480c9024642ac531412389de20147e2815d0b96273a064c0c9024613bc40288091f8a1ff40ae86b913a60bcc54241239696299c179917a81931a5435b879f107501de002818523c20aac106928b0bb205e40b683530022146c01086b10bda032403b857f0ab212bc0d940c98d62454c152819f0376040c09182c680ef0614155820d000a4a2c8f085ed0bd605e40b683530022176428d80210d62479418d82b70192194c2ae81b3095e213c03b83a2819303740fe80c883670ae42608707096a12dca0940c9835600dc0eb8640810b10ec42440218d064a0a008c5eb0bda47841ae802106be004408093a7020606ac271863f010a213c06881fd057e0af415b8ef5054a1a0c2574085830a4de432586450b020ac400b801d06ba3cda002c2ab041a03242f687050a860014a7280ab015e06b42cb8543035a07c40c294f5259a3f0441c84eb058d001606485ed0e220aac1068705047e021440d829f2812240c004800b001a081c06a844d1f9a0014310864e800b0aac10685ed047e08441a186250c92083c28693ed03821acc17b800503660bec3b8808719b607546a447719b46075467142fb9b4e021c6af41b383660bec0438d7885f733940e88da48367079c0e78cd9010e3382002cb110fca095c0d987930e621ea417d80050ee2021c0d88d4a8ee333946d294b51b510bde17b890d036637643b88d288367095c3c987910e621ffc4f581b31659243666b890d125a33a40e88dbe925b079c0e78ce6921b1dc46ec42f785ee24343f29476921b51dc48682530f221d0c4cd8d78921b09dc0f38d0c85ef2c443f282571fca0bda3f2c7e51da10bde12b87930f221ea43a18a8905ee0bee07a82fa8e230374aae8654810b0aac10680c90bda08fc04f90ff038e1c14332821102f241dc1a18625040e0354226843b1fae1c4432781f10b2e041496681291f82083c042890d04ae1e4c3c887310e861ffc5448b2d036645a4a3b41b3836637146e1892d1b8d06ce0d981b1009a33aa596c105165a348c692933f1a692cb6a3b82771ae12a264f5899b1a9635fc99d8cdc93d7367c6df933f1bf5266e0168f15015124366b68ed10ee304143b887e59bb609dc7644771820a51dc6ef8fed1bc11c462e08649287a188a103c0df26621942064c18502da0aac1069077068642ec5b792bb040e1c4494f940d00160034008803702921dc406f80c924da06141a182ab041a081c38885e5281a00444868037285e4a7c2f583530fca1bec5ac866992c234047508dcf0cd23aca4b0c2151b19243626593070f5d1f9610390bb0e0e3f2c3e6c7cd121a08546bc8d711a5e361c66f87e51b0924366808ea11b9e3a64096827713f51f363e68d5f1aba359c66d8d291aca1f9613b812d070628523e6ced11a0a376c76e8ec91dbe04b413b83d1142d1dc62ec85e50bd60aac1068353068610ec32583c103fa0afc15b81bb05621ebc22a86630df613449368cb1194a085464447118e0a36dc380d26d0df31f9437c8701042a362a380ceb10df3088c10b8d528dc3003405b4641963a275486f8a7281934e1c0d7940d0a721b84327865501a607f40dc81bb0192190431146e1a5fa1f340d4864f25ea140c28286228d1f2d9c5b59199151118fe21d840687bb3e9497b418d831a0f722ffc4ad2c124124aa3916e88ef0054004810687bb35a471a42879b920a1a165cde901c90b0686b86c684cf107c1b183dc844b18fc11240e987ea1142032c173041a03a41958267061a04141a8806501ee37ca032c267061a041410682ab061e01942ff8351058203dc6f582af1b810b06133830d06a20414160812d1c110b06186830f00ca11dc1a88d1e84cf099c074830f068649b4106830d06a21b641958d9516e605b44df4267991e03a6603820d05560c3418780e901fa041403285ff04b6379c1688a0e81d3)) (q (ReplayFast.packedGroup 6 0x137c44f889d063e1b5c49b88a1024616bc101958d2bc91f6eaf18a0d02a21f6c1e983c711431b5c9e9884b0ddd1f6eaf18a0d2bc60f0c3518a07141228142e684391ed6260c2dc44b1a0f61f6c2e684b09093123c27788072086212421091371411213e89b89bc9093123c277880720f61f6c82191371412212450644b189624fe2424c5cd27f2053c258c459096120e6ad0959d029d17a62f4858d0ca9144e2e48512906b0c44a24482b89aa57cca36481ba37e4a2441b47f5a9e244c41a747eb8776171a3f2c1eb23151f3618583308f53239c18593fe8f3f1a8c95285b88f3712e426587068ee30c2c9364711854a08fc076815286630cc41a946a995921aa2380c2012815169e2e48dba850b3c74702827d050a3f347a541638d5e139436e94ad2046058c2d346f5895a1b240a1960d05911b8625d84cb07dd1ae645082a90a824f3a2d3c6af11464f941db44c5ab6633f21dcc75b20863f1440391fe82c7058c39043938622536a0b1c5ef088e02cc48189170d0e195426283b902c60e4c2d3468d80f649c22bfd51d274a15fa343c4470bde240c97c86548cff01f49e24669a7b60a9a331c80521261b6419087130d26553232fd5e70f351906a4b82a48c7f03540b24513a7b60b12280c6a709ae4e948cf91e10d0611f49f2851288ff135c18785f528090edea6d8311295a19fc34386dd09ca4e942f584d712821aa4852847f220a14041db95130fd613422f3c2070479179634194ac8aff1a9c84b85ff0afe430a14bc2970d91176607791ec8347176c2f340b5816a068a2ccc4d70d0641a22bfc3b70abb17ac26b844721fe583c1f645599d5640140d94531a08641ec0a886ef0146502a289c8350d89143621f93a88a130bcc78e44eb815a4612260d057107d12de166831d242e43cc23484671f0a1eda047c6d7011d0d063fa89dc8527134c892420d8316061472441e3a0921c120e5d04920d1026616a82e1013102de11e8645039902be16a809985da2842042c1e303ba387203bc20d1cc100160b98004807702dc7818e5105063c42008c1cb16150016042830f00224ab40c285ed047e02bc382800502da036c03b80cd0ca200ecad18099281251943058340813302141878011255a17b411f8705019a53940b68665042200141a18625038e06640f89555020a130404c827d92fa3c1a05bcc0b1cba09f4798408580ca0014042920709d612dc01e8293251606ac06d80d7016d0a4ea0692b10e0902de01e8653016e07f4009913c83533fe4999415d86de0e8a055c04d0a9a4b5204cca97015627ea01dc35f0075021604284b702da0614931800506a606a404c92b305261c148a986450b020574158906f068102660d48353096e05b40c2926300220014275937f007a4e9c2c087af212202dc04c85090e0a0a9432282b10cbe406c1a04509830a51942ec8919068113ae93280110993130c77241a9810a12dc932937924c6004400281a9035e48cc85d8599001a010437c85eb099219a477244c984da1f32261c9611d6913067548edb1b563a0412b849b90021e3a0e5c4c109364da40e58edb03923a020e5c1cb1cf9130672e8e4503ce073c67a93691c4112de0088343036649b2257c49b1cba39140f38cf48937126c68881db1a15126e0f09228887b02fc17dc74f0f290bde27c8608841b3abc1098ede83673ad4a2a8ee482bb0d741af84050201021606d864b00221be4932401185ee02140d9801105ee021406d902f0ca100460328565010a0d0c93682f70e0a19940b6817902ba0bec6a09379040e113421d8353063600420ebced11af2088c78c415d80ca02141a182f70e0a05740eb843d0c9e498c93680db1a822dbc10685970d1910f604291a083af02141a186511f9240bc06f871103ad057627482f727c204a40ae808505f600148d08651081e0d0c0b6926d09da20144038fc5208652644e391df1451109e4ee89e10ad2277a205c66500d10bee22385eb1f9e194481790fe85ef02142ec8208857f4a4c0d5420d8a2619fc94992b082bb0214401815c83af350493641b3a342193a0aec15d00ca1c120aec49b0cca05742e08651081e13b4403857b11a9057604282088157043446a87e906a63f1421e4095943e165450a4085800a0c3c0b683530bda1c140c48341115a429c04282290a86025410791050026002c80d913d0c1e519438881ad040e19240fe4095861e17b438285430c164b34328864f203606642268b88810b0c3c2f692b923e2036c305865080ef036ca7285550ca100ee1ae863f0201001600282ab041a0d0c01d926d0bda4ae411d80ab01b61884328403b800a0aac1068211007635049c09502807700ec03b8105055608341a9831b0d4e08440d9800502da41dc2e485eb10064ad405180cd01b6021436f867b0cc61c1c47c850904b212e4204815d03ae025495195251431075e60292a31811057655992a3156902564158a16810b17ac1088803256a0a549d38c9702da02542ec85e503ae0ac42be96090d8a11d437a86fb223501de155820d23c24f8401082bd02ba0404158403b842206cc002816d02f20aac106907702520afc94591e106a60af418d815d0202021403b86650e0a0aa4401844300764ad2042d091088e481c2f58084857f05e409481b3000a05b4155820d20ee041415f82f705f6102c0b682ab041a) (q (ReplayFast.packedGroup 6 0x9ec4404083802a0064006820f035a020c05b8cef0146021467c40af81ee1a8c84b92a7015e199482940af8d46425c1a1843123da1b148fd85890c8a192410694ad06ce179417180af05ae2c9a2f2c0f7020a24246fc8df71bea0f3c5d2928d172908361a1843123da184c0808105062a268431f820d015e238a0c6c18d09830d0c0aa817a831b02940c684c1115a1794332868309d91796081857d8d8a15f42c4904b21a2470a276c9852156272ca8889d089830d0c19c8983115a415a0c6c0a5031a1a8c0928337297a585426086130201063605284ed014a1a0c5bb92a723de4f248d086012a8a04042f286e9068623e436291fb02061624ad68645026e53747ec818d0cfa1b0c3738a2b144e15a451446e785aa278437389de8d87262416a8a2c8cfb0b5c1768b128c7f2ddc4d68b77254e22b4351867d140e13bc84f8807063641ec39086cf099e1b8c37785c913b21b0c32a847d0c7d19f69539627121113b63519097115a277433286850cfa13b44d688ad13ba1994342867d09da42ac43c86a3212e4a9c85291ed0d9e27ac48444ed8d46425c95388ad0b2e1b2c23c9611214a47b436784cb0dd61f6c50a94e70ca62974207844709da561c5294a1581ee57d472346eba3da1b3c3519097254e42ac37589eba0fa13ba375d1ed09961b3c35185970d9611e4a7386530dd6295c223884b09b6482452649dd8d46425c36291fb020626862c492a72b2e48f4a6e831b04b226844d6ca0d2c0a2ccc3d18c248fb71f6c53249a1921213bc40287ad2b41040e0c5800f003e061408182a6930b123c24a89ca8ed71dac4e8498390d62334aba88b8838303f4aee40a5814a05d40e0496da2c626b48b44961849629ca496c6a30e4a47b44b68338913b43448f64669a2c62e6a27ec5c90cd10e3e83d8838838307041c784fd27ae2e6a27ec0a521ba059c25684fd023e123c277880720862a940a780ed2b8a050c302805f091e13bc40487d1100a3f145f18b1f17860c7caa4949520f2532422c846f03d20e3233fc215112d13f65d4848f09de20147e28f7f15490e3e5ec81c1814a04ac1a1892d02ce07041c784ad211647bc5a98339218634242aa86650d02419c33f9214871f123c2778807208620143d689a113060aac0a793d701e22e7c4c294c92b42552444e8b7e8383437424784ef1022440440487d1100e410c4028fc5095a1a8c2728961023e053c07681430c0a5714036838f0cca2774125834b063640ec16482911aa2070465784fc93bb5524591438f823e12b40a1805f0d921bd42b2831b0696092c58b8a7308460e3c83c49618e7e532c4a0834b0496258403d819924ea44fc03849a1891e13bc4028fc513063dfc5c789a91759260e54b89a9155125865398f7f162525068ad8a86925b24b40528343128220fc5a98431095a260c19c90c31a123de433286810cfe050c07689611545266e4b08ab69307059c052492d814a25041a18315095a059c4968ee492fb47348294961829e52cc8294941814a1a8c4ce8bdd014a12b4351899d02ce24b44868936925b0924a258bdd154601ec496493782ce2a8a496c12b132e2e9c44f80ed1019243618f879d8dae0d2c3db87b90f5a410c83d88a2896f1e7405f408f896e023c24784ef213e201440382cd0f5a410c83d825f1579023e57e808f156d218e0298b488fc7014c54144b7958e2ab44d48aca84c312948f940a5814a05bc13044b18bea450a130c0a504c212c43f184b70962282225bc48f09de2044880880720f6410c40287ad121a27f44318a0d13aa0c7425b814f299627ec07689ed0d064fea486c92d13f9218e16a947884bf097c18e88630dae0c123f1c0a5140e12c6130925b09611f6eb028c30896358145d342618d46049419b908b0fb612c43f1848f09de201440387ad208641ec1308a6902a21b5c37782c504b20c1c10e886284c30cdc8458a0d091e13bc403907b208620143d684d905562c3c93980f101f6054485486d729e219ac4d087d7060e022c32f826089631f6c19b908b0fc6136424784ef100e410c83d84b114d21b5ca3f81508963123c2778807066e422c2109273096228323f1ca070fb71f8c486893724b60cdc84581250d4644dc3ad876321561eb442a8bdd0fb61b5ca7886ef06460b142e480b327b524de92d8bca8fc71f8c486d25b17b11f8e92d8337211644dc3b18855258e2f72052c0a50fc6212425288fb21160c6c54f952514051f8e05287e3121a129447d8a02925b1b5c18e88a2921b02943f189bd121a282248cc0fd28ed24365038a0d091e13bc403907b208620143d6831f0dae228e4d0830491431d6c82187630f5a1ee442a95a106920d2c44e90a8913f0c7c0a7835512f61d6c8218fc50f7241e41a4834b022222761258fdc8fc7578c3f184a511f62a7a3f1d5e324b62a8a3edcb990cee2f723b5d605159502961a180a5113a1dac0bd91950896271445089e9137d1dae8f7860110924654225843911421dac44f87da8ed73dfc978876b14321f8c50a48a18d06474244fd61f140227a44fd489d814a422c18d9525109246542258439154a2a8424f8a9c90930d0c0bd47db942227a451346ed85ae2df494e40a5909202944de91370ec6215455492c715490296af180a50ec6215450692c714110296af187db141a52640a78151014a03ec07886ed075a) (ReplayFast.packedGroup 6 0x2bf45658063a7123df2027c25f00220d640b38321009e018c86a828720b1018e57c818d0ac64212027c321095a04ac3ce824b112a013c08f8d090cca0d5484280ed2b8a29fa027c12b06421e741258895049219f426e801106860cec3f1808f1e7201ec18b8d1f1e460664735802903221ddc3bc87ab0e7a0be40318001211e1a7c08b804f0922488212fc01106b212b412f8c7918fa3df40b38805100e20445848fc52086440418f9079029e0d2c08580ed049657145a7425f80220d640b3825f18e62c142009549050f158c5d4425f895a04ac008825f2b5e0c7c143889f01da03ec07888a102a216d4619811f121a57141258b4a8b6b123c7be894d0cbe201a12fcaff1efa201440387ad208641eca7890a90cca097c6848acc86b31bac26e867f0dda0d6453483210db205bc4e893ab08d61f7c3db875b22161f54a65834b069205448b183050496022c2da95cb04050d6633f86eb0dda44dc19086d924d242ac3ad875f20860d643d690930fda1ee4182830328620ec62da8657092a1c4c1a4869d07611bb63768a0906421e741258895114705bc4de489586421b4486a90591086227c3edd3d501e23f72376c6d109ba03dc24a845f0cd644dc19092690dda060e47f875b20861d8c4bd83590f5a424c3dc885503061e9e1829145069620dc36a82170d3a0f243bf46eb8cfe00443758a712bc605bc58446eb8cfe00443758a6b2bc605bc58246eb8cfe004450784952bc61b5c89b88ff0ec60d8442a94f1258e1bbc2e4816f152a2bc4222914e8cff1bac33f8a0d24b62f723a5c7db1efa20144039093208644dc8cd8a308cff1374368874b17b2123c7be8805100e1eb4821907b106e0c840a883050fae19fc90c474b8e963df440288070f5a410c83d86d10642228a3a5ca070ddb1b4489b83210eb61d8c3ce909310aa49e438a46eb80221b0e5ef925b141d1a965338c690f462d2a33ec6772a52497a279d0510b89117e94c845e875f1a7c26e9157022a3f0a166c0fd05990c9624a83ae82530c9409489d08863043c16b8f94859b0b34acc44278d4a4d6218ec31d064e109c91a8bee884f4b8c86a8c0e863b30442008bf4831b2be45d48b05031a2c0a171c9cb13a62744b1b89c0831b0c94996412981ee12543764011825205d4008415f89ae12c418987068023004407e9273063900460af80111739057e0948175031a0044094843105c6047c35793e502be109c456902320361b0c300860b0c1e053ca3280ed272e18145e69499170a2e042b48b78884f0b8c0c6815f063e00440948431023e0aac139812b063a123c7be83b9292a4864402814f02a23f1407680a320f2548c30281130172021c21381c700f60be406f87a708a21d241fc80be884f13cc5f0415f802204a42188167023e2bb457d848f09de201c821814f293203b4549860506222b8c0af83630cca0aa48f28f3e831b0b8c36e81290862139426b8167249a0d0c08f8163078600448f086af27ca109c18f818d2086053c0a880f101f6028c5ed848f1efa48644028fc52a4602e433e952317c22f544958929049202ea33ec42f209e17c4a7944278252059c33e42e385c6109c00886eb17ce0044361801109be1b5c0a8818d291e1d2a213c2e3078619f40088431055609cc18f818d084e410c0a8814f01e203ec32fc6d709be442c83d87d52b420c1485486ef011655ec10e865e8e9700445e646eb95f62c1c57684d9091e13bc36b94808dcf02e40ad46c387722f6a33ec011154d18fe18896128bcb0c4496b44f384962c82218c43102ea04a2262c767071f410c885838e869b09141a644b788f61224ae244618e9612da218c01105c62f6c24784ef100a3f145d58f7f154d109e0088be6863b00445ed42e382ce04a6008812914150a56a928aa6825304a400895e3154d04a60b781288213041408442879efe1d9c83d94f1132d09a62bd85c4841f0c7c90c41298022282c00881292c4e2f6a106ccf720b624120e0d1631d2e053a0c6c8071efa2f6a052c6af066e4e32041d01b0bc24412008c08302ea02940088082816f06240c28137044a111c14a4099a022118407e8ab680230d0c008843123da182c30986a309ca026484b932522de0404256811f2a3a17fc48784c481331a8c1a1843102ce51aa04ac0150232489a042c23b288208fa008c095010a4374351916f0cca22b44188099022a004204cc9512a922562008c3430d4654ac9928095010a0554a3588ad106206240c2892d0e3a191418f828702b200443b394e104790256272951d272620c2042d52b21ba059c3f188ad1062233445c831d0109020e0528083016e0264b1e883f063619e427984a523a247cc332856512da025450c8069142d02de1a180992c7a10c48f686010cf213cc927816f137e27144e481c1138d02be53b8ac302622b1204cd63d09e6040433c84a5249e47448f987650cca159444c889500d22242042c2d5213d020e0c6883f01060cdc4244083831a029442480af010619943519097254e0d0c21891ed0c26040441f831b010a429c8b48880810b0d0c18a8085013202dc4d482cd146102dea888a208133286c1668a2c810b04146f880fd1319020e0828343086247b405786c50b12021413491fb26f61a8c84b860b0c26180441f831b041a23e4a568313140e109c04c8082810b184c08094dd030a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c244d48abe85f301ec406425f85f2097c34f42f9986e4bc460a425f93520c720c1c07b271504a67bf903d069902be0278153068602bc432817a815f013c0578129064e0e7c12f86a70306129433c924f2302582436586c70972113c2b2866512da416451088a7114a292452990ad0a2e01a43f48a5d1f8a1834298952284bf013c0a980af02520e7c193801106860cec12f84e90cf2493c22782f9067e487ca808366867f0c9c19f8a311492294c4c4836305aa3c7a19fc3272b9243547a68f4f07a228a217cc4a52c12165c3ec91fb2c221a4c350866520c210ca12fc74b246a097c5164129815e004409441318dde0f3432f4129abc6283a057c04f02a6004405786a702520cfc190813102a6274433e82ab009e071cb0c82f913950cfe008804f02a602bc09486a7067e04c642484a50cf2493c8e68130867f03dc008804f02a602bc09486a70686165cb0c84ed0cca1b2423e934904b2496c1aa8afc82531a9c4e99137092a42ac8218665100e40842778ae70cae1e8cb0c8a84815f013c0a980110ed6158c05789c10252129c84040af82a61dac0088563009e1894855925b2b22199419f82d70cf247ec057456393a65814566453181721022098c13113a2271c2fb89c4826323543f6885120722b94541813115dd02be05781298252434cac882d5137102be05789c085f33df4403907b100a424c24789d110da21a484f90f50da240e441b866b0cea0be434e87150b56205a280d525140d10ce2cb88a7089e48ba218c21d112d100688594610a610dd61e6837503ce0e321fac3cd0efd0f2624784ef100e41ec2b190a882a7059c0a9432582c2008a176c57925a600020a9c16f02a5052e4f3814a822f1b4408b42d78cf2493a0a9c04f0022060c0a982d705da3df44039043064a1a0c44f43259efa201c82188050f5a123c1a191fb0db20c840a883052432085444f93c9026d0bb60a98a0685af283c0a9c0f724e6054a106d509184d054e200820d16c6054c1768105064a17b4353849501ee40848fd82d724d223fc1e483c507960d8470780db1a650c9607b834306263812106c2ed06860c941068312864b17ac07b90910e0a132c33288d521fe1fcc0518e3685db054c35380f706861a0c9e491fb0a02408409b814f0ebe1fb416b80a70b8a2cec19082ed048a33e216bcc650f462cfa0a9c495068610c416b85eb02a608345f78313224e45a216bc4952c0a2fbc614926911fe27a41d68361184630b42ca84a90865083624a88ff06c2240a0a9c4d701ee4b2c087832505ae19941068757228e0d8482184cb02a60fd2218c3430d064f248fd81372c0a2cc4190913705da09144804401ac0a42ac61986650d4e40848fd86a487630c8433e41838022013c36184dd0c4a060c2478f7d100a201c3d6904320f60ec450690390da220dc3358321060a50c40a887d50daa43d443d821d079a10021d8d25b0307004402786c3030629944d289a30761060e50386d109ba189407b8495215619ac1909137030649a21aac32112f50cfe855866b092a1b4426e8953129e0c8489b926911fe1d6c82187630f5a424c3dc88550f4d013e1aa81750c820cfc218804f06aa0cfc3209195094a587c3bb8ba8886328245cd951715490cfe0278355002219040ba919509aa1294ab788fb0872187c19f8431020a246470b860315422e5ca8b8a0488631bac376951717410cfe8ca834308721354ab7961f067e1cfc2188eed1eae092c1248b1b2c260c443ed4431894a23ec5e38bd1175e10c4507464182de0d561aa8bd91efa201c821866900222f947be88072086123c0278641154a496c8e08a09272a2ea2320d13702ce28221aac8950c821f7c0278011068619fc1aa8f7d0dea047c19e86628deb123c9eb8a9723822e3a1aac34317322a8c3e5832706aa458c4b6944b289a1d6c332950b20322f4c5e094c113d22f2a33fcba127ae2f7a320c7df009e004433f889506860cf47be88112202201c82188050f5a3f1434186e90dea190408f86628c834abca65864112811bd61a1833d1172053c353811f01da1bd245cc343067e2aac7bf8d2a8c830c4436c83210c82053a450c6a72b4d19fe02787df00220d0c44a8bdf067a03243418aa30db219fc9ea86a7023e438244ac1670fbf1f7c44a8a071efa201c821889fa2c627ea3efc0110d86227c92d87df113f013c3418a071efa201440388110f5a410c88086d90642053ca65830301da27b412c95cc912b0044361925b0fbf013c374891f12360ec23edc68303324fec2218e710f5701d493a477780221ddc47d84390db258145278a59131627323cec25926911dde53595e31609190607686408ddb288c52a89e914951bae4e98af115ce127c57b469f98222bfc9788c328cff1f7c23593ab0db2410c3db93d5029e532c12c80ed2b9a2db232bd5e315fd0ef618883bc8b6b135c86543b1a26e49a419086d921561d6c3af90430f5a424c3f687b9060a0ec4181442b95622aca1acc32106b1100634e877e86b3416442187db20610d5619380fd29a90b8e8aa82a0850f10ac348425fab2243544c282e2809f0d640ba804e822f0b54843404f86b2004412f804f095a059c190808f023e3424332818d022e2c0a0c6c6a70db20c841a193d504b253da08bcafd091e4864833824b01da5714541408f811e46643ef8c30811f) (ReplayFast.packedGroup 6 0xac47e439fa7b200421c8c52511e10e368c9801086eb45340084367807e439a1acc80f00210d563598010869b183c30586130202146a19fd159002107560e38e8481c30754070431da0061c12176c49511fd0b96196846a85c710441ec42d985b20bc44e042e1a22e004216ac0112b1e2832166d58f00210a5e1908bea852b0b641728aac851715b424e838c84bf55bc5734245a87e2aa2106d5e113f9080e39f834883970044178866f01ea483c3ae883d239106e633290f8831b0594063861d0abe0292093c12703720b1a05bc07d0b2a121c05b41838672560a0afc3b9029d054e07692aa8263053c819904308d245c2094c61323d9045e2038100811f178c763406986c201a2027d0932289008636887c0802300840ba801080430084505804f002200840b78321052901a61d583ec8023004403486d9064203f40a7875b0f5a0c0c82187b921261c4c1a4846704f245a2008c021011e004463b93d7182502be17182a2811f09cc034c04f011e0aac0348f7d100e410c40290930f5a123c36c832102a20c14181814f0e261c5490c80890b62085410180f10d361c3204cc2030f121e2c3cc87472af6145c054408f80d2013c7be8805212600848cd8baa80d300845ed404f804200445f44021815e05d40348021015e054c0278011011e46640478327068602644b686651a121f2a04cc08f0132137425686d90f0e1a9c08f90c31a12425c2b2866517fa266c076814300be15fc14b8c008133466419384ad01321a9c08b896d22c619f433290430d921ee42cb834905c22d2208bc4dd0c4a303c49d893d20b2215c36888432b92152c332866b0cea216c42e90210d92410c83d87d50fa22ff42b28597029e20dc2d6808b09222cac22c837481330c9c18e92f10cfa30c2047c08f0d4e057c84b8d090cca045c7be9067100e03f42bd80990afe10aa08bc08f1a1219943539097068604a4098811f0f3a045a0afc15f1efa201c82191631efa201c83d9043100a1eb426e8abd06421b641828151106e10c43eb415f956e0ec457e413194fe29d436c832101fa574a094c6a7095a165ca7b86c90cba50ac17c408f8d7e023c094909f05c20b545564129956e443c5634117956e2b7c07e82e109220a2a05bc07d089a56ea047c08f14ee0b3453a408fa402122425696090b2e01ec0ff81fd02860104497810680d302bc0ba80af0042054c0088069031a00440a980af00d200841a1833d023e2a8c3318f7c80d300840a9804f00220d0c19d86bf00d202dc08b808f0d064f248c881370b2a16241cf8367025204c41228f591e9a1164a6a4131a3322cc2094cf7f0ece3f1482187b729320d348cc8b3e822f00840278625025102de03481530042013c0e39205011e0084057812b0da243541ac406982a6004435f8343067602bc010804f00d2023c341899d23221a4c2ca839f022e46442ca9205016d045e5638ac3158a1b642479284816f02dc16a8f22816f29fc53d8a7d083a0ffa034c0210dd2054c00886bf06860cec05784ad009e02dc3f186d1022e2b1c2478f7d210a1efcae890f5100a201c4048665048a1a4c3d6907b0fa24084545883900d23f5448140b7825618940e3859700f602dc0ff83171e6a344c176837f070a3f547994129864e137491a905910ae1b4433a95c921aa253c4a9854b10b62184821907b0faa411c0a78837011616b40ad80fb01e2088c1e685d701760ecc41340b78b2e060a034c48f25b640e487a8ac50cca1a4c23690970d922b0c2b2841d22c900860578153009e00440108175016e047ca8e86a7095a04a409890972c12342486186650cf6159419f848f22d2414c4a28bff01da17fc158814301ba15fc3288c050c1a01a460441318262123c18f8343062a4f5c7be921907723054402880702a21b5c3d68401060a0854347413198f256bc6084129816e1a9c55f8aff01fa123c9dc9052816f05d412f869f091e349c05b812917424bc48b48c2b0cca27a41064129895a111c0948595212e01f49094129868604a43329169174104a60af83910d8902de1a1833b157e30e456640218022013c0a980af095a0d0c0988683279246449028021233e165435f839f0252465426a84370c96438c08080b7039504a61a19205279204dc8cf8355025252643ad90431f8a201c7bf8c332b6a309a094cc2b02522d021cfc5eb22860e46265855c86ab0d0c90293c9026e467c46c88db15fe2b9c5668a850b320b541228af1083a426a098c0af02ea04c214bc3630a2e0e443f487f30fae1d8c1e38150826300440278153015e0d0c1aa839f052e2f7c247811f095a3df4402880710123f1482187d1029e054407680fb01e218140a1805f026226dc4da8b4f18da0c7ca4a90792a464864089808703d21cb423041319efa201c821814f02a203c407d907b100a0aac139831f27a61b5c0984297823e1a9c256859729ee0a5c3a2439f8d7e0e7c7be882506964b8c4028807186e257c4ae8fc50f5a4f4c821907b0dae41e4a9183050122053c3778113022223bc07d958a873f1afc63c8c331efe1d9c83d910b20860d0c81f8d3b10720b5418b819900a50d56057801102a62c2457f8f7d100e41ec85486651a12004436b8f7d100e41ec377904302a220143d6848f0d7e2b3484f921910720b541118a7303322a5219fcc11272231a212fc69f04be)) (q (ReplayFast.packedGroup 6 0x8c08f86af27ca092c1a188ad02c60d3c01c832101331b74a2c860b0c1e4784a32834d056202621a7d1e728d1097e12f824b2896004418f834b0f6e3f140ac846928962c741ab8bd884bf1abc36e8023023e092c1a188ad28b2183c305816304be1e5c1c68b9923c20c449f28347a5160d3212fc24b063e00441c6825f023e092c1a183470f72410c5cc93e528ca4e5c09b94991795068626b842f209e17c43484099834216342a3408b869e092c0cf839f05d22f741258023063e137c08f82ab04e6004436b866d290a27d43fb87b3161a212c42980ed01e203ec04587ad0fe218141828bc1042a16cc04c43f58f6e1eec7e287fd244605621cfc24b05d22f7418f834b0f7241ec1c9d4850021067e0cf82e8869f03141a782e904962f7435780ef049600445cc91dd29050d3e17480110496511c1cf8bef290630c20cfc39f033d0d061258321871a2e62174c24b041a2a8a170c81b00210b661c7885a85ab206458e42c386b2201c2bd801122a22e82159c3b917e9097e1778b1c841b059c011419f84962e9a062c24b17bd008e1a1824b02f6004412f82d9141e394c10682c305b2092c5038a0f0566031c08093df0182031400882e106860c5c19b81250d5e52f43b782c504c6008c06692b5033e2752161c9ed041b0044106825fab260b52106c20d04962122106ca0f05b2394c008824b05d208344e5925d13a1083612f8625141e08340928337031b40acb0a84cf0dca0632106c20d0022092c53294cd145a1a64161425f84be0ba612584c084bf0ba4125834305aa05ec190825f06820ee45d4434186b2204488088090ffa201c2bd9043002212642f6834106220e4c9cb866520221aec514815107aa3d1a1a0c01128ea0d2418d92ed13f630e44fe43219ca6283a174c2d905c2283c16a89bd066e1abc0928a0d0022203c403907b208620143d686d702a21bbc051851285cb1a5c36a83f50fa90b8616a8a0d00224b0c4fd42d9841a0b561258a06841b004440788112202083212fc24b14ce0ee4519424b88fa097c125846d05aa0844174831105c2004412f824b1eba05d4249832713aa0b94b0d819905b10ba612f824b064e004434a817509be0e3443f88830db2204a125c01105c218941aa825f05aa13540ba824b2c2609241cf956f09da1b747c682e9223a516418d85c30c02532ca4d87bd22960c842b68a0086433afc10e863a85d305541a18a27063e15b419c8f5084970044170862506aa097c16a84d502ea124c174831109da1b7485a956f0bca199490f8f8d069e0c8488e945900220b5426a825f05c205d4249834f064255bc188824b20a63cfc0768341033251440fc88f705410ba60ba848885c3097c253846d0022097c16a8175094e0c9c2358493071a0ba450e82e52c360b84188857b04b20bbc057819913c90ba634a834309aa05d422785ed0ca2195430085650e2e20ec35e86b70cca4e5c3818881110a0ba436f85e90b79129e23e84a702ea282412f839f05aa0d0c26a817502aa460423d84dd23c213b426a86dd115a406c307860b10f2117a276c175141d13764158a32894f097c0ba838d2bc627ea23ed5e304bd0b662bd82d888db584c1e6c3270db20b941e690432216054410a830488570cf479c435785de21ca1a7d16b00210c86ab7846c84bf05d412f42d984b202ba12fc38d04be05bc16c834f05aa00441ab82ef05e226e436c93dd06420f3442d82492086442cb098151060a0c440cc95a486af0b8412f434f8642129c4df42d982ea097c0b782d9059a273216cc25f02de1c3c16a84d500220d0c8c0847b08fa1b649ee832105c2216c16c910b0f3a0c0a176d21f05d9097e0ba825e85db51bc381425f80220bb416a84d5085655bc0b7835504be0e341ab80f705e244dc855875f2086199494a87b9216a3ec41a7863e86af0bb421582d509aa55bc1aa825f1f1a05bc1c689bf1f663d14188961304923bca176c42b05aa1354ab7835504be3e340b784e900222b844e680f705e20bb486090ab09e614b41ab838515d61114794442b82de2aaa12fc2d509aa0d0c227816f236a543c0ba847b08fa097c36e88ad203651b4307860b02c610ac8f0845f10d62314460849d81ee13ca22fd46505621c0a215c38d137e10ac176425f85aa05d4227950f08fa11ec0b784d5071a00441a189d3157e097c07b82f12c0a0bb486084f3159a0e0c5e89349238a0a3c6fb43f388864fea16ac3f305aa0cfc0ba8327093910ce249866d08bd0b5621982d502ce2aa216ac43305aa0fca253c01101ee0bc4a5d443387e64fa400843f382ea0fcc219831f093b11ac506428b892615b48db828a88d754f4008443387e605bc55443f382ea11ac2198011092619b482980f101f6137c1d983f310ee21ec504890d0dae0c7ca4287f7161a0924425808b1f8a1eb40ac8305022616ccb0543f38022124c33683b309be521c2278a050fee2c341d683ab0146280c269956107e647e221bc5ef0d0e02cc2f3424b849610da244c38d13f510ce0ba843288db289c3e98a2888d705d41d988a287e702c41f793e707e511867ac83451e6110de177884528c510ce1d98a0e88630414a0044018d0a45021ffc51f13250f66111861881c309dc07043d1a27200421e6d4d300210f1e002882c8773261c00841e580520792018c3d500610ece88380108763) (ReplayFast.packedGroup 6 0x59406380d10c3a157c2aa8bd927e20b52060c0990046011c0038011049650fc55180bb8d5e585419b81252056184ca5e84cf02021aa40b280cd034a0304a214099800e0b340624047800e011c045d1a506b101be333907b05ca1bba023c24b174e00e6b028006805b066418883f28047001c1258b9903962f72003c0ff063e022c1ac8807208604dc0a780ff02a200b40768023000e02ec0e388051f8a3dfc1398811220220243e887fd0f5a00440ac815b0696042c23784710222044c04394670072011ca6582151246249436d4047810e00b447a88f316ae0d3c5ad4039800e008c05d807b01160d64ab28807208608340a780ed01fe20147e281590216519c0ad80b9096e0544051804702c20d0c938803900de0264a36406f811603fc1ac8807208604dc4028151004602ec408910106964664106814f01da12dc3d6834300de53dc12c8301042a2d8209bc08b06b220147e280ff28be001c01180bb00f606640ff8565008e022c1ac88090ffa201c821801109321adc332913f27f501be023808b06b220147e280ff1efe04dc5d740478176071c003808b06b2201c821802306aa0d0c0a7815101da057ca34807b008e0c5c35c806f1a363cfc22c8f4b17f646e47a388e11e8901be07f831f0176022c07f802300f60d644039043029e054401680a3100a3f147bf800704e605640ad8111017249c403794990cbe2f3a037c04701160d64403907b07262d7a023c023017601ec0458359100e410c0a780ed02be51a407f800702c220243fe88050f5a3f1400883550332011c35793f103fe06ec03794250b3a092415385370e4209640ec8ff50d9e0d14181406f80f607fc08f86af27ca4fcc037831b20760994101406f8aca1abc24c815908e21adc33282490e41011e00380bb03320d0c011820d01160d644039043029e03b40af946901fe0544051816106aa0cf45bf804700f64fc4a1281ff0376167429b81d9068a4a3c2304047aa5e066403d806f27e210340ff81bb04ca098c2c685dd0a3608f41038205088e0e5c023415f81160d644028fc501fe3dfc403907b07262eb209bc08b00220d6440280ff064e4fdc05c869501763f147bf880720860834011819f128252640a88ba501461a3205dc0ff0022022c24c83430516058c05d813716ba083a05dc02302c6097c08f80ff01160d644039043100a3f1400884990422525418f8151029e548c177802d01da03c446e88df163e18140af8b17059e02ea0b1c0230516097c08f80ff01160d64403904300220d0c14a81370ede526458c919902c62c9214ac25f000e0a2c8f08023023e0c4414a86af0dba4f941a3871e852b03fc045801116fe0bbcac98b248517022c1ac880720f6004414582ef07262c8a145c08b16fe03fa12fc08b06b220147e280ff1efe004424c82951625092689f936a833f001c011808b06b220243fe88072086004424c8199106a028c0a680ed27f6199435b856500f607fa07fc00701160d64405914b100e410c402909300220834011835527ba0ee40a780ed033e05844588aab154a2a64357825f28d22a7492e8aa905160c6c3928601151a092407f428b841a022c008819f06aa008c1ac83b91532097c92e8aa9154a22c40b0800710224404a6580ff81fe2a1a12fc20d033e2a94045896107a229ca0cfc08b06b22014849801127ba08340cf825f06362aac357925d21fa2aa212fc023000e067c0458359100e410c0a780ed0022201484993dd20f6126410683430726485c1778161116229cc5558aa9013251a41db8038833f022c1dc819e84074fcc2c6834d0e4d067e1068a9882bf0d644028fc502b2044c08888072086057c0a8802d010e573a003c19f01160d644089101100e410c4028fc500460a2c101825f05622e6c4858907063e05440a790792a46532c01680ed0222044c0438729000e51a43a0874d172602a416780be8563097c101828b033e022c1ac8807208620147e28023056246640a8814f2a462e8405180ed017201ec35783c724e251a480d8b97172a53145c942b18406022c1ac880720f60e4c5cf428b8116097c1458b110022126414ac2ef29290a2e12f808b06b220448808f8b0021097e1068a970407022c1ac88070af64544008419f81160d644039043100a3f1410680230686080c7bf828b04be403c8cc814f20f2067c15980ed021601ec0a1847b28d90a2e0458359100a3f141018f7f100e41ec12f839317e5097e045820d0e7e0dd2101c08b06b220448808011041a0a54101419f86b22044880801106ea0d241778b268117022c17483cd0646022c1748341033e0d0c193870f041a0c44215419f867e092c5ee408b8046092c1aa808b033e047c17480c50d5e097c03d93e505620e34145944d173206640ff80ff06ba114c1eb943881ff01ec9f881bb033207fc8f0945106223e1c12192d11d26141407f94690b390a2e12f82b100460e3408f86af27ca01ec125831f29aa03b4a34848706420d048f0816117b20d2c391876d29361ee43dd846f08e2044c051808720861ff43e881a101f603c40e3824b00220a2c4bf898118ca1ccc39494990ef21cdc5ba819100020c440cc8cf08517124c2b6828b0fde24fc4c8898f10810d3e396828b0e7224fa190c31f0022124c1258bd917a62f041a583730ada10643dc87bb07ea410c3e888328563))) (q (q (ReplayFast.packedGroup 6 0xe7728f470c4a000c35980ab1e8a19542a6851f03a64cac2ba8dad103a3fa406987c31a3502ae7728f47000e16541c682ab161602ac68d824b0c923d0c1328d8d047e0f4c12882f5a66236b2132cf431dca3d1c0658dad04a20f0c13240ab8b2a0aac1c68625063e3d243248f4304ae1e4c3ba87c710ce0ec47338fd51e7d000e3128ee51e8e000c7a286550a9a074c05580d91b1a088c06993111b5909f67f3892681573b940018f4503a63d1c28f86550c4a346c1ba947b088e3f5c79f95690155038614f89991c0a3c74783827d025a0abc07082f486eb346c7a3851f1dca0c9e0038e6704420ba6014900c80073b947a3800706ea0e340018d1b049615543248e651e863cfc1e7825105d1092e7a38ee5071a189400386511e9256141254003871a2c2c312804d063e3d2412b87930f1e1dd439d878510ce399c193837f0602019c6c6800304524d9c75a438d8422088c1108d8d26fe399a1bac2ab1dc90d6601b9408815700ac05543579fce1f0a1aac04d2aa10d3e25d91ce869703f4509405b80b6167a1a4c5391fe10d1e8e395d6868b0d1479e83871a290d161c083831a310216a04892101090d061088208867f06148569440866f170c1fb43278aaa14e42d1432183f2157c96e4287850e11e46b7431f9fce52d2180c37f0e765542178c5491a360f0c1f383e91e863cfcab4862b0a46207c7e342efa6260ba60688dac85cf08a48174295873a0a52155c1cf1e39094631a931104a23fbc98741b787860fa44618f3f038e0e0c0db8f450c6e3f1c4a187c9104615e478e8f1b025a4acc70241b78056071c0f88f1d1d06013403387370e723fa43e2836509ee14b40db8f4b05560abc7f08f0685cb0fe430e4045aafa0ffc29485271e8a3cfc7a58045072a480a170c6cd1c090b661ea8f3f05ab0e547eb42958c920a52167c1e71e390b3631b81a885874d140018f728567346c79f95690056148caf692d326850ac60f48f1c828b0f3c0a242978c4e4d020edc1db1e390a562aa81f5105d0a2e10881e484cb3d0c7a38655079e0992144c53d23a50996af78f3e84bf03346d6424581463d1c12183d50489092e0698dac8493401446181b2848b3f5c79f40558aa601540da4049809202fa107c91322790836ab48f44838307045ef4207a6363ad2101ca4d06c629120eccad10b9a2b6a0ebd36f15a101a648280690965072e3368a3e8377001c56b828915a106968cd832b05b102ee01080bb034900860dd8065004107063018bd28043008c01041bb826e00820d2c1a5033f05cc0cf8a06834b02640cfc1790349058e0b185cf0ba231220b1cc5b0ba631120afcc3d06c6311209bc2110625008e108831880430c8c0b18021004604dc0af819f01760c3c5cf419f81ee40c20afc02102be04de5d080210046058c5ef81bb024a42ac0cf813683771f845d741638042008c0458007172203d4062c32d1051008e0dd8173018a2f7c50d8163004629920ddc099018b0314b0981a5061e05dc082887128ee38120d2c1750021057e9d589a6818b0084062815f02ee031408281a5144221c407e832d06a238220d2c02313f5057e0628177141d031607f808b02d6008e33b912122c500860628021004606945cc80c50042008c191812b02bd0696b09819f861e02ee09580ba833b0b7c556402381fe03140108099000e2d54011812b01ea26520c6cbb90c062ed2011c18d000e008c56e819f024a2b62011c18d01ea069417581bb0046049625290b8804704ac08282eb05ce049426a80f5000e2cdc4b989710db2125482981c10cca37f413c875b033a08cc3d6870306061ebc18d80228377001c63084a50d4e12544be41a581ea04ac895418d8116001c8868ba2804306340bc8b99031a05e45ee80c5031a05e401041a381461c020cdc00903361eaa010c02117bd067e34a9128831b02640b7803882d7001c5de41658cde03d4907883d0eae472a0b1c0071476286c4f9815f861e21c20adc007177104de33b867318fd0446560910f15b903160628937140d031606288a281ff001c5c840c582ee001c0b58a9a814b001c5dd4099800e2eda045c007177d011e2e68a368073001c54d401193fe001e125800702560d0c0bd80110116001a011c6b109e90046023824b013200e45d38e53049602640628039174e049419b86af123a0584011800700220bc41a1831717ba1b5c3fa94a517b22f2c07f8797014a0b147f181bb04c6099427581a303ad03fe1788ed0818b008c19140478686008c18980c48047092c003812b068605ec011804706220316008888f000d02ee082806f81ee3812023c023008e394c05d806f058503067198ba08177011c0118e53013101be1668006804702ec0118011048a001a011c047024a02ec037802301820c6c0c6829681830044aed800680df02ec008800700de091205dc3b3000d01be0608047017601ba060c06f008e1abc0088023000e0bc484e831b0ff101be011806f0022001c1788297213901be011835910121ff4403907b20862014008800701820544854907b0dae1bbc2e4862509b2084449a893300de4fd42b2864f0c021954a3d844708762f1c5e8856917ad0306008800706b220243fe880720f62014849869505c215949fa4023818202640118007002250fc1258aa3008e092c0089615066e049481584cf0dca) (ReplayFast.packedGroup 6 0x19142af818702da0d4c9ff871d25ba071429f81ef03b600240098015069a037c0cc814908aa40520edc1ef253e037a0a2c53f253e051428d405b80b641244f741b1800e31620c0d4ff253d00c6272871d006105fe82482c0828b519418e412f9e82345c1c28f3a822f149417440e386ba0d7c08b40cb845624c2055c22b0a66165c49840838ef6056202ec1fd1185016e33d831c80af14ec93040458be6020a019d0492355000e0018f47000e015c0198ee5008a071c0f881ef1e8a346c319805b05ce363411182570f261e4439d8743266236b48d080251dca3d1c11195531cc60dfc122405b9e8e00cc001804503e23d1477286330c9e016c055835280b700cc001804503e23d147a3864f1dca18cc0ad40458006015c48a803300ae000c7a3805b1e920114772862900ba02ae18d816d17b22a940b990df14110176001805700660d4c02d40459e8e3b947a48629000e193c328838d04a61e443ff804507863bfc16a93ee80b7245477280071e8e3d243148bb91e8e3b947a48629000e193c328838d16aa08a46c682530f221ffc02283c305b100ce02b80330b8247c2019c033038e399c7a38ee5044214ac0018f490c52016c7a2864f00ba090c05185490b5618a4110852b000e093c5ec87930f1e1e443ba88210ff61ffc433817d052e1824abe849710e901760018e671e8e14ac772822100663d24314805b0c9e2d6a02dc1c701c63b92019ce671e8e3b9411080570006016c585824300663b9448a8f490c522c7a019cf471dca14ac11089151e9218a4003803280b7399c0ed8ee48067193c328836700663cfa02bcf47199a332400180570c4a016c77286331e8a07c4055405b80ae189475a80071e8e000c733821b1dca08ec31a86330c522d547a18f451e92016c0e3835304a236b45b283332b71016e0ed8b0a80af3ad40038f47000601740e3805703de3b9449c8d1b04a236b40668d8d0112009412b87910e8602a41e980d51e85015e02e81c700b63d1c75a80070006399c10d852b1dca08ec0978b83028a3d2406581ff00ae0d4c89e833106662a448cc8b8a8197001c75a81c71e8e086c29580cb1dc9051612787930f1e1dd43c282c2825f000c7a38eb500ba399c10d8ee50a5626bc0e380e3800e032e0f982e91a35025e3c98775263d017675a80071e8e000c772893900ba4c9c6d688ef012e1e147a2878f0562093a02ecf471d6a3b9449c805d0b5e06040038f49012e3d1428f854901962d1447685d5049e1e4c3c78791104220543fd87ff0aee1b4c7c7957d092e5622065c2b11dc9025e001809700ba333466480aa80bb24e477280971d6a001c7a380030196017411f8ee50c9e19442ad80d91e3a346c7f581e704a236b2065cee51e8e001c02e8fd11e7e3d1c327937f0e563632055c539013701449bd40979e8e3ad40018e6704363b9411d8b0b03ba077c68d960d1e89016e003805b038e24e45aa825104be08fa02dceb5000e3d1c0018ee51272016c02ed3271b5a4d54477405b800e24e45aa823f1e3a001c772800300b62cd40f481e71e8a4d4c68d405b81b6194202ac47700e101462ad935100ba016a001c003038e3d1c74180071dca0a5404b8d8d044601447a2863304fa36b4068826480a33d1c7728d8d0446001c0e380511b5a026c02a81f51a3602ac3108f4880ab3d1c7728d8d0446001c73382432b563f243b98f490f2218a41274051844605fc0038ccb038e0144043824d0f261e3c3ba87310e761d24ad5933d00aa06c405e8e6709fe154408a81f51a363c74012893f055e1ca4097812d01c61d4a04bce831e8e025c0e38e831dca3d1431981451b5a032c0fe4145800e06a204bc0971dca3d1c0e381450c5218d47a48f430b820aac1738ee506ce3cfc003824b1ccd0aae108820a828b051477242959dca001c7a38003038e3ad449c85af052a36340449314852b000c0e3825104bd099600383571a3509161e1824484a33b940038f471d6a24e42d7932884973f4c0be414584be001c0e381451cce07d468d83351d6a09543c98731296a0b9c7a44145800e0884295824f0f261e443ba87310ffe4c740be933d1a363cfc98783c306d503867fc94b481a720047ff409d981a0b7c50d403189a2027431040278dba4b5a001ce830006009c7a2803101a63b947a3863305dd034e7418003004e3d140188ee51e8e034c01b82111272088c0d592311b19034e77281d31e8e18cc0038e6704422c2c121824f0f26032c39889271b5900c677281d31e8e18cc0038d1b0062034c58580ab1e92038411f931305e903860e98b0b009a3d1c31988ed0a3e15340bf803d0452038475a87051e9616bc3c68b4d29d657aa069cee51e8e084449c82231b1a48c49be40319a363d1c28f8ee50c660c9a013ce8300063b947a382ab004e346c0188b1f0c6a18a47a182951e9100c60138d1b1e8e3b941c6800305562c2c7338243006203647a14031871a18d45a2803106fe0e6c0a28f3e806318d459e80cb083a09446d6402780063b941558f47071a001c06980271e8602ac7a4834906fe0e5479f824b1b1a0d5498680308497009c7a18007071a0aac58582291d6a16bc99480cf1b59009e02682ab071a001c31a8b45063e095c7a4879306921cec180837f00ce000401394350ea9034e7a38ee5071a0aac0038e671fa6219a055c629063d)) (q (ReplayFast.packedGroup 6 0x17468d800700063b9400b8625000200240ee81eb1cce3d14461855b0c8a192c6c68f491e8600946d681871d6a130c2d8935526150096461853f0c4a001c025808707fa02fc3a887490fce1e3c12984c3014e02ac212837f0b450026000801700ba00246d693272b02035432940098002005c3128ee51a36001c00180091e92012412a87930f1e1dd439d8749004a3d141599515005e399c01481e52bda07440f7402f84563f42012c04b000614cc3258f4307fa019c05f837f0706021c79f8d8d07d2474a004c04b0c4a001c00186470c8a3d0c7a2838700a2019a000c0011e9200240e380170c4a06a2000c009038e005c3128ee51a36001c00186470c8a3d0c7a283871e3a07fc0c380cd1d6a363426180250112095c3c9879110421f1c39d87430af257a400080a91e363cfc09683c305c100260e380170c4a3b9402e8d1b000e000c6d6802f1e8a00247a4865305660f8c12a87930eea1cec0e18e6700520e44af68d8d03a30dfc14441c387c64792004cdad1dca00bc7a281c70c4a001c00186471e860e1c0048eb5200a3634aa980518e7a1e5412a40099b5a3b94001804b038e1894003808d04aa1e3c3a480bf07f200247db402f838e000c322802f1e91005e772805d1a36005c7a281eb0386014405c93271e9218b45a2816d02e62a044aa89e480a3070c7728d1b002e3d140f5805d000e000c6d680511e9218b415982550a7a1e4c3ba804901960bc41f180de8197083c00140499dca000c75a80492636230c6c640519dca012c0f580070abe245475a808d00a23b9400380030a7e230c45980cb07f207420e1cee51a36005c7a2805d0006081c0e18f4904163d0c1c3862d03d6001c12a8bd90f26208439d9343000214842e5420b81aa081a08bd017030e084408b8e668387070c1a942079dca346c00b8f4503d6001c6d682071e92152431682b304aa1e4c3c788210ff6082c7a1838707fa0bdc9a1420b9dca07ac003862d04aa1e4c3ba80030a7a0f8c105820f8b7644bc2fd828b1ccd082e77280071d6a023499b80db0985081e7728d1b1b5a005c7a2805d0006081c7a18637070e2f0c0aec15d01bd081e2af80030b6e3b940258f4503d6001c30e861b07f20384802833703d3363410881db810e074621e824c81c33b9400380031d6a023405f87490f1e093426181e9036501460d98e671fa6079200bcee51a360b3c02e8ee51a36005c7a480511e8618bc07081a99dca000c0668d8d1f72081a070cee51e923d0c31780030a66156c6d683fd005e2d0c1cc85a080a3014406a8dac80a3005c7a480030a66156c7728007005e16840fd873d0f2a093410880cb07ce230c2fd85bb009100be7728007000607c47338f1d06a60124802900b1b1a3aac783824d04ea00ba024cee5000e3ad40d99334802f156c7728007199a332400185b7002e07c41a983df0c3a070c19983f91b5a083c0e28eb50366023412682fb0091005e2998051002d017602d86251d06346c0038ee503a201740708f4880bb3a0c68d805b1dca076c7a2854d03a218940268007000606a46d6805d0369076e0e88007000619143258f4903be3d0a0c0c0bf019f0fe4228405b83023a0c68d800700063b940e881db00b63d242a794b503be1e0c7a187b504163d14316831f019e147429e95692685082e77281d1009a001c0018533036a033e06780cb8196000a02dce830302076c68d8ee50006016c7a2854d00ba07440268007036b40040da405d84223f240d9805d0985016e77281d1009a001c001853300b6401c7a1837f036e231c033c0032aa2019c6c680291186399a0edcd1b1dca074400380031b5a082c7a2853303b63d24a5a81df0f023fa47a1873d0f1e07ec12685a1042225dc1f380cb8992032c755420b9dca346c0e880070006249c3c08fe90e7a1e3c126824903df084468d8d8d1d56554c7e8956883b7000c2db8dad1dca346c2998e4f200e1554015861d01c612a42db842906ee101c8ed93090742076c1b7942880570dfc0e8800700060e540fd8f3f0e6e1ce439e802b1fd21f143ca933d049a13dc1088365078608b20c0c01d038e346c741800700063b944b781811e86077c7a481b71dca071c0268007000609343c9878f0e621e140da84fb1f723ad49f180cd1b1906de772800304223f248ed81b3036e130a0c0c0d50039016e2db840323ad00766d681c71d06346c00380031dca25bc02d8f4303be3d242db82cd1e8a155430e801d0b3a10a41bb85fb080e084404f824d09363ad200ec0071a363a0c0e38ee503be3d241668f450aaa000c2db81f72aca00740698235036e06020efc62f01c1016e6d68e831dca346c001896f038e001c0ef805b03de3d24a5a87811fd21cf43c7824d042207eca29897707ce200c06941fb86fe0e54af6802b1e7d07be2db85551a5a167202dce831dca05840ef8d1b038e001c001858503ee55940f78f49296a3fa43c7824d0422016c06d80d280b716ec02d41ef838e000c2db801d01a607a61f3818083bf3a0c7728d1b038e000c7a281fb00ba3634069877d225e0f8cab4401d8b7608ac105801d00b7016c47240d3800e3ad426180d2838716dc2af861b06660162097c345025d061e1159016802f4dc400b855b204e14cc2d084a9030e16dc45d933921ae070a0edd0490f35004e2dd822b0a7e0afa004c4e50c8e) (ReplayFast.packedGroup 6 0x24007831702de006a092c179012d045e0049487020212943b24097801e025a044d4af1831007e2b6841f28e23d9200dc4e109aa1b7492694872302022423a847b0036007c80d85bf1c9903d60df94e880d301a4354408ba20612ec00484490946521c080817706a201a439086a9090a162ca2d40898dba13548c0847b203651b4307860b23c2117a014c26123de1a0c1168702801305e4004401da43e216436240098012003c003801d232a00a4625844f089605d421c8c5d1886290c24f8c52805313a40108009003a465406d8175011205bc003800f2c3e0c4419d802916aa03d404580a71b1e075ca4c875b1f8a455c3ac8a248117001c0998a368113007426a956e803b022c274801d0041014600384f3188100760ba8125000e0024007816f022e014452089c3144a28dc51e908d00390146004812502de045c0078051000e00a4a928088822f001c252800f230212e422782d7022e29044e18a25146e28d436891570922190c3b383af0c02048c1b884051471045e00380f7026605140879267117a22fc0558f9505b6045c53c4145800e13cc60b4051800e03e402895248267001c60c926715a1049600484a50d4e1b2c3638291053a049408f880d058e07cc2134125800e27fc0928008822f113c2cb91fb2c0e1f6207ad46f23ca0da4601400982f2002405240e1800e03dc1a540d588220d8caee8e0b0c022164a37864c81a7001c51a80ab23062fda004c007001e13a405d8009061a1354188961301a62f440ba956f1486030c62140d389d202ec00483112c260c34007809709aa55bc0ba800713fe029c07b814b225a05bc05540c386c6012a004c1790011012e07b83dd12090026004800718c644640ba8a42801305e40258008812f001c5d9404b886619b407b911102ea001c0b7804a801305d40038009148100e625080f505d64aaa007c175001d005e08f82c6801f05e4008800f11f611ec0b78179000e005c87e831b2a4a2a6a00bc00702f205bc04b8038801f05e418a88fb094a05bc0bc844509a6003c0618317000e005c56c40c3a232003e47d84a502f2003c0038c5e801f111447d847908ea05bc0bc84d31f3603540698287076a030ca4386171f3e064c066948b07de47e429e800f001a43440a4829281a705e40b788fb094a11147cd831701c202cc09990ab022e03e4338821101a615b420c8f671b2e16940e381991cde3bc498c87730f22001c1264133800e3142069c0d31881045e0038c5a81f3001c56d40e1862e240c7ea843681ab001c0048c6281a750fc63540cf8d7e016a065cc1717ee043c168905c818f043405f402f8cda00ba062c49501ee04ca05fc495226e03dc96240bd800e259a055c007159d02a608280f881370c2cb09409781ee03145df401789be1b5c00b408d97da3dea044cadd03762b02043ca3f039651cc1e593d280d3142c28c86890205005e07b8017029e08dc3ad875f0fae1fb41d592491209019e1c48373147101760c68bbe808f011c520405b80524db4610405195b60cbc60f404d865a2a6a014d35d0051012e19689c2809314bc2184033948200ac56d402fa7761962015c10d24f900a61958ac0802f005c89b4025851e0b1200ec5cd106d005e3af87630fda01a2004d0731779000e0048ee50002346c00380031e8a07ac58a40038012000c299805b1992333404d40098012071c7728d1b000e000c00e8f43002e3d1431b8117002e00747a18ee51e8a18dc00080071a360e1c61e83a306c231540048003068e06c40128c4f082631141f484c316aa463c2fa8c5a804b3d0c7728f450c6e001c1c38c3d018e145445b8ad6802f00240e38003002e07c478e8fb91cce3b940008d1b000e06cca448fd30052000c0be8191032e3cfc1408f4b07d20b8200bc0030a6600747a18009038e3b940008d1b000e3a0c02681df1e9206dc5aa8025002e3ad2012c04d000e000c12681b50f261e3c27b84fb0eea1e1498f93e31cce08d46c6401d81aa002677280011a36001c00180091e8a00747a18637070e057461e401d80123d147728d1b1b5a012c0e38001000e000c00e8f490c5a0acc2a48c5504aa14f41f187930f1e1dd43a487fb01963ad42d8808d0c0e466405e401d803a3b9468d8dad0096071c0038003004a40b484c9005066e0fe40f440258abe000c2db804b038e0b9407040099b5a071c77280011a36001c0048f49004a07c40158f430c5e2ee2015c003005616ec299802f07ce08c42fd402f9cce00a4772804b000e36347558087049a076c3c9879107f21cec3a181fb269a02a2012cee51b5a3d240018d1b0096001c741933f03be153c3c08f43036a1cf43a7821103f6200c0018eb501a602341f381808013346c6d6804b038e000400180091d0607c4012802b200a037a015ce671dca001c75a81b32652093427c8096804b000c7728007004a426480283f91b1a3aac0ed40259cce3b94003948903660d9c1268f3f2bee1e4a004c0030b6e3b9468d8dad0096071c00480e3004a005c10440258aaa000c2db8ee5000e3ad40698025042206cc46b8185028900960da84fb265100267728555000616dc2998d1b0096071c015859d0012062400b88d7045a135c1f383e3006616d40804017800e000c1088231045606d41268d8d1cce13dca7d879280133b940e3800301a603841f380ce8003)))) (q (q (q (ReplayFast.packedGroup 6 0x19c05f8009140e00240638c31169200ac57e40c780122f6400480530616034c2e7824716c60c2c00d91670d8a12a408088d70692031a080c01b06a2560a063c0091dae390416d81e1018e2b1a069c00913e6034c5b640cb8152006c185806701960ccc05294e921ee155426586e501ea18741489167031e11e49938407081e49b44758100819702fc054830b24b6283424780cb13d904065048051141902fe0b680a8801f04340078061017d038692a8b3281ab002456587e3021e0b6c93d40a9801202345db40878d5e15f48a493e480570b6c015406780ce1abc043801b066654bc39086e30dca026c052c3330d5e1b1436582912835026e0b091ea810f021c18b89ff0332026c5de4097808e2eea033c009012e029400d8bdd00ce199400490a910a61fc446a8a0680cf0c2c8fd81030d8a16142c880a90012281c0048ba70012034c06a884b00cd03567e291df1545034e0049255151d02960048bb7012f025c33280a52a92172c4e8923714610296052801b012e199435192cf017a172c50640bd8d9e41b204bc0a50036123c04b91fb0d8a040c2c28591015202f492d8a0d019726f4061c4ef100a201c7e2907b23be53c45d440bd891e13bc40288071f8a410c89b89f123be26ea054c6a3259e029e0b090d0814b025c18b409b8dae1d5440288070f5a410c83d814f02a242a437780ed0146199427e40978616023692d89fe81173df41c78806808f001c00486b3008e2edc00386b3008e49745de402f805e053a044cf812151008e0238022810f00245db4069a46e2ea2028d06b29e1012616e8f2c808f05cc00dc30b003627b492d801b06160c8a00dc04700362832023c01b00a2497450540299f42203a00dc01b24b600a2019c3291e45006e36b8033003601a4456835102da136489b875b0ebe410c7e287d70fda201c48290e9078a021c5768049008e177a043c157179a0fec0248bd4803701a400d8be080d3203c403907b208620143d6830b0c7a1b5c0a8814f0cca1bbc10e80ed04460c1c12c82a71db6555c09693791a15019ea788bd880a3002450340498c2625e492340478a1a01a2019c00922322f6a014c00917b9007e6c08edb04463cba00dd5190ea900260bc8008801f292492a8c248013006c004800f003e00a426a8033232a05bc0ba956f0872011c41f831b000e03fc008953b15ae2b4c24f80aa808f001cb1e8a36806705d40148009003e003c26a956f01de001c08280e102de012424980d3008e0d8c019808d05da37d2019d11d0636448c0194047800e011c5684033800e2abca928a12805f42f409a4029862a007e017801f0622002436e84d5001e00a2017c175005d007e00f80a4805f00bc007801f000e0024019804bac7a27fa019c007188e28fca92849d018e44dc18d8c3f00be1d7c251956f08961fb425d89050e420d84ade402f803e006c0038009001e2eec25286a30f3e00bc1ad816f15ae075c0ec8f62805f0024003801f17760984017816f0b1e160c45f88bd01f2270c44e923d01ee0c6c36b814f12f642ac3ad82590cca54e4837861515a500be003800f02de2b4200fc175092600bc359801b000e0024007803309aa0c44ab796131f1a011c053808b0ba2012c51a841f06c615b4133801f0fba10e43e88066809703dc015952505be0c6c88e8144808f001c51b802b2a4a0b7c0444033805e1acc00d80070012003c09280330cda42ac51e80470de6212c42987610fe2021c0a8403382aa001c520803301ee549416f80510636307cab786af295500be0ba800f000e05bc568801b15ae270c01784d5062255bcb0981d7009500be00380f903b200ba045c007147a057c025402384220c5a00dc17902ea05bc00d802300120124252918109aa0c52024c00717f22b6451f953b215600ac18d852f223a3dea00dc097000e006c5aa80230012012404d91930115026e0038101230612748da8bf68093003c0048023000e006c5aa80970d66012408280e1290e2abc56989c3089e026c8da80d50155026e35980a88093041407080ef000e40ac046804909aa46d42f687030cca487c6fa8363019628d2011c01b0136006c0049487000e003c5aa83110046098408b85650b2a02f44ba896312d60dcc1b1841109221b5c09187cf0711008e0038bbb001e001c00d8b55062200240118175290e001c24981250202290451c866d075a1b5c9e980c28203521c08080072a4a00ac24e911906360bcc4ba8c410d522ce422485e8824b001c6249119146d008e0ba8097000e006c5aa83110012521c2498023148228e40e584db075a1b5c9e880c38eb61fa4425845b0de20f540a84023812e001c00d8b5506220024a43816f01f22b4c32c84db075a4f443f4401b8186001400d8022815304ac34580a88187006c09b408b800e05d4509401b8012521c092801b0186022c2528261022e459c2b2859502ee224420588988117030c099801b061a04940538009290e022c0ba8a5b14da291c36b85d308220f6a061c13300360c340928009290e03dc06190ab093a4bdc332875b23a2022c63594a318cd030e00d800902e20494a4380c3094a098408b91670aca1654460840b1191030e099801b02e2049404580c315c504ce00d830d024a0024359808b026605d40539487141a28041718a048267127488c8bc481170c34045401b8422) (ReplayFast.packedGroup 6 0xc341888b5500520094007830d09b217ac2478f7d100a201c821857b02a2028c87f949307560d843eb845b0db21994a568bbe804b003c186831116aa0094014cf7d100e410ca4c8bb2804b003c186815b001e00947be88051f8a016c8ef88072086053c076830d005212ac03e880d174500a6007830d008e3df44028fc5100e410c0a7805b1776477c40487d1005201644a58c170846013a02cc00f061a0c445aa8047004a3df44028fc5100e410c0a8814f00b62eec26b802900b2139436e924d0146202c8a588090fa2478408f86af27ca018c4ed8bb1009e0c6c81d9535051a18048d08a8d07b253e2027c56d091e013a031c4d7291606841bd8f8880b700a4007830d153501660078029061a4d92027c15908ca11c41c484592081011e83a8025001e0c340a780ed009e43740148f7d008e201456e923f1841013e9ca800e808f003c7be88050d0612b424784d70052136418686d9008e1f5c04883ab101a211c97c8ece8053059c012c00f061a0232007c02500122f740078029004a2faa014c007005200949b14029804a2ef40b48028808f45dc8cd4029805200960128009001e2f7c023804e809b001c60d404782e60094023804f00120c2c026822f13e5011e012804702aa002400780c90a01013e0128062809b0024185816d151d011e004802504220c5c015c16d15450096003800f00562efc003802b232e013c0128ad9009a469a012c047009e465c0158025001e0f24048805b034a4b6c14c8497016e02aa027c167008f001c046802b8056003c18580a902d2011c54a925d171a0f24052805916e1011e0b4830b0dae4664027848d008d013e0b4830b009e02940d28a8a815300ac1a1877080eb01d4687402b842200ac18b40a585360a64362914926f247a204bc211012e200c6a28d1d260100ae0b9802a812f086410f8ca28057496c0078a0f04220c5c0b6925b232e26f2012c009004a2f74015800f001200945ef402b804a00ac031408b800e2b52041cae906c62b7a015c00901060094015808b02e62982045c009045e2be2041c30b005600940048082810f2b1c3ac8a2c81070c8ca78884b27562a8a031c009013100ae004802502da0262012c02502d605cc01280299efa201c821913714190096014815b00c600a40158025009e05a43689199091a2c02031c02902b600ac0149199091e05b4b1389cc809f0d446848291114100a601280290056018c6848665052240e4a8888a11096119c18d804e80c7001c046830b091e0144812921c8053001c015802900c60c2c368919902d212340528a9280c700ac368848d177500a6015808d0616496c3688a0b0052173c4f6402b80560094007806324b60f245354063801e00ac92e8c7a8057001c031802b095a009435386c700d31994aa4402b801e00ac185808a8057003c0154063801e018c92e80511719018e185925d18c100ae92d8a42804b001c012802b010e05b4185817300c6020ca788853218e46643aa89c08057003c04b802b00d22c12015c30b091e00ac02892371529025e007809724b605a4535409782d20c2c007808ba4b601444fc4025801e0094045806301234664560408b80b630849718adc804b003c012408780c62ea2012c02500c6496c0b38a24804b496c0124083a3322a2a023d199152500ae5b880c3159900960b38a4280371a14921400f800e003c0b9801a80471b5c26c813109de544440288071f8a1eb43ea80fb01e2056418295a1012255ec08991608037006c0078097115a2444418401b80122edc5de8097001e008c015801b0046003c35793248037006c08f86af008e009414c831b0115011e08f91e900fa01b49a882c9058e0c6c12c828d017d006e357801b095a0be2011c009176e00ac0118185128e25d403388bc804700ac0118949246e22fa011c0470d46003c25680230056002404186c90cca0a6c06a80530672021c9b081cc810f02f4393408380560ce4015894b01a6011c0078023010e020c06340878d0a48f2041c94b01060a641a4860502164b9454d4083929602a454d86d7010e0a9c30282590216020a054c0cb010e02a206acc1f01f20ca406340d3808e00ac0c140cba91a02fa043c0ed25c6021a063cc1f25c603e205fc6d701520c0c3d890c7208e03ca054cad7159e0e3c211880723c5011e0158047183a48dc56c40678652019a043c1311581008e015833900450166194808a8047008c351800f095a10040e3802b09ca01ec18b8211033207fc0fb956513ae1614a1b93cd0e8a434414e828f0e4e41bc02c86152a0a3fcc7d7894b0b5232a465993291915008e01580470046317c60e8ad916aa0ca40cc8067898a477a015c167001d006e14e916e801f019c054801b005622b4007808706660a4407a400f815200ac0b6830b00ce002405f80cb140e032c00d86a3212e00240638b49001e2bf2065c0cb0036283445680090d46425c95380d320ae1d9418d8479137a53b4500811510be105c20e8a05248e280a069c86b020606e444440cb80361a8c84b80c701aa003c07040c7915a031c82b831b215603dc332897b0d8a0964837904a818f2d8c08140bf81a6496c4f640a58b9e3e847be402b8152006c185806700560ccc05294e921ee235c2aa84cb0dca170c07a861d05220a348b3818f08f24c9c203926d01b60892015c0cb0152)) (q (ReplayFast.packedGroup 6 0x84019d0770225008600c8179004605cc0108c0d14c602ecab68144804305cc00c8179004602ecab682ad063600cc8898021158d00ce5f78a1b013a0422010d113007228b200dcbfd180209a43b340198046006c01080188037006c00c800900462f7200dc019001e239c0b98019001e03bc004801b0d4620fc967831b004600bc55b9525143500be33b90a92b2a212c7e28086803705cc00d816d00320d4400c800f0012008c019401b82da0064007800902aa0d44011810c803305b4011817917ba008c00c817902e6006c0898aa30192281c3ac876720f603d463792c718e5006e011801902f200bc351801b15d22be42e68f4700ae16e200dc02f06a60ccc3518023003205e40b9808f0182006c2dc8088811f0d4c18d81252a762e62037c41f0ae241c200cc17900462f740b9817900de008c00c817902e603240628066803302cc1a98333003206640604019811e006475180f08183218c78e80011dca4d5c060406f822605e40b993ff020a008c0378124811f023c12140c58da203d43b3885b0e2a031457c822f14c1031630081c1085e53cc3738aa280cf299ca92814a80c703143ac402f82ca00bc031817302f2008c0ab8c7515f631dc012d3ab23aa0cb43ad884b0ece442c012406382f200bc0b2817306a60c6c011815900c603ec0ae4063a80e2bf2017c02f004605e45ed402fa7fe05940bc802300ce04040178ac718621b5c04485c90dde212c7e281370eb100be0cc8063005e2bf2031c2df0942018a080c02300ce05e4284886280c70ca40a9806280cf008c0bc8aa3004605940bc8101033205cc516806714c90406011817910c604040b98a2c82e3096413183091d2651120b2c11302ca05e40b988e700462fbc04e8f1c82cb044c0b2817902e6239c011814502e10596089817902e6239c011812502ca460c57e41818be634fa0bec66511a901160228f79064101260e38b69009105de59f8363167503ce28b80f323f90496516812514c905c65368a2f143e420c4e740638652477c03187688187031c061844305760ae415b80351f7505a63188ee082bf4b742ce9453282905262c2950681131b5c0cc800f1b7608ec0518201161a0544332875b01861eb4a11402f805e03cc0444133826603b45d3802f140d04ce05f80c70cca09643d94033838e0844099814917de02740194149829205940a2413395f6233c4658ab715f22b1c33786d7223e096c16986990265021604292d0821b158409b81d4818b0434062876882bb008c5ef40c5a1b203120acca6701f629920abc02314c5055601188628297008c57f414994ca272c5168f8314c5051661787e115f504de5d38329154504d677280011d0607240e98e672aba3d12099c99f109a212c2b3856b08c611a43d087ad04ba0ad418385b30e6904b600880ba824b286c84189ca822f133425e83ef046a0fb2089c0230175032e0118b468183073c7414051a03a3422011c051000a044c0608023022e03bc87b80ca822f46649eb8117182503060b98051000a044c011812d001e09cc0928352804705cc0118113018203bc87b883f06360512060c0230182044a011c17304e6044c02880d5000a008c4569057024b0c6c24792e3026d008e0288113000a09cc069831b091e4b8c8cc90df14e222a44558022822705cc09240cb9efa20147e291df27ae4a44aa48bf280a305cc0288133002205240658f7d100a4f5c7e2811320ee26cc86f88b482274f5c274925b098e2882065c105002204d4065811320ee052c07b8b29033a37fa0a5c9b1137d0526077883f21ee0c6c0928145a1be4b8c9eb8a10822700444e88e331579032e247801124b62c3c4df4051826601440b9800f1efa20147e280cb23be4ffc5d440cb8022496c4e6405182e60142024c56f009101460a28f7d100a3f148ef813300a20ab418d90df29d9014692d81131efa201c82188050f5a41ec506848f24ba014406589f6828b044c099814524b641dc0078011139e270427480011e3a0b744dc807f138a03742118f42828b00440a2925b13a10516008925b24ba273a089c13302e6003c139848f022604947be88051f8a477c1a9813786360ccc86f88871116008c51841138d46003c8f791910d0641dc8ce855524c6044c25485a100ea00b209ac01127ae2aea099c173024a496c8cc8a0e825b466492d8a6f24ba29c2092cf7d100e410c008884e818346649eb80c11445032e00780cb2439048e07e91fc816b003c05a401182ce004208bd25d18290456308860d03c5004692d801082271b748f78707218a1b12008c16d0021042e6cc8d810d6a3672081cf1b1e39040616e8f1c8197032c85440fb8dae46c442d80f5a086442c83d8024819703d433280ed04b2032a07cc1510dae1bbc05185a681eb054436b86ef03460c1a079c66501da031a02ec62500b900a6111802881e3003c9f54021801e0082070c00f2859035600782bc81a7003c1a940cb801e0a92063c00f0551030e00782a2817f003c15040bd801e0c6205bc00f062502be00783148157003c45740a9801242d2052c00f199902561088d90812309cc142408d801e1c62031c00f0f49016e00780ae80b3115c04a404f85223582023c483157100a643e83d8804b1b4400795a1207220dc18282590cca17241008710801f0024012800f061a0262012c007001e) (ReplayFast.packedGroup 6 0x366a00fc00f02ee007c00786fd02ca150ca86800b030e04e404a404d82da037a018c6dd0301005e00a80170cca061c00480fd0062123c0459035009900c68b48186802f12b4021800f002a047c02a80af0cf61bfc37b90c3023e1a9c256800f0062005c0a14031823e00d4007801500a201b404f93510592120419e80310a21005ea15847726a2005a02ac29f06b2050a028c0d701ed010e01a800f001200540bd84ad00aa1a9c08f82f9008602acaac8de90082014407b93490c4254ca021c015001205ec256805505f2029c2cd80430b2e1a9c01a808f0b36047c35384ad001e012405780510cf61bfc9a481270596026a047c00902f6047c24584b5097e138c0478cd301b603a2053c015001205ec8618055802a02bc00a800902f6061403d84ad006a003c02486ff0dee1a04aaa8339129601540a480d324ea07146688ccf022607f4360859b014e3eac26887eb077e016419240a7801e061c1658f0b19223822041d321108d00d600a803500c202ba03ac965030d00ee003934a806b0224092801501de04a40c481870dfa380c007803b2856143c85886ab00ea04fc08f895b01ce020c6f48107006a12bc0538b7b078245fc0b380e4814f514c053413f827e380a0c4c1870dfa380c0078104814f07fc00d408f8012001c047409b89ca16442ab809b014e509c1be418780ce003c07f4037806e000a0adc5812879038e831901080a30144858408582b6008c071404584220112010c085004106160cd8020822f045c01040b5816a008200ac0150041060e1089376804f009c01040e181c200820c0c4b1004105fe96b802081270844049417d842225da0bbc2111b6d05c610893808273084409c408d811a00820b6c211202d0596108865a82c308448ed415f8e1600820aec21110050566108937882af08449bf415584223f220a9c2112609052e10892b2828b4ae40104137842240ba09ac2111f9504ce10883a88183030401041298bc20082092c2330041045610881ae8227089c010410f840a0082086c1990041042610881aa820317bc01040fb842217f207cc243004103de11e802081eb08e401040f1842217e205ec211017902de10880b681df17d401040b381660082071c17917b10116446804481ab058408a40d382c205fa065c161067d011e0b0804681930584ad640c582c24122061c161220903060b08f86813b058428d408f93b630ec626841918a9022602980ae810f3dd401d4083998632841418cd480ff12b43644075a2de0412014c07500fe09dc0148dca80ff0bfc6a7407587c2085c10e82771ab901be239807504ee01ba03acecd1aea085474e406f87c2374a033c01500ca02f2031c0fd10dd01862f680208093001c024891080af08eca8180208093015c032804880af0124029c0150179012600a8021031206140d94045a5fa069c01e802a807300544014033802a1324010402fa7920082016c0ef025100ae37c823f0041009612082fd00430c8c003802316a9007620d84211791006e0038b148033004404c401580460054002817917ba008c00c800f02f2005400d87a90f9a00840698173250e0c6c44d801d00ce003c015802501063cfa015c2031e7d008600a800502f20064011801b0f521f340648173004200ac07d802515f500ae0bc8019001e2bfc63b87591e3a1d9c179904320f603e45a5402182b2298a00dc015003200840b6800f004605e4002801b018100860b6802302f2008400c8bdb026e04ac007850900a6066409940218046067a00dc015003206642cb938b06424d3a00cc02300321ea405d4019804605e45cc8023002a05e40028bdd02da05cc0118179026e00ba00ac019061e00541a981730042006c3418199005a030c03a401b8032008c00d90770175006e01080230176006400a8173061e0d4c18d816d02f2008c23f86a304e20074015801b156e2b1c5748adf05a2043c7ca401b81ee54ec00d87588057041450d820301fa3802010c019061e00541a9831b02da05cc0bc8023004200cc0ca919f0952281c015875900c61d9c2bd890502ee01845e04033803200cc010c01900420112015caf914fe2ba40378ade804300640b6817900460c3c356802b004204d453f402b802a1a8c00c91ef27c246440c0919c804300641878353063605cc0bc8023004254eca678b2b05b62fba010c13513c500560bc802317b601240b98019061e00541989077004205e401180c9007200ac00c830f066205e401189cb119a234436c91b310b6442c2bd805702fa0ef2015c02b0071015e0cc945102e100e600a801920ee00e2024c17300320c3c00a833120ee05e40118039009229848968af88093008c00c8179061e0054198817320ee00e402489e3225a29fa024c019061e00541988179004641dc06481730ade00ac4e584a105e646a2015c179004605cc024401582f2008c0b9802b185e298c00a8c7723360cac43090470eb205b457d4015804600640bc8a63185e55b400a8afb026e4dcc0654045861e07b41a9402b804605e4022817317be00ac024d12d140d01160b9801902f2008c187956d026e0054024805715f10056010801901aa1b741878199002a49d406e80d101ae01fc0718dbb008a057a00ac0151ce203c2024d56d00922b1c5168969166101260248b1c80af29844b48b44807305e40ae40218032))) (q (q (ReplayFast.packedGroup 6 0x4814461403389560162017c0d90ca100960fc80c8803f001c0174019800e0172001c11b00320dbc0014009874a0162001c0330012000a00ec01d00a1002601980190236011407f80090a66009407d801f07d6013cab78058804b011401980190236014c0be90050049014e07f9195003200cc09380092ade514a022c11b01b6046c00c88c30066021400480530b0e155402c80750089014e00480330032014c25184a528a5014e00c803311f6543c07d404f808a015c03b80890706084c07840338032046c0298059089a04bc00a4019809e046c07f80330156021405d812d016255fc07f80ab00320162055c03301fe013c0018f9b0946543c055403381fe046c09680330032005402c812f80124aec0ab412d823604a600a8eff008103fe06d811a811303fc1c180888237046c007412789aa000a08dc113009a046c0018445225e025a08dc1270252113408d8059002a3f5c029412981be055432941278a6616ec0b680df0c963eb4222800280eb010c317807482370f8c325843f0236016204ec0c31a42079c04e403b80761074033405380a6046a004c3a30011041e2268058820b022ca0e808e81d30ddc02c40a7901a03b4aef4039807202a429d90fd014e44ea01dc007013d002600480588003000401d40ab800202aa06ac00102d50176000805c813f00045d9409180022eda043c00113fd01c60008a9a80df00045df4057812a03a4109808680ab057403040338066176c1f48341022500ce007803300ae0f9409b865080670f940388650805f00045da40218206032a006c061006a00bc045800d13560d62006c061005e012402a8021001a165c04f803300dd003603080350d0200bc011808b053e06b4006809080fb01f402c40d387460162040c08100b1032e00380628193073400d4065821a07fa031c0011775016600380011761015621d806101aa194200dc0010035014e3258018808b030c04a838301f100b600080628033041c00c83830085008602480d30d461394011802d0bb2183c305909723e61b1c2cb80c90c8a0194029810512ca011401040538d8e019402c805312ca4bec04540538d8e0154065940900a64e1c06f4125800205ea069c023095a041407e80d281eb00045d1409980022ef2033c0010131005603c8067002a03d2090c157001d047e0ae81128013002409740bb801202ea019c009006500de0048036815f0024057411b8012083208cc009028901160048044822b00240af40218012008206ac00901a9040e0048102804f0024013411380121322048c009012100ae004802a80ef002403b408b8012022a047c009011d04460048d88821f00246c2410780123cfa07fc0091d5903e60048edc81ef002438440f58012399a078c0091cbd03a60048cf080af002402b40e78012331a072c0091989034e0048e04819f002464040c580123b82061c0091dbd02f60048d16816f002467d409d80123c5a04ac0091a0902260048eae810f002468040178446013a00ac221009d00060048001002a24e40b88016804b00240d9800901de02cc01240038012000a03cc0090ab101d60048f4880e3002400b82e71271019e0048ee480cb14d404a405197a610545e5404f80123d1a023c0091e39010e0048f428083002449c403580121c1200cc0091a35003e00b8009806a00540048019006a00540078035002a002404c80411f4e061a020c035002a014201ac067016d003e007800902f500ce019802a803f16ec078401780823b92007c17302ce003c05b8016801f007c68484ad001e061c8b786c522921a8401a871b010d00d60c3800f02865574135827a803f12b40c38065003e1b148a4814303ea380a00fc08900ca05cc00f80b70086139c01a8079010201c405e84ad001e012437f80c50dee1a0433d804f02420c940a383bf021e171c03a804700a5013e256800f04d609bc02786a70776016200fc065095a061c00791e9101a046c08c804304da007c4b240658186022435180650d4e03b4003809c8187022425686c700ca02dc0b38016817702ec31a816881773d043198ede813b003c05d812d030e033c098811080ab12b408d805480c700445db4051800e061c00480c28083351402080511b1a003c0c3801f1b3a018c08a85072a86034a020c223042a3d1c7618187003e3dc4072804111a60272072c2231e8e003c00f8f71030e085476181150a0e550c78782791e5d018e0c3804111a6018a069cd8104f235da061d3d718ad02f62568148815f05fc077834e8157001c0b140a78b6e030a04ecf0f04fe3852029d55d0d9500e60048038809705e40254037806e0272025c175000e012a01cc4d5280900de2e085b700ad00ce2e0864e800b192c8974001814e000401c803300a605e400a8065000a023c29f8037022900ce0008039001e00ca053c001007200ca000c0d700ce05e400040a181420c92005c139001654b2011c0231732001c0bc8b90813f01848b64023804603fa04ed1f100ad026e209857306c6126496f40958316197404e408f899203d2045cd4101f101be0ad8622805303bc1f8401f817a007c0b2800b001e05dc0c3814b0dfa04d4aa0806e803f022c2e4801f001e05dc0c3814b0a8604d4014408b82ca002c397801f001e05dc0a58187011e088c045408f82a6061a045cd7704ee34e2028cd5b042e) (ReplayFast.packedGroup 5 0x6c2bd8011010e017c01b806700460026256848f01fa048c833845d002e19941b0807f090a0022033c007001a006c01b805f012213c4403857b021a03cc00b8064806f017c0038091001a006c27888070af6410c02480631f4e00dc0114059821a203408e8142806f053c0a8949901da028c032810d01c2023405f80f3011619740108040801b001c048802d09e220243fe8807208620147e280710022021c006805f029e03b401b8085091e015c031806701ea1f9402c80c280cf2034019809d013610ec00f4037800e024401680710022021c31288072086053c07681c70af620147e283c3000e458c011805700c635ec2b780f5101a00cc28b80f3006e19948f2889280af001c02b8047a3be03d2006c0070022021c02381c701ce02f4072813b028223a40064047800e02440238085020e10ec00f83630715011e003809109e2201c821814f01da20243e8848f01fa008c4ab80a5038e001c0088087006601f4067880d037a025405b81cf008d0046033801102560492030c083019500a600280b30051017600a906680b3103caa588090ffa47dc6bd81070109015e256880c80870014059804280ab04040424045a0ce014433283610089014e01a806b006101462479172809f00140574029800a00a2026c005023101160028114808700f448b4041800a030201ec00501dd00ee1bf836c806f0dfc2d24035874e0162018c3a100b100be2208058805710d402c40278b2a0162010c58700b100762c9805880330de402c40178b36016200ac6650cda03540028030801f0014013400d9de23cac0e78e86801700640424005800a035c0014005823e003c0208005025202b409980f6800b002c26b801523ca00140068021003a01640158381021e005c07c402b818a005c088401d89ae0014005800d000612e426a80d1081e46bc00e86550109008600584d70251003626b800509aa003401d8058801b005400584d723ca001420784d50972008495d8085003a48448d781550019008600a81210017005437d84d7000a0084089912f0016032c0158113081e0132010c0150a7e1bec26b800509aa12e401e80930042002c0658003005705640814021881e02140b084090039001600280210146003a010c0050146135c37d8003012e14fc0ac8113030644bc8fd8020800b001400180d90085001626b8d97001e044c04b86fb000a44bc005810b01950036066802a80170114006800b006a00bc2cb94e4805f00343419441003612bc01b802e808b002c01a8683002a05dc007400b806a1a0c0308045002a002c089404580c2011403c4035806a018400a80450226015401a4045a53e)) (q (ReplayFast.packedGroup 4 0x1c048802d001e01c2002c007012200b40388011010e002404f800b000a0034007d19900dd00360038091091e0264587802300063df440487fd0012027c0088087001a018c02e80a701da03d402c91f7003500360038091091e48740088007010e00b40488f7d100a3f1403880ed00ad00160038091005a00440438009013e123c038800501660114076880d01ea4704007806e801700bc0038071002e3df4405914b000602cc00680d300620fc43708565090a03a400c85c9020222cc04286390016037c39380b90636428a006c0071efa20147e2807106c2003200bc01f0066005a00fc40f091e001c2118417010a007c1da80430132000c58780b30202008c216808b016a00762a2803a802f00741b08016803b103c01880e90006007c059841b00aa0fc200bcf7d100a3f14003800d80a203b4406804680130044003808701220f0c004840f08421074209807d010a00cc00f80e9006200d41b0802700c6014c8f2918f007e013406a4009800e0244278880720865264006801b1016452c2bd83c30022021c024848f002e0024011810d00b603cc01980811a420164076814d08ba028c032810700560f540fb808b011e159400e8021010a402c31c8105008219840054009a2a2048c065807d0011005e003809109e2201c8219499001a) (q (ReplayFast.packedGroup 3 0x140038071000602a433288d50fd23f143ac831b009200e2002c16f0007001c048802d00e2000c7be88051f8a001c02340038006035c00580070122002404f80030022021c002802300fa01ec0368073001a01cc036807b0092037409e80d107e2003c00a8109022e004c07580a0802b01a4063400f8a0614cc29f9359004900361b0803b25f2463c2a080608017001c004809f0006004404380d5007a002c06e807d00e600a400e808a8017001c04894e31ef900167be8807208603f44d4814d01aa028c0224003800e0244004809f0022021c00284ad00c6002c00a80e306c2003400180b2801b497402780d48017) (ReplayFast.packedGroup 1 0xc0ba80010196001c0438009000605d40008007010e001403880cb225a01ba000c00302ea0014003804b00e2021c00095248013002488c80d48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29638 : (runProg 6 (evenMask 217) (s29638,get4 s29638 0) p29638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h42 h64 h72 h78 h80 h87 h88 h92 h93 h106 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have good : Claims4 f s29638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R (R Z4970 u23 23) u87 87),Z1042,Z1042⟩,⟨Z2018,Z5627,Z2018,Z2018⟩,⟨Z2787,(R Z7258 u30 30),Z2787,Z2787⟩⟩,⟨⟨Z187,Z4070,Z187,Z187⟩,⟨Z1321,Z5204,Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R Z5994 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2983,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z506 u78 78),Z4350,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5307,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u49 Z2505 49),(R Z6809 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3204,(R Z7695 u92 92),Z3204,Z3204⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4603,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,Z5491,Z1849,Z1849⟩,⟨Z2661,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2661,Z2661⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨Z2063,Z5671,Z2063,Z2063⟩,⟨(R Z2838 u87 87),(R (R Z7410 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z244,Z4108,Z244,Z244⟩,⟨(R Z1354 u92 92),(R (R Z5228 u23 23) u87 87),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3028 107),(R (R Z7588 u30 30) u92 92),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4404 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1576 29),(R (R Z5337 u23 23) u87 87),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2524 49),(R (R Z6873 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),(R Z7744 u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z924,Z4700,Z924,Z924⟩,⟨Z1885,(R (R Z5520 u23 23) u87 87),Z1885,Z1885⟩,⟨Z2677,(R Z7070 u88 88),Z2677,Z2677⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1146,Z5019,Z1146,Z1146⟩,⟨(R u72 Z2088 72),Z5759,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2865 u64 64),(R Z7430 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z328 72),Z4218,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1407 u92 92),Z5248,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3080,Z7628,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z609 80),Z4460,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5396,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2556 113),(R Z6937 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R Z7782 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R Z985 u87 87),Z4925,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1939,(R (R Z5554 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z7207,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3619⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1278,Z5047,Z1278,Z1278⟩,⟨(R (R u42 (R Z2180 u41 41) 42) u46 46),Z5787,(R (R u42 (R Z2180 u41 41) 42) u46 46),(R (R u42 (R Z2180 u41 41) 42) u46 46)⟩,⟨(R u113 Z2937 113),(R Z7455 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4260 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1424,Z5281,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6734,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3139 109),(R (R Z7655 u30 30) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4512,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1731,(R (R Z5430 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R (R Z6973 u30 30) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R (R Z7826 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨Z1003,Z4945,Z1003,Z1003⟩,⟨Z1979,(R (R Z5581 u23 23) u87 87),Z1979,Z1979⟩,⟨Z2769,(R Z7234 u88 88),Z2769,Z2769⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4975 u23 23) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2046,Z5637,Z2046,Z2046⟩,⟨(R Z2810 u23 23),(R (R Z7271 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z200 1),Z4074,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1328 u30 30),Z5209,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6068 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2993 u106 106),(R Z7567 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z4370 u23 23) u87 87),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5312,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u113 Z2509 113),(R Z6824 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u128 128),Z7708,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4616,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1858,Z5503,Z1858,Z1858⟩,⟨Z2665,(R Z7004 u30 30),Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z4994,Z1127,Z1127⟩,⟨Z2076,Z5682,Z2076,Z2076⟩,⟨Z2844,(R Z7414 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R Z270 u8 8),Z4117,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1359 u92 92),(R (R Z5233 u23 23) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2276 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3037 107),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z559,(R (R Z4409 u23 23) u87 87),Z559,Z559⟩,⟨(R u29 Z1584 29),Z5342,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2528 49),(R Z6905 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,(R Z7754 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z931,Z4708,Z931,Z931⟩,⟨Z1889,(R (R Z5528 u23 23) u87 87),Z1889,Z1889⟩,⟨Z2681,(R Z7134 u92 92),Z2681,Z2681⟩,Z3583⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1216,Z5027,Z1216,Z1216⟩,⟨Z2092,Z5766,Z2092,Z2092⟩,⟨Z2872,(R Z7435 u30 30),Z2872,Z2872⟩⟩,⟨⟨(R Z352 u87 87),Z4226,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1411 u92 92),Z5255,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3102 u92 92),(R (R Z7634 u30 30) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4476,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5410,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6947 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z990,Z4930,Z990,Z990⟩,⟨Z1949,(R (R Z5559 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2734,(R (R Z7214 u64 64) u128 128),Z2734,Z2734⟩,Z3639⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4053,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1301 u93 93),Z5052,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2214 43),Z5810,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2950,Z7464,Z2950,Z2950⟩⟩,⟨⟨(R u65 Z449 65),Z4295,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1428,Z5287,Z1428,Z1428⟩,⟨Z2435,(R Z6754 u92 92),Z2435,Z2435⟩,⟨Z3158,(R Z7663 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z809 80),Z4560,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1779 u106 106),Z5440,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2634,(R Z6978 u88 88),Z2634,Z2634⟩,⟨Z3463,Z7838,Z3463,Z3463⟩⟩,⟨⟨Z1007,Z4950,Z1007,Z1007⟩,⟨Z1988,(R (R Z5585 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2773,(R Z7239 u30 30),Z2773,Z2773⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z4979,Z1095,Z1095⟩,⟨Z2050,Z5646,Z2050,Z2050⟩,⟨Z2819,(R (R Z7286 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u1 Z213 1),Z4086,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1340,Z5218,Z1340,Z1340⟩,⟨(R u43 (R u42 Z2244 42) 43),(R (R Z6232 u64 64) u128 128),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨(R Z2998 u106 106),(R Z7574 u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4382 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1563,(R (R Z5327 u23 23) u87 87),Z1563,Z1563⟩,⟨(R u113 Z2513 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3232 u64 64),(R (R Z7732 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z904,Z4631,Z904,Z904⟩,⟨Z1863,(R (R Z5511 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2669,Z7012,Z2669,Z2669⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z5000,Z1131,Z1131⟩,⟨Z2080,Z5700,Z2080,Z2080⟩,⟨Z2852,(R (R Z7422 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4198 u23 23) u87 87),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1382,Z5238,Z1382,Z1382⟩,⟨(R u45 Z2309 45),(R (R Z6460 u30 30) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R Z7601 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4416 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6909,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3322,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R Z957 u23 23),Z4724,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u45 Z1905 45),(R (R Z5542 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2694 49),(R Z7190 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u23 23),Z5033,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2096,Z5772,Z2096,Z2096⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7443 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4236,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1416,Z5269,Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7643 u30 30) u88 88) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),Z4494,(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1654 80),(R (R Z5418 u23 23) u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2590 49),(R Z6961 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3390,(R (R Z7811 u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨Z995,Z4935,Z995,Z995⟩,⟨Z1956,(R (R Z5565 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2750,Z7219,Z2750,Z2750⟩,Z3654⟩⟩,⟨⟨⟨Z175,Z4060,Z175,Z175⟩,⟨(R Z1306 u93 93),Z5056,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2224 43),Z5851,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u42 Z2960 42),Z7484,(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4308,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1432,Z5291,Z1432,Z1432⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6784 u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7677 u64 64) u88 88) u128 128),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u80 Z813 80),Z4578,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1784,Z5453,Z1784,Z1784⟩,⟨Z2647,(R Z6983 u30 30),Z2647,Z2647⟩,⟨Z3488,(R (R Z7851 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1019,Z4954,Z1019,Z1019⟩,⟨Z1992,Z5595,Z1992,Z1992⟩,⟨Z2777,(R (R Z7248 u30 30) u92 92),Z2777,Z2777⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z4984,Z1101,Z1101⟩,⟨Z2055,Z5664,Z2055,Z2055⟩,⟨Z2834,(R (R Z7292 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z227 65),Z4094,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1350,(R (R Z5223 u23 23) u87 87),Z1350,Z1350⟩,⟨(R u43 Z2248 43),Z6318,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3009 43),(R Z7579 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4396 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5332 u23 23) u87 87),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2519 113),(R Z6851 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,(R (R Z7737 u30 30) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨Z1877,(R (R Z5516 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2673,(R (R Z7030 u64 64) u128 128),Z2673,Z2673⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u88 88),Z5014,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u72 Z2084 72),Z5754,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R Z2861 u64 64),(R Z7426 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨Z1398,Z5243,Z1398,Z1398⟩,⟨(R u109 Z2315 109),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3074 u64 64),Z7610,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4432,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1619 u87 87) u93 93),Z5380,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z970,Z4921,Z970,Z970⟩,⟨(R u109 Z1925 109),(R (R Z5547 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),Z7198,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5038,Z1254,Z1254⟩,⟨(R u42 Z2175 42),Z5783,(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨(R u49 Z2908 49),(R Z7449 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4250,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1420,Z5274,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6717,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7650 u88 88) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4506,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5426 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),Z6969,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3434,(R (R Z7817 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z999,Z4940,Z999,Z999⟩,⟨(R Z1965 u46 46),(R (R Z5577 u23 23) u87 87),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2762,(R (R Z7228 u88 88) u92 92),Z2762,Z2762⟩,Z3671⟩⟩,⟨⟨⟨Z181,(R (R Z4066 u23 23) u87 87),Z181,Z181⟩,⟨Z1311,Z5198,Z1311,Z1311⟩,⟨(R u107 Z2228 107),Z5868,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2968,(R (R Z7502 u88 88) u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u42 Z475 42),Z4318,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1437,Z5303,Z1437,Z1437⟩,⟨(R u49 Z2491 49),(R Z6796 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3193,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4588,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u107 Z1818 107),Z5478,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,(R (R Z6992 u30 30) u92 92),Z2653,Z2653⟩,Z3495⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4965,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1996,Z5614,Z1996,Z1996⟩,⟨Z2782,(R Z7253 u92 92),Z2782,Z2782⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1065 u23 23),(R (R Z4971 u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2032,Z5628,Z2032,Z2032⟩,⟨Z2795,(R Z7263 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z191,Z4071,Z191,Z191⟩,⟨Z1322,Z5206,Z1322,Z1322⟩,⟨(R u107 Z2236 107),Z6036,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2985,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4352,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5308,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u113 Z2506 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3205 u128 128),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4604,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,Z5499,Z1850,Z1850⟩,⟨Z2662,(R Z7001 u30 30),Z2662,Z2662⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,Z4990,Z1111,Z1111⟩,⟨Z2066,Z5675,Z2066,Z2066⟩,⟨(R Z2839 u87 87),(R Z7411 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z247,Z4112,Z247,Z247⟩,⟨(R Z1355 u92 92),(R (R Z5230 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2273 107),(R Z6412 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3031 107),(R Z7589 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4405 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1578,(R (R Z5338 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u49 Z2525 49),Z6884,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7747 u64 64) u92 92) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,Z4701,Z926,Z926⟩,⟨Z1886,(R (R Z5522 u23 23) u87 87),Z1886,Z1886⟩,⟨Z2678,(R Z7083 u88 88),Z2678,Z2678⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1147 u88 88),Z5020,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2089,Z5760,Z2089,Z2089⟩,⟨(R Z2866 u64 64),(R Z7432 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z330 72),Z4220,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1408 u92 92),Z5249,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u128 128),(R (R Z7629 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4464,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1625,Z5399,Z1625,Z1625⟩,⟨(R u113 Z2557 113),Z6938,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z986,Z4927,Z986,Z986⟩,⟨Z1943,(R (R Z5555 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z7208,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1283,Z5048,Z1283,Z1283⟩,⟨(R u43 Z2211 43),Z5788,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2942,(R Z7457 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R (R Z429 u13 13) u41 41),Z4262,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨Z1425,Z5282,Z1425,Z1425⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7656 u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4554,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u42 Z1742 42),Z5431,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨(R u113 Z2617 113),(R Z6974 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R (R Z7829 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨Z1004,Z4947,Z1004,Z1004⟩,⟨Z1981,(R (R Z5582 u23 23) u87 87),Z1981,Z1981⟩,⟨Z2770,(R Z7236 u88 88),Z2770,Z2770⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u87 87),(R (R Z4976 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,Z5643,Z2047,Z2047⟩,⟨Z2815,Z7272,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z201 1),Z4075,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1330 u30 30),Z5210,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2241 107),Z6138,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2995 u106 106),(R (R Z7568 u88 88) u92 92),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z512,(R (R Z4371 u23 23) u87 87),Z512,Z512⟩,⟨Z1556,(R (R Z5313 u23 23) u87 87),Z1556,Z1556⟩,⟨(R u113 Z2510 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,(R (R Z7711 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4620,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1859,Z5505,Z1859,Z1859⟩,⟨Z2666,(R Z7005 u30 30),Z2666,Z2666⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,Z4995,Z1128,Z1128⟩,⟨Z2077,Z5686,Z2077,Z2077⟩,⟨Z2846,Z7415,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z276 72),Z4119,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1360,(R (R Z5234 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 Z2277 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3041 107),(R Z7597 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z565,(R (R Z4411 u23 23) u87 87),Z565,Z565⟩,⟨(R u29 Z1585 29),Z5347,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u49 Z2529 49),Z6906,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3318,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z932,Z4712,Z932,Z932⟩,⟨Z1890,(R (R Z5529 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1219,Z5028,Z1219,Z1219⟩,⟨(R u72 Z2093 72),Z5767,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2878,Z7436,Z2878,Z2878⟩⟩,⟨⟨(R u72 Z380 72),Z4233,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7635 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4480,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5411,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6949 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z991,Z4932,Z991,Z991⟩,⟨Z1950,(R (R Z5561 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2736,(R Z7215 u88 88),Z2736,Z2736⟩,Z3641⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4054,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1302 u93 93),Z5053,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2221 43),Z5814,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u42 Z2952 42),(R (R Z7467 u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨Z455,Z4296,Z455,Z455⟩,⟨Z1429,Z5288,Z1429,Z1429⟩,⟨(R (R Z2456 u46 46) u64 64),Z6761,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7665 u88 88),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u80 Z810 80),Z4562,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1780,Z5442,Z1780,Z1780⟩,⟨Z2639,(R Z6980 u88 88),Z2639,Z2639⟩,⟨Z3464,(R (R Z7839 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨Z1008,Z4951,Z1008,Z1008⟩,⟨Z1989,(R (R Z5586 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2774,Z7240,Z2774,Z2774⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,Z4981,Z1096,Z1096⟩,⟨Z2051,Z5651,Z2051,Z2051⟩,⟨Z2821,Z7288,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z221 65),Z4088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,Z5219,Z1341,Z1341⟩,⟨(R u43 (R u42 Z2245 42) 43),Z6300,(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨Z2999,(R Z7576 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4384 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5328 u23 23) u87 87),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2515 113),(R Z6848 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),(R (R Z7733 u30 30) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z905,Z4632,Z905,Z905⟩,⟨Z1866,(R (R Z5512 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2670,Z7014,Z2670,Z2670⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨Z2081,Z5701,Z2081,Z2081⟩,⟨Z2853,(R Z7423 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4200 u23 23) u87 87),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1383,Z5239,Z1383,Z1383⟩,⟨(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R Z6462 u88 88),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46),(R (R u45 (R (R Z2312 u13 13) u41 41) 45) u46 46)⟩,⟨Z3052,(R Z7603 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4417 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1605,Z5361,Z1605,Z1605⟩,⟨(R u113 Z2549 113),Z6913,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3325,(R Z7769 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R Z958 u23 23),Z4728,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1913,(R (R Z5543 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u49 Z2699 49),Z7191,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5034,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5773,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7444 u30 30) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z386 72),Z4240,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1417,Z5270,Z1417,Z1417⟩,⟨(R u109 Z2357 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3111 45),(R (R Z7644 u88 88) u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),Z4495,(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46),(R (R (R u14 (R Z696 u13 13) 14) u30 30) u46 46)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5419 u23 23) u87 87),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2591 49),(R Z6962 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3403,Z7813,Z3403,Z3403⟩⟩,⟨⟨Z996,Z4936,Z996,Z996⟩,⟨Z1959,(R (R Z5567 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2754,Z7223,Z2754,Z2754⟩,Z3656⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4062,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1307,(R (R Z5194 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 (R Z2225 u41 41) 43),Z5865,(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨(R u42 Z2962 42),(R (R Z7485 u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4313 u23 23) u87 87),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1433,Z5293,Z1433,Z1433⟩,⟨(R u80 Z2479 80),Z6785,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z7681 u64 64) u88 88) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4580,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u43 Z1789 43),Z5474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,Z6984,Z2648,Z2648⟩,Z3489⟩,⟨⟨Z1025,Z4961,Z1025,Z1025⟩,⟨Z1993,Z5596,Z1993,Z1993⟩,⟨Z2778,(R Z7249 u92 92),Z2778,Z2778⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,Z4986,Z1102,Z1102⟩,⟨Z2057,Z5667,Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R Z7399 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1351,(R (R Z5225 u23 23) u87 87),Z1351,Z1351⟩,⟨(R u43 Z2249 43),Z6320,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3011 43),Z7580,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4401 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R (R Z5333 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u113 Z2521 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3250,(R (R Z7739 u30 30) u92 92),Z3250,Z3250⟩⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1879,(R (R Z5517 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2674,(R (R Z7033 u64 64) u128 128),Z2674,Z2674⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1143 u88 88),Z5016,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2085 72),Z5756,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2862 u64 64),(R Z7427 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z318,Z4208,Z318,Z318⟩,⟨Z1399,Z5244,Z1399,Z1399⟩,⟨(R u109 Z2316 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3075 u64 64),(R (R Z7611 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4449,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1621 u93 93),Z5385,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2553 113),Z6933,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3353,(R Z7776 u30 30),Z3353,Z3353⟩⟩,⟨⟨Z971,Z4922,Z971,Z971⟩,⟨(R u109 Z1930 109),(R (R Z5548 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z5039,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u42 (R Z2176 u41 41) 42) u46 46),Z5784,(R (R u42 (R Z2176 u41 41) 42) u46 46),(R (R u42 (R Z2176 u41 41) 42) u46 46)⟩,⟨(R Z2916 u41 41),(R Z7451 u92 92),(R Z2916 u41 41),(R Z2916 u41 41)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4252,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1421,Z5275,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4508,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5427 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3451,Z7818,Z3451,Z3451⟩⟩,⟨⟨Z1000,Z4942,Z1000,Z1000⟩,⟨(R Z1967 u46 46),(R (R Z5578 u23 23) u87 87),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2763,(R (R Z7229 u30 30) u88 88),Z2763,Z2763⟩,Z3672⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z4067 u23 23) u87 87),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1315,Z5199,Z1315,Z1315⟩,⟨(R u107 Z2229 107),Z5870,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2973,(R Z7507 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u42 (R u14 Z477 14) 42),Z4320,(R u42 (R u14 Z477 14) 42),(R u42 (R u14 Z477 14) 42)⟩,⟨Z1438,Z5304,Z1438,Z1438⟩,⟨(R u49 Z2495 49),(R Z6797 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3201,(R (R Z7688 u30 30) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4592,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u107 Z1827 107),Z5480,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2654,(R Z6993 u92 92),Z2654,Z2654⟩,Z3496⟩,⟨⟨(R Z1038 u88 88),(R (R Z4966 u23 23) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2000,Z5615,Z2000,Z2000⟩,⟨Z2783,(R Z7254 u92 92),Z2783,Z2783⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1078,(R (R Z4972 u23 23) u87 87),Z1078,Z1078⟩,⟨Z2043,Z5631,Z2043,Z2043⟩,⟨Z2804,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z194,Z4072,Z194,Z194⟩,⟨Z1323,Z5207,Z1323,Z1323⟩,⟨(R u107 Z2238 107),(R Z6062 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2987,(R (R Z7545 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4360,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5309,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u113 Z2507 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u128 128),(R Z7703 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4608,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z5500,Z1853,Z1853⟩,⟨Z2663,(R Z7002 u30 30),Z2663,Z2663⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z4992,Z1114,Z1114⟩,⟨(R Z2072 u8 8),Z5678,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2840,Z7412,Z2840,Z2840⟩⟩,⟨⟨(R u14 Z256 14),Z4114,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1356 u92 92),(R (R Z5231 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2274 107),(R Z6416 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),(R Z7593 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4407 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R Z5339 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u49 Z2526 49),Z6903,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3262 u128 128),(R Z7748 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z927,Z4703,Z927,Z927⟩,⟨Z1887,(R (R Z5524 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2679,(R Z7085 u92 92),Z2679,Z2679⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1212,Z5024,Z1212,Z1212⟩,⟨(R u72 Z2090 72),Z5764,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2867,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z331 72),Z4222,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1409 u92 92),Z5250,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6578 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4468,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1630,Z5408,Z1630,Z1630⟩,⟨(R u113 Z2558 113),Z6942,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z988 u87 87),Z4928,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1944,(R (R Z5557 u23 23) u87 87),Z1944,Z1944⟩,⟨(R u113 Z2726 113),Z7211,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3906,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1284,Z5049,Z1284,Z1284⟩,⟨(R u43 Z2212 43),Z5791,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2946,(R Z7459 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z437 65),Z4276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,Z5283,Z1426,Z1426⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6738 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 Z3145 109),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨Z1754,Z5433,Z1754,Z1754⟩,⟨Z2628,(R Z6975 u88 88),Z2628,Z2628⟩,⟨Z3460,Z7833,Z3460,Z3460⟩⟩,⟨⟨Z1005,Z4948,Z1005,Z1005⟩,⟨Z1982,(R (R Z5583 u23 23) u87 87),Z1982,Z1982⟩,⟨Z2771,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2771,Z2771⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1093 u93 93),(R (R Z4977 u23 23) u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2048,Z5644,Z2048,Z2048⟩,⟨Z2816,Z7278,Z2816,Z2816⟩⟩,⟨⟨(R u1 Z206 1),Z4076,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1338,Z5213,Z1338,Z1338⟩,⟨Z2242,(R Z6199 u30 30),Z2242,Z2242⟩,⟨(R Z2996 u106 106),(R (R Z7569 u30 30) u88 88),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4372 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1558,Z5314,Z1558,Z1558⟩,⟨(R u113 Z2511 113),(R Z6830 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3210 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z883,Z4624,Z883,Z883⟩,⟨Z1861,Z5507,Z1861,Z1861⟩,⟨Z2667,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2667,Z2667⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,Z4997,Z1129,Z1129⟩,⟨Z2078,Z5688,Z2078,Z2078⟩,⟨Z2847,Z7419,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z277 72),Z4120,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1361,Z5235,Z1361,Z1361⟩,⟨(R u107 Z2278 107),(R (R Z6456 u88 88) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3042 107),(R Z7598 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,(R (R Z4412 u23 23) u87 87),Z579,Z579⟩,⟨(R u29 Z1588 29),Z5349,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2530 49),(R Z6907 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3319,Z3319⟩⟩,⟨⟨Z933,Z4716,Z933,Z933⟩,⟨(R u45 Z1892 45),(R (R Z5530 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2687 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1222 u8 8) u23 23),Z5031,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u72 Z2094 72),Z5769,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R Z2887 u128 128),Z7440,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4234,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨(R u109 Z2326 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7639 u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4484,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5413,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6959 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R (R Z7802 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z993,Z4933,Z993,Z993⟩,⟨Z1953,(R (R Z5563 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2748,(R Z7217 u92 92),Z2748,Z2748⟩,Z3652⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4055,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1304,Z5054,Z1304,Z1304⟩,⟨(R u43 Z2222 43),Z5816,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u42 Z2958 42),(R (R Z7473 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z459,Z4299,Z459,Z459⟩,⟨Z1430,Z5289,Z1430,Z1430⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6781 u88 88),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z7666 u64 64) u88 88) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4572,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1781 u106 106),Z5449,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2645,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2645,Z2645⟩,⟨Z3465,(R (R Z7847 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z1009,(R (R Z4952 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1990,Z5588,Z1990,Z1990⟩,⟨Z2775,Z7246,Z2775,Z2775⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z4982,Z1098,Z1098⟩,⟨Z2052,Z5652,Z2052,Z2052⟩,⟨Z2827,(R (R Z7289 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z225 65),Z4090,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u43 (R u42 Z2246 42) 43),(R Z6304 u88 88),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨(R u43 Z3005 43),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4388 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5330 u23 23) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2516 113),(R Z6849 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),(R (R Z7734 u30 30) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z906,Z4636,Z906,Z906⟩,⟨Z1875,(R (R Z5513 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2671,(R (R Z7015 u64 64) u128 128),Z2671,Z2671⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨(R u72 Z2082 72),Z5706,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2856,(R (R Z7424 u88 88) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z292,Z4202,Z292,Z292⟩,⟨Z1384,Z5240,Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z6464 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3067,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4419 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1608,Z5378,Z1608,Z1608⟩,⟨(R u113 Z2550 113),Z6914,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R Z7771 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z959 u23 23),Z4729,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1918 109),(R (R Z5544 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2700 49),(R Z7192 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5035,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7445 u92 92),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4244,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1418,Z5272,Z1418,Z1418⟩,⟨(R u109 Z2358 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3113 45),(R (R Z7647 u88 88) u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z724,Z4496,Z724,Z724⟩,⟨Z1678,(R (R Z5421 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3432,(R (R Z7814 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z997,(R (R Z4938 u23 23) u87 87),Z997,Z997⟩,⟨Z1962,(R (R Z5569 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2756,Z7225,Z2756,Z2756⟩,Z3661⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4064,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1309,Z5195,Z1309,Z1309⟩,⟨(R u107 Z2226 107),Z5866,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u42 Z2963 42),(R (R Z7487 u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z4315 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1434,Z5295,Z1434,Z1434⟩,⟨(R Z2482 u128 128),(R (R Z6792 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3189,(R Z7683 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4582,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u43 Z1792 43),Z5476,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2650,Z6988,Z2650,Z2650⟩,Z3491⟩,⟨⟨Z1031,Z4962,Z1031,Z1031⟩,⟨Z1994,Z5597,Z1994,Z1994⟩,⟨Z2780,(R Z7250 u92 92),Z2780,Z2780⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z4987,Z1105,Z1105⟩,⟨Z2060,Z5669,Z2060,Z2060⟩,⟨(R Z2836 u87 87),(R Z7401 u92 92),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1352,(R (R Z5226 u23 23) u87 87),Z1352,Z1352⟩,⟨(R u43 Z2250 43),Z6336,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3016 43),Z7584,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4402 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1573 29),(R (R Z5335 u23 23) u87 87),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2522,Z6859,Z2522,Z2522⟩,⟨Z3252,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1882,(R (R Z5518 u23 23) u87 87),Z1882,Z1882⟩,⟨Z2675,(R (R Z7036 u64 64) u128 128),Z2675,Z2675⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1144 u88 88),Z5017,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2086,Z5757,Z2086,Z2086⟩,⟨Z2863,(R Z7428 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4214,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R (R Z6530 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),(R (R Z7617 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z602 80),Z4451,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5386,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),(R Z6934 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z7777 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4923 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1931 109),(R (R Z5549 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1258,Z5040,Z1258,Z1258⟩,⟨(R (R u42 (R Z2177 u41 41) 42) u46 46),Z5785,(R (R u42 (R Z2177 u41 41) 42) u46 46),(R (R u42 (R Z2177 u41 41) 42) u46 46)⟩,⟨(R u113 Z2928 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4257 u23 23) u87 87),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1422,Z5276,Z1422,Z1422⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6721 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3134 109),(R (R Z7653 u30 30) u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4509,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5428 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6971 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,Z7819,Z3452,Z3452⟩⟩,⟨⟨Z1001,Z4943,Z1001,Z1001⟩,⟨(R Z1969 u46 46),(R (R Z5579 u23 23) u87 87),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2764,(R Z7230 u88 88),Z2764,Z2764⟩,Z3674⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4068 u23 23) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1316,Z5200,Z1316,Z1316⟩,⟨(R u107 Z2230 107),Z5871,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2976,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4334,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨(R u29 Z1477 29),Z5305,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3202,(R Z7689 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4596,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5483,Z1833,Z1833⟩,⟨Z2659,(R Z6997 u92 92),Z2659,Z2659⟩,Z3498⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z4967 u23 23) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2006,Z5620,Z2006,Z2006⟩,⟨Z2784,(R Z7255 u92 92),Z2784,Z2784⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4974 u23 23) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2044,Z5634,Z2044,Z2044⟩,⟨(R Z2809 u23 23),Z7268,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),Z4073,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,(R (R Z5208 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R Z6064 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2990,(R (R Z7556 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4369 u23 23) u87 87),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5310,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u113 Z2508 113),(R Z6821 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u128 128),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4612,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z5502,Z1856,Z1856⟩,⟨Z2664,(R Z7003 u30 30),Z2664,Z2664⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,Z4993,Z1126,Z1126⟩,⟨(R Z2075 u8 8),Z5679,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2841,(R Z7413 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z267 14),Z4116,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1357 u92 92),(R (R Z5232 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2275 107),Z6444,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),(R Z7595 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4408 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,Z5340,Z1582,Z1582⟩,⟨(R u49 Z2527 49),Z6904,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨Z1888,(R (R Z5527 u23 23) u87 87),Z1888,Z1888⟩,⟨Z2680,(R (R Z7108 u88 88) u92 92),Z2680,Z2680⟩,Z3581⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1214,Z5026,Z1214,Z1214⟩,⟨(R u72 Z2091 72),Z5765,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2869,(R Z7434 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u72 Z335 72),Z4224,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1410 u92 92),Z5253,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6580 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7633 u88 88) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4474,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5409,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2574,(R (R Z6945 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3378,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z989,Z4929,Z989,Z989⟩,⟨Z1947,(R (R Z5558 u23 23) u87 87),Z1947,Z1947⟩,⟨Z2731,Z7212,Z2731,Z2731⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3962,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1296,Z5050,Z1296,Z1296⟩,⟨(R u43 Z2213 43),Z5799,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z440 65),Z4293,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,Z5284,Z1427,Z1427⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6750,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3153 u93 93),(R Z7660 u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4558,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1778 u106 106),Z5438,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2633,(R Z6976 u88 88),Z2633,Z2633⟩,⟨Z3462,(R (R Z7836 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1006,Z4949,Z1006,Z1006⟩,⟨Z1985,(R (R Z5584 u23 23) u87 87),Z1985,Z1985⟩,⟨Z2772,(R Z7238 u92 92),Z2772,Z2772⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z4978 u23 23) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2049,Z5645,Z2049,Z2049⟩,⟨Z2818,Z7279,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z207 1),Z4084,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1339,Z5217,Z1339,Z1339⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R Z6230 u64 64) u128 128),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨(R Z2997 u106 106),(R Z7570 u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4376 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1560,Z5324,Z1560,Z1560⟩,⟨(R u113 Z2512 113),(R Z6843 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R (R Z7729 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z894,Z4629,Z894,Z894⟩,⟨Z1862,(R (R Z5509 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2668,Z7009,Z2668,Z2668⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,Z4999,Z1130,Z1130⟩,⟨(R u72 Z2079 72),Z5699,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2850,Z7421,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z285 72),Z4192,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1362,Z5237,Z1362,Z1362⟩,⟨(R Z2294 u106 106),(R (R Z6458 u30 30) u88 88),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u107 Z3044 107),(R Z7599 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z585,(R (R Z4414 u23 23) u87 87),Z585,Z585⟩,⟨Z1591,Z5351,Z1591,Z1591⟩,⟨(R u49 Z2531 49),(R Z6908 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3321,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3321,Z3321⟩⟩,⟨⟨Z934,Z4720,Z934,Z934⟩,⟨(R u45 Z1904 45),(R (R Z5531 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2688 49),Z7189,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1223 u23 23),Z5032,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u72 Z2095 72),Z5770,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R (R Z2888 u88 88) u128 128),Z7442,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z383 72),Z4235,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1415,Z5268,Z1415,Z1415⟩,⟨(R u109 Z2327 109),(R (R Z6626 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),Z4493,(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30) u46 46)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5417,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),Z6960,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3388,(R (R Z7807 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z994,Z4934,Z994,Z994⟩,⟨Z1955,(R (R Z5564 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2749,(R Z7218 u30 30),Z2749,Z2749⟩,Z3653⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4056,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1305 u93 93),Z5055,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2223 43),Z5831,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2959,(R (R Z7478 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z460 14),Z4304,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1431,Z5290,Z1431,Z1431⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6783 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z7672 u64 64) u88 88) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4576,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1782 u106 106),Z5451,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2646,(R Z6982 u92 92),Z2646,Z2646⟩,⟨Z3467,(R (R Z7848 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1018,Z4953,Z1018,Z1018⟩,⟨Z1991,Z5593,Z1991,Z1991⟩,⟨Z2776,(R (R Z7247 u64 64) u128 128),Z2776,Z2776⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,Z4983,Z1099,Z1099⟩,⟨Z2054,Z5663,Z2054,Z2054⟩,⟨Z2830,(R (R Z7291 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z5222 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u43 Z2247 43),(R Z6316 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3007 43),(R Z7578 u92 92),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4392 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5331 u23 23) u87 87),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2518 113),(R Z6850 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3236 u64 64),(R (R Z7735 u30 30) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z907,Z4640,Z907,Z907⟩,⟨Z1876,(R (R Z5514 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2672,(R (R Z7026 u64 64) u128 128),Z2672,Z2672⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1141,Z5013,Z1141,Z1141⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z2859,(R (R Z7425 u30 30) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z298 u78 78),Z4204,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1397,Z5242,Z1397,Z1397⟩,⟨(R u109 Z2314 109),(R Z6488 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),Z7608,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4420 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1617,Z5379,Z1617,Z1617⟩,⟨(R u113 Z2551 113),Z6915,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7772 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z960,Z4731,Z960,Z960⟩,⟨(R u109 Z1924 109),(R (R Z5546 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z7193 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1227 u8 8),Z5037,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5780,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7448 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4248,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1419,Z5273,Z1419,Z1419⟩,⟨(R u109 Z2363 109),Z6714,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7648 u88 88) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4504,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5422 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),Z6967,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3433,(R (R Z7816 u64 64) u128 128),Z3433,Z3433⟩⟩,⟨⟨Z998,Z4939,Z998,Z998⟩,⟨(R Z1964 u46 46),(R (R Z5571 u23 23) u87 87),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2757,(R (R Z7226 u64 64) u128 128),Z2757,Z2757⟩,Z3665⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4065 u23 23) u87 87),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1310,Z5196,Z1310,Z1310⟩,⟨(R u107 Z2227 107),Z5867,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u42 Z2965 42),(R (R Z7488 u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),(R (R Z4316 u23 23) u87 87),(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1435,Z5297,Z1435,Z1435⟩,⟨(R u49 Z2490 49),(R Z6794 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3191,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u80 Z822 80),Z4584,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u107 Z1815 107),Z5477,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2651,(R (R Z6991 u64 64) u128 128),Z2651,Z2651⟩,Z3493⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4963,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1995,Z5608,Z1995,Z1995⟩,⟨Z2781,(R Z7251 u92 92),Z2781,Z2781⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z4988,Z1107,Z1107⟩,⟨Z2061,Z5670,Z2061,Z2061⟩,⟨(R Z2837 u87 87),Z7406,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z5227 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u43 Z2251 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3018 43),(R (R Z7587 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4403 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1575 29),(R (R Z5336 u23 23) u87 87),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2523 49),(R (R Z6862 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),(R Z7741 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z923,Z4696,Z923,Z923⟩,⟨Z1884,(R (R Z5519 u23 23) u87 87),Z1884,Z1884⟩,⟨Z2676,(R Z7043 u92 92),Z2676,Z2676⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1145 u88 88),Z5018,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2087,Z5758,Z2087,Z2087⟩,⟨(R Z2864 u64 64),(R Z7429 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4216,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1404,Z5246,Z1404,Z1404⟩,⟨(R u109 Z2319 109),(R (R Z6532 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3078 u64 64),(R (R Z7626 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z604 80),Z4452,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R Z1623 u87 87),Z5392,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2555 113),(R Z6936 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z984 u87 87),Z4924,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1936 109),(R (R Z5550 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R Z7205 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u29 Z1267 29),Z5041,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u42 (R Z2178 u41 41) 42) u46 46),Z5786,(R (R u42 (R Z2178 u41 41) 42) u46 46),(R (R u42 (R Z2178 u41 41) 42) u46 46)⟩,⟨(R u113 Z2934 113),(R Z7454 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4259 u23 23) u87 87),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1423,Z5280,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6722 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3137 109),(R (R Z7654 u30 30) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u80 Z751 80),Z4511,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5429 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z7822 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1002,Z4944,Z1002,Z1002⟩,⟨Z1976,(R (R Z5580 u23 23) u87 87),Z1976,Z1976⟩,⟨Z2768,(R Z7231 u88 88),Z2768,Z2768⟩,Z3675⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4069,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1317,Z5203,Z1317,Z1317⟩,⟨(R u107 Z2233 107),Z5872,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2979,(R Z7526 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z488,Z4336,Z488,Z488⟩,⟨(R u29 Z1481 29),Z5306,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2497 49),(R Z6808 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3203,(R Z7693 u92 92),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4601,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5489,Z1837,Z1837⟩,⟨Z2660,(R Z6998 u92 92),Z2660,Z2660⟩,Z3501⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z4969 u23 23) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2017,Z5624,Z2017,Z2017⟩,⟨Z2786,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2786,Z2786⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29638 ok29638)
