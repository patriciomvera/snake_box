import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s17001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114358336774152) (lf 57349) (lf 57349)) (node (lf 33539064487979) (lf 107763951239228) (lf 33539064487979) (lf 33539064487979)) (lf 1892455) (lf 3359055)) (node (node (lf 3422724115) (lf 140753327775852) (lf 3422724115) (lf 3422724115)) (node (lf 5302198343) (lf 8781713136357328388164) (lf 5302198343) (lf 5302198343)) (lf 1080994218401956012) (lf 3539327)) (node (node (lf 57728185999399) (lf 8707610878401625505806) (lf 57728185999399) (lf 57728185999399)) (lf 8781650092566125297862) (lf 16577880247) (lf 92365419708456)) (node (node (lf 11476983951) (lf 8560145024297365651492) (lf 11476983951) (lf 11476983951)) (lf 1007643) (lf 3408145) (lf 131955623329876))) (node (node (node (lf 2483200005) (lf 1044957720103157796) (lf 2483200005) (lf 2483200005)) (node (lf 1423172670715281452) (lf 129756332163180) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 66528037642313) (lf 3408225)) (node (node (lf 1515671) (lf 8707601867903835865096) (lf 1515671) (lf 1515671)) (lf 114912455614661) (lf 17114718439) (lf 1015875)) (node (node (lf 101716168319113) (lf 114360215437332) (lf 101716168319113) (lf 101716168319113)) (lf 1990867) (lf 8523833451) (lf 116559775957036)) (node (node (lf 1466419) (lf 8707628905994274553894) (lf 1466419) (lf 1466419)) (lf 778271) (lf 3195173) (lf 918834384642506806))) (node (node (node (lf 11208417415) (lf 950367284923760682) (lf 11208417415) (lf 11208417415)) (node (lf 140200551866551) (lf 1153049060304551992) (lf 140200551866551) (lf 140200551866551)) (lf 1925227) (lf 3162479)) (node (node (lf 417827) (lf 1153014972222357512) (lf 417827) (lf 417827)) (lf 1663051) (lf 141303419347153) (lf 13422362654)) (node (node (lf 12550774955) (lf 747687702123823140) (lf 12550774955) (lf 12550774955)) (lf 974871) (lf 14093884496544365527102) (lf 12482773050)) (node (node (lf 34638441930791) (lf 140751448358950) (lf 34638441930791) (lf 34638441930791)) (lf 1990885) (lf 3506477) (lf 1144016568389730362))) (node (node (node (lf 1679499) (lf 130856045117550) (lf 1679499) (lf 1679499)) (node (lf 55531042086981) (lf 1071986461069115452) (lf 55531042086981) (lf 55531042086981)) (lf 68727060930661) (lf 3424633)) (node (node (lf 10846928731713944436742) (lf 8560145008904202862600) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 13758980293) (lf 68727597867123) (lf 94569274638376)) (node (node (lf 15906218155) (lf 882802294994272292) (lf 15906218155) (lf 15906218155)) (lf 9076798002143725928598) (lf 2105598) (lf 17046683712)) (node (node (lf 7010591510958326464662) (lf 1062942977796046890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047258149) (lf 3375425) (lf 139646433460288)))) (node (node (node (node (lf 548883) (lf 1044957718224109576) (lf 548883) (lf 548883)) (node (lf 105015911276715) (lf 130853695766588) (lf 105015911276715) (lf 105015911276715)) (lf 7449927719) (lf 3539279)) (node (node (lf 151738241949714) (lf 140753864745076) (lf 151738241949714) (lf 151738241949714)) (node (lf 13490512007) (lf 140753059315816) (lf 13490512007) (lf 13490512007)) (lf 69826572574823) (lf 1597470)) (node (node (lf 57727112224777) (lf 140749300678670) (lf 57727112224777) (lf 57727112224777)) (lf 8781650092016033906830) (lf 66528306077753) (lf 918826689403387944)) (node (node (lf 16040419471) (lf 8707745998485074772004) (lf 16040419471) (lf 16040419471)) (lf 2056403) (lf 3195157) (lf 983136))) (node (node (node (lf 11074084997) (lf 116010289250342) (lf 11074084997) (lf 11074084997)) (node (lf 1564735) (lf 140753059053672) (lf 1564735) (lf 1564735)) (lf 108807751488355205487820840) (lf 3514795)) (node (node (lf 118759605059720) (lf 6789149491433807593480) (lf 118759605059720) (lf 118759605059720)) (lf 119311039013061) (lf 62129856946281) (lf 109957605818435)) (node (node (lf 128104984289417) (lf 13960085524) (lf 128104984289417) (lf 128104984289417)) (lf 102762974726248130400632900) (lf 17114816699) (lf 139649520484396)) (node (node (lf 11289920815357025861650) (lf 8560118003799113007142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1585320401457348696) (lf 3326245) (lf 900819987475267638))) (node (node (node (lf 4899282953) (lf 1071972721200316458) (lf 4899282953) (lf 4899282953)) (node (lf 35738356260921) (lf 114361960480828) (lf 35738356260921) (lf 35738356260921)) (lf 8255266859) (lf 3408241)) (node (node (lf 1466531) (lf 1044931879700856840) (lf 1466531) (lf 1466531)) (lf 15772278987) (lf 141303419314353) (lf 16107044894)) (node (node (lf 129205167038635) (lf 8707610890496253411364) (lf 129205167038635) (lf 129205167038635)) (lf 1777863) (lf 141304358985967) (lf 131953878499386)) (node (node (lf 65424767508519) (lf 882802295396925482) (lf 65424767508519) (lf 65424767508519)) (lf 1990887) (lf 3277107) (lf 954865382027067450))) (node (node (node (lf 112161729888388) (lf 129757338239036) (lf 112161729888388) (lf 112161729888388)) (node (lf 97926681115943859833552900) (lf 936856487383826494) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792233005) (lf 3539321)) (node (node (lf 10847144912192639614982) (lf 1044949471886901256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 15906513101) (lf 13724918087124272316500) (lf 11274813480)) (node (node (lf 1062946280693907620) (lf 140749300858916) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 8120967257) (lf 3187075) (lf 13422788680)) (node (node (lf 9076653868811560468630) (lf 8707718980185845383210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564517) (lf 3547567) (lf 1080977167783559246)))) (node (node (node (node (lf 1597575) (lf 116009885581332) (lf 1597575) (lf 1597575)) (node (lf 137451705688242) (lf 1044939578966605886) (lf 137451705688242) (lf 137451705688242)) (lf 15638257863) (lf 3490133)) (node (node (lf 2080563207) (lf 6125057697579801018376) (lf 2080563207) (lf 2080563207)) (node (lf 1646665) (lf 140753864622196) (lf 1646665) (lf 1646665)) (lf 16175194347) (lf 1335360)) (node (node (lf 101716705222823) (lf 936853185627668494) (lf 101716705222823) (lf 101716705222823)) (lf 132505178579145) (lf 13872496543862660726840) (lf 9371873823335123632168)) (node (node (lf 1071961176731369614) (lf 1071971071530221604) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 6510321741) (lf 3326229) (lf 16107143280))) (node (node (node (lf 13221798021) (lf 1062940778773078054) (lf 13221798021) (lf 13221798021)) (node (lf 35738356211743) (lf 1153025970157371442) (lf 35738356211743) (lf 35738356211743)) (lf 128108474212521) (lf 3228003)) (node (node (lf 34636696870927) (lf 8560036922513145774088) (lf 34636696870927) (lf 34636696870927)) (lf 128106595131529) (lf 202317723713640) (lf 92365419511838)) (node (node (lf 8560118005452542083208) (lf 114361960480788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 134154915848402) (lf 68727329366077) (lf 102266795671606)) (node (node (lf 133603213598867) (lf 1062940778772791334) (lf 133603213598867) (lf 133603213598867)) (lf 876645) (lf 3260711) (lf 100063880609846))) (node (node (node (lf 900812293645844612) (lf 14161412156) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 175926223011896) (lf 1062957271447273532) (lf 175926223011896) (lf 175926223011896)) (lf 15906726059) (lf 3506545)) (node (node (lf 10773348921001831055364) (lf 936849886690082824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 59928551710789) (lf 8892402629997261095088) (lf 100063880069150)) (node (node (lf 59926403964965) (lf 7010528450110397169700) (lf 59926403964965) (lf 59926403964965)) (lf 2023635) (lf 140204578889919) (lf 13422362688)) (node (node (lf 105015777091763) (lf 140749300908074) (lf 105015777091763) (lf 105015777091763)) (lf 1925315) (lf 3178809) (lf 954875276826345536))) (node (node (node (lf 5301854223) (lf 116012436979780) (lf 5301854223) (lf 5301854223)) (node (lf 125907571875973) (lf 1153049060707205182) (lf 125907571875973) (lf 125907571875973)) (lf 132507057873069) (lf 3416479)) (node (node (lf 12282290311) (lf 140751448113160) (lf 12282290311) (lf 12282290311)) (lf 12322920488879339946054) (lf 16443654356) (lf 11275272232)) (node (node (lf 16040468651) (lf 1153022670682914852) (lf 16040468651) (lf 16040468651)) (lf 1777865) (lf 3260675) (lf 13691191372)) (node (node (lf 66524816023593) (lf 140751448391722) (lf 66524816023593) (lf 66524816023593)) (lf 15638241477) (lf 3260741) (lf 8322482272)))) (node (node (node (node (lf 1089541) (lf 122607359000612) (lf 1089541) (lf 1089541)) (node (lf 35738222026797) (lf 114362364067908) (lf 35738222026797) (lf 35738222026797)) (lf 15503777959) (lf 3391835)) (node (node (lf 1499287) (lf 738665109706276872) (lf 1499287) (lf 1499287)) (node (lf 48933166948361) (lf 1153052362329145452) (lf 48933166948361) (lf 48933166948361)) (lf 17114734831) (lf 1597536)) (node (node (lf 128104447402121) (lf 1062963870799069198) (lf 128104447402121) (lf 128104447402121)) (lf 131955422757064) (lf 8389615731) (lf 100067101294636)) (node (node (lf 16174686381) (lf 8781713118765142343716) (lf 16174686381) (lf 16174686381)) (lf 8389369933) (lf 3473695) (lf 17046683772))) (node (node (node (lf 4765048839) (lf 950357389318963242) (lf 4765048839) (lf 4765048839)) (node (lf 69823216705567) (lf 140749836877880) (lf 69823216705567) (lf 69823216705567)) (lf 8855486620552901755048) (lf 3342697)) (node (node (lf 10551960982613777367054) (lf 765686707470549000) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 8560226109437932765320) (lf 132507192074417) (lf 11543085086)) (node (node (lf 10994520700901422022666) (lf 140753863868436) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 729111) (lf 14020088513050138345532) (lf 12214599734)) (node (node (lf 1089973376418857106) (lf 8707718977986822127654) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 942187) (lf 3195179) (lf 927843783054721082))) (node (node (node (lf 1400971) (lf 127557510234216) (lf 1400971) (lf 1400971)) (node (lf 1630403) (lf 130855843250236) (lf 1630403) (lf 1630403)) (lf 16846250155) (lf 3277173)) (node (node (lf 8412490009117514285188) (lf 1044909887320457224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1495254455082893380) (lf 16846332147) (lf 116556554731550)) (node (node (lf 97318390292645) (lf 8781415881189735350308) (lf 97318390292645) (lf 97318390292645)) (lf 1826967) (lf 9445881518900173848766) (lf 786496)) (node (node (lf 135802505339063) (lf 8707691958588081111082) (lf 135802505339063) (lf 135802505339063)) (lf 1876069) (lf 3277117) (lf 1144027563506122816))) (node (node (node (lf 18253725704) (lf 17181573215) (lf 18253725704) (lf 18253725704)) (node (lf 8412634141899923931268) (lf 1153055657777070142) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 130307497500845) (lf 3408255)) (node (node (lf 31338833174565) (lf 1153055654153191432) (lf 31338833174565) (lf 31338833174565)) (lf 100949364644899552838074382) (lf 8523817079) (lf 837761893963087912)) (node (node (lf 12819243151) (lf 1062939679261163556) (lf 12819243151) (lf 12819243151)) (lf 680011) (lf 3449251) (lf 13825409102)) (node (node (lf 12416630952) (lf 1153055656434892842) (lf 12416630952) (lf 12416630952)) (lf 15906676901) (lf 3424585) (lf 1004393985495842824))))) (node (node (node (node (node (lf 155653) (lf 116012436488200) (lf 155653) (lf 155653)) (node (lf 33539064422427) (lf 13960085564) (lf 33539064422427) (lf 33539064422427)) (lf 7449944167) (lf 3440975)) (node (node (lf 12013723795) (lf 140753327874156) (lf 12013723795) (lf 12013723795)) (node (lf 98531217785703672605851654) (lf 1153051260133146692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1080994217999302828) (lf 286750)) (node (node (lf 57727112241161) (lf 765690006005432334) (lf 57727112241161) (lf 57727112241161)) (lf 8191291231262545068174) (lf 17114783975) (lf 92367030321192)) (node (node (lf 16040419495) (lf 8707718976887310499876) (lf 16040419495) (lf 16040419495)) (lf 104576584825608356753915930) (lf 3457297) (lf 14228095060))) (node (node (node (lf 4630683653) (lf 140751649669156) (lf 4630683653) (lf 4630683653)) (node (lf 11658900736126696767532) (lf 130855843790958) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 66528037642281) (lf 3440993)) (node (node (lf 12416376969) (lf 1153011673687425032) (lf 12416376969) (lf 12416376969)) (lf 128106595147973) (lf 16040911055) (lf 102265520914490)) (node (node (lf 128105521160357) (lf 1062940778772611092) (lf 128105521160357) (lf 128105521160357)) (lf 1728659) (lf 8523833403) (lf 11543511084)) (node (node (lf 11289668611578869858322) (lf 1153014974235623462) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1827023) (lf 3227941) (lf 954863182198341686))) (node (node (node (lf 13356032135) (lf 116012436766762) (lf 13356032135) (lf 13356032135)) (node (lf 17114325179) (lf 8781713129760258621496) (lf 17114325179) (lf 17114325179)) (lf 7449976939) (lf 3285391)) (node (node (lf 1351843) (lf 828759097586679816) (lf 1351843) (lf 1351843)) (lf 5302231115) (lf 141303419347121) (lf 13690830878)) (node (node (lf 11611234443) (lf 7010510435711887654948) (lf 11611234443) (lf 11611234443)) (lf 103367511432038938879508502) (lf 14093884494345342271550) (lf 112162668904506)) (node (node (lf 34638441930775) (lf 1153049059096592422) (lf 34638441930775) (lf 34638441930775)) (lf 1876163) (lf 3162419) (lf 900822186498523194))) (node (node (node (lf 1417349) (lf 17181597872) (lf 1417349) (lf 1417349)) (node (lf 46734412128261) (lf 140753326932028) (lf 46734412128261) (lf 46734412128261)) (lf 68727060930637) (lf 3449251)) (node (node (lf 10847144912192706764834) (lf 1153025967338799112) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 15906480331) (lf 68727329415253) (lf 774711499179786280)) (node (node (lf 11879686309) (lf 114361021792292) (lf 11879686309) (lf 11879686309)) (lf 6510288981) (lf 17249059056) (lf 112163608428616)) (node (node (lf 9076653869361651925158) (lf 1071950177185005610) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315693637) (lf 3440961) (lf 954873078608461896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 140752454746120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 138001528610987) (lf 134152230699068) (lf 138001528610987) (lf 138001528610987)) (lf 6912794663) (lf 3375445)) (node (node (lf 1243039678052057092) (lf 936826796945555464) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 15503843527) (lf 1071986467645800556) (lf 15503843527) (lf 15503843527)) (lf 69826572574799) (lf 4295254046)) (node (node (lf 57728185999369) (lf 114358739238926) (lf 57728185999369) (lf 57728185999369)) (lf 114912858317001) (lf 13872496543863466164312) (lf 918826691014000680)) (node (node (lf 16040583311) (lf 1153029267752779812) (lf 16040583311) (lf 16040583311)) (lf 2056395) (lf 3227925) (lf 1015904))) (node (node (node (lf 13221568645) (lf 116012436733990) (lf 13221568645) (lf 13221568645)) (node (lf 35738356244535) (lf 140753327489132) (lf 35738356244535) (lf 35738356244535)) (lf 108807456308923179341512744) (lf 3539297)) (node (node (lf 2080595987) (lf 747672308961034248) (lf 2080595987) (lf 2080595987)) (lf 128107132035269) (lf 1657386792662171752) (lf 11274616862)) (node (node (lf 128105521160329) (lf 17181310996) (lf 128105521160329) (lf 128105521160329)) (lf 102762974726248130400632852) (lf 16846315707) (lf 9371765739143089799212)) (node (node (lf 102816619585683) (lf 8707691956389057855526) (lf 102816619585683) (lf 102816619585683)) (lf 193520556818524) (lf 3162407) (lf 954863183003811894))) (node (node (node (lf 9740205152082650513412) (lf 1098994318964588586) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1441187619047702584) (lf 1062953972912341052) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16040960235) (lf 3441009)) (node (node (lf 10773096719422698307588) (lf 1062946278210371592) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13893197963) (lf 132506789224625) (lf 983070)) (node (node (lf 8633913990596238000266) (lf 1153012775078117412) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 2023641) (lf 141304358953199) (lf 12483231802)) (node (node (lf 34638307680295) (lf 114361021841450) (lf 34638307680295) (lf 34638307680295)) (lf 1892547) (lf 3309875) (lf 954865383906115642))) (node (node (node (lf 1171471) (lf 134154579509308) (lf 1171471) (lf 1171471)) (node (lf 117111747322053) (lf 8707746012778725933118) (lf 117111747322053) (lf 117111747322053)) (lf 110016824881924623630630988) (lf 3187075)) (node (node (lf 12282306727) (lf 1062963870396416008) (lf 12282306727) (lf 12282306727)) (lf 15906480325) (lf 13724936103172250566740) (lf 112161460944936)) (node (node (lf 11879669927) (lf 828752495416639524) (lf 11879669927) (lf 11879669927)) (lf 8120901705) (lf 3219847) (lf 139651399532616)) (node (node (lf 1515577) (lf 1153025969620500522) (lf 1515577) (lf 1515577)) (lf 6778560549) (lf 3178821) (lf 113258019946574)))) (node (node (node (node (lf 1204363) (lf 1004393987374891044) (lf 1204363) (lf 1204363)) (node (lf 137451705688234) (lf 1062953977476120638) (lf 137451705688234) (lf 137451705688234)) (lf 15638257831) (lf 3359063)) (node (node (lf 3691241495) (lf 6272631650169745866760) (lf 3691241495) (lf 3691241495)) (node (lf 57729259987013) (lf 8781713156148537688168) (lf 57729259987013) (lf 57729259987013)) (lf 132507192058063) (lf 786467)) (node (node (lf 97318121824393) (lf 1153025967741452302) (lf 97318121824393) (lf 97318121824393)) (lf 114912791199944) (lf 13872496542763149099064) (lf 954855486422417448)) (node (node (lf 1071961176731336846) (lf 140751448342564) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 8389402717) (lf 3359007) (lf 139654083887216))) (node (node (node (lf 1006706695) (lf 140752454991910) (lf 1006706695) (lf 1006706695)) (node (lf 69823350956087) (lf 140751448457266) (lf 69823350956087) (lf 69823350956087)) (lf 132506789159081) (lf 3309923)) (node (node (lf 10551960965571011592206) (lf 8707610875103090622472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 128107668971721) (lf 202317723697256) (lf 92367030124574)) (node (node (lf 8560118009301034123400) (lf 140750239547412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134154714497220) (lf 14020088513050675347548) (lf 12214337590)) (node (node (lf 837769598262853778) (lf 140748628918310) (lf 837769598262853778) (lf 837769598262853778)) (lf 942181) (lf 3309863) (lf 1144014369366933558))) (node (node (node (lf 1138699) (lf 14966718524) (lf 1138699) (lf 1138699)) (node (lf 565315) (lf 140750642249788) (lf 565315) (lf 565315)) (lf 16846282987) (lf 3539313)) (node (node (lf 10773348923200854310916) (lf 8560117987306438590472) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 59929625468997) (lf 8255348851) (lf 113254932676638)) (node (node (lf 59927477723179) (lf 936842191987621924) (lf 59927477723179) (lf 59927477723179)) (lf 1728663) (lf 9445881521099734106334) (lf 13690830912)) (node (node (lf 101717107957927) (lf 936846590436851754) (lf 101717107957927) (lf 101717107957927)) (lf 1925283) (lf 3277113) (lf 1080976068271767616))) (node (node (node (lf 13892706443) (lf 1099000917779185732) (lf 13892706443) (lf 13892706443)) (node (lf 125908377247941) (lf 8781713133058793504830) (lf 125908377247941) (lf 125908377247941)) (lf 130307900154029) (lf 3506557)) (node (node (lf 15503646887) (lf 1153049057083326472) (lf 15503646887) (lf 15503646887)) (lf 12322848423038629232654) (lf 134706416615636) (lf 11275305000)) (node (node (lf 12819243175) (lf 855774093315112996) (lf 12819243175) (lf 12819243175)) (lf 761931) (lf 3285391) (lf 13691224140)) (node (node (lf 1405158271937331240) (lf 1153049059365027882) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 15638241445) (lf 3293509) (lf 139646433460320)))) (node (node (node (node (lf 1409359877) (lf 114360215822372) (lf 1409359877) (lf 1409359877)) (node (lf 68723839311931) (lf 1062957276011003972) (lf 68723839311931) (lf 68723839311931)) (lf 1908841) (lf 3539291)) (node (node (lf 12282159251) (lf 7010501413119470108680) (lf 12282159251) (lf 12282159251)) (node (lf 57729259970569) (lf 1153055660864077932) (lf 57729259970569) (lf 57729259970569)) (lf 16175194319) (lf 1335416)) (node (node (lf 101716705222821) (lf 140751448162318) (lf 101716705222821) (lf 101716705222821)) (lf 696403) (lf 8389615723) (lf 102266124582956)) (node (node (lf 16174686377) (lf 1153051257985663012) (lf 16174686377) (lf 16174686377)) (lf 794719) (lf 3490079) (lf 837769590544482358))) (node (node (node (lf 9597689991) (lf 950360687853895722) (lf 9597689991) (lf 9597689991)) (node (lf 69823216672799) (lf 7231979461982978293816) (lf 69823216672799) (lf 69823216672799)) (lf 1049465172316979368) (lf 3178861)) (node (node (lf 303139) (lf 936842190108573704) (lf 303139) (lf 303139)) (lf 8560262138234951729288) (lf 141303419363505) (lf 12214255646)) (node (node (lf 10994736881380184383522) (lf 6272640672762163413028) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 778263) (lf 14020088509751603462204) (lf 12214796342)) (node (node (lf 8929061901273685835922) (lf 1153025969352065062) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 106994141370981130044981282) (lf 3244331) (lf 954865381221597242))) (node (node (node (lf 1663115) (lf 127558315540584) (lf 1663115) (lf 1663115)) (node (lf 1663171) (lf 17181573180) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 3252619)) (node (node (lf 1026913085091496068) (lf 1062924286098374664) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1495254456089550922) (lf 16443662515) (lf 8322285598)) (node (node (lf 11879686315) (lf 1153014974101405732) (lf 11879686315) (lf 11879686315)) (lf 2023623) (lf 9408965512754617893054) (lf 16107044928)) (node (node (lf 101717107859607) (lf 1153022671085568042) (lf 101717107859607) (lf 101717107859607)) (lf 7315726437) (lf 3244351) (lf 1144030862041055296))) (node (node (node (lf 2228238) (lf 17181696208) (lf 2228238) (lf 2228238)) (node (lf 8412670170696942895236) (lf 1062963874422947908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1080994218402152652) (lf 3441023)) (node (node (lf 22542605918217) (lf 6272631653468280750094) (lf 22542605918217) (lf 22542605918217)) (lf 131405666967755) (lf 8121147447) (lf 7822257249148155150376)) (node (node (lf 16040583345) (lf 1071946878650122276) (lf 16040583345) (lf 16040583345)) (lf 679963) (lf 3514795) (lf 13825441870)) (node (node (lf 1531963) (lf 140749435174962) (lf 1531963) (lf 1531963)) (lf 16443547845) (lf 3457353) (lf 950352988990685192))))) (node (node (node (node (node (lf 90119) (lf 114358336872456) (lf 90119) (lf 90119)) (node (lf 67624059232299) (lf 127555160834108) (lf 67624059232299) (lf 67624059232299)) (lf 7047274567) (lf 3457359)) (node (node (lf 115460667523219) (lf 140753462091886) (lf 115460667523219) (lf 115460667523219)) (node (lf 13893181639) (lf 1153055658179723332) (lf 13893181639) (lf 13893181639)) (lf 1957999) (lf 1335326)) (node (node (lf 31338833158153) (lf 8707628892800135020558) (lf 31338833158153) (lf 31338833158153)) (lf 8781650092566125297806) (lf 17114783927) (lf 1144006672785080360)) (node (node (lf 12819193999) (lf 1153025969217847332) (lf 12819193999) (lf 12819193999)) (lf 2056415) (lf 3522833) (lf 139652204838996))) (node (node (node (lf 4630814725) (lf 140752454975524) (lf 4630814725) (lf 4630814725)) (node (lf 1423205656064114732) (lf 17181573296) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 62129453998121) (lf 3473761)) (node (node (lf 1515657) (lf 6272640657369000624136) (lf 1515657) (lf 1515657)) (lf 128107132035271) (lf 17114718415) (lf 139646432968739)) (node (node (lf 101716705222793) (lf 114360618139668) (lf 101716705222793) (lf 101716705222793)) (lf 1744981) (lf 17114816755) (lf 11543707692)) (node (node (lf 11289920815357227327522) (lf 1044931881714122790) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 2089183) (lf 3260709) (lf 100063880151094))) (node (node (node (lf 7305658333200028598407) (lf 1044951123436044330) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 17114325175) (lf 1153051259327840312) (lf 17114325175) (lf 17114325175)) (lf 7315742763) (lf 3342703)) (node (node (lf 1368227) (lf 96766150541320) (lf 1368227) (lf 1368227)) (lf 7181279307) (lf 132507057660081) (lf 14227767326)) (node (node (lf 15772000427) (lf 936839992964333604) (lf 15772000427) (lf 15772000427)) (lf 1777875) (lf 115457101795695841518534718) (lf 116560715481146)) (node (node (lf 65425170178103) (lf 1153051258119880742) (lf 65425170178103) (lf 65425170178103)) (lf 1876131) (lf 3195187) (lf 927843784262795322))) (node (node (node (lf 1679493) (lf 17181696176) (lf 1679493) (lf 1679493)) (node (lf 97926681079912863791333380) (lf 140753461166140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68727060930605) (lf 3473785)) (node (node (lf 10847144904496058220550) (lf 936856483759947784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 130306155323589) (lf 68727597867109) (lf 100066832859176)) (node (node (lf 15906250925) (lf 1044931881579905060) (lf 15906250925) (lf 15906250925)) (lf 8120901717) (lf 2105584) (lf 13422559304)) (node (node (lf 9076653869361651925142) (lf 140748897353770) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315693605) (lf 3506497) (lf 112158508318796)))) (node (node (node (node (lf 1204357) (lf 950352989393338382) (lf 1204357) (lf 1204357)) (node (lf 138001260109995) (lf 17181311036) (lf 138001260109995) (lf 138001260109995)) (lf 16040927463) (lf 3391829)) (node (node (lf 151738241949700) (lf 8707502788712033533960) (lf 151738241949700) (lf 151738241949700)) (node (lf 13893165191) (lf 140753327751276) (lf 13893165191) (lf 13893165191)) (lf 13503521126143666995278) (lf 4496818206)) (node (node (lf 97318121824421) (lf 1062927584633257998) (lf 97318121824421) (lf 97318121824421)) (lf 132505178595533) (lf 13872496543863466164280) (lf 918826691282436136)) (node (node (lf 1071961176731369638) (lf 1044949473765949476) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 137453853360330) (lf 3277077) (lf 17046683744))) (node (node (node (lf 1351813) (lf 1044957720237375526) (lf 1351813) (lf 1351813)) (node (lf 35738356244511) (lf 140753461706862) (lf 35738356244511) (lf 35738356244511)) (lf 108807751456828358694338600) (lf 3162467)) (node (node (lf 2080595979) (lf 7010510420318724866056) (lf 2080595979) (lf 2080595979)) (lf 114912455598217) (lf 1657386792662171752) (lf 92363272028190)) (node (node (lf 6789194545579406164104) (lf 129749620326420) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1098997070630109380) (lf 16846250171) (lf 837764092986343468)) (node (node (lf 133603213631667) (lf 114360349851686) (lf 133603213631667) (lf 133603213631667)) (lf 193520556818520) (lf 3211559) (lf 1144014369366736950))) (node (node (node (lf 11342520455) (lf 140751649718314) (lf 11342520455) (lf 11342520455)) (node (lf 175926223028284) (lf 140750239547452) (lf 175926223028284) (lf 175926223028284)) (lf 16846266603) (lf 3457393)) (node (node (lf 10773348923201055662114) (lf 140749300629512) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8634004080183119200394) (lf 141303419117745) (lf 1015838)) (node (node (lf 1417261) (lf 792727003911766052) (lf 1417261) (lf 1417261)) (lf 1777815) (lf 141304358953151) (lf 12483264570)) (node (node (lf 93696104730989123407855638) (lf 1044931881982558250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892515) (lf 3359031) (lf 1080966172667281466))) (node (node (node (lf 2080497675) (lf 17181597756) (lf 2080497675) (lf 2080497675)) (node (lf 125908377215173) (lf 1062963874020294718) (lf 125908377215173) (lf 125908377215173)) (lf 110016824881924623630630956) (lf 3219847)) (node (node (lf 11342766215) (lf 1071971069651173384) (lf 11342766215) (lf 11342766215)) (lf 1062963875027697860) (lf 134706416615636) (lf 116559507521576)) (node (node (lf 12819243179) (lf 8560118002699601379364) (lf 12819243179) (lf 12819243179)) (lf 14564368585) (lf 3227907) (lf 116561923440716)) (node (node (lf 66524816023607) (lf 936856486041649194) (lf 66524816023607) (lf 66524816023607)) (lf 15906709733) (lf 3195205) (lf 1080980466318442580)))) (node (node (node (node (lf 1597587) (lf 950352990869733412) (lf 1597587) (lf 1597587)) (node (lf 137451504287914) (lf 1071961176730878014) (lf 137451504287914) (lf 137451504287914)) (lf 16040911015) (lf 3424599)) (node (node (lf 1237139) (lf 792723703497785352) (lf 1237139) (lf 1237139)) (node (lf 40136939708425) (lf 1153051262549065832) (lf 40136939708425) (lf 40136939708425)) (lf 16175194343) (lf 1335392)) (node (node (lf 128104984289447) (lf 936856484162600974) (lf 128104984289447) (lf 128104984289447)) (lf 131955422773452) (lf 2056315) (lf 92367030583336)) (node (node (lf 1071961176328683662) (lf 8707908128071660404772) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 6241820749) (lf 3408159) (lf 1015928))) (node (node (node (lf 2617319431) (lf 116010289283114) (lf 2617319431) (lf 2617319431)) (node (lf 69823350956063) (lf 1153055656971763762) (lf 69823350956063) (lf 69823350956063)) (lf 1080992019110461640) (lf 3178857)) (node (node (lf 10551960982613777399830) (lf 1153012773199069192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 119311039013001) (lf 132507192107217) (lf 92367298560030)) (node (node (lf 8560118009301034107016) (lf 114362363183124) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 729159) (lf 14020088513050675347516) (lf 112162400469046)) (node (node (lf 1089973376620322978) (lf 936853187238281254) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 876647) (lf 3326247) (lf 1144014369366966326))) (node (node (node (lf 2885804043) (lf 116011631509572) (lf 2885804043) (lf 2885804043)) (node (lf 581699) (lf 127557308317756) (lf 581699) (lf 581699)) (lf 16040943819) (lf 3178869)) (node (node (lf 774711505958748292) (lf 1153022668803866632) (lf 774711505958748292) (lf 774711505958748292)) (lf 12249124504285601153092) (lf 7852679219) (lf 131948912050206)) (node (node (lf 59927477723173) (lf 8560054952304818077732) (lf 59927477723173) (lf 59927477723173)) (lf 1827015) (lf 9445881521099733975230) (lf 13825065024)) (node (node (lf 101717107957911) (lf 1153019372550635562) (lf 101717107957911) (lf 101717107957911)) (lf 1990851) (lf 3178813) (lf 112158508154944))) (node (node (node (lf 13892706439) (lf 130856045379694) (lf 13892706439) (lf 13892706439)) (node (lf 8412670172896167502018) (lf 1153051259730493502) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507057823949) (lf 3359103)) (node (node (lf 8486322021408760414342) (lf 8781713103371979554824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12322920488879339945998) (lf 16443539668) (lf 139649252048936)) (node (node (lf 11879637135) (lf 114360215633956) (lf 11879637135) (lf 11879637135)) (lf 1007709) (lf 3293443) (lf 139651667968076)) (node (node (lf 1405189058732695606) (lf 8781713122063677227050) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 16443613413) (lf 3342661) (lf 139646433460344)))) (node (node (node (node (lf 2483101701) (lf 116012436717604) (lf 2483101701) (lf 2483101701)) (node (lf 68723570860077) (lf 140750643134532) (lf 68723570860077) (lf 68723570860077)) (lf 66528037642343) (lf 3318163)) (node (node (lf 12282159239) (lf 936838891573641224) (lf 12282159239) (lf 12282159239)) (node (lf 12101532535098123534404) (lf 1153055660998295662) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 17114718443) (lf 1597560)) (node (node (lf 97318121808009) (lf 8707908115977032499214) (lf 97318121808009) (lf 97318121808009)) (lf 1745107) (lf 8389615675) (lf 11543248940)) (node (node (lf 132503030833321) (lf 1153055656032239652) (lf 132503030833321) (lf 132503030833321)) (lf 778319) (lf 3522847) (lf 7822257256844736544822))) (node (node (node (lf 11208302727) (lf 116009885728810) (lf 11208302727) (lf 11208302727)) (node (lf 11732696719620923932726) (lf 8707746009480191049784) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1080992019110232232) (lf 3195245)) (node (node (lf 319523) (lf 8560054936911655288840) (lf 319523) (lf 319523)) (lf 8560262142083443769480) (lf 132507191877809) (lf 12482723870)) (node (node (lf 10994736873683535806474) (lf 792724804888477732) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 974919) (lf 14093884496544902529118) (lf 12214829110)) (node (node (lf 1499191) (lf 8707745999584586399782) (lf 1499191) (lf 1499191)) (lf 1892581) (lf 3260715) (lf 102261024358458))) (node (node (node (lf 13624500363) (lf 129756533489772) (lf 13624500363) (lf 13624500363)) (node (lf 1613893) (lf 1062977062656868412) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 140746615652360) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1495254456089550916) (lf 16846315699) (lf 8322482206)) (node (node (lf 130304007577771) (lf 828759099465728036) (lf 130304007577771) (lf 130304007577771)) (lf 1630359) (lf 17249059056) (lf 983104)) (node (node (lf 135802102669479) (lf 855777391849996330) (lf 135802102669479) (lf 135802102669479)) (lf 7852597349) (lf 3277119) (lf 139646433230912))) (node (node (node (lf 2228232) (lf 140753059438696) (lf 2228232) (lf 2228232)) (node (lf 8412670172895966150788) (lf 140751448604740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1080994218402152620) (lf 3473791)) (node (node (lf 57727112241189) (lf 738668408241160206) (lf 57727112241189) (lf 57727112241189)) (lf 114912858267791) (lf 8523800631) (lf 837761896110571560)) (node (node (lf 16040468623) (lf 140748494700580) (lf 16040468623) (lf 16040468623)) (lf 1007691) (lf 3293449) (lf 139651802185806)) (node (node (lf 34638710399027) (lf 1044936280431722552) (lf 34638710399027) (lf 34638710399027)) (lf 16443547813) (lf 3391821) (lf 116010289004552))))) (node (node (node (node (node (lf 155655) (lf 122609506254856) (lf 155655) (lf 155655)) (node (lf 34638576115755) (lf 129754184122428) (lf 34638576115755) (lf 34638576115755)) (lf 7047274535) (lf 3490127)) (node (node (lf 151734014066692) (lf 140753864646772) (lf 151734014066692) (lf 151734014066692)) (node (lf 15503794375) (lf 1062977069367787624) (lf 15503794375) (lf 15503794375)) (lf 69826572574827) (lf 548894)) (node (node (lf 57728185999397) (lf 1153014972625010702) (lf 57728185999397) (lf 57728185999397)) (lf 8781650092566125265038) (lf 1144050111280365750) (lf 900812290893873192)) (node (node (lf 16040583339) (lf 936856485638996004) (lf 16040583339) (lf 16040583339)) (lf 1728715) (lf 3178773) (lf 16107044960))) (node (node (node (lf 1122437) (lf 950352991003951142) (lf 1122437) (lf 1122437)) (node (lf 1423205656265465900) (lf 1062977067220303976) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 66527500509225) (lf 3490145)) (node (node (lf 1777849) (lf 792724803009429512) (lf 1777849) (lf 1777849)) (lf 114912455614601) (lf 1974385) (lf 109957605818403)) (node (node (lf 128105521225897) (lf 11811651604) (lf 128105521225897) (lf 128105521225897)) (lf 64327135043605) (lf 17114816747) (lf 11543740460)) (node (node (lf 11289920813158002606098) (lf 140749300875302) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1585320401457348696) (lf 3309861) (lf 1144014369366474806))) (node (node (node (lf 1122313) (lf 1062965521945559082) (lf 1122313) (lf 1122313)) (node (lf 139650796044470) (lf 1153055657374416952) (lf 139650796044470) (lf 139650796044470)) (lf 7449960491) (lf 3375473)) (node (node (lf 1400995) (lf 114361021562888) (lf 1400995) (lf 1400995)) (lf 13893214411) (lf 141303419314385) (lf 786462)) (node (node (lf 102815948431499) (lf 8560036937906308562980) (lf 102815948431499) (lf 102815948431499)) (lf 1827033) (lf 141304358985975) (lf 12483035194)) (node (node (lf 31339772698647) (lf 96768432242730) (lf 31339772698647) (lf 31339772698647)) (lf 1925351) (lf 3227955) (lf 9371873833230728282170))) (node (node (node (lf 1679533) (lf 129756532932668) (lf 1679533) (lf 1679533)) (node (lf 97926681115941660810297348) (lf 140753863868476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129722466349) (lf 3506553)) (node (node (lf 88859811120682653817520134) (lf 8707745983091911983112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14027432133) (lf 68727597867093) (lf 102265856147496)) (node (node (lf 15906218149) (lf 1062946280089419812) (lf 15906218149) (lf 15906218149)) (lf 6510288969) (lf 3162371) (lf 13422755912)) (node (node (lf 9076653869361651826838) (lf 936853187506716714) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852564549) (lf 3522881) (lf 954876377143345230)))) (node (node (node (node (lf 1204359) (lf 140752454795278) (lf 1204359) (lf 1204359)) (node (lf 104466155454634) (lf 114361961414718) (lf 104466155454634) (lf 104466155454634)) (lf 16577798375) (lf 3473749)) (node (node (lf 2080563219) (lf 114358336258056) (lf 2080563219) (lf 2080563219)) (node (lf 15503777927) (lf 140753461969006) (lf 15503777927) (lf 15503777927)) (lf 13503584176538450182222) (lf 10939760670)) (node (node (lf 92919941079177) (lf 140747018305550) (lf 92919941079177) (lf 92919941079177)) (lf 132505178595529) (lf 13872496543863466033208) (lf 927833890268758056)) (node (node (lf 1071953479747289230) (lf 1062963872275464228) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 6510321749) (lf 3293461) (lf 16107110512))) (node (node (node (lf 1613957) (lf 1062940778772979750) (lf 1613957) (lf 1613957)) (node (lf 69823350956091) (lf 140753864360052) (lf 69823350956091) (lf 69823350956091)) (lf 128108608430249) (lf 3195235)) (node (node (lf 3959676955) (lf 936839991085285384) (lf 3959676955) (lf 3959676955)) (lf 128107668906181) (lf 202317723713644) (lf 918826688060915742)) (node (node (lf 8560081976655523119240) (lf 17180360724) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118761551708356) (lf 1144052310303654074) (lf 7822257251347178405932)) (node (node (lf 133602945163411) (lf 1044926379994873894) (lf 133602945163411) (lf 133602945163411)) (lf 843877) (lf 3227943) (lf 9372026953419035902006))) (node (node (node (lf 13490266249) (lf 140752455024682) (lf 13490266249) (lf 13490266249)) (node (lf 175926223028280) (lf 114362363183164) (lf 175926223028280) (lf 175926223028280)) (lf 15906726091) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 936846588155150344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1679437) (lf 9445818464107210014896) (lf 17046683678)) (node (node (lf 33538124898341) (lf 6789167521225479897124) (lf 33538124898341) (lf 33538124898341)) (lf 1728711) (lf 141304358887615) (lf 139650460008506)) (node (node (lf 93696104730989123407757334) (lf 1062946280492073002) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1990891) (lf 3506487) (lf 1144016568389992506))) (node (node (node (lf 2080497671) (lf 17181696060) (lf 2080497671) (lf 2080497671)) (node (lf 117111478853765) (lf 140751448555582) (lf 117111478853765) (lf 117111478853765)) (lf 110016382146554406048989228) (lf 3391869)) (node (node (lf 15503532199) (lf 1098992667415445512) (lf 15503532199) (lf 15503532199)) (lf 1695823) (lf 16443654372) (lf 11275075624)) (node (node (lf 11879669903) (lf 8707691955289546227748) (lf 11879669903) (lf 11879669903)) (lf 1777877) (lf 3252619) (lf 13690994764)) (node (node (lf 66524279136297) (lf 8707746001783609655338) (lf 66524279136297) (lf 66524279136297)) (lf 16443580645) (lf 3227973) (lf 1144030862041382996)))) (node (node (node (node (lf 7158066364012550996100) (lf 116010289233956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1126004372998078634) (lf 140750240481342) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16577781927) (lf 3359067)) (node (node (lf 1237127) (lf 6789140484234552836104) (lf 1237127) (lf 1237127)) (node (lf 57730333745221) (lf 1153055660595642472) (lf 57730333745221) (lf 57730333745221)) (lf 140203907735759) (lf 786499)) (node (node (lf 101716168335497) (lf 8707745986390446866446) (lf 101716168335497) (lf 101716168335497)) (lf 131955422773448) (lf 8523849851) (lf 92367299018792)) (node (node (lf 11879686313) (lf 1153049058962374692) (lf 11879686313) (lf 11879686313)) (lf 8389369941) (lf 3440927) (lf 17046683768))) (node (node (node (lf 2617368583) (lf 122607359049770) (lf 2617368583) (lf 2617368583)) (node (lf 34638576148511) (lf 1062950674377441336) (lf 34638576148511) (lf 34638576148511)) (lf 1080992019110461608) (lf 3211625)) (node (node (lf 10551960982613777399822) (lf 792727002032717832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 128107132035209) (lf 132507192107185) (lf 1144006672784883742)) (node (node (lf 1400875) (lf 140753326931988) (lf 1400875) (lf 1400875)) (lf 974937) (lf 14020088513050675216444) (lf 116560447045686)) (node (node (lf 1089971177395601554) (lf 8560145025396877279270) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 942183) (lf 3162411) (lf 918836583665762362))) (node (node (node (lf 1171595) (lf 13960085587) (lf 1171595) (lf 1171595)) (node (lf 1614019) (lf 129756331606076) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 3195253)) (node (node (lf 1026915284316102818) (lf 114358336585736) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1495245658989871172) (lf 16577896691) (lf 139646432968734)) (node (node (lf 1351139264859291684) (lf 8707628904894762926116) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 2023647) (lf 9445881521099197104318) (lf 14227767360)) (node (node (lf 135802102669491) (lf 828755793951522858) (lf 135802102669491) (lf 135802102669491)) (lf 8929278100447367282850) (lf 3244349) (lf 1144026463994478656))) (node (node (node (lf 113259295359110) (lf 17181573203) (lf 113259295359110) (lf 113259295359110)) (node (lf 7822338331541218279556) (lf 1153052359242137662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823917) (lf 3383707)) (node (node (lf 1384489) (lf 1153051256106614792) (lf 1384489) (lf 1384489)) (lf 12322920488879339913230) (lf 2023543) (lf 819747495453573160)) (node (node (lf 16040468647) (lf 1044925280483246116) (lf 16040468647) (lf 16040468647)) (lf 761883) (lf 3318163) (lf 13825212494)) (node (node (lf 12416639145) (lf 1153051258388316202) (lf 12416639145) (lf 12416639145)) (lf 15906676933) (lf 3211591) (lf 1004392885984198664)))) (node (node (node (node (lf 4630585349) (lf 122609506484260) (lf 4630585349) (lf 4630585349)) (node (lf 68723839311917) (lf 127557308907624) (lf 68723839311917) (lf 68723839311917)) (lf 66528037642341) (lf 3375457)) (node (node (lf 1237129) (lf 8560027915313891016712) (lf 1237129) (lf 1237129)) (lf 12101532535098123517960) (lf 16040943823) (lf 1015843)) (node (node (lf 128104984289445) (lf 1153051256509267982) (lf 128104984289445) (lf 128104984289445)) (lf 1728707) (lf 8523833459) (lf 112161729380396)) (node (node (lf 131953275011240) (lf 8560054953404329705510) (lf 131953275011240) (lf 131953275011240)) (lf 1040479) (lf 3178789) (lf 837769592691966006))) (node (node (node (lf 11208351879) (lf 950363986388828202) (lf 11208351879) (lf 11208351879)) (node (lf 12819325111) (lf 140751448506424) (lf 12819325111) (lf 12819325111)) (lf 1080992018976014504) (lf 3244397)) (node (node (lf 352291) (lf 8707628889501600137224) (lf 352291) (lf 352291)) (lf 8560262142083443753096) (lf 132507057856689) (lf 524318)) (node (node (lf 10994736881380117200906) (lf 6789149506826970382372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 581655) (lf 14093884496544902398014) (lf 139650191573046)) (node (node (lf 34638441930803) (lf 1062963872409681958) (lf 34638441930803) (lf 34638441930803)) (lf 1925349) (lf 3391789) (lf 102262903406650))) (node (node (node (lf 1417355) (lf 129757338796140) (lf 1417355) (lf 1417355)) (node (lf 46734412161093) (lf 140753058463804) (lf 46734412161093) (lf 46734412161093)) (lf 62129722712141) (lf 3408249)) (node (node (lf 1368103) (lf 936853185225015304) (lf 1368103) (lf 1368103)) (lf 14027432139) (lf 2007157) (lf 139646433460254)) (node (node (lf 11611234469) (lf 96768029589540) (lf 11611234469) (lf 11611234469)) (lf 2023575) (lf 17249059056) (lf 1015872)) (node (node (lf 105015642841255) (lf 114360618287146) (lf 105015642841255) (lf 105015642841255)) (lf 7047258181) (lf 3350935) (lf 131949717749824))) (node (node (node (lf 1204243) (lf 1099008066416705644) (lf 1204243) (lf 1204243)) (node (lf 1630279) (lf 8707908145663846449220) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 3506559)) (node (node (lf 31338833174537) (lf 8707601871202370748430) (lf 31338833174537) (lf 31338833174537)) (lf 131405666967695) (lf 17114783987) (lf 9371783751342576058408)) (node (node (lf 12819194023) (lf 936853187104063524) (lf 12819194023) (lf 12819194023)) (lf 614427) (lf 3375377) (lf 14227865684)) (node (node (lf 34638710399019) (lf 140749837828152) (lf 34638710399019) (lf 34638710399019)) (lf 15369543845) (lf 3457357) (lf 122607358771208))))))
set_option maxRecDepth 524288 in
private def p17001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32426d81b6966306d4597c0c909ba06da579c803100e10ec57945f38c3a17ca579c8c702ca2bca596cac30b3d2ca62cf866b0b6e071c44e80bb02f62be409d4b01838e2c0444e4b138176034a579c1b5118e03240db83c1079e072423f41b5802600340da88d7029a00540e3889d1006201c0a78155117623ac106806908770b8c1c641b5911e00540d8807f036a23ac21d88ef15cb0fd4277443b838e227401080bb07d22cb20dcc531044906d6447807f038e227405d8adb0b4a190c2c68021010d06ce02a88ed02fa222a045c12709e60dbc21d832e802b06cc0e988af037a2ca446380c9038e227405d801503722b9447783e901162c3406941af85c20e32045c1c7113a02ec2cf866b0b5606d41e483c1024e10dc26488f0802b06cc0e988af03ae07540de8b29038e227405d800d002a01fc0d7888f00422cbc4778af309e60c94045858d0c86169458980d295e7071c44e80bb07b20fbc06988e90b3e101c07e8af2965f071c44e802101760fa4069859f0b4a19ac32185ab0b1a022c192832711ca2cbc1f881b4965f071c44e80bb1006201c13d8acb036b23a420380fd01c506ce59480c9038e227405d81b50366136c03f88ef111e0fa40108b2d81a61694595c6430b1a021a594c1c7113a03244638b1d11762c9e0a788d6963b235c0e3889d02aa2c72592c14f02aa22ec58ec8eb00b2114458e4b2382de23b44458409164300dc0744b1f83fe04ec09c83b5000a03a258ec15b029511b6254846c9637094c1938266963302ec0664b178b76196c2d180cc962b23b446f8aa1888e2a82589c1c7113a0fa447784db07b213ba588c1c7113a02ec0658b0f838e2274586c021111d2bf64768409088e2bf2585c5b70b5604ec09c83b5000a0392584c5d704412c1e0b0814a88772b2c1b0841108752c161b683609607104c06281c7113a02ec06980cb07b20f941f483eb01ee23ac47788e509b6095c1eb8471086d2c0605d83e101a52bfe02180f4838f071c46346358a6218d214bc3f3052d2bf605f85ab0b6e0394002813c95f716ec2b78ad695f3111c47645678ace002a57bc65b0bad2bd605e81c101c60384204803711da06244454af1829a0a5a13ec25705d609f2316c25307ce0c9c13445c38cd6170a236c443080611b206dc0c301b511b623683bb0c7619ac31640db87e6036a32cc25704f917c62f886430cb12bb61fe80d78186035a561c66b0b552016061803107fe036a2b7c56f0b5d2006222813a8caf11ec32ac44d089e0e3231ac8ef0bd7136c27745798b5a15ce33685b8838f071c2b5c10d0ad3058c06ac0c3005a03522a7c16b117513ae04081a2891f2bac2ea40dd8186037214bc0c3052d071e0e388ef02c60f7606183fd052f00b406e41c9898623c20e3c8af02c6030c2f581c711d2047c57641c782c62b8c46881c111be235c05e84070202071c29888eb11e20fe4261847d0882114445d81791116015456b85ad0ad616e409f821d0279071e0b18ae311a20404203850907ba223c31a842d0522195c27586550ad216ac0b18ae311a214241ee888f0202101c31a842d0522195c27586590ae617c421481c9038e070426f88051002200c2a784d311ca094c0118297052609a41a186150af2180c33d8333091e1c8423388ea89a7095c01883ff04f1123e320862d094e101c1ee80bd100a0fe423f8441089611441dd88ed1176134c56b853f091e0b0c179454f911e0b3c2a788e504a6008c134454f82c62b8c46881c111be153c17588ea8a9f129c25488f111da153c2b14657864a0c9c472825700620ffc13d463582c62b8c468850907ba223c06186370ad6195c275832711ca00c456145eb915e02f4447816315c623442f580f7023e23a41ee8509080e2bc4192832711ca095c01883ff04f60a442168af30c692bc645785eb023e23a4203816315c6234428483dd01ee223c5788429094e15944784af1817a18d431b85690ad616ac2c482bf0002001c04545eb911e058c57188d115be239412983e700460c9c57888e90a12101c0808af509d62bdc2d585690bd618d41348429059e129c231848111d52bde4688101080e163e05e80e28aef15dc2c74af58202101c05e865515e715a42d580e295e3058c577c0c315db0fcc06b4aeb8cd616da574c5ad0cda1712573c36d066117be32d85ee95cb136c0dc4ae3805a046c570c0c301a92b7e061803107fe036256ec65b0b452b6e1f2802101a52b6622d805d0295120e2b786310775120624083bf09052b5e05f803701c92b562bf8ad38cee164a51fca3f14b609245374a9d953a2a5a568c035080e039254eca9b09522a72567c3ef09d92b3627c85110bf7093c33086630bc510fe32785fa887b10fc1de843c956f0e8c55b4acb855e0a8c1b04ac9842a2b1e296852b07ad0afe20380e685730afc1a482b8958b030c561c3ff01b915362a6856288a71154229838c95830b241c6845306112afe1b880a8957b188455dc6710c192ae633886208c0f0b2c1844551874a0d842a8838c8af715ec303433b86820cec29f4ab7850a0c1a55ac5290aad2ace16382ec95630e840578523016e2abe29f859b0c5219fa556c403088e1232555c3ef08691a7634e869b07ad2aa61188aa4954f0e6c1b1838f07512a9604980b495470e4416b405b80b60e32550c0bf03fe04ea54fc0bb019d) (ReplayFast.packedGroup 6 0x23b44458055027e16ec32d85a30b8e18c40d480030012034c1dd8151080623ac57a88e882bb04ec45d8015119e04e447784d5038e22740c588df0176072c0d285c90c8616c42de815d111605f44768447081206d20aec055006e2a8409f413b802a233c09c88ef09aa071c44e818b11be02ec0b7816b02e2222c45788ed039600dc20481a515d203a209cc1c7113a04e409d83d907ca0f8447588e9097e068c0ae845108f9068e09c813b0316237c00a88cf038e227445d82070346222c0ba88af0366072c2dd865b037106ce0c588df002a233c10381b311ad06e61d980bb0391068e0c581a3038e227409c813b07c223a41f288eb00d62bd40ca41a3827204ec1d7818b11be005446781c7113a02ec0b8817702fa22ec457888b040e072c01b805501d215e409f41398316237c00a88cf038e227405d8441076a0afc45781cb037223b40b8817d034622ec44588eb040e00dc02a83f5096e03a42d6866d0b7204e40a6847c83730054467818b11be06e40e3889d01760afc45783b5002a233c0c588df0396111c45d816f111600dc07485ad0cda17141dc81a4857f05ac0bb8af9117504ee0c588df002a233c09d82bf037a072c0df88af11a204440fc42bf8802062c46f8015119e071c44e80bb057e23b40b8817702fa22ec457888b040e101c01b805511d204fc1f784b90b76196c2d780e101ee10da15fc3b70316237c00a88cf038e227405d8409115e05ac0ba88bb1116081c02a813f0b76196c0e4c5c7034904ee0e488eb034604ec47641a38316237c00a88cf038e227405d817102ee05f445d88af11160afc0e580370b7615bc074413b839223ac0c588df002a233c0e3889d027619b42d085b90b8a0afc45d81a3037307f446b41a3838e22740dc8015119e062c46f816b115e072c0e3889d0176068c00180d2857f02ec1038151100104ee47885ad0316237c0e3889d027623a41f784c9057e234400c85d1115d0afe26483ef024e10dc111c3c909dd04ee0e3889d11ae2c3409d41c9961e0724474813b11ad034605d80d08277062c46f8015119e071c44e80bb0276053c45d816f02d6222c4578037039603f415f8b2d01a10726587818b11be005446781c7113a02ec25f88d70276053c45d816f02d6222c4578037039603a42d5866b0b3e053406880f7033d04ee00a88cf038e22740c588df03fa02ec069859f0cd616ac2db813b111e22ec457816f03962c8444541b581d2001409f418b838e22740da88bb164e062c32d85bb0392231a0c5c18b01ee071c44e80bb0b5e231c0b9817902f622bc44588ed01f200dc20488d101d206f40fc418b831622bc0b988c68317235c0da88bb038e22740a781b51176071c44e8b11019a167c445866b03162bf20dac16d118d005600a88c68117114402c8b068033070420481b4802b032404580150dc6235a00ac01902da22ec00a81c7113a05cc0bc83b1115d07260bd8af9038e227405d81790c69022e00a8019038e22740fd82091176235c0a78b291621005600c801511a2071c44e80f902e622ba00cc54f0446071c44e8803100e235c0aa814f11d622ec106843b0392005446881c7113a02ec02c8069003200bc47283eb02d6022c45785ab01f22c8a2eec5dd0c8616f2447c16b036622ea396caf70b45088e11181c9002a234438e86e103e21c92111c54f03f6071c44e80bb01ee088c45d872d115e223c585472d81ee088c45d854f03f6071c44e80bb022a23a41f0817711da111c58b813a8a9f032446b86e3002a234446f824903921cb40ff88bb0a9e03dc111cb110b3e19ac2d582228a9f005446881c90192153c371c1c7164a22722a7c249038e2274371872d01f207fc2a788ae95eb12fc1f685d18826045421b40e3817617442e9866b0c8616ac2d280e301c20ebc00080d08c6b11fc4454223802a022c46841c98392056c45d41c9829a005446881c7113a072457a88ae8393005446881c7113a235c0a680bb1606041c474817502e6222c46f8055049207fc09c85bb0b6e196c33585a30baa0724111802502ca239447583f10c692c0e0a68b110b3e19ac2db817302ee2c52580c44708fd2bd607c8af502f20ec644580cd806e02ec1d880e5075e0ed40668af308fd0ec605d85ab0b5a19ac336859f0b7203341d8847e95eb071c44e80f9029a02ec46f81c111ae2c7c447c66b0b3e2c422ecc6430bb111fe02a813c8393053400a88d1038e227405d80d301960f8407c88e9160622ba0dac0bb01f2038a045c1c7113a05ac0b688af11be03e457a401591ae06d40e988af03a2237c00a81ad03ae07540de88c7038e227405d8803100e223c0108b31117608340458b01029a0554475843b08a205c40b788ed0392222c204847f006e0fb407488e90b5603f4591c66b0b3e0342580cb311176071c44e80bb1602167c33585ab02e22c8a045c1c7113a200c40383e907c2022a580c1c7113a223c01080bb1006201c5804b31838e2274447802111ae02ec4018807029e2c7c335859f1603034c58083e9011723a404588ee963f16ac2db8b1e8367071c44e814f017606ca550c3b501d1022e1f7808a836b071c44e8aa111d606d40dcc15511ad06d60e3889d161a2a8447581c7113a06d459988ef07d200540fd80bb01a6168c32d85d70372235a579caeb0b3d2a865988af283672a840d981389667)) (q (ReplayFast.packedGroup 6 0x1652594c6310c3d2c9e1868304964b12642ac4b23892e0c02583cb070441164e33d8592964302bc11c852303912c7e27c850e963b14a41084b178a2e13e4299850b095214f258ac37f05b502ce03880b28e3f118c38f4b1184ca2c4c587c5f50b512c3650e8327125519860498660961701c445d46138652184c2854adb95b602ca583c4830bad19a62ce86689607199c2a783a889b313642774b018a52156a57fc28506012bf61be82da958b118c56282d495f3153c1d54af7805e09da57ac2810c810e76140839c95670c345594ae986920d74054453780d614dc1844ae787fe196256dc33f05e523a611b80af11d115d61ad8308877715d420e83ba95b3015c0344ad185b62b161be85328cc302bc330439d80e20e72560c5c50b312af61bf82d695730df429e4ab587020e7a558c05b00d118c656984410b27164c3184aaf8a2e200627c853c8c07165c301839c882f08ec40084169553148c552c4f9073d2a8627c81e291770a04179409d87ea11f204dc09d0135200633f81a9017119de28b85328ce30e3c2738aa7157a0ca225bc4b707510bc617884ab0af715ec328466d89f2145c1cf466b87f609e2331c613065113d6163830089e313d41e084f08cc3148c11b866e8cb70dfc179464f87e209e2322c0eb03cd190e569861f0759190616182f08b5f00ac197409b8136005a1cec39d11750e6e1cd85ae89430e6c2504207871e081a31ec3a3158118e60168ac48b5708e455844eb861e16aa067c3eb019d11fe05e847e81830304275463382062b42317c0bf100114fe05d8ada816f0e8405b40e1817a03821d6c39b0759069e06081a681cb02f4072413d817e04f209fc0bf027d0996129826484cf094c133426984a609a2179c39d05e50cae18d832a86530c6c19443ab87360eaa1cfc39f0a7d02ce1d080b281730e8405c4541873e150229ec39f0a7915161cf854485f30e7417c42f7873a0bda178c39d05e10bd61ce82f4819702ec065456d8cb615b22c5c65b0b15185633686148bdb19b42f645898cda16222d0c66d0b411876336863c8bff193c2ff45838c9e160a1a1c6630685186e33186608ae319c42b845fd8ce217f22dfc6710b7d17de33b85f68bbf177c32246198bbe18e22fac5df0be915f630e857c8ba7190c2e9458d8c8616322b3c66b0acd185e3358640877718cc1dd46158c5e0eea1c1c61b070517de30b83828ae318641c143438c2a0d0a141c5f70505002e2b8800a8adb15b400548078a4602bc40348ef880e039e05e80e6874f0e6c1d348ed87de13ba474c093016b0e8405a4543873e150a472c3a1155104ee18e813a8c5b008c31648df817e2c02468c3a51569181e1d1860684eb095c13a427b84ae09ea042c3230109036606180d881eb031407a4333863a0cca197c31d065d0b3612d82cc84ef095c13b427984ae09e2181c3a30605052e063814a860b0e8c182430187460c02183c3a3060d0c261d183088ab70e942ad4553874a154a2abc3a50aad06ee06481ba836f03240db4555874a15522acc3a50ab1022e063808a919f031c56c48c788c62a3245dc0b306fe0bca457c2c305a90f261e484368ce70e8c14283608bd317a433941b9874a14a40dc43a987360ea20f7c1ef09f6143a0aec15d049d17e633185f8913b144432e86758cee0e7c33a853e911f069428841c983920ce419b866e91170c8c1b0418b8742062a2bac00b0c3a15d2318c3a104762a92314c3a50c61184608588a28b570a142d545e98c5218422c2c5e90b09180633b860082730c7409c464d8c9e19320d1c3a10345201e11c866f873e19ba401c6130a1d034e28283a501a51b8e163838c81a7090406985290ab616e624c856483c70e6c1c985170b7107860f0835f03c519be55780b48c6b0c6c273832a8c630904069418b816a062c127462782ba0932309cabb0cbd06d61cd8369072606d2306c31d15cd181618d825f0651179e01380688b9b19dc2e645d18cee184c1a1450389fe140c1eb43b984620ee42d145938702105a1dcc59304360ee22e4c5e90bcd171e33e85c58c9e18122dcc53f096e0ea22dbc05b002d0e9e1b383a6894317842f286770c52164c31384a1016916762f4859c8347068c05a45af8bc2179433b86290b26189c05a8377075105760ae86748b57125c180459b8a4e14941eb44bf8b3612fc1264331863a0cc22d1c093057d15e61f6847c865b0c74196454f8c52189a29bc4850961128619c83a8893b127425083d689ab147410d853683930e7c1d4861f0cee164c33a81c8897f18a42f241cb8396183225bc61f088319dc33a4419873e13f4119853e882f0e7c27e823b0a7d0ee633b85e104950ece0d98536876319c433742bf874208b405780b4840f0c6c1b1832b157a2a9a0e5c6710cf1072605a83410a7d06e61218554836b14dc1d481b3957219ba0d4c6290b35069631386290ccd068e125818b8b26057633b85e0819f0094067413b86da0cba09cc26b065d03a620c841706c1034e29485050aa90056062841915fd000e00188c680130fbc21b40038316237c00a88cf038e227405d813911de0fa426a800903f6081c45d80c702de05ac0b8888b115e23b401b81cb081203a42d585ad0cd619b42cf85c5034e000c58e80d280130054467813911de13540e3889d07d202ec09d88bb02ba22bc0bb8175057e) (ReplayFast.packedGroup 6 0x2f965ef879885e30b0c1784b2b8a0a09142ad4b258a0a09145924ad580be026a16dc46705b51f7656a807a8f9f15c42ca45498a920e323d6c21d0e81192e28b851d0f81002e595800a8b7313ec0f6850e883f07b404981a28777107c1dd4555846a08c43d644ab8aaa16e42ad42f189560bc4325833d16a51ef63ee87bd046a1f3a3eec22d04721f72111c3bd04452f8e1c3830897c303a407a4bd3877a2f4a5efc4e70f090f361e283cd086d0b5e1be82d681af047406b4bdd874202bc28e8baa95cf058c291427580622b9a09ac27704ea134c01583f102692f6e23384b297ab0adc21e42dd877e0f0429742d985b20dcc16e452d97aa0fdc1c6852d08f5193e155864e97b30d9431a4bd78a52084a5eac3f7089e11ea5e9c3c708f52f462988a94979f03b40974bcd80e20bca572cbbf15c90f0e28b83c289db0efc1e784ec81af0ff40b180d69797129418a4bc982b62ea25e3c3fb178b00bc32c43c3878619b25e1c16509012f061a3838c8a4f0e944678059071a149c0a54bbf87820f3c23d4bbd86ca0dac3f14ba980b201a22cbc60d1751164e2cb859297770a341844bb98a4625f25b2c7c3084e1bf22c4cb650661102e213839504be198a12ac075002d00e618d832b0652174404082630072102c043858904a92ede035887f861e21fa5dac4e70e6d2ece23883d6955308e4554467789ce11a433b4bb188d20b6a5d7c113007a01425d5c3b115760e641b284e706522eac4534bad87fa13ba3c0c4e70f012eae168853295a30ec42fe839908d22b425d4c4d306652e9e1b78330959b08d4117833915992e8e56082f295fb02bc116818a8ceb0dd457e422f89f208d4127818b0bc20e0433a415d845e05741824b75843608643934b6f80f615fc5adcad3088202dc1c08aa4939f259c5a589ce96a3090c2948b3a8f4f13ec27c87a6920b1d7c273875691ff243447f814f12092cf60a583bf01b92c1623384ae8cc70d943314aef82ee05cc2ad466b90a60dbc3358330956f02540424961940225840aa8a1a9417025c02249279402282c193892694670fc432c488386de220a4d2c03b004e01420dcc243037216e4580420193e228cc1008a5a914f0c6c1ca85708af72d6c2bd84b08a1b143419b85128cc7198c2894645848a141404c81f70c89181e03986069107214c19883fb16c209e243fc49b156d17a61cc84e704be13542f483288ce30e645a844178126105a141c3630ce1095612a82828d3b145c20c452380522dba275c3a509d5033e05d80ce860b148c1178aa48393145c11a81c885970c1c182828d05950f561d386250c9a12ca1e8c31d16090f0e33c83b10a65095e12b83d507860dbc277832c87970f0c1ea83d107961a7206cc11d01b121ce1c88b3c90bf0e7c29dc341016909661d2831f04b2141429d485386de0cba427c5ff0c49096e12d8259164520de45388c912ca03ec4d2482d823e2bba29dc09906c114d629a83750a75206623284ae8e0b214c40c814f106d1bde429881902aa217a24ac7050d5a08ec37b427d805e0fdc13e4491892a12441eb4821909e053c437481387462dd2319c3a310f62dd444140bd817a18ca404c3a50ac51fe61c28ba304211fde3fc88131042040c3fb47f9905a1fe407e8808905b03ec084882c87d30f641f583e907ca21cc43f802f04f92e865d080d0974b2cb40704ba382da08525d0c57d0b4d2e7e09484cb033d2e761c28b3a97370adc028485b90321ffc084885a973300f401d818e967f111409e446f888611ba2decb3f10dd08862de85d90441198627e8660972f2cb45c34b39870a0e9459c8246972b08e43824b93806a2e0a5c8c05502792e3e01a80e6971b0e8c02b8b769717111c09e4b89880610aa104c209048d2e1e01b8b82970b00dc07046ff846a1bfa5c1c40901c92e06253830088e711cc1eb4b7f80ae01da5bec40701c92dee2158b798c3216d25bbc03b00ed2bce579813c8c87007454f449380e2190c05b4301889611ea145c49305160c024d4c2c7061a11d413982ec928f0ac41f8802b04f5234e1b383ac88db0f6c23648b180560fc41588278913f22c44b6894701fe227a458c8d301f2041445848d391a603ec4d4493d852210d2453c93d021203f4453493d927a225259ec36916792dd6174831493d708044f54b738b0a18aa49ec10312792dc61b48423111f223c1d44b6f823a2b825b6c40f0a0d2dae1b483a896530e441d4466f812613ec1b4823b0cde2ca41d44b6987260e443b9471f96d2119438f4b698ee6119c3934b6787260ea21bcc5990b8a165c1d0807105020d0c1bc82f2853f097414f4b6589de0fec19742cb8596005a09cc36d02712d8e042801696c300bc1974167805a059a5afc3e1153e2cb40724b5d89fa078a17fc2ff06292d6e16182f496b305041074b578716155a5aac79308421daa5a9c61b0a212d46231851d0a712d3e03387289007097c4018328969b11a429c4b4b829e05445034b4987fa03725a3c375075112de25b854286570e5419542a585660a941b044118822103c1b04b45829e2742396cb19044f1cb41134b4389fa2cce59983a882cf0fe40b380dc96831b3439e823b0f312cfe441853111112cf6581850e8cdf0ddc1ba866e967705041094b39828208520a4c14907ad2cde39d84e70e792cd6137813a966719d430f4b318762))) (q (q (ReplayFast.packedGroup 6 0xe8c163830d051602b20f7c36916ce188c30d86211576187c27381ee8b5f0e8c37145ab80e21804569838106fa2b6a0f7c1ef05270a4c285442b947229140a989da88171e64337873c880b296c2988a8c84ab0974205407380e6095218dc2df07190a4e1c98369063618d414185d100460f7c2028293085609942c9c5ed0c6d0eee2428b0481230d04048808f0776142a2c3c0710ef50c2e163830b15fd02b64d480ac89d70b1c1868b2288430b1c27543d588420f522bdc353012e16da208c411086d15de1fb86588aab119c3a94513900a0cca288c6450f390936250824c89df177c2da44bf845a1bfa125c28111a6187c3008640842f002c38441a38496068c10b85e2895713e4255851106ea2c0a255c4f911390f461b483d0893b024c11880b887a317842f284410a9e0f420f4c0c9018a07a2229c0c9018e083a1fac3f707ea0cb221fc6670a9e096220bc03b002d102e1cc8ac487a32d1c55243c385ce2bda0c5c2310126062a1dcc06b01710e7e3ee80b6872f0e5c27384d481830da45b3862b0b9207b4118824e8113030404085cb0aee0224043802305050ce6282824509550cae1398332860b0da45b3862b0b9208b410d824c85e714a411742f1872611941ea42db97ce188216bc21f04990a7e1f58b12850f12fc05a427f893a2caa12cc36916cd07361a7838c82bb1e0c553861f15a605741218b1c835313ec04981cd0b9e153c0d4825884c716e432e866715a6153c12cc8e506ee0ea2120c4f10716136413983f505d908be24c8b2a842f0d045a941cf88d219d45a6419b83da1cda0aec74d11d22cda09ac369075218ac2e4874d0de608b40f8824e815719b45ef405b89661614329403980b60b32005c19b01561d64167800b0072220c3bf4039846207b427d8365072a200c01c400b8e7204d400582630eb104d60ae80990156002c1678135039e1914389822f087d073e0ae8135001602ac3ac83650c8a1bf42f48706826b02ac3ac80f7026a1f0c5b2836b08160124289829f0f91057600585050372002a055c759015619943ac80ab02ba1ce43c583b90e8d00e604984fb07420d941ca850f0cba197c56985cd157602e40e781cd00e200e20aec19b042e002c29480ab074a1d645a8815d012608c427d8243049e17842e681cd03422c720aec2cf02b9085e1b280ab0eb219f439c415d95621eaa055c00b0eb2098c0cd800b03261d640558135826a0ce457e40ab8eb2085c0ae800b0a0a0dc412c8099074a1a8c3e4831d10a60f44339826d04fe0a1c3e2859b00e20b0c17986090b92093c11480ab0ab508be0fb86ee842f1d640ae83650e8e04d6116822e81571214055822d093212943e681350f890576005850501320dc41d28759059e14a41208b0104c6057418e88530c1a19cc1c6845304da0b3402e84ef09b6085a131c1f10325072e16182da82bb002c1208505160205740e586450e25072e2428499094a1fb43f38135884601c42bd40ab849e04d42f18339066a02aa0aec00b04821414580836502ba064e32286ee82bb1214005849916a212943c387230eee108c23382f0826b093c2fd85e306820cf4055c61b16de14342118499094a1fa2005c78d026a02ac3ac81930016137c5d38bbd039605740f685090f3e1eac12f82d683971f0c33087a880170b3c3ac80ab026a1ef40c98883177a098c330800b03961eaa131cbbd0f86072c3e4419381560b3c04c815d03d610fc3bf826302ba0b3c055809903d610fc0c98509177a1d6409a825f0e8e0b5e27c8305100e19ec19f8be884c702ac3b241938eb204d40558192839713e41ca825f05ae0ca2005cbbd09f21a9c3e186a90fc60c142d58807072a19e4037806d011e2aec194832b04c6002a0c9cbbd0e8e1dfc3b28305072a097c0e5415d826a1d640ae8746826b1e343ac81350cca064a16bc60b0c1e11042ff82d7073d064e09a80ab0326066e26f8ba70cc5064e3ac823509f20b3c4418bbd0a1e197432f861b08822aec2c9839f0f561ea41ba8604826b1d6405582cf026a07c4377819317de198a0c9c759046a13e416786ef0eca2fbc1b5877f04be0e5419486130c1610842208b5b0f0e150c0358485047e03ac0cd8192826b1d6411a80ab059e1d945ec83c3047e1e1c377819b17de07dc09a877f04be28ea1e1c427159908be57e83410bf502ae1b880ab09be0cc433140ab8f1a1d6405585550f161ce41cc83c30a2e161c23184170eee2edc3c340ab86e216bc26f83310f1a1d643c5822f0efe1a4c34b80aa8b5f1d6455f822f0b5d2dbe03882c316dd08be19c878d157e1bbc0f8822e8ccb07b439c45af8f1a1bbc27c823503e217ea21fc36f0cd616bc054429f8cca214c21f829e97df0dbc33585af17db02640fb80a88cc71dfc273878a8bd30e542f4825f0cc61c5a5f5c23f16752afe04c804f03ee2afa5a6c399043e2d32331c4270cc52f662108acc8c270d943094ba381d604ba5b7cba3017119fe211850c8cfb13ec11885fb8bf6143a2c3c071058608d4336867d0cfe17140d482f3067e02e222dc45b059902b6563838c8157139c1cc83a1046a145c336867915762eac5ec8329015602b401180870b0e2dbc2b3c06f0acd19b611a866c97d317e414e4b35849202da0e5c1cb06512c2e1618b0a95630c7459a8ab083ab07541b047818f021e425f3c3b10a69) (ReplayFast.packedGroup 6 0x2d9c18286210c5617242c280ab0c8a141419c81b90a2a149405a86e70e861d140f88bab049e02c403d40ab86d22d9c31083b10bfa030439a829316a2073c38c409181121584048840b06d21dcc5b48799075213e411a8b210c42188c599874d0bfa186c1be823f035a24cc278878314f20c9c551409186d22d9c30f84410cda0244055836916ce1894326877507261e4c23183d509661dac21181a881570da45b3861f088219b4182874f01220da45b3861f088219b431083b10bfa08fc3ba80ab039e1ca2055c199167614ac05a84f1015628ba048c36916ce187c220866d01821cfa044c0890ebe0da4048861f0882188405681fb15a6095c19c87530a4a2f7405a8756815b07ec28e408986d20244312864d011215943ad80ad036a034c0798740815b1d7c044875b0aca0da404886230c3618841d8861f08820e4c056875303de1f040d08b1681131d7c04484a7035e08bc2948740835f0da404886210c3e2b4c12b81b916a213dc27f871d016a06bc4828ad0811302243af41ad81322e9c05a84df0a0206b4103850e81130da404886210ea615840f4873301120e440f7408981320da404886230c3618841d8861f08821f0404481a109f2078c5d380b50a1e08a428084db040f07ac0f241ef876208fc0f784f1120a2b4438e81411676299c4fc85150a66088431741ef974e02d426f852b15a22cec38e41e98cde1d820dac7d50f7e14a45a882430e3a0eec2ab40f38a522d4412184810aae2f2c46340d38f6e14a45a882430b6a1c72056c3690122188c30d8621076217f430f84410f4e02b406981b501e62e9c42984df04a906d6231839106d20a0c273825304c214cc2858b170a6a0df428d8519083a1a945d88b06835f0e843d087d1012607ba044c56106d21efc2c881a10f821edc1c9864b09f214f433b85330a16121438e845d011103ce3d1866f0fb5034e3f0866f0f4902b63eb866f0f4102465b383a907221f52044c41b0332133a008c08900220c1411680af015a02442828369048a0ce429280d30aca156425280f281a70c140698aa7016a1e0a069c305045a02bc1b4861f15a602dc03580d301e7124c3bd401186d20eb405680910022189432680670aca14141228559090a18a43a4874d0e3611942578748802302b40488011011102d61b7858880230ce41c583890132141412281e909322c940dc83a500ce01840d78527016a06d412e82070982130c07981910022096c03b420785da2acc266818d032203c403b41b585061d32079c499164a091423a84c301e502d63e5836916ce18ac2e4872f016a0b5a079c0f30b35034e24b828a816b06f41b4822d0f9614445b386fb0c5607c42e4825100ce1cba048c273011202b41b480d30122143430f86230882186c3cc80ab0f2602d45aa876b05e22d3a05ac793016a06a655f86f4816b07c433f409186d213e411a81e3075a187c2208b5b154a150c0358515090a02443c0848b0ef60e8c0d44091846a0da427c81e3075a187c5698441154a0e0405a85210a3e188c30d862115762d6c3c886a10d3e1e0c036820704c6008c04840d384e6022416d8be5073a0da413980890ac20b6c28686230c36188455d861f09e21e64548830d0c022b4c1b487850efa098c03885ab01a622ec0da837f16690e76139808905b62f941ce450d96ce2a9c3f7439d811209cc2b082db09e21dac1888a9085b70da427c823503c60eb411a84f90c3e11045ad854300d61214145858684e7158416d408986d202241d640d38a1a291c14d80a511f1022604480d3074a06bc2788905073a1d7a0d7cba710a609cc26c81ae81a716dc044c0ad01a618841d880ad037a158416d84f1120a02243af45b78c3e110428e45918fb62aa43dd451d8ec22aa43a0432983562ada044c39301120ca21cec61f00ce1c743d681b510d6145428e838d058e16ac3dc40898a2a14cc28a81b503f6019c49c871d0112054c51a820d13f1068626f84e7174e1eea056c1a1073a0da41d68591034202b430f8ad311d21894326866f0ec21d042948b5104861c742b2875f0b6b155c24288188b2302b43ad439d83da0da404982310736093a0d0c067015a1ccc2b281a105b613c41ce8a6716ea1cc20d0c369075a187c22082db09e20e7419485150a52068411a8aa4873b2ed439e43299112221c18d8a9085b70c744298ba704e60b9c17084d910f60e32131c38f065106a616381cd061106863da87af0e562d9c10f846505b5066e0768a0a815b0da4056875f02bb1cf40f6866f0462098c0d484df03421e645d3815c815b02b406080ad03360a4e182873083370da45b3861f088202b4336819b09ee16d20cdc0ad06d22d9c30f84410cda188c30d84a7059e0e841ce8bb50a1e066c0f88293011e16421cec06500ce0dbc4298ba70b6e09cc2c482eb074a037426d872b0ff21bda056c36916ce187c5698257015a13ec39942578e6623a43a040ad86d22d9c30f860115a6129c16783a10e66024c0f7875704ae04e43488751015a0e743aa41af863a06bc4294251843e09422c8c36916ce18ac2c286230c36188455d83930c6a0a0c27380230a16021c1ef85910bea099414d807c85270da45b386230c36188455d861f09ce0a4a2dbc31d10a62e9c17084df071a145429481b5043e1caa2dac1b90e7d03ce079818c85170b1c59340ad863a)) (q (ReplayFast.packedGroup 6 0x69e41a88450ff60074084809d81f2167c561809c81f3001c0a681a7153d02760be817510922e4c4134007906a213400380f701f21fec08481e8800f001c4268835000220ec0f38845013a067c09281110ff60794413409d909a20d426181bf0139079e09381e681bf0c7406f41e9908a079e264819e81f30004052883a813b027407c8726823303ec17a40e78536095204ec119106a039c4258119063a02720f2c379058d046608c81bf8a7220f20ddc321063a2b3a08cc84b108e0f94190831d09e60fbc1fd8845023221040128845106a000441d86e1153e0494088859f0ff610444134119800220ec08480a50ff503e618e872509ce1c82000c001106903ae013803d02322e6a000c83d0002209c0b9883f04920e241098175101a0d3c1c38177061221241a88aef06420c8c07c81bb01d606fc35686d30dae041c2458845109a132436a41bf80e207a207cc83f049207ac1a88353107207940fe81bf0f35039e261884c81bf0a4414d88410786210a000c31d01ce000406f81791069037e41a80f901be079c4208025101a0bd4424817b0001079e2d4861901f2210c017831d0a160b9c4228bc704ee101c42582910a1210b206fc0df034f0c740734001863a0004073c3eb07ca210413e8846800300042d685a101bf0a4c003c0211021000641f81c101f20c7400385c30b3e000447780e7108a0ebc1498025003a21044a387fa800303e418e8001006a0a4c16387fb07d621144a38840800f20fc0e080f90b1e20fc0e080f9076e037c41c81a7000e038206fc35103d60d4c06f81e701610c7e013831f0646015c20b453982aa053c4234535868a2f02277c0fb08122e1c277848c8a4f1b1c21e8788866f102419b44e9853623aa113c22716250d7e25e82fe826b08d409a404186be010212ac01f04a909961f5826489570da4255419b809a066a133c02504cd09a61f5826887cf0f9c274452589ae23b222dc1631059017602e845a84d3009413441e3815e078a0c5c18b049e0ddc57c85e48a432a544cd810911ed14761f28a9e8a3725b4081893e8a2b2c3451742f987ce0be2289c3e50c85038e07181f287930f041e4447d95122a342548a8e8797041c44a436786ce2d72161c3cb0d320044344429d88f6019c23e425f815e08b41cf424b954e188c2fc86210bfa0e3c1b382810586097c14e824a8a230e241c2836086f711dc5d94343847a177409f41598caa15e206cc15901b102e61a18b92816f08d424580b900e202da1bccb2d01790d0e596864281670de41a1837b0165143e15b83188473007c11c450d95da144a285c2e70c9d140600d804a89f30d840ee8be0852f053414b44f5899a15921f1c10307c50c2e0138057134a05f45bb830b00d10f8e203829b003e0f8c12a80bd08ce2dea276c4cd033d13a60118b1a899f053431c40d5829a0352014c14d00522b8225fc14d0a45103e156840e894312fc355449b829a0f7224bc3f108ab00bc13c860d0cb1094612886368853101c21440d980520362208cac30179057611a815c881f19ac13b40b98b3a1a042cc85c500e2122c05c426787d6099c58780ce87e708d4207437d86de02a21b9c36909f20df41b98b32839b2d5c0e642cd88aa0b321efc3f3082108e61ef823885171024223828a892705940b1898e88eb2b0c5758ad7076a11fa214c0e516f210a221ec011001510761f6847a881f145c10f86271549102e2a5819487ab086c3ca43bb8d9a086c35e429d85aa12a414e43ad87021b321d4ca11142a12a4509403980720e32178caf305e10276276809c873b24143ae439b818a031c0c7438189ce1b121bfc0950af50d962078acb08790d3652c8a550952295a1a0c95f1696271a19fcbd1152d0cf6533850914bd0cee0128b108673029c0508360866f00745c78b2d153d0cd61b48aa0826b178409a84a108820cdc55a432b94c625f40a889e4861b2bec23f4305888a2e4217cc327163617c427442a589960a9421e4041869a076c02042f787e22f1207ac1550a7d010600a80f500820d8217acb9701a10bc60a8853e85db008416dc15107ca2c4c2cf8aeb088a11fa164c2b308790b1e1f080d0852703e4068428b81ca001409e428381f6269a13fc8dd0536294a132c0250b4217b4067846704c909ce164830884c70da44474261848a2dcc03d425b86ca0da43bf425780d6126c0c8425587be02f413285ed0b5909461f585a101a1052e22c814a849b0c9c3b6424587220eaa05cc2f705ea0cf455c40b7817202dc19f834106fe0e0417c85c70a8908e614d8264845f054c31742218466189c34e4207815e08b405b41ad846a06b20f7c59b04fd06b62208ad3035907a60f48239045a1f620f4c7b9046a1f1a0f1c393043609320d4c235015702ac30f81a883930e4c0e441cd8aea15620dac06d0acd06a603881a9075a0ddc1b98335016e2b045e64091892e0242079c63101e506be0088794835b02dc05c8381067506a61d580ab0c3d06861218b0082bb2b4c22085410a860e0429d4135846a17842f2839b0882153c5a3833a81e7187c1d540d396920cac06e40c18a2e14e2058c323064206da056c0110eb902ae3008ad300e202e405b833f0cb502461d182c7061a073427a4089871e1db2008c0110112024405580ad0c8a14140dc8b69026902b61b4815c8157024404483690742) (ReplayFast.packedGroup 6 0x544481419d92ee236407d89ae827704ec555833281b300b40338ae081af0d441c48552817b2bac145403d807a009c13340b9852209e2028c0c7158e052a020c0b900a228340208a63017a297c06c897d005a058c12880d912fa0b3c0ee88dd02ee26cc2038163023a2b7c52980d714ce05dc4d9817113ca0c2c4878ad70b5a17b40ce41dd82ee26cc52d82cf05ce039c52940d982ee26cc07e81771366101c0b889e502a21114186853e817b014450680bd1366103425c8a6308b625f40b889e5088a05440ee80f701f623740be890f08fe16ec02980d914a5014e012805283bb116c4be817113ca054420684b902fa243c23a859f0a26033c46e8a53025203661588438817b01440bb8a0c80a3014405cc04105d2296a029cadd053d01465328a0d0082298c029814d00a202e44f28151177102e60a6852314c6110c167897d01760f940b7816b121e26cc01b840904ca297c25480fd085202f45c18a530b5a094c30e85ed0c2a11ac13484e1064a079a051c02505e90146029814d14ca298c5068041059e028c016845b14be0f6c05e825100a1028e46e897d014602e44d940bd85ce296a05cca6501f6298c029815113ca00741f280b905ea243a05cc16f1419028e531805312fa05440ee89e480a323740288a5280a729945318443141a010416780b914be100c25483b70c7618fc57586170bde028c05e88dd01b2279446f8b8b091a243c02982ef16ed036606c83fd07fe299c0ce8a52817b028c5328041059e0edc31f85ef0c762b0c11c8a5304fe02f44d9427f941a04340b18ade8147299402082cf076e18ec5758ac3141a25f405189e511be243c0ba89b301fa0a2a051c041059e0edc31f8add12fa07744d980fd014502e605c845b141902e65318a0d01722374132ca5b0252132c5ea40b992fa0f945328a0d04ca279405c801d07ca05d42a2426587ca077405cc9b301f602e20eec16b14190676316892e81471474010892e80a309fc11c85930aa901060208a5b141a13145e1404180822834573897d00a2296c07b802710da21bc1538a5f020e03f451c89b3014600f4132406983ba0d82028ca6314b6009c5e489e502a20f9422282a714be014414882ad14a6150c0678a650b5218642aa4051854e297c0138bc913ca0c6425e8a65080601a44d28051121e00f418689b280d3009c5e489e5022606744d98069061a14f2153c4cb0a1d099e051826580a20a9c15a84f8839b009c5cd4041808200b45068163039a094607b8ae0839b2374531845b14be058c0168bc900d2279402b8445121e07342b589b307c614ea0e6c6e1021a0c044d940418a4e28344be88dd14c601040a889e5039a03ec13341cd94c625f4020815113ca05c453283e511ba07341488a5b179200bc4978a5304ca297c128855484cb2f240178a53052205c453284cb062a0bbc221816f02d6243c4d984ef170e09942d6426782d626ca0e6ca6307ca296c5e48319005e24bc52982510a9506fe0178bc8808325f41f288dd14b6010428981bf0b3e16a4285802f0c2e186452f8bc913ca0734148855514ca0d7c48784750a5d073652d83190626129c25e82ef155a2992020c97d11ba21b443780f7098603ec08284cb136628e418a831902ea104c1648041050a0d840ee83c916da05dc0b981cc837f294c52d83e511ba007406785a70b5215f430c854b06320a4413380630dc224bc1828a5f0aaa29941af81bf121d15562548b88860b04544d980350a01099e5298a5b11ba0f9406785a90c32152c18c8291179227941338aa70c561614067859f15d615544d98175060a243a2aac47500f5152e25384cb097a297c532829b1711151648788df0b762b74589454386be05dc48789b301fa150623a859f019d14fe0be890e8a7b015c487453b8c72294a299c14d00d1067e0a6819e842f085c38a4287815e0a1a297c1771365002e3f2800b0fe103061cc80c08a4f149c3b7445988b214ba234c5550fbe11a43e9451f86de14cc1984149958e0522236c51f08d914e61f580d08293052410941e3845a078a17cc02305f10eb61d686ca85970b0c16543b787b60eda020c35300810ebe00e83ae8a1700bc2854251804209421bfc35906fd14ce26d80b488df03a423744f383da1aea17ec2fd06c111e62cd855a850f08b4143418b8462062a1fac31d07ea195a21cc3f1087111ce23c847287670ecc5b344e78c8e12ca0d2c1a50b71132607e88a8898723744be810914bd11be237818c892328345a2896886830d04248896702a62532248c34102aa273a245c3eb05e911be1618490886b083c5978212885b27f40828964882f08cc5a144118aca23421dbc4a908dd0ebe1f08109153d0d161f88acb08690c06203830c84ab0314063818c81f303e445541e987ea11ea0f3c4f114cd069e0d9853281f326bc084894081bf12d418040db86a60d140544001800220d204ec12301b50006000881502c6000440a809d15c620ea04ec09d06a60d140f580a8813b000440a85230002058c40a4007898211ea000c0011076029442188350ff600740038175104e03ec04e40078ff6203401980df106a132c00e8007034e03e42d3857d03ce0a44033831883cf007402541a78ff603ec413883507120d4457785631099037e3fd884501be21143fd801d021203e42d3857d034e20340dfc0330095)))) (q (q (q (ReplayFast.packedGroup 6 0x12fc0d680da8363123c11241ad823615a20d4c31d04ea133c03341a580be005a0d1c823104a0e320d0c0910871067608583ca80c30194030801683330ba421c419382960e3209cc353069e0c8c261409381260672056c8ff03ba055405640f39126054c45040ad839e23fa055c9f514c2053c4cc40938126054c0a78982812725440aa89e8812302443ac80910125026e04d888b002d024e05686be8123024c09c809101561b2c3cb830d0f2a08d40d481c905ae1de405780670e961dc4122861f035a08fc0cc814104ad02ae05581390122004436786cd075a0cd412481b0815704e404880ab06d2004436786cd075a0c12055c6cb0f2e0c3411a824e81270244049873f015608d435d40ab81261cec048873f02720cd439e40938126024409c81a5046602ac1e8830c81570884119824f03da1e52049c0910272064c0d0806701e61dd405586cf048a21fc118809303e2187a079c1390342019c11980f30d861b2c19a81a30365068639d81a1027106ce09c82450c4217f430f84410cea10620c9c0910272064c39d81a180221aea0c9c1a50342064a0d2c7990f2e069400883ac834708cc27e86cb09e61b0c343868306d212ac1c8841708da12da079c66f01e60e443b841a1826a08d4318861f048a234c3b484890ec5064e35d86cd0d8208cc1b340ab8e7e1b3c3be8231015504e604887890f1a1e2c36383f30a4d02ce00887968123068436387890a4e1e2c0488765027210843bf866304b61ddc03884290e7212341cb8b31040d02460d085270f161e24363836b01221d1c10d80af045a09e439c81a3032502460d086c70f1214a4048877701660bcc39c41af843e08643a641a1835e068400881e304b206cc008874b0e76024c2d1828715a6019c30f82450ee106ce3bc81b906ea0d6c27581b284b3004405582310e75078e28281b9035e068400881e30e95068636581af04b2126417981a10d760d2c27f81a50b120e0212cc1af04b218841d883930d7a0eb426a41af835e1b3222cc4dd08b10a7e012829e807f031401f44e58192136c1eb41db80c6076a270c0fd11590fce1f98066898b087c3ae44c3808a005a128c2510986253c0aa89d88987053c0a9896e88b3083422c44bd902e21440aa885c8973237447c853111ed127624e8a2088df11bc46144939196124c44a449d82aa258a249c1551189111e2238055027d00fe02b803f002d0bee3ff87fd071900a60908028859b0bec16644038806156a237c42d0212257221ac43508de0dea246c2f30e8d122616b8066890f021400b41b383661dc20d8c36903610eb626f8ba70759032e00e80ca829b053427640d3829a034a19bc14d0a19069e0d383368027004c19b448396b20cda240c14d15b1076e0ed833684d305341344051829a0142206c40d066d05660a6815886f70dec19b447f89260cda0a5c14d029511e60a68b4888ef05345d44475829a2cf2239c14d173d11c659c833688d72e7419b4445829a1c7a221c14d119d03760a680dc82bf057c19b416382c60cda0b2c165066d05860b0833680c7018c19b415b82b60cda0a2c145066d050e0a18336887f11c419b419983320cda21cc14d090110d623b8336885316e4334849c884f2fac19b428784320a1a20fc00110a2053c40b440f8dde1bc400886aa8587289c0a989cc817b2b0c05e423b8d8e1e3411d8738820b04145d0804a834f0b0c0d340138586004a039c2c300e507be16181ee822f0b0c08b41db8586076a028c2c300a11036161847286f70b0c1bd437f85860dfa04dc2c301351026161850288070b0c2cd43fd85862b221ebc2c307ad005e161801686170c2c1fe8107021223521fec61112e10f76502896502aa289a1edc153139105060a08336877312942ae4021804202321dbc81d103e0e321a0c6950d0a004434d406780ce0cda0cbc197066d05a60b48341066d017e02f8336871f0e3c3c343b396760cda1c7c6c900221e3a1bbc15512d10dd65a883368443087c1104363941a27440a98a2a811302241d541a586d2069412c40d3805a0f740698596867b213c55143378e461ae4008872482930d8c1c7814886570cac19b899b02a6256a19bc14f02aa27da0ecc1d903ae083a021c04300d10cce47980fb13850c662548a888627209443e810910150bbe50f82ef14410c363cb81350d95073e0a988fa8363145c0e741a780c62b520a4c463034e2ca2009c013158e005c10881b102910c2e4cb8a41020a23ca044c39101110a0e4f58a30828f23341418968816701c405940138026051a005c00b0db5085e10b86b0860b10fc58f428d8a22156a0cdc075051a066a180ca6f03fe27c2177c4a91445051e0a38434856b2abc58b8489090e1394270848285630cf451c411781de060c23c403d822e00f2015c02b081d054607d8150854f03ec19b4135846a04d20f8cad3077104d62f0813515a611041bb837510bd073e1c983b2834707c421381a2836709140d982450c4217f40e7428181fa22d2059c28106d60e8404984fb0166180a13fc6ad172a1be213cc231083d030623180c083b7017c5b1406983b601a2134c0590bcd099626b8bac82a30544132426785220c62132c4750b3e144a128c9d7146e05444b5423992f605444f141e79132236c0a888b8833b27744b98151149503e607c819d01fa040c44c41dd91fa) (ReplayFast.packedGroup 6 0x73c1e98439034e000c0c7819101e2077c0ed400387a605a4226844f00060c7c5c6838c80070c841df8169087206641e783c707a607bc0de844d089e073c001800f06460e341d18b7e8007018c01f845d00060edc15383258ac618ca153c535071a0fd4415887504fa0a9c1f58870864305a4226844f078e0efc21f831186421c141c6419982d2066421f84c1092106660b4844d089e204c1c683d302d206640de844d089e073c191831d021a09f40788b991052205c430885505f60fac153419d88de067421688c8859f051c5c389a6858f159401542bb85360f74263824285730dac19a42b181fe00aa149c56300550a162748a7a84ff086c3794237845608dc35641e583ca006208bc17f022d08f61b3835a845f0b7c01e414b80b2052a10fc2bb02210876233835a84330c4408841e583ca28220f6c40701fa2d7a0a5c14b0ac507962548a0483c728041ed8a1a835f06bc1ae41b1836208ba002c23d0bb615bc2c780e1076a00141a141498a32138c0a441cd850a04420d6c091020d0696211835a8327158c020413588ca04d20a9c40515210536222835a826b087c00c411385720442027c04f02210416232821f020a0062088c7670eca0044360410d80c60692083c565008104162608198820708d409a824e816708d43c682350165035e1d280d70aa6195420440ff81221572015ca0d06ee28aa00dc01b00560e32075c0eb0031028e15881e30856028c28481ec81d7297c2548a6481a31d1c10e878a819705a425e86f7032502f64658153116d028e0a989f8809727bc0a789888077128413f402b9042068a00dc3cb0001006650380a313620064530817113c200ec46d803501d628dc07f80bd033e032c08f802d14ba03442038481121a2b5c49685b3003615f40258291053600aa065c03b11b603ac05e819f014626c451b80ff003229844bc8131003a05ec0be8a4b121a07045c28a570b5a142c2d08a5107d60a4a05ec0a3136228dc07f8035003229840b889e102c625e405e8a5d020624340bc8a4b038203842d685a10195040e2a08a510a16295a075c03b11b60064530817113c2028c4d881ad12f203ac07d8127033e05f4066890c81d700ec46d81ad12f2007405189b114ba040c0f240d18076236c05189b1059e08641738a56817b0de41d7403b8032298401d8047003201f42c28653095e0e3a051c01902ee298201dc4bb14c500ae2698a508033281c01580190146047408f810d11b629744d8803500762e4c2d9857d017a294414d8501125902f62678018814715a400c403b82c60062015c019140e03dc2b44021812210da00cc9790042295c00c80a311b600ec07b886710d2073452e80fd020e00ac4d840a381f6034200cc019140d00f61c6820d032500664bc801911b6007452b802102ea26c45c985ad0b4200f405182e7005e120200cc0210076295c00c8a5d0252073200cc021014a28dc52b897914c602f40a681790226292c4d8801900ae009c29985ad05ce16841638a50817b25e41f080211632167c0ba816f136202f44f040d1940e05d44d840218042281a051c53914a100f61d780cf14ba142c528402b807a28da010c90d12f2219c434802111b6009c015815b13c2237c2dd8add0ade295c051810501a226c40758baf007a29741568a3707c229440838025153d041607b811307c503465c380fd17aa2972051c4cd14c500ae52b802111b624344bc8473033e297407b811307c226c4068802b0145034607b890d136225e417380a381462942010c047121a25e446d8a570042056c4f088df0b762b741d78a5d0a160a7c528402191b6243452b8979003a067c01080f7022a142c4d8848b14a100864bc890d11b6067c07b892d14ae00740198a5d07c20fcc0888a3701a204142d28291053616345288021064a0f0a1f9c97914ba0f8407b88db003a243417a89b087c72e1c4d843d187de1392190c321083e031c22883d68797208c0a7886c878b264c52d814f13e10e5e232835a87270dbc5b0837e8203040444f83930992225a1c9c1090a350d9e1b38a28870300b402c847486cf28ac2548a2c869b0f141e9847b04ad0c160ad816b02de05c40cf835b01ee049c092811b032e0d341828381150d0c161b3815507c223ac1828a8b03ba24621c0c15513190dae173802f08ed0d763a0821d0ebd0b1e01282c68117022c106843a829714a40a542fd87460bf2080c89f020e04021a9c35d06a615241844367931e12a44c84009832e0244004435b81220e3a104c1d104110d2e048856485df1344177838e832701642218192866b0aec18b419f8122067a12bc0c3018e05a211fc257047d090e24e8a0280e701cc5dd8016847301cc16541e784862f5a055c0ab0472054c0aa895881e7079c0798155029e22fa08cc01d02310c363fa80110dbd0c164a28155137d0bce081893a85af10242a9428782aa264a0dfc2e7037d09e64cb898b1296228c1f1899a84b72614526815514e9096612c899f01f622f212cc10901fa229212bc257136e03ec47042578212138211fc9811286040c44d4239847202aa119c23304621ada110c07d0b061894122410b932e252c08188a2820304040858890843329740738a5083e301640b6855711a2052a0f6c2b103c6054c4f941e388562a6c2848a9483bb007417a41cf88ae112c0b441b382c6)) (q (ReplayFast.packedGroup 6 0x120c17380a1012a0a840cb8091062a0c2403a810d03561b941198494802707fc19a8377014208a4009803105ce028c0b4817d02ee114c04a82a1055a0aa4505801f021a02a419481eb0d5608ec37481030de9028e1fb80de8027114c018809505560ab40cb8ba3179e04bc0b4841507ee00bc00940a1812a0aac1568031014220dc08584cd01460b9c1dc83148147025415680a1055600c441b810b099a028c0bc823f01f205bc1b8825911260bcc4aa40a3812a0aac1568031014220dc08584cd0fee040415080ab05860ce40ad81de814302b4050809505520ab4150817702ea024406280f700ce0c541d18309071600bc1bf80a3015102b6050817702ea024416180ab80ce0c52050c031012a0aa415080f7055a0aac42d819d0142028e03481f88143216440b81090ff9027e13f86e8812f085c0588391075618842fe82bd05aa1c3c1b98710812b02440338266812700bc1a14051805e019c13b404f87f60cc2018c09107fe00c402888050352030c033827501722e9c0278bed02be017c00f8565020e147c132848700b611c401b408b87fa0cd2042c5651449016e02d820e80e70a04089405b850607fc0fe89d480ab08dc19a4051801e0dbc13d404d81220a42025c375066901160a08334807b061c0b44037812e0d9a00fc097054d006e0488565000b001401b801f007a0cac17482e30482006a00fc19f008a047c08d801e808b0cac17483c4806f001401b803d800a067c08f811b005a11e400fc1ad15e20fe4051801e806f0cac013c0911785007e2628794800b067c02c80c7000a09a40138129013e013c0268487002e0c8c1a58091071e05c40f884590b5e0a4443d8a8f0632022c546400580b20114299802f012210e40d6803d033e05ac00281310aca09e40aa801f0609001602281ad033e024421c803d02de05c40938ae901b6001401b830902960c540254005833e049c0488045087206b401e816d02de05c4221805d08220c1c2b1800504b60554234824912e101160d6803d0122067c02c816f02d6031c022812700ca04e45748a0b002e025404280a9068e15940ac822f00970a1c546404582d6067c01e8131035a01640b6816f012205c40638065027202840d78565008a084428f84f100960b7c171830480970e340d18833101e221440583e90231011604881ad033e05ac09881af0aca05bc063838b041a2adc2438073008a0a24147829100a20c141fb8280807b067c02c816d02de05ac0488171018e06cc08e811f023600b4299804b070a0e2c01e8ae9156e282c030404b80b200b4299803705be0b842218113038e10442b181a6806f14d41c683590151007e0df8171000a067c07b81ad012205ac0b7816d0096007c45088e7111a009401b805a803f007c4c48a7f1502245c00e83e105e9007e09b801f02ae26542e080e70a9e266c12285630822034200fc01f006a14e402d859f00aa247202dc3eb0a720bd42cf8a9300ab2b0c5be404b89ea2712002c19f01ee06b420d8127022a142c265838f01e6001441789ab129220c44de814f003a268429c816f02da16942d389011372174c2be80331246092428081f3052a0a640e281c30ba2139a002c19f01ee045428584cb01e606b4071804b033e06b428584cb01ee045407980e3006a007c002817b02f202ac0568b830b5a16842b980550a72255a02ac44703f60d72002c01f033e049c0718251006a0e3c08a841b01ee024c0e0824901c216b42d883790ae6174c0ff800500b612140be84ad015a191c02a8441027e112440081f480b70654035805b00f5038e0cf812701ee04dc0b8816d01c60dec00f837886f700d45c980e11486070453940e394d6262451e81c10492038a1bcc41b0b5a16841c7819f01ee14e40ab85bf0c9212ca079c0f31142239c459816f02e20fac012888d05ea23d21bbc22903fe2f5c19a42eb85d605a21b8c22903fe0cd45eb8562841f083c19a436d900a0cba04dc505074a026a08bc409022d0cd619a874686d70a6c10f436785120d821aec1af03590d4e231835a8687019c05c43358e96004435e4333839a0c1a0e5c39103950c960e68302862f0e8c1a941f182e207c205ec0bd03590af61c888ae84d309a40ad4199805e0662148c291062d09ee148827a84ef0a4413b4111857a0442137c26f02210c3e187811085570aac08842ad855a0442135c26b02210abe157811085470a8c08842a185420442190c43302210c7e217811084db09b4088427184e20442188c43102210ace1598110856f0adc08842a985520442172c36d02210a261448110825704ac5ea4117818a045a029c0530b750a060d388f08217042c199810905010b0e1a78be2854f025408641ef901221ea0efc5630a9a102a0eac1d703a9073e1618a04837b0b942bb41a795120a6c53e419985ce1962078ca9501af23dc14d8a828007051400140b1842e1abc008870a801f0dc4088400381e20f4c1e383cf02d20dec0588003089a073c1df800f0322035c0b4400f82d21134078806307a60f1c1e7840d06f602c400181cf077e003c01f818d01af091c2b280d6801f003c1918b7f0746195a058c1e702d20f3c1e983c708ba03c41bd8325078e0f4c0b4844f089a0efc1fe800301620e32078c169089a113c1e383bf0621000e0b483c7077e113422780030622019a001c1690642) (ReplayFast.packedGroup 6 0x129c1a24065894e1072030c4a707bd017e25382c880bb129c5e94057894e0f32026c4a715c900f61d98334807718a419a4039867e297a01bc3d50eb900ae01582e90036032c03282e7035e034c23c838106c6249c3ab835b020a1e0a015c02b006e06e4015801b00720c6c07f88648073006c07f8862806f0d4401c402b80360ba4294802b012200f2015c01b05d200ac01b80d9041614a422c810f02420784048838f0ac6285c5158465168100de00d82e90dee12f418d8529056100ae17482e7003600dc24986f7097a258418d8529007600ac15d82928077006c10c8292806f019400d82e904ae0b7c173829700ae035406e83bd078200ec02e8389070a116455b8061033603b409980a703ee141c026803680bb0b7c173801b0a6a017416f8535063616bc1aa8091057100ee294803b0a6a01761a7885505f60dac42c405785d20b9c00d80bd03ce078c01e821905360d8c26381ce807b158c1b1403b874a14a41c6403986ae0c6a017c1fb07761afa00bc993138203f454440099326270448d80cd13e1001e0178007002e0d04048800103de019c519831d0122065c00f8ba706ca002200bc00702ca0004048838f0aca11f2003c001000e0bbc01c803100060584175803c800f001c07b8056800f005c003818d000200ec0b082ee807700c400180010072001c12a809300ae0c7c190803b0abe289202bc067000200e417b8093055e162404883c880ab024449e403f81222efa003c007000200e401780670cb1001e00080390062000c0038067012622c417282ef012207a2003c31d002e000401c8031007e019c04982e500aa0bbc12b81690546007c0038185060e282c02e81db0aa2082202ac25d08ba02c410b82d9109e091201fc001007200c4001812f025a00fc0b482eb01260b9419081e8807f000401c80c702820614033809305ca0ccc151805d063a07dc00f8551048d005e0178016807b024423d4017800200e4033803100be03140018455081e03bc07684e5156e005a01dc409080500e61fb83f105dd004e0bd803c800f007c1be4001800205840098095055600040038189069608f2003c03100260b9c0008145012a0aac15082ad055200ec097818302fe001c01f83f7047a00e42ad828d07160c5c02a40398002031c0a18095055a00c400982ab00762f3c0a2812f000e00fc138801706460fdc0c1823d074a0b9c2a38565061e00e201fc0c7022d001e0008095055a0aac0188013007604bc0c18007012206641fb8563047900ee17380550026001c04a80a10002050401781bd066a0aac187838f0076027c0f2403b812a0e8c00382e70002050401786590286031c1568183059a129409c82dd0719004e0ad8000800f00040ad8095055a0aac0188013025e09ac0488315071e0aa40508001028605041378007066a031c1508161007e061403a83a9007608dc04d86e4807f00c404a82ad0556004c15480a1000205041358007018e024418a82a1025e0c241c583a3063a282c1c980a903b607540fc4013812a09ac0488315074600c415482ad055602840008145028209b4003831d018e0a840c083090716015a003c171030604bc0488335062a129404f81928003004c01882e70122000404a800704da01a40bd803e80d30c541a0849f094612941eb8563149a016c26d8454800f00c4173801300d2000404a82ab055a01dc048817702f60c54252807b0ac626ec0038a751226238c0a8898480f700c40b2807784fa05a2034c2ff06be12d40b4401380020b9c050825d0026065c034806b00ee01ec2c085830bfa189404487090d621c4c1cf8395157901de173801301220c540348075012a0a843038197055a0aa418e826f0682005c00f8ab705fa02a40eb81f880d30d0404a82a105ce004c048831506120e2c0cb82ad055201a40ca80770332282c1c981db015207440fc407780d20254150803105ce004c048831506120b041c780a1032e0aac156825d07b20fdc1fd826d00ee13d40758a9d0a6212e44cd891f138a077454c40778e2e1c3419e808880d302540098091071e0004155817300d20fdc2b28a7114ee12a453a4069812a0a841738091062a0c241c582c304e60e8c154819900af2e9c1c980e906c2135c1eb401380260e6c0c78031005e05a413e83f70006025415582ad0552017c02b8bcf01de005c1eb833109b62ada02bc03102d20fdc1738455006205a422e800300020b9c050825d00ae0e941d1809680af09f418e83f7012a0a7418784d90071004e01882e7012a05a41fb827d002601d402ac0910629004e02b831d00ee0e8c1878656800306b401882e70002004c01fc0a302d1004e000801300620b9c04a82ab055a02440be8177062a12942b1800792b623044f989071346007401981ec8003004c003834105ce024418a81970002028404a82a10c0e00bc1d182e7055a0aa400f8361015200fc136805500d601d403d84870b06075c31286e501121c0411886b080ab0e8c1148195061201a41c586e50766015201fc0a1012a0a8415682a90332115426f83a3003e0d841be84f703d6085c058887304c21c0c359806b016618f4204400780620b9c001816907ee001c4e84013802608a40ff833508a611ac241803105ce0254154837704260e2429580ab02d206440c6852d005e00fc0418434815708a4109838b08a6))) (q (q (ReplayFast.packedGroup 6 0x16ec047856c8033059c0084015801a0e840578207040a1f3a008c015003605940068019002a006c0088007010a05dc0098027071600f411689b514da279c488897f05da24c2013c3250606024c0288349009d006600a801b00b6004200ac003001a00445018963002a0064510892901ea16942ec8225045a283c0098006803300540b083a300ee0dbc03a40118006003400283a10022280c50c8963002a094c05d80250032009c4e58929053e167c2d28aeb0b1a1764112822d015e08141cf806d036a04f404782c5057e1654453808c804f00540b04019800600340088a1912c6009405d8253002a280c510825700c624a407a859f0b4a1764112822d015e283c1cf8013036a01fc11c40118036009c0b280050036004452789751216006403680d102b6277c029813c8023006c0088987122a29ec036800501a2056c49a82f113d9004600d8011000608942eb85d515ba2bac14f80288023003411680af073e00b4006898f004a02ec129801b053e167c0da808f057e1664326858315d601f40ad8047005e004446f80c6805b0034116802d02da001400682d305a201b4057801b074200bc59f82050b762b742c5829f103624841c180230b3a021c04782be805f003400d8063045a00b41298953124a02ec012829f0b3e06d403f808113a6032400982ca805b006c488897f14da01b414f859f15d6056c59f89e6804f0034035825f001a05e40138a4f12ea2924118802d11ae05d44d680fb006a2e94067402d801a05e4052834b147d009e0018005001a05e411285d70baa2b745758029053e29a411a843d004d00a623f815b0c5e254a00ac0f30485004620d828502250036001875e80030444000821e8007000c002c0ad017a0044058400381de000c00282450c420ec40064003800610f43ae8095048a187c2208005002a1a74013c04b0f2d005601380050006025402580150f65009e0028003069600ec0134015848a18842fe839906a60052013c2450c4217f41cc83530f2e005658a81c8800b0044001c3990d962dac31083b1000600bc06d400387321b2c5b586250c9a188c30d86210762187c220836900060d2c00a8027075a03542dc8004804f0e64345868d00961b5c06080ed161100561a980f301be2b442848a44801b00dc06d40058d9e00ec35d4003869600840018015001a03cc00280f3004e046c1b18059005a03fa013c4cf01e600a40788a83012a032c01c8a9b0dd20cdc3ac81a5126e1d5c07c82f8801b00840018015007e010401380391536266c0a98001001a2a0c14f85a70be624dc541832707ce031406b81250dd90106010803f008228744b48025053e16942c6892b0a2a0232020c001144900fe010816302ce02aa00ac02108ba0e5c0558163004211740a980a70042000c22e8397007e02ac0ad815300020d4c02080a5035a0054061404188ba0e5c0cb80aa807f003c22e80a702a5003619680a705c9000e010800308ba02ac22d81270042000c22e835302a603a402f832f00f612e40068a67125e038c529400d86a603341cb8531133a2a1406180490675000e0108003001a02ac00d815a801b000c01080ab024e000c0108a9b110200642de81f9174e02641ce821b02a6022415240038082106c001821b01961d6412286250c9a02ca001c065089a11441f6803f00ba0d04045809703a206dc006809d01e6009c001403387ee0374003402180660fbc021812704460082021c4f100660fbc111805505ca00840918b61009a05a402c80ff0376149404d834b0106011443d801f00d100ce1a5804d0066126c002c005013d00ce278834b00660114512812500e60fec2f584d900850116053800100cd010e512815b04020282019c0a50682013427881f906960c741b780b506da026426d840f0a420c4c08580f70086076a00ec969020a05a40a28045121228ac1f28a0d119a00740198107134e051c54f859f15860b3c07280e1145a10040c38a1703fa08ac4fd83d101561cb2083c105028a011451583e5141a104c0bf8a1703fa27ec1e880ab044e08b4124822b13fe074c3684105941a03cc0aa8a2a820311f41ad402b80560bda053c02b014e0d6a07fc02b0a65028e1ad802b014503f60e5835a81f305241ad409f813e0d6a07bc02b0299026e1ad802b013503ce01581a0801700ac00540ef8056149a076c2b506b50306060835a8107020c1ad407b80f60d6a03ac35b005601d2034c06906b502de05b835a81d7092c1ad40e98056125a073c02b08a90196015806506b50186030835a80bf017c1ad40e38056093206fcbdb06b501761ad802b00b9015e02b835a807f00ac01f404d86b600ac02640278056009a06ec35b00562e0206dc67106b503665b8835a81ab2c5c1ad40d38a6e0d6a068c45f06b50336230835a819700ac3a940c7895a0d6a062c42506b5030e01586ea817b00ac3b740b989620d6a059c4b306b502c60158770815b00ac361409580560d6c04a813480cf0b94197402b8056019a042c17d000d00ae00d835b00560212055ca2f141a14c4515405b82e2001a015c02b00cd0056185810b043e05cc00a81d300b502162538084814f129c13340a3894e0c52050c2150669027e25382c68137129c1a6409784260cd204ac4a70871024621383348113076419a4083894e04ea03dc4a7025501d625383f480d3) (ReplayFast.packedGroup 4 0xd6103800c80632bd4002402f96160012016ca3f001900a61688004804f0e44002400380060892011c2d30009007e00187ea803b000c3f9401980061dea007c0030db1002e00186da800300640e6800b000a000c000400b800a002c079821d069628aa005c01b000a000c00c81cd0003003c00080470442002a00cc0050006106c00c80df0ca2153c122878a803300640cb8003001600141d181cd00220adc159841b04c20e441d586250c9a034c1c3801d00ae0014001800d0022106c13081cd07220eac312864d01a60e2c1c3862b0b920acc15b83a3003e02a41b081eb09ee062c12782630f6208b4048401d800a000c1c8868f0d6a007c054836103d613dc06c86dc8033000c00882b305560adc04d801910a6007c05486d900420d2c28a40198006003404d801900220acc15b841b039a008c1848273003a0e2c188834b00160b5c186801f015207ac0814023800a003400184850172191c328815d0a9e091425287f2803b006400882b3056e07341d182c304e6019404d834b003a007c0304019800a000c03582610015004600880030d9900561a58a248023006400880150036058a00ac0050006280c42b8a21125208740188a1904a60b44169802302be272c0d88005001a02fc10e83a1015e081400a857100de01b42ca8b3f057e)) (q (ReplayFast.packedGroup 3 0x182400e859d006a012a001c001014e004400c8001004e0e9c31085fd0c3e1804017803700620014242800f000e214a000c34b0046000c01c80150002028c0b1800904da001c009802d0042039a004c0a3001200ac0bb81008013028c02d802b0202005c0be80088047000c01c8032800700e400a81650002028c01c801502c6264c53e802514b621e443b8a8d0052008c0ad89f1053e167c2d28ac315d617640018301040a080c2fb857f0c8e00ec023817300f20b6c4e0403b91e2044c20d81730172270407d828a802b000405180148073000400dc0f301ee028c00d8a20800b03f4002400d816e003201bc0eb0009) (ReplayFast.packedGroup 0 0x10006002c05380110036007c017800d00e2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17001 : (runProg 6 (evenMask 217) (s17001,get4 s17001 0) p17001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [18, 53] [40] 0 0 (by decide))
  have Z6387 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h40 h64 h70 h76 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s17001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6005 u40 40),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1471,(R (R Z7653 u24 24) u94 94),Z1471,Z1471⟩,Z2575,Z3680⟩,⟨⟨(R u1 Z414 1),(R Z6698 u64 64),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u43 Z1789 43),Z7827,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2784 u126 126),Z3886⟩,⟨⟨Z998,Z7091,Z998,Z998⟩,Z2043,(R u107 Z3041 107),(R (R Z5377 u96 96) u112 112)⟩,⟨⟨(R u87 Z1186 87),Z7463,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u45 Z2311 45),Z3393,(R (R Z5639 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6332,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z7674 u24 24) u40 40),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,Z2645,Z3759⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z6789,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,Z1864,(R u87 Z2831 87),(R (R (R Z4463 u26 26) u90 90) u126 126)⟩,⟨⟨Z1029,(R (R Z7196 u40 40) u74 74),Z1029,Z1029⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3119 45),(R (R Z5437 u26 26) u90 90)⟩,⟨⟨Z1254,Z7497,Z1254,Z1254⟩,(R u45 (R u43 Z2395 43) 45),Z3489,(R Z5664 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1611,(R Z7762 u64 64),Z1611,Z1611⟩,Z2681,Z3818⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1890,Z2880,(R (R (R Z5238 u26 26) u79 79) u90 90)⟩,⟨⟨(R u87 Z1070 87),(R Z7402 u94 94),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u43 Z2224 43),(R Z3235 u64 64),(R (R (R Z5598 u26 26) u90 90) u96 96)⟩,⟨⟨Z1365,(R (R Z7556 u40 40) u64 64),Z1365,Z1365⟩,(R u113 Z2508 113),Z3533,(R Z5716 u96 96)⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(R Z6482 u24 24),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1748,(R Z7791 u94 94),Z1748,Z1748⟩,Z2745,Z3860⟩,⟨⟨(R Z957 u23 23),Z6858,(R Z957 u23 23),(R Z957 u23 23)⟩,(R u70 Z1976 70),Z2947,(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R u70 Z1131 70),(R Z7427 u24 24),(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u107 Z2241 107),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R Z5616 u26 26) u90 90) u96 96)⟩,⟨⟨Z1407,(R Z7601 u94 94),Z1407,Z1407⟩,(R u49 Z2526 49),Z3614,(R (R Z5788 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6012,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1503,(R (R Z7657 u24 24) u94 94),Z1503,Z1503⟩,(R u49 Z2588 49),Z3688⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R Z6712 u64 64),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z7836 u40 40) u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2792,(R (R (R Z4204 u26 26) u79 79) u90 90)⟩,⟨⟨Z1005,(R (R Z7117 u24 24) u64 64),Z1005,Z1005⟩,Z2048,Z3067,(R Z5392 u112 112)⟩,⟨⟨(R u87 Z1190 87),Z7470,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2323 109),Z3413,(R (R (R (R Z5644 u26 26) u90 90) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6354 u24 24),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1572,(R (R Z7681 u24 24) u64 64),Z1572,Z1572⟩,Z2650,Z3763⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z6796,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,Z1874,Z2841,(R Z4603 u112 112)⟩,⟨⟨Z1034,(R (R (R Z7232 u24 24) u40 40) u74 74),Z1034,Z1034⟩,Z2176,(R u109 Z3147 109),(R (R Z5442 u26 26) u90 90)⟩,⟨⟨(R Z1279 u26 26),Z7526,(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R (R Z2458 u16 16) u64 64),Z3496,(R Z5675 u112 112)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z6438,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1626,(R (R Z7770 u40 40) u94 94),Z1626,Z1626⟩,(R u49 Z2699 49),Z3827⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6824 u24 24),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 Z1930 109),Z2884,(R (R (R Z5243 u26 26) u79 79) u90 90)⟩,⟨⟨Z1077,Z7407,Z1077,Z1077⟩,(R u107 Z2228 107),Z3239,(R (R Z5604 u26 26) u90 90)⟩,⟨⟨Z1369,(R Z7571 u24 24),Z1369,Z1369⟩,(R u113 Z2512 113),Z3559,(R Z5738 u112 112)⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),(R Z6588 u94 94),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1756,(R Z7797 u40 40),Z1756,Z1756⟩,Z2754,Z3864⟩,⟨⟨(R Z962 u23 23),(R Z6869 u40 40),(R Z962 u23 23),(R Z962 u23 23)⟩,(R u70 Z1985 70),(R Z2970 u26 26),(R (R (R Z5342 u26 26) u90 90) u96 96)⟩,⟨⟨(R Z1143 u94 94),(R (R Z7433 u24 24) u64 64),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u43 Z2248 43),Z3318,(R (R (R Z5623 u26 26) u90 90) u126 126)⟩,⟨⟨Z1412,Z7608,Z1412,Z1412⟩,(R u49 Z2531 49),Z3620,(R Z5843 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6182 u74 74),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1515 u77 77) u94 94),(R Z7662 u24 24),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,(R u113 Z2604 113),Z3713⟩,⟨⟨(R u43 Z530 43),Z6779,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1837,(R (R Z7842 u40 40) u64 64),Z1837,Z1837⟩,(R u87 Z2817 87),(R (R (R Z4430 u26 26) u90 90) u96 96)⟩,⟨⟨Z1020,(R Z7146 u40 40),Z1020,Z1020⟩,Z2087,(R Z3077 u64 64),Z5402⟩,⟨⟨(R u87 Z1198 87),(R Z7476 u40 40),(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u45 Z2331 45),Z3420,(R (R (R Z5648 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6387,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1578,(R Z7711 u64 64),Z1578,Z1578⟩,Z2670,Z3769⟩,⟨⟨Z738,Z6801,Z738,Z738⟩,Z1879,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z5203 u79 79) u112 112)⟩,⟨⟨Z1039,(R (R Z7266 u40 40) u74 74),Z1039,Z1039⟩,(R (R Z2204 u74 74) u110 110),Z3176,(R (R Z5587 u26 26) u90 90)⟩,⟨⟨Z1299,(R Z7535 u94 94),Z1299,Z1299⟩,(R u49 Z2491 49),Z3503,(R (R Z5705 u124 124) u126 126)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6458 u24 24) u94 94),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R Z7778 u94 94),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2714 113),Z3831⟩,⟨⟨(R Z907 u26 26),(R Z6842 u40 40),(R Z907 u26 26),(R Z907 u26 26)⟩,Z1949,Z2889,(R (R Z5256 u79 79) u126 126)⟩,⟨⟨Z1102,Z7415,Z1102,Z1102⟩,(R u107 Z2233 107),Z3250,(R (R (R Z5608 u26 26) u90 90) u96 96)⟩,⟨⟨Z1387,(R (R Z7577 u24 24) u64 64),Z1387,Z1387⟩,(R u113 Z2516 113),Z3581,(R Z5762 u96 96)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z6630 u40 40),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1773,(R Z7811 u64 64),Z1773,Z1773⟩,Z2764,Z3875⟩,⟨⟨(R u87 Z979 87),(R (R Z6873 u40 40) u64 64),(R u87 Z979 87),(R u87 Z979 87)⟩,(R Z2017 u40 40),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z5349 u26 26) u90 90) u124 124)⟩,⟨⟨(R u87 Z1178 87),(R Z7452 u64 64),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u107 (R u76 Z2277 76) 107),Z3323,(R (R (R Z5629 u26 26) u90 90) u124 124)⟩,⟨⟨Z1431,(R (R Z7622 u40 40) u64 64),Z1431,Z1431⟩,(R u113 Z2551 113),Z3637,(R (R (R Z5866 u112 112) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6304 u24 24),Z35,Z35⟩,⟨Z1521,(R (R Z7667 u24 24) u40 40),Z1521,Z1521⟩,(R u113 Z2617 113),Z3735⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z6784 u94 94),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1852,(R Z7850 u64 64),Z1852,Z1852⟩,(R u87 Z2822 87),(R (R (R Z4452 u26 26) u90 90) u112 112)⟩,⟨⟨Z1025,(R Z7159 u40 40),Z1025,Z1025⟩,(R (R Z2101 u72 72) u112 112),(R u45 Z3111 45),(R (R Z5431 u26 26) u90 90)⟩,⟨⟨(R u87 Z1231 87),Z7483,(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u45 Z2337 45),Z3464,(R (R (R Z5652 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6406,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1588,(R (R Z7740 u64 64) u94 94),Z1588,Z1588⟩,Z2677,Z3800⟩,⟨⟨(R Z749 u16 16),(R Z6809 u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1886,Z2873,(R (R (R Z5209 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1063 u23 23),(R (R Z7292 u64 64) u74 74),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u43 Z2214 43),(R Z3182 u64 64),(R (R (R Z5593 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1305 u90 90),Z7542,(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u49 Z2499 49),Z3519,(R Z5710 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z6474 u24 24),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7784 u40 40) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2725 113),Z3847⟩,⟨⟨Z932,(R Z6851 u94 94),Z932,Z932⟩,(R (R Z1966 u6 6) u40 40),(R u113 Z2924 113),(R (R Z5301 u79 79) u126 126)⟩,⟨⟨Z1122,Z7420,Z1122,Z1122⟩,(R u107 Z2237 107),Z3262,(R (R (R (R Z5612 u26 26) u90 90) u96 96) u112 112)⟩,⟨⟨Z1393,Z7593,Z1393,Z1393⟩,Z2522,Z3602,(R Z5773 u96 96)⟩⟩,⟨⟨⟨(R (R (R u8 (R Z376 u6 6) 8) u24 24) u40 40),(R (R Z6671 u40 40) u64 64),(R (R (R u8 (R Z376 u6 6) 8) u24 24) u40 40),(R (R (R u8 (R Z376 u6 6) 8) u24 24) u40 40)⟩,⟨Z1780,(R Z7817 u64 64),Z1780,Z1780⟩,Z2779,Z3882⟩,⟨⟨Z991,(R Z6883 u64 64),Z991,Z991⟩,Z2022,(R u43 Z3005 43),(R Z5363 u96 96)⟩,⟨⟨(R u87 Z1182 87),(R Z7457 u94 94),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u45 Z2306 45),Z3333,(R (R (R Z5635 u26 26) u90 90) u124 124)⟩,⟨⟨(R (R (R Z1461 u90 90) u96 96) u124 124),(R Z7632 u64 64),(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,(R u113 Z2555 113),Z3654,Z5976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6006 u40 40),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1474,(R (R (R Z7654 u24 24) u40 40) u94 94),Z1474,Z1474⟩,(R u49 Z2576 49),Z3683⟩,⟨⟨(R u65 Z446 65),(R Z6700 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1807,(R Z7829 u64 64),Z1807,Z1807⟩,(R Z2786 u126 126),(R (R (R Z4201 u26 26) u79 79) u90 90)⟩,⟨⟨Z999,(R Z7098 u94 94),Z999,Z999⟩,Z2044,(R u107 Z3042 107),(R (R Z5379 u96 96) u124 124)⟩,⟨⟨(R u87 Z1187 87),Z7464,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u45 Z2312 45),Z3395,(R (R (R Z5641 u26 26) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6346 u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1541 u26 26),(R (R Z7675 u24 24) u40 40),(R Z1541 u26 26),(R Z1541 u26 26)⟩,Z2646,Z3760⟩,⟨⟨(R u76 Z599 76),(R Z6792 u64 64),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1866,(R u87 Z2832 87),(R Z4534 u112 112)⟩,⟨⟨Z1030,(R Z7211 u74 74),Z1030,Z1030⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3121 45),(R (R (R Z5438 u26 26) u90 90) u112 112)⟩,⟨⟨(R Z1275 u26 26),(R Z7500 u64 64),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3491,(R Z5666 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6426 u40 40),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1613 87),Z7763,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2682 49),Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6819 u24 24),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z1892 45),Z2881,(R (R (R Z5239 u26 26) u79 79) u90 90)⟩,⟨⟨(R u87 Z1071 87),Z7403,(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u43 Z2225 43),(R Z3236 u64 64),(R (R Z5600 u26 26) u90 90)⟩,⟨⟨Z1366,(R Z7560 u64 64),Z1366,Z1366⟩,(R u113 Z2509 113),Z3553,(R Z5720 u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z6490 u24 24) u64 64),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1749,(R (R Z7793 u64 64) u94 94),Z1749,Z1749⟩,Z2748,Z3861⟩,⟨⟨(R Z958 u23 23),(R Z6862 u64 64),(R Z958 u23 23),(R Z958 u23 23)⟩,(R u70 Z1979 70),Z2952,(R Z5317 u96 96)⟩,⟨⟨(R u70 Z1133 70),(R (R Z7428 u24 24) u40 40),(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u43 Z2243 43),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z5617 u26 26) u90 90)⟩,⟨⟨Z1408,(R Z7602 u94 94),Z1408,Z1408⟩,(R u49 Z2528 49),Z3616,(R Z5802 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6028 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1507,(R (R Z7658 u24 24) u94 94),Z1507,Z1507⟩,(R u49 Z2591 49),Z3707⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z6742 u40 40),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u107 Z1827 107),(R Z7837 u40 40),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2795,(R (R Z4213 u79 79) u96 96)⟩,⟨⟨Z1009,(R (R Z7139 u40 40) u94 94),Z1009,Z1009⟩,Z2076,(R Z3073 u64 64),(R Z5394 u124 124)⟩,⟨⟨(R u87 Z1194 87),(R Z7473 u64 64),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u109 Z2325 109),Z3415,(R (R (R (R Z5645 u26 26) u90 90) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6378 u40 40),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1573,(R (R Z7684 u24 24) u64 64),Z1573,Z1573⟩,Z2651,Z3764⟩,⟨⟨(R u45 Z631 45),(R Z6797 u94 94),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1875,(R (R Z2861 u40 40) u64 64),(R (R (R Z5195 u26 26) u79 79) u90 90)⟩,⟨⟨Z1035,(R (R (R Z7237 u24 24) u64 64) u74 74),Z1035,Z1035⟩,Z2178,(R u109 Z3150 109),Z5453⟩,⟨⟨Z1292,Z7527,Z1292,Z1292⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3498,(R Z5693 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6442,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7772 u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2708 113),Z3828⟩,⟨⟨(R Z904 u26 26),(R Z6825 u24 24),(R Z904 u26 26),(R Z904 u26 26)⟩,(R u109 Z1931 109),Z2885,(R (R (R (R Z5244 u26 26) u79 79) u90 90) u124 124)⟩,⟨⟨Z1093,(R Z7410 u64 64),Z1093,Z1093⟩,(R u107 Z2229 107),Z3242,(R (R (R Z5605 u26 26) u90 90) u124 124)⟩,⟨⟨Z1371,(R (R Z7572 u24 24) u40 40),Z1371,Z1371⟩,(R u113 Z2513 113),Z3560,(R Z5741 u126 126)⟩⟩,⟨⟨⟨Z300,(R Z6594 u94 94),Z300,Z300⟩,⟨Z1768,Z7799,Z1768,Z1768⟩,Z2755,Z3866⟩,⟨⟨(R u87 Z967 87),(R Z6870 u40 40),(R u87 Z967 87),(R u87 Z967 87)⟩,(R u70 Z1988 70),(R Z2972 u26 26),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R u87 Z1175 87),(R Z7444 u94 94),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u43 Z2250 43),Z3320,(R (R Z5624 u26 26) u90 90)⟩,⟨⟨Z1413,(R Z7611 u64 64),Z1413,Z1413⟩,(R u49 Z2532 49),Z3632,(R (R Z5845 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6296,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1516 u77 77) u94 94),(R Z7663 u24 24),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,(R u113 Z2605 113),Z3716⟩,⟨⟨(R u43 Z531 43),Z6780,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1840,Z7843,Z1840,Z1840⟩,Z2819,(R (R (R Z4449 u26 26) u90 90) u112 112)⟩,⟨⟨Z1021,(R Z7151 u64 64),Z1021,Z1021⟩,(R (R Z2097 u72 72) u112 112),(R Z3078 u64 64),(R Z5403 u112 112)⟩,⟨⟨(R u87 Z1199 87),(R (R Z7478 u40 40) u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u45 Z2332 45),Z3460,(R (R Z5649 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6400 u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1579,(R (R Z7722 u40 40) u64 64),Z1579,Z1579⟩,Z2673,Z3773⟩,⟨⟨(R Z746 u16 16),Z6802,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1880,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z5205 u79 79) u124 124)⟩,⟨⟨Z1040,(R (R Z7271 u64 64) u74 74),Z1040,Z1040⟩,(R (R Z2206 u74 74) u110 110),(R Z3179 u64 64),(R (R (R Z5588 u26 26) u90 90) u96 96)⟩,⟨⟨(R Z1301 u90 90),(R (R Z7538 u64 64) u94 94),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u49 Z2492 49),Z3505,(R Z5706 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z6460 u24 24) u94 94),Z194,Z194⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7781 u64 64) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2718 113),Z3832⟩,⟨⟨(R Z908 u26 26),Z6843,(R Z908 u26 26),(R Z908 u26 26)⟩,Z1960,(R u49 Z2898 49),(R (R Z5270 u79 79) u96 96)⟩,⟨⟨Z1104,(R Z7417 u40 40),Z1104,Z1104⟩,(R u107 Z2234 107),Z3258,(R (R (R Z5609 u26 26) u90 90) u96 96)⟩,⟨⟨Z1388,(R Z7582 u40 40),Z1388,Z1388⟩,(R u113 Z2517 113),Z3585,(R Z5764 u96 96)⟩⟩,⟨⟨⟨(R u87 Z342 87),Z6648,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1774,Z7812,Z1774,Z1774⟩,Z2770,Z3878⟩,⟨⟨(R u87 Z980 87),(R Z6877 u64 64),(R u87 Z980 87),(R u87 Z980 87)⟩,(R Z2018 u40 40),(R (R Z2996 u90 90) u124 124),(R (R (R Z5350 u26 26) u90 90) u126 126)⟩,⟨⟨(R u87 Z1179 87),(R Z7453 u94 94),(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u45 Z2299 45),Z3324,(R (R (R Z5630 u26 26) u90 90) u126 126)⟩,⟨⟨(R (R Z1434 u12 12) u26 26),(R Z7626 u64 64),(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,(R u113 Z2552 113),Z3639,(R (R Z5868 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6325 u40 40),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1523,(R Z7669 u24 24),Z1523,Z1523⟩,Z2628,Z3741⟩,⟨⟨(R u107 Z554 107),Z6785,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1853,(R Z7851 u64 64),Z1853,Z1853⟩,(R u87 Z2823 87),(R (R (R Z4458 u26 26) u90 90) u124 124)⟩,⟨⟨Z1026,(R (R Z7162 u40 40) u64 64),Z1026,Z1026⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3113 45),(R (R Z5432 u26 26) u90 90)⟩,⟨⟨(R u87 Z1234 87),(R Z7485 u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u45 (R u43 Z2383 43) 45),Z3465,(R Z5653 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6410,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1591,Z7741,Z1591,Z1591⟩,(R Z2678 u124 124),Z3810⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6812 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1887,Z2875,(R (R (R Z5235 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1064 u23 23),Z7398,(R Z1064 u23 23),(R Z1064 u23 23)⟩,(R u43 Z2221 43),(R Z3184 u64 64),(R (R (R Z5595 u26 26) u90 90) u124 124)⟩,⟨⟨Z1306,(R Z7545 u64 64),Z1306,Z1306⟩,(R u49 Z2505 49),Z3521,(R Z5711 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z6476 u24 24),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7786 u40 40) u64 64) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2726 113),Z3854⟩,⟨⟨(R Z933 u90 90),(R Z6852 u94 94),(R Z933 u90 90),(R Z933 u90 90)⟩,(R (R Z1967 u6 6) u40 40),(R u113 Z2928 113),(R (R (R Z5305 u79 79) u112 112) u126 126)⟩,⟨⟨(R u70 Z1124 70),(R Z7422 u64 64),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u107 Z2238 107),Z3263,(R (R (R Z5613 u26 26) u90 90) u96 96)⟩,⟨⟨Z1394,(R Z7596 u64 64),Z1394,Z1394⟩,(R u49 Z2523 49),Z3609,(R Z5778 u96 96)⟩⟩,⟨⟨⟨(R (R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24) u40 40),(R (R Z6672 u40 40) u64 64),(R (R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u6 6) 8) u16 16) u24 24) u40 40)⟩,⟨Z1781,(R Z7819 u40 40),Z1781,Z1781⟩,(R Z2781 u126 126),Z3883⟩,⟨⟨Z992,Z7069,Z992,Z992⟩,Z2025,(R u43 Z3009 43),Z5367⟩,⟨⟨(R u87 Z1183 87),(R Z7458 u94 94),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u45 Z2308 45),Z3337,(R (R (R Z5636 u26 26) u90 90) u126 126)⟩,⟨⟨Z1466,(R (R Z7642 u24 24) u64 64),Z1466,Z1466⟩,(R u113 Z2556 113),Z3656,Z5978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6007 u40 40),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1475,(R (R Z7655 u24 24) u94 94),Z1475,Z1475⟩,(R u49 Z2578 49),Z3684⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R Z6708 u64 64),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R u107 Z1815 107),(R Z7832 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787,(R (R (R Z4202 u26 26) u79 79) u90 90)⟩,⟨⟨Z1003,Z7103,Z1003,Z1003⟩,Z2046,(R u107 Z3044 107),(R Z5381 u96 96)⟩,⟨⟨(R u87 Z1188 87),(R Z7467 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u109 Z2320 109),Z3399,(R (R Z5642 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6348 u64 64),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (R Z7677 u24 24) u40 40) u64 64),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,Z2647,Z3761⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z6793,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,Z1869,(R u87 Z2833 87),(R Z4585 u96 96)⟩,⟨⟨Z1032,(R (R Z7221 u40 40) u74 74),Z1032,Z1032⟩,Z2155,(R u109 Z3143 109),(R (R (R Z5440 u26 26) u90 90) u124 124)⟩,⟨⟨(R Z1276 u26 26),(R Z7507 u24 24),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u109 (R u107 Z2420 107) 109),Z3493,(R (R Z5670 u96 96) u126 126)⟩⟩,⟨⟨⟨Z139,Z6430,Z139,Z139⟩,⟨(R u87 Z1616 87),(R Z7765 u64 64),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2688 49),Z3825⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6820 u24 24) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z1898 45),Z2882,(R (R (R Z5241 u26 26) u79 79) u90 90)⟩,⟨⟨(R u87 Z1072 87),(R Z7405 u40 40),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2226 107),Z3237,(R (R Z5602 u26 26) u90 90)⟩,⟨⟨Z1367,(R Z7563 u64 64),Z1367,Z1367⟩,(R u113 Z2510 113),Z3555,(R Z5733 u112 112)⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(R (R Z6492 u24 24) u64 64),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1754,(R (R Z7795 u64 64) u94 94),Z1754,Z1754⟩,Z2749,Z3862⟩,⟨⟨(R Z959 u23 23),(R Z6863 u40 40),(R Z959 u23 23),(R Z959 u23 23)⟩,Z1981,Z2957,(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R u70 Z1137 70),(R Z7429 u24 24),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u43 Z2245 43),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R Z5620 u26 26) u90 90) u112 112)⟩,⟨⟨Z1409,(R (R Z7604 u64 64) u94 94),Z1409,Z1409⟩,(R u49 Z2529 49),Z3618,(R (R Z5830 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6118,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1510,(R (R (R Z7659 u24 24) u64 64) u94 94),Z1510,Z1510⟩,(R u113 Z2602 113),Z3708⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z6744,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨(R u107 Z1828 107),(R (R Z7839 u40 40) u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2810 u23 23),(R (R Z4215 u79 79) u96 96)⟩,⟨⟨Z1016,(R Z7141 u94 94),Z1016,Z1016⟩,Z2078,(R Z3074 u64 64),(R Z5395 u126 126)⟩,⟨⟨(R u87 Z1196 87),(R Z7474 u40 40),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3417,(R (R (R Z5646 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z6384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1575,(R (R Z7686 u24 24) u64 64),Z1575,Z1575⟩,Z2652,Z3765⟩,⟨⟨(R u45 Z633 45),Z6798,(R u45 Z633 45),(R u45 Z633 45)⟩,Z1876,(R (R Z2863 u24 24) u40 40),(R (R Z5198 u79 79) u96 96)⟩,⟨⟨Z1036,(R (R Z7261 u74 74) u94 94),Z1036,Z1036⟩,(R Z2202 u110 110),(R u109 Z3151 109),(R Z5454 u96 96)⟩,⟨⟨Z1293,(R (R Z7533 u40 40) u94 94),Z1293,Z1293⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3500,(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z6446 u64 64),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z7775 u64 64) u94 94),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2712 113),Z3829⟩,⟨⟨(R Z905 u26 26),(R (R Z6828 u24 24) u64 64),(R Z905 u26 26),(R Z905 u26 26)⟩,Z1939,Z2886,(R (R (R (R Z5245 u26 26) u79 79) u90 90) u126 126)⟩,⟨⟨Z1095,(R Z7411 u24 24),Z1095,Z1095⟩,(R u107 Z2230 107),Z3244,(R (R (R Z5606 u26 26) u90 90) u126 126)⟩,⟨⟨Z1383,(R Z7573 u24 24),Z1383,Z1383⟩,(R u113 Z2514 113),Z3572,(R Z5743 u112 112)⟩⟩,⟨⟨⟨(R u8 Z302 8),(R (R Z6598 u64 64) u94 94),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1771,(R Z7804 u40 40),Z1771,Z1771⟩,Z2756,Z3868⟩,⟨⟨(R u87 Z968 87),(R Z6871 u40 40),(R u87 Z968 87),(R u87 Z968 87)⟩,(R Z1990 u110 110),(R (R Z2993 u124 124) u126 126),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u87 Z1176 87),Z7448,(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u107 Z2270 107),Z3321,(R (R Z5626 u26 26) u90 90)⟩,⟨⟨Z1420,(R Z7612 u40 40),Z1420,Z1420⟩,(R u113 Z2549 113),Z3633,(R Z5853 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6298,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1517 u77 77) u94 94),(R Z7664 u24 24),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z6781 u24 24),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1841,(R Z7845 u64 64),Z1841,Z1841⟩,(R u87 Z2820 87),(R (R (R Z4450 u26 26) u90 90) u112 112)⟩,⟨⟨Z1022,(R Z7152 u40 40),Z1022,Z1022⟩,(R (R Z2099 u72 72) u112 112),Z3105,(R (R Z5409 u112 112) u124 124)⟩,⟨⟨(R u87 Z1200 87),Z7479,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u45 Z2334 45),Z3462,(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6402 u24 24),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1582,(R Z7732 u64 64),Z1582,Z1582⟩,(R Z2675 u124 124),Z3793⟩,⟨⟨(R Z747 u16 16),(R Z6805 u64 64),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1881,Z2869,(R (R Z5206 u79 79) u126 126)⟩,⟨⟨Z1041,(R (R Z7272 u40 40) u74 74),Z1041,Z1041⟩,(R u43 Z2212 43),(R Z3180 u64 64),(R (R Z5590 u26 26) u90 90)⟩,⟨⟨(R Z1302 u90 90),(R Z7540 u40 40),(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u49 Z2495 49),Z3506,(R Z5707 u126 126)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6466 u24 24),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z7782 u40 40) u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2719 113),Z3842⟩,⟨⟨(R Z930 u90 90),(R Z6847 u64 64),(R Z930 u90 90),(R Z930 u90 90)⟩,(R Z1964 u40 40),(R u49 Z2902 49),(R (R Z5273 u79 79) u96 96)⟩,⟨⟨Z1113,Z7418,Z1113,Z1113⟩,(R u107 Z2235 107),Z3260,(R (R (R Z5610 u26 26) u90 90) u96 96)⟩,⟨⟨Z1389,(R Z7587 u64 64),Z1389,Z1389⟩,(R u113 Z2518 113),Z3598,(R (R Z5766 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u87 Z345 87),(R Z6662 u40 40),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1778,(R Z7814 u64 64),Z1778,Z1778⟩,Z2772,Z3880⟩,⟨⟨Z986,Z6878,Z986,Z986⟩,(R Z2020 u40 40),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u87 Z1180 87),(R (R Z7455 u40 40) u94 94),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u45 Z2300 45),Z3325,(R (R Z5631 u26 26) u90 90)⟩,⟨⟨(R (R Z1436 u12 12) u26 26),Z7627,(R (R Z1436 u12 12) u26 26),(R (R Z1436 u12 12) u26 26)⟩,(R u113 Z2553 113),Z3641,(R (R Z5872 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6326 u40 40),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1528,(R (R Z7672 u24 24) u64 64),Z1528,Z1528⟩,Z2633,Z3756⟩,⟨⟨(R u107 Z558 107),(R Z6787 u40 40),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1858 u40 40),(R Z7852 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u87 Z2828 87),(R (R (R Z4460 u26 26) u90 90) u124 124)⟩,⟨⟨Z1027,Z7163,Z1027,Z1027⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3115 45),(R (R (R Z5433 u26 26) u90 90) u96 96)⟩,⟨⟨Z1240,(R Z7488 u64 64),Z1240,Z1240⟩,(R u45 (R u43 Z2393 43) 45),Z3467,Z5657⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6414 u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1594 u23 23),Z7750,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R Z2679 u124 124),Z3811⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6813,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1888,Z2876,(R (R (R Z5236 u26 26) u79 79) u90 90)⟩,⟨⟨(R Z1065 u23 23),(R Z7399 u24 24),(R Z1065 u23 23),(R Z1065 u23 23)⟩,(R u43 Z2222 43),(R Z3232 u64 64),(R (R (R Z5596 u26 26) u90 90) u126 126)⟩,⟨⟨Z1360,Z7548,Z1360,Z1360⟩,(R u113 Z2506 113),Z3522,(R (R Z5712 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6478 u24 24),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1731,(R Z7787 u94 94),Z1731,Z1731⟩,Z2734,Z3858⟩,⟨⟨(R Z934 u90 90),(R (R Z6855 u64 64) u94 94),(R Z934 u90 90),(R Z934 u90 90)⟩,(R (R Z1969 u6 6) u40 40),(R u113 Z2937 113),(R (R (R Z5310 u79 79) u124 124) u126 126)⟩,⟨⟨Z1125,(R Z7424 u24 24),Z1125,Z1125⟩,(R u107 Z2239 107),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R (R Z5614 u26 26) u90 90) u96 96) u124 124)⟩,⟨⟨Z1395,(R Z7597 u94 94),Z1395,Z1395⟩,(R u49 Z2524 49),Z3610,(R (R Z5782 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24) u40 40),(R Z6688 u64 64),(R (R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z379 u6 6) 8) u16 16) u24 24) u40 40)⟩,⟨Z1782,(R (R Z7822 u40 40) u64 64),Z1782,Z1782⟩,(R Z2782 u126 126),Z3884⟩,⟨⟨Z993,(R Z7073 u94 94),Z993,Z993⟩,Z2029,(R u43 Z3018 43),(R Z5368 u112 112)⟩,⟨⟨(R u87 Z1184 87),(R (R Z7460 u64 64) u94 94),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u45 Z2309 45),Z3357,(R (R Z5637 u26 26) u90 90)⟩,⟨⟨Z1467,(R Z7647 u24 24),Z1467,Z1467⟩,(R u113 Z2557 113),Z3672,(R Z5982 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6008 u40 40),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1477,(R (R Z7656 u24 24) u94 94),Z1477,Z1477⟩,(R u49 Z2579 49),Z3686⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z6710 u64 64),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨(R u107 Z1818 107),(R Z7833 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2789,(R (R (R Z4203 u26 26) u79 79) u90 90)⟩,⟨⟨Z1004,(R Z7106 u64 64),Z1004,Z1004⟩,Z2047,(R Z3047 u124 124),(R Z5385 u112 112)⟩,⟨⟨(R u87 Z1189 87),(R Z7468 u40 40),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u109 Z2322 109),Z3412,(R (R (R Z5643 u26 26) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z6350,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z7678 u24 24),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,Z2648,Z3762⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z6794 u24 24),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,Z1870,Z2840,(R Z4601 u112 112)⟩,⟨⟨Z1033,(R (R (R Z7229 u24 24) u74 74) u94 94),Z1033,Z1033⟩,Z2175,(R u109 Z3145 109),(R (R (R Z5441 u26 26) u90 90) u126 126)⟩,⟨⟨(R Z1278 u26 26),(R (R Z7511 u24 24) u64 64),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R (R Z2457 u16 16) u40 40),Z3495,(R Z5671 u96 96)⟩⟩,⟨⟨⟨Z141,Z6434,Z141,Z141⟩,⟨(R (R Z1621 u79 79) u96 96),(R Z7768 u64 64),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,(R u49 Z2694 49),Z3826⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6823 u24 24) u40 40),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1918 109),Z2883,(R (R (R (R Z5242 u26 26) u79 79) u90 90) u112 112)⟩,⟨⟨Z1076,Z7406,Z1076,Z1076⟩,(R u107 Z2227 107),Z3238,(R (R (R Z5603 u26 26) u90 90) u112 112)⟩,⟨⟨Z1368,(R (R Z7569 u24 24) u94 94),Z1368,Z1368⟩,(R u113 Z2511 113),Z3557,Z5737⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R Z6586 u94 94),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1755,(R (R Z7796 u64 64) u94 94),Z1755,Z1755⟩,Z2750,Z3863⟩,⟨⟨Z960,Z6865,Z960,Z960⟩,(R u70 Z1982 70),Z2958,(R (R Z5341 u26 26) u90 90)⟩,⟨⟨(R u70 Z1140 70),(R Z7430 u24 24),(R u70 Z1140 70),(R u70 Z1140 70)⟩,(R u43 Z2247 43),Z3317,(R (R (R Z5622 u26 26) u90 90) u124 124)⟩,⟨⟨Z1411,(R Z7606 u40 40),Z1411,Z1411⟩,(R u49 Z2530 49),Z3619,(R Z5838 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6168 u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1513 u77 77) u94 94),(R (R Z7661 u24 24) u40 40),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,(R u113 Z2603 113),Z3712⟩,⟨⟨(R u43 Z525 43),(R (R Z6758 u40 40) u74 74),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1830 107),(R (R Z7841 u40 40) u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2813 u23 23),(R (R Z4246 u79 79) u126 126)⟩,⟨⟨Z1018,(R (R Z7144 u64 64) u94 94),Z1018,Z1018⟩,Z2081,(R Z3075 u64 64),(R Z5400 u124 124)⟩,⟨⟨(R u87 Z1197 87),(R Z7475 u40 40),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u45 Z2330 45),Z3418,(R (R (R Z5647 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z6385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1576,(R (R Z7687 u24 24) u64 64),Z1576,Z1576⟩,Z2664,Z3767⟩,⟨⟨(R u45 Z634 45),(R Z6800 u40 40),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1877,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z5200 u79 79)⟩,⟨⟨Z1038,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1038,Z1038⟩,(R (R Z2203 u74 74) u110 110),(R Z3153 u126 126),Z5458⟩,⟨⟨Z1296,(R Z7534 u94 94),Z1296,Z1296⟩,(R u49 Z2490 49),Z3501,Z5704⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z6448 u64 64),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7776 u40 40) u94 94),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2713 113),Z3830⟩,⟨⟨Z906,(R Z6833 u40 40),Z906,Z906⟩,Z1943,Z2888,(R (R (R Z5246 u26 26) u79 79) u90 90)⟩,⟨⟨Z1100,Z7413,Z1100,Z1100⟩,(R u107 Z2232 107),Z3246,(R (R Z5607 u26 26) u90 90)⟩,⟨⟨Z1385,(R Z7574 u24 24),Z1385,Z1385⟩,(R u113 Z2515 113),Z3578,(R Z5746 u112 112)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R Z6600 u64 64) u94 94),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1772,(R (R Z7807 u40 40) u64 64),Z1772,Z1772⟩,Z2757,Z3874⟩,⟨⟨(R u87 Z969 87),(R Z6872 u40 40),(R u87 Z969 87),(R u87 Z969 87)⟩,Z1996,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z5347 u26 26) u90 90) u112 112)⟩,⟨⟨(R u87 Z1177 87),Z7449,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u107 (R u76 Z2272 76) 107),Z3322,(R (R (R Z5627 u26 26) u90 90) u112 112)⟩,⟨⟨Z1422,Z7614,Z1422,Z1422⟩,(R u113 Z2550 113),Z3635,(R Z5862 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6302 u24 24),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1518 u77 77),(R (R Z7666 u24 24) u64 64),(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R u113 Z2616 113),Z3733⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z6783,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1851,(R Z7848 u64 64),Z1851,Z1851⟩,Z2821,(R (R (R Z4451 u26 26) u90 90) u112 112)⟩,⟨⟨Z1023,Z7154,Z1023,Z1023⟩,(R (R Z2100 u72 72) u112 112),(R u45 Z3108 45),(R (R Z5410 u112 112) u126 126)⟩,⟨⟨(R u87 Z1228 87),(R Z7482 u64 64),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u45 Z2335 45),Z3463,(R (R (R Z5651 u26 26) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6404 u24 24),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1584,(R Z7737 u94 94),Z1584,Z1584⟩,(R Z2676 u124 124),Z3794⟩,⟨⟨(R Z748 u16 16),(R Z6806 u24 24),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1882,Z2870,(R Z5207 u79 79)⟩,⟨⟨Z1042,(R (R Z7289 u64 64) u74 74),Z1042,Z1042⟩,(R u43 Z2213 43),(R Z3181 u64 64),(R (R Z5592 u26 26) u90 90)⟩,⟨⟨(R Z1304 u90 90),Z7541,(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u49 Z2496 49),Z3517,(R Z5709 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z6469 u24 24) u40 40),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7783 u40 40) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2720 113),Z3843⟩,⟨⟨(R Z931 u90 90),(R (R Z6850 u40 40) u94 94),(R Z931 u90 90),(R Z931 u90 90)⟩,(R (R Z1965 u6 6) u40 40),(R u113 Z2921 113),(R (R Z5276 u79 79) u96 96)⟩,⟨⟨(R (R Z1118 u6 6) u24 24),Z7419,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,(R u107 Z2236 107),Z3261,(R (R (R Z5611 u26 26) u90 90) u96 96)⟩,⟨⟨Z1390,(R Z7588 u94 94),Z1390,Z1390⟩,(R u113 Z2521 113),Z3601,(R Z5767 u96 96)⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z6669 u40 40) u64 64),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1779,(R Z7816 u64 64),Z1779,Z1779⟩,Z2773,Z3881⟩,⟨⟨Z989,(R Z6880 u64 64),Z989,Z989⟩,(R Z2021 u40 40),Z2999,(R Z5353 u96 96)⟩,⟨⟨(R u87 Z1181 87),(R Z7456 u94 94),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u45 Z2301 45),Z3326,(R (R (R Z5633 u26 26) u90 90) u112 112)⟩,⟨⟨(R u76 Z1447 76),(R Z7629 u64 64),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2554 113),Z3644,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6328 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1534,(R (R Z7673 u24 24) u40 40),Z1534,Z1534⟩,Z2639,Z3758⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z6788,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R Z1863 u40 40),(R u87 Z2829 87),(R (R (R Z4461 u26 26) u90 90) u126 126)⟩,⟨⟨Z1028,(R Z7169 u64 64),Z1028,Z1028⟩,(R u109 (R u107 Z2139 107) 109),(R u45 Z3117 45),(R (R Z5435 u26 26) u90 90)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),Z7496,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,(R u45 (R u43 Z2394 43) 45),Z3488,(R Z5658 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6418,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1609 87),(R (R Z7758 u40 40) u64 64),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R Z2680 u124 124),Z3813⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6814,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1889,Z2879,(R (R (R (R Z5237 u26 26) u79 79) u90 90) u96 96)⟩,⟨⟨(R Z1068 u23 23),Z7401,(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u43 Z2223 43),(R Z3234 u64 64),(R (R Z5597 u26 26) u90 90)⟩,⟨⟨Z1361,(R Z7553 u40 40),Z1361,Z1361⟩,(R u113 Z2507 113),Z3528,(R (R Z5715 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R Z6480 u24 24),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1742,(R (R Z7790 u64 64) u94 94),Z1742,Z1742⟩,Z2737,Z3859⟩,⟨⟨Z936,(R Z6857 u40 40),Z936,Z936⟩,(R u70 Z1973 70),Z2946,(R (R Z5312 u79 79) u126 126)⟩,⟨⟨(R u70 Z1127 70),(R (R Z7425 u24 24) u94 94),(R u70 Z1127 70),(R u70 Z1127 70)⟩,(R u107 Z2240 107),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R (R Z5615 u26 26) u90 90) u96 96) u126 126)⟩,⟨⟨Z1397,(R (R Z7599 u40 40) u94 94),Z1397,Z1397⟩,(R u49 Z2525 49),Z3613,(R (R Z5784 u96 96) u126 126)⟩⟩,⟨⟨⟨Z406,Z6696,Z406,Z406⟩,⟨Z1784,Z7823,Z1784,Z1784⟩,Z2783,Z3885⟩,⟨⟨Z997,Z7078,Z997,Z997⟩,Z2032,(R u107 Z3037 107),Z5372⟩,⟨⟨(R u87 Z1185 87),(R Z7462 u40 40),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u45 Z2310 45),Z3392,(R (R (R Z5638 u26 26) u90 90) u112 112)⟩,⟨⟨Z1468,(R (R Z7651 u24 24) u64 64),Z1468,Z1468⟩,(R u113 Z2558 113),Z3675,(R Z5984 u24 24)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17001 ok17001)
