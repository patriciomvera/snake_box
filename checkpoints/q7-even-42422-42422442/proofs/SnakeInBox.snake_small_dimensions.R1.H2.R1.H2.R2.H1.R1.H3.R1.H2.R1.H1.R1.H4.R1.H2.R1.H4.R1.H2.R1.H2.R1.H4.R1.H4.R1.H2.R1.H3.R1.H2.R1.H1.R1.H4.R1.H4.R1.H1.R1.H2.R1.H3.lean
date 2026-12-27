import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s25088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288798956634136) (lf 57349) (lf 57349)) (node (lf 10773348921001831055364) (lf 9371900839435329765406) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630343) (lf 639588116658765836) (lf 1630343) (lf 1630343)) (lf 15973843152)) (node (node (lf 84122371432581) (lf 954870335600754742) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 9371900852629469298742) (lf 15772115115) (lf 15772115115)) (node (lf 1728659) (lf 9002947933666353479692) (lf 1728659) (lf 1728659)) (lf 16846250171)) (node (node (lf 10035389073414974177288) (lf 9150341744470226436112) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308986035) (lf 950357387439915022) (lf 16308986035) (lf 16308986035)) (node (lf 6510321749) (lf 1071946878650023972) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 972865490711134356) (lf 1144001175226662940) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1423172670715281452) (lf 1062965522482430002) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6912794663) (lf 1062957271447273532) (lf 6912794663) (lf 6912794663)) (lf 3359067))) (node (node (node (lf 1597579) (lf 107213926793244) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 9150404808059149271080) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044953874766020744) (lf 936836692819181580) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 16443662549)) (node (node (lf 13624254603) (lf 1144021520219095098) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350157) (lf 7822347334334842257472) (lf 33538393350157) (lf 33538393350157)) (node (lf 974871) (lf 1062927584633257998) (lf 974871) (lf 974871)) (lf 1148553160883421374)) (node (node (lf 936828446616682632) (lf 8265006115321614434320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104703966975552176150) (lf 1071972719723921428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1826975) (lf 91263492096038) (lf 1826975) (lf 1826975)) (lf 3326247)) (node (node (lf 33537050976269) (lf 1144008871808172060) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200686117051) (lf 130856044576828) (lf 140200686117051) (lf 140200686117051)) (lf 15638257833) (lf 3178857))) (node (node (node (lf 11074084997) (lf 878307491057238046) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7822239236948668891180) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 765688906225369100) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 79174300680324) (lf 1117009268907638868) (lf 79174300680324) (lf 79174300680324)) (node (lf 11476983951) (lf 9371954912317672259668) (lf 11476983951) (lf 11476983951)) (node (lf 8120901717) (lf 93469226270762) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 10182981046451145187332) (lf 6346436649659320827928) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136297) (lf 1062965521542905892) (lf 66524279136297) (lf 66524279136297)) (node (lf 106994141370981130044981282) (lf 1098971775351783466) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031)) (node (node (lf 8191075032088930599054) (lf 1008922871206674460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 7674485120582419595272) (lf 17114325151) (lf 17114325151)) (lf 15772246187) (lf 3277173))) (node (node (node (lf 10134560903) (lf 878301994438541356) (lf 10134560903) (lf 10134560903)) (node (lf 127554691580068) (lf 9150539918246993887276) (lf 127554691580068) (lf 127554691580068)) (node (lf 6510223439) (lf 1071933684510490636) (lf 6510223439) (lf 6510223439)) (lf 136905708437720)) (node (node (lf 10671480971) (lf 756683904920027152) (lf 10671480971) (lf 10671480971)) (node (lf 35737416572945) (lf 1071972718918615048) (lf 35737416572945) (lf 35737416572945)) (node (lf 761883) (lf 747687701855387684) (lf 761883) (lf 761883)) (lf 3522833)) (node (node (lf 12282175639) (lf 7084387477402337886232) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 116009885728810) (lf 34638576115755) (lf 34638576115755)) (node (lf 7852564517) (lf 127550328635440) (lf 7852564517) (lf 7852564517)) (lf 3260741)) (node (node (lf 1008894837821472912) (lf 9371720695450234617886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953567392) (lf 74770817679368) (lf 12953567392) (lf 12953567392)) (lf 16040943823) (lf 878285499884830736)))) (node (node (node (node (lf 155659) (lf 878304192119652376) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 6715389554328785485864) (lf 15369314469) (lf 15369314469)) (node (lf 14027382921) (lf 6051198665889813790732) (lf 14027382921) (lf 14027382921)) (lf 7852679219)) (node (node (lf 92919001391241) (lf 1116999922186387510) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350187) (lf 7600923351756606799930) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632852) (lf 738668408241160206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16779215084)) (node (node (lf 79724190736521) (lf 8264916043329066860560) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443138213) (lf 1071972719321268238) (lf 16443138213) (lf 16443138213)) (node (lf 6241820701) (lf 1062939679261130788) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 1269787) (lf 864783491727163420) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 116011227922488) (lf 35738356244511) (lf 35738356244511)) (node (lf 16040911047) (lf 1071986461069115452) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 872488965) (lf 105564055535644) (lf 872488965) (lf 872488965)) (node (lf 127005875298439) (lf 7600923341861002149928) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772278987) (lf 738667308461096972) (lf 15772278987) (lf 15772278987)) (lf 2040053)) (node (node (lf 7453250302387237781643) (lf 1008913531800387648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 8265096213702441074752) (lf 59927477723173) (lf 59927477723173)) (node (lf 1777863) (lf 936836693356052500) (lf 1777863) (lf 1777863)) (lf 8523620417)) (node (node (lf 3422724115) (lf 9150539902853831098384) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 130856044986478) (lf 135802505322675) (lf 135802505322675)) (node (lf 1013431976714764496) (lf 936839987327369254) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260715)) (node (node (lf 10478164998020038606860) (lf 1008906378532012060) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 1098994320306765886) (lf 12953575583) (lf 12953575583)) (lf 2040041) (lf 3309929))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 7084387488397454164012) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556239) (lf 8560054939110678544396) (lf 61028197556239) (lf 61028197556239)) (lf 17114783927)) (node (node (lf 94567664820356) (lf 1144037459110920227) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040419471) (lf 950340894362599432) (lf 16040419471) (lf 16040419471)) (node (lf 8120901657) (lf 114359947362352) (lf 8120901657) (lf 8120901657)) (lf 3293449)) (node (node (lf 10268876933) (lf 7822176175558769311768) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 116009617260582) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 1044928579018129450) (lf 1925315) (lf 1925315)) (lf 3277113)) (node (node (lf 8191210140077751713934) (lf 1144037459110920220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260913) (lf 6272631650169745866760) (lf 35738356260913) (lf 35738356260913)) (lf 1941739) (lf 3424633))) (node (node (node (lf 13356032135) (lf 878307491996762156) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9372062976718496792620) (lf 1400875) (lf 1400875)) (node (lf 1712335) (lf 855760899175546892) (lf 1712335) (lf 1712335)) (lf 2056315)) (node (node (lf 1187857) (lf 1008885487810871312) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 1004392886252634124) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1810643) (lf 765702100364902436) (lf 1810643) (lf 1810643)) (lf 3227925)) (node (node (lf 12282159239) (lf 9150449835259330035736) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276699) (lf 1044951123436044330) (lf 105015911276699) (lf 105015911276699)) (node (lf 15638241477) (lf 936853181466918960) (lf 15638241477) (lf 15638241477)) (lf 3440973)) (node (node (lf 303139) (lf 7084387480700872769566) (lf 303139) (lf 303139)) (node (lf 565315) (lf 936823494652952584) (lf 565315) (lf 565315)) (lf 1958119) (lf 774708755769425936)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 7822194198753371848744) (lf 1368103) (lf 1368103)) (node (lf 15637979273) (lf 7674512144379207122956) (lf 15637979273) (lf 15637979273)) (lf 9224480056519836713138)) (node (node (lf 6198790635083801870468) (lf 878307492936286266) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 9371810782835944980538) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 765690006005432334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16376496348)) (node (node (lf 114908697059465) (lf 8264961079325340647440) (lf 114908697059465) (lf 114908697059465)) (node (lf 16376021140) (lf 950357387842568212) (lf 16376021140) (lf 16376021140)) (node (lf 1810645) (lf 1062939679261163556) (lf 1810645) (lf 1810645)) (lf 3227941)) (node (node (lf 3959660571) (lf 1144006672784883740) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 129756532932664) (lf 69823350956063) (lf 69823350956063)) (lf 9076870068535266164902) (lf 3473761))) (node (node (node (lf 1409392645) (lf 116561319460892) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 9371810772940340330536) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529797) (lf 8560027917512914272268) (lf 7315529797) (lf 7315529797)) (lf 2007269)) (node (node (lf 24740957921293) (lf 1144021520621748288) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739125925) (lf 9371954901322555981888) (lf 130303739125925) (lf 130303739125925)) (node (lf 2023635) (lf 747678906030800916) (lf 2023635) (lf 2023635)) (lf 3187075)) (node (node (lf 12013707411) (lf 9372062961325334003728) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 122606552743972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843877) (lf 801734195516145706) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 10551960965571011592206) (lf 1008908577555300380) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911309471) (lf 6124949611188743929864) (lf 105015911309471) (lf 105015911309471)) (lf 1925227) (lf 3244397))) (node (node (node (lf 1105927) (lf 1144021518340046878) (lf 1105927) (lf 1105927)) (node (lf 57728186064937) (lf 7600923344060025405484) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929432590) (lf 801717702841729036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 66528440393785)) (node (node (lf 9961593089371192508422) (lf 1144050655733727352) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 950352988990685192) (lf 16040583311) (lf 16040583311)) (node (lf 14564368537) (lf 104464342564924) (lf 14564368537) (lf 14564368537)) (lf 3293453)) (node (node (lf 1237015) (lf 7084324427007554584600) (lf 1237015) (lf 1237015)) (node (lf 11511308769138242289688) (lf 1044951123167608870) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7315726437) (lf 97860561813552) (lf 7315726437) (lf 7315726437)) (lf 3178813)) (node (node (lf 106113677910161) (lf 7084306415907579953182) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592305) (lf 747672308961034248) (lf 4362592305) (lf 4362592305)) (lf 1941677) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 1008913530458210348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 7822284278442500816950) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843409) (lf 855760899175579660) (lf 1843409) (lf 1843409)) (lf 2089211)) (node (node (lf 26939175854089) (lf 8264852992934283558928) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289668611578869858322) (lf 76971384471564) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2056415) (lf 8707628904894762926116) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 10330573011789929414664) (lf 9150539907251877609496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126004372998013082) (lf 14965735472) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906676901) (lf 127550328635448) (lf 15906676901) (lf 15906676901)) (lf 3539279)) (node (node (lf 1351843) (lf 9371783745845017919518) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 7674701293364533772296) (lf 1613893) (lf 1613893)) (lf 17114718443) (lf 864780748316999696)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6863008542915004121128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874766020804) (lf 801728703997820940) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1675403390463279188)) (node (node (lf 2885804043) (lf 1008908582051905594) (lf 2885804043) (lf 2885804043)) (node (lf 59926403964941) (lf 9371900854828492554298) (lf 59926403964941) (lf 59926403964941)) (node (lf 729159) (lf 855761998687174670) (lf 729159) (lf 729159)) (lf 115457101795695841518534718)) (node (node (lf 114909770817677) (lf 8264979093723850162192) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 950367283447365652) (lf 31339772796967) (lf 31339772796967)) (node (lf 778271) (lf 801731996492890150) (lf 778271) (lf 778271)) (lf 3162407)) (node (node (lf 12550660251) (lf 927836086473162780) (lf 12550660251) (lf 12550660251)) (node (lf 69823216672799) (lf 116011630624828) (lf 69823216672799) (lf 69823216672799)) (lf 1621361843598311464) (lf 3162467))) (node (node (node (lf 4630683653) (lf 139651063988252) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 9371954888128416448552) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094292082700) (lf 747674507984289804) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 8523800631)) (node (node (lf 80999653353768227677749252) (lf 1144027568137027662) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983303844) (lf 9150593980134220103758) (lf 129753983303844) (lf 129753983303844)) (node (lf 2023575) (lf 90170691289124) (lf 2023575) (lf 2023575)) (lf 3252619)) (node (node (lf 46731190542357) (lf 1008889885857382424) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 950363985986175012) (lf 35737953558569) (lf 35737953558569)) (node (lf 876647) (lf 936842186350526506) (lf 876647) (lf 876647)) (lf 3162419)) (node (node (lf 86441664369572064459407374) (lf 954868679756480540) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 7674476113383164837896) (lf 140200551866527) (lf 140200551866527)) (lf 7449960491) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1008913530189774888) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 9371810775139363586092) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092566125297806) (lf 882782497342357516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121032761)) (node (node (lf 9731956871) (lf 7084234350616960499728) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 950363984107126792) (lf 130854635749518) (lf 130854635749518)) (node (lf 2040025) (lf 129753110380604) (lf 2040025) (lf 2040025)) (lf 3293455)) (node (node (lf 3691241495) (lf 9371720692151699734552) (lf 3691241495) (lf 3691241495)) (node (lf 67624193466427) (lf 116009885630506) (lf 67624193466427) (lf 67624193466427)) (node (lf 7852630117) (lf 129749620293680) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 123705863905425) (lf 7084324430306089467934) (lf 123705863905425) (lf 123705863905425)) (node (lf 4362543153) (lf 7674611221371986198536) (lf 4362543153) (lf 4362543153)) (lf 1648378493627318350) (lf 3506559))) (node (node (node (lf 92918464454791) (lf 1144021519279570988) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 9150512902146787754038) (lf 15772000427) (lf 15772000427)) (node (lf 696403) (lf 1062926485121630220) (lf 696403) (lf 696403)) (lf 17114816755)) (node (node (lf 44531361882121) (lf 6715371526736136437776) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550856883) (lf 950340894765252622) (lf 12550856883) (lf 12550856883)) (node (lf 2056395) (lf 90163980402724) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 88520954912905) (lf 774706000279355420) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 116010422599730) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 936853181466918972) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 1351717) (lf 9371810767442782191646) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 8781587002582412951560) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040960209) (lf 1008913528579162128))))) (node (node (node (node (node (lf 90117) (lf 774708756306296856) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 9150593953745941037086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503843527) (lf 639588116927201292) (lf 15503843527) (lf 15503843527)) (lf 15973810384)) (node (node (lf 92918464454789) (lf 1008906383028650038) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 9150593966940080570422) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 87970460172302) (lf 1744981) (lf 1744981)) (lf 16846332141)) (node (node (lf 10035389090457605750796) (lf 9371702673355143708688) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213631667) (lf 116008006647822) (lf 133603213631667) (lf 133603213631667)) (node (lf 794717) (lf 1098968476816900132) (lf 794717) (lf 794717)) (lf 3408159)) (node (node (lf 972861642219094152) (lf 774711497837576220) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1423172670715166748) (lf 1071972721737187378) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 16040927463) (lf 1062963868517138492) (lf 16040927463) (lf 16040927463)) (lf 3391835))) (node (node (node (lf 1597587) (lf 100066497314844) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 7084387486198430908456) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044953874766004360) (lf 1044923083876270092) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 2007283)) (node (node (lf 11476787339) (lf 927848738507571264) (lf 11476787339) (lf 11476787339)) (node (lf 59927477755949) (lf 8265069192104676802624) (lf 59927477755949) (lf 59927477755949)) (node (lf 103367511432038938879508502) (lf 1071934784022216718) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 936836693155233932) (lf 9150449830861283524624) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407757334) (lf 1098994317488193556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 1044926379994841126) (lf 1843297) (lf 1843297)) (lf 3162411)) (node (node (lf 10478020865789331144716) (lf 837769590141796380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 134154579509308) (lf 12953575607) (lf 12953575607)) (lf 16712016101) (lf 3211625))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 8264961094718503436332) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523139655) (lf 765688906493804556) (lf 44535523139655) (lf 44535523139655)) (lf 17114783987)) (node (node (lf 774698310208405636) (lf 1144030866671910996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419495) (lf 9372062998708729348180) (lf 16040419495) (lf 16040419495)) (node (lf 5973385241) (lf 10737877040) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 10268876947) (lf 6715371531134182948888) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 1071972720797663268) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 93462515351594) (lf 1892581) (lf 1892581)) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 1117009263874179100) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9371810785588751548574) (lf 7674512142180183867400) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 9224444023324234301610) (lf 3252619))) (node (node (node (lf 11208302727) (lf 864785690750451747) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 9371900847131911159852) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465169) (lf 1098955282677366796) (lf 5436465169) (lf 5436465169)) (lf 1121531563521933528)) (node (node (lf 10671480967) (lf 774698303697944592) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132547092496) (lf 87970326142988) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 614427) (lf 747687702123823140) (lf 614427) (lf 614427)) (lf 3358995)) (node (node (lf 10671546515) (lf 8264979098121896673304) (lf 10671546515) (lf 10671546515)) (node (lf 32439015923739) (lf 122606955495466) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 129749620326448) (lf 6778560549) (lf 6778560549)) (lf 3342661)) (node (node (lf 1008911880453079192) (lf 8264961087021922041886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953567392) (lf 936823494652919816) (lf 12953567392) (lf 12953567392)) (lf 1958123) (lf 89619861569552)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748853870616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 6862963506918730334248) (lf 11611185285) (lf 11611185285)) (node (lf 15637995657) (lf 6272559594774731063308) (lf 15637995657) (lf 15637995657)) (lf 16577896691)) (node (node (lf 10268844169) (lf 1144014371850010678) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131661) (lf 7822284280641524072506) (lf 26941055131661) (lf 26941055131661)) (node (lf 134704470204565) (lf 747675607495917582) (lf 134704470204565) (lf 134704470204565)) (lf 16779215068)) (node (node (lf 88520417992845) (lf 9150359758868735950864) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443023509) (lf 950349691261059092) (lf 16443023509) (lf 16443023509)) (node (lf 761885) (lf 882795691481989156) (lf 761885) (lf 761885)) (lf 3522847)) (node (node (lf 2080612379) (lf 954855485616750620) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956091) (lf 116011630624824) (lf 69823350956091) (lf 69823350956091)) (lf 16040911015) (lf 3375457))) (node (node (node (lf 1409359877) (lf 107215269134364) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 7822284270745919422504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 738667308729532428) (lf 13893197963) (lf 13893197963)) (lf 16712114405)) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9150539929242110165056) (lf 59926403915789) (lf 59926403915789)) (node (lf 2023641) (lf 1098966279941685268) (lf 2023641) (lf 2023641)) (lf 8120967233)) (node (node (lf 3422773267) (lf 9371900831738748370960) (lf 3422773267) (lf 3422773267)) (node (lf 105015642742935) (lf 950350791846445092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1013431976714764448) (lf 1044926379994873894) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867)) (node (node (lf 85837127663780156267462668) (lf 1144014369366392860) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 1044951125986181200) (lf 17114341567) (lf 17114341567)) (lf 16712016041) (lf 3342697))) (node (node (node (lf 11074183301) (lf 1116982328389730334) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 8264979109117012951084) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465414) (lf 8707628891700623392780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577781943)) (node (node (lf 1171471) (lf 1144037461594194016) (lf 1171471) (lf 1171471)) (node (lf 12819161231) (lf 116009215262728) (lf 12819161231) (lf 12819161231)) (node (lf 15101272277) (lf 10737909816) (lf 15101272277) (lf 15101272277)) (lf 3178765)) (node (node (lf 14295441557) (lf 9150341748868272947224) (lf 14295441557) (lf 14295441557)) (node (lf 66524279021593) (lf 116009617293350) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990851) (lf 1062942977796046890) (lf 1990851) (lf 1990851)) (lf 3309881)) (node (node (lf 88521357598865) (lf 1144050653250650140) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592317) (lf 738665108900970504) (lf 4362592317) (lf 4362592317)) (lf 15906726061) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 954857689941966892) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994520700901422022666) (lf 8264979114614571089974) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14027448465) (lf 936825693676175372) (lf 14027448465) (lf 14027448465)) (lf 8523833451)) (node (node (lf 9346855575561) (lf 1116971880478375952) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381381648) (lf 950352989259120652) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1810635) (lf 765702100633337892) (lf 1810635) (lf 1810635)) (lf 3293461)) (node (node (lf 6715326495144419672198) (lf 9371810764144247308312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855786745484361882) (lf 1062965521945559082) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638241445) (lf 1071971067906097200) (lf 15638241445) (lf 15638241445)) (lf 3359055)) (node (node (lf 319523) (lf 7822257243650597011486) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1044909887320457224) (lf 1614019) (lf 1614019)) (lf 17114718415) (lf 878296495001272336)))) (node (node (node (node (lf 1335429) (lf 1008895936929988632) (lf 1335429) (lf 1335429)) (node (lf 10846928731713944436742) (lf 8264916056523206393896) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638143185) (lf 738678309214519308) (lf 15638143185) (lf 15638143185)) (lf 2007157)) (node (node (lf 1138699) (lf 927848738104918074) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 9150512904345811009594) (lf 59926403964965) (lf 59926403964965)) (node (lf 9002984002601856041108) (lf 78069352497166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089087)) (node (node (lf 114909770817679) (lf 9150404794865009737744) (lf 114909770817679) (lf 114909770817679)) (node (lf 16375906452) (lf 116008409301012) (lf 16375906452) (lf 16375906452)) (node (lf 794719) (lf 1071946878650122276) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 3959676955) (lf 819749693805658140) (lf 3959676955) (lf 3959676955)) (node (lf 34638576148511) (lf 130856044576824) (lf 34638576148511) (lf 34638576148511)) (lf 1908841) (lf 3490145))) (node (node (node (lf 2483134469) (lf 123158389325852) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 8265069178910537269288) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436383245) (lf 8707601870102859120652) (lf 5436383245) (lf 5436383245)) (lf 2007253)) (node (node (lf 1946296333) (lf 954876383787122766) (lf 1946296333) (lf 1946296333)) (node (lf 130303739125901) (lf 9372062987713613070400) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728663) (lf 765693303735009300) (lf 1728663) (lf 1728663)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 756688302966538264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 116009483042852) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 876645) (lf 93462246850602) (lf 876645) (lf 876645)) (lf 3244337)) (node (node (lf 10551960982613777399830) (lf 1116994970222805020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200551866551) (lf 6272523563778688778248) (lf 140200551866551) (lf 140200551866551)) (lf 7449976939) (lf 3342701))) (node (node (node (lf 1006706695) (lf 878301994170105896) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 7822284272944942678060) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912858300559) (lf 76969572433932) (lf 114912858300559) (lf 114912858300559)) (lf 8121131113)) (node (node (lf 87420906365067) (lf 1144050657881211000) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635782310) (lf 950357387037261832) (lf 130854635782310) (lf 130854635782310)) (node (lf 1843417) (lf 107762877497404) (lf 1843417) (lf 1843417)) (lf 3326221)) (node (node (lf 1677910035) (lf 7822194189957278826520) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 1062965521677123622) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 4026990640) (lf 7852597349) (lf 7852597349)) (lf 3195197)) (node (node (lf 123705863954577) (lf 8264898036627138740254) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738222010417) (lf 7674593206973476683784) (lf 35738222010417) (lf 35738222010417)) (lf 15906676909) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 1116987276527599660) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736881380117200906) (lf 8265006136212335362102) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101206673) (lf 882782497342455820) (lf 15101206673) (lf 15101206673)) (lf 2056435)) (node (node (lf 44531361898505) (lf 9150296708473952649232) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920815357227327522) (lf 116007872462860) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728715) (lf 8781415881189735350308) (lf 1728715) (lf 1728715)) (lf 3424537)) (node (node (lf 10330573028832560988180) (lf 9150593950447406153752) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126002723126591642) (lf 14160461872) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547845) (lf 129749620326456) (lf 16443547845) (lf 16443547845)) (lf 3375445)) (node (node (lf 1368227) (lf 7822284265248361283614) (lf 1368227) (lf 1368227)) (node (lf 6778691653) (lf 7674728314962298044424) (lf 6778691653) (lf 6778691653)) (lf 17114718439) (lf 878307490117713936)))) (node (node (node (node (lf 1597575) (lf 1144021517937393688) (lf 1597575) (lf 1597575)) (node (lf 12282306727) (lf 7084369471799921393704) (lf 12282306727) (lf 12282306727)) (node (lf 972891882010476680) (lf 87970325921804) (lf 972891882010476680) (lf 972891882010476680)) (lf 1675405039932047444)) (node (node (lf 9597722763) (lf 1008913531397734458) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 9150593969139103825978) (lf 33538393350181) (lf 33538393350181)) (node (lf 729111) (lf 855761998687207438) (lf 729111) (lf 729111)) (lf 1148555360443678942)) (node (node (lf 114909770817673) (lf 9150422809263519252496) (lf 114909770817673) (lf 114909770817673)) (node (lf 34638441930791) (lf 950373880517230612) (lf 34638441930791) (lf 34638441930791)) (node (lf 1843423) (lf 91263223595046) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 12550627475) (lf 954857684640038940) (lf 12550627475) (lf 12550627475)) (node (lf 106115691405495) (lf 116012436029500) (lf 106115691405495) (lf 106115691405495)) (lf 1621361843598295080) (lf 3195235))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 9372062974519473537064) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688330010636) (lf 8560036924712169029644) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 16712130803)) (node (node (lf 95117487743115) (lf 1008922875703066708) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303820) (lf 9371954909019137376334) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002143725928598) (lf 90170691387428) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3285391)) (node (node (lf 46731190509573) (lf 6346391613663047041048) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 950367284521107492) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 1044928579018031146) (lf 942183) (lf 942183)) (lf 3195187)) (node (node (lf 88521357582479) (lf 1008911876090232860) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819292319) (lf 8559919828922833928200) (lf 12819292319) (lf 12819292319)) (lf 16040960235) (lf 3178869))) (node (node (node (lf 2617434119) (lf 1116985077504344104) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 8265069181109560524844) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 936825693676109836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 113643491687329514818043960)) (node (node (lf 10671497359) (lf 8264825971336519286800) (lf 10671497359) (lf 10671497359)) (node (lf 35737416605737) (lf 950373879711924232) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777817) (lf 134151156957244) (lf 1777817) (lf 1777817)) (lf 3326223)) (node (node (lf 10268893331) (lf 7084369463003828371480) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 122606955397162) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693637) (lf 104457765879856) (lf 7315693637) (lf 7315693637)) (lf 3375425)) (node (node (lf 123708011454617) (lf 7600833264370896437278) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208975238779568176) (lf 74770817613832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1648386740300103758) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 878304194132918326) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 9371873831031705026614) (lf 102815948431499) (lf 102815948431499)) (node (lf 1745107) (lf 1071933684510588940) (lf 1745107) (lf 1745107)) (lf 17114816747)) (node (node (lf 44533509398541) (lf 7084306408210998558736) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 122606285078542) (lf 12282388627) (lf 12282388627)) (node (lf 2056347) (lf 936838887815643172) (lf 2056347) (lf 2056347)) (lf 3440925)) (node (node (lf 119307817394325) (lf 864777994168942620) (lf 119307817394325) (lf 119307817394325)) (node (lf 33539064438813) (lf 950363986925699122) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 1062953972912341052) (lf 7449944167) (lf 7449944167)) (lf 3359063)) (node (node (lf 10773096719422698307588) (lf 9150512888952648220702) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1630279) (lf 9002947931467330224136) (lf 1630279) (lf 1630279)) (lf 16040927441) (lf 1116999919636250640))))) (node (node (node (node (node (lf 90119) (lf 878296495538143256) (lf 90119) (lf 90119)) (node (lf 11611218085) (lf 9371954882630858309662) (lf 11611218085) (lf 11611218085)) (node (lf 13893165191) (lf 7674485122781442850828) (lf 13893165191) (lf 13893165191)) (lf 15839592656)) (node (node (lf 92919001325701) (lf 1008913531129298998) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 9371954895824997842998) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 6272631653468280750094) (lf 64327135043605) (lf 64327135043605)) (lf 16443613405)) (node (node (lf 10035389090457605750792) (lf 6715389541134645952528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 116008006680590) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510321693) (lf 90163980468260) (lf 6510321693) (lf 6510321693)) (lf 3440927)) (node (node (lf 972865490711134344) (lf 819747494782369820) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 14160461880) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1062977062656868412) (lf 16577798375) (lf 16577798375)) (lf 3440987))) (node (node (node (lf 7158066364012550996100) (lf 107214597963804) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 8264979106917989695528) (lf 12282290311) (lf 12282290311)) (node (lf 1663051) (lf 6272631652368769122316) (lf 1663051) (lf 1663051)) (lf 16712114405)) (node (node (lf 11476885643) (lf 954870336271843392) (lf 11476885643) (lf 11476885643)) (node (lf 59926672416781) (lf 9150512907644345892928) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777875) (lf 87970862825492) (lf 1777875) (lf 1777875)) (lf 8523817057)) (node (node (lf 936836693155233928) (lf 9371810759746200797200) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 105015642841255) (lf 116009886548010) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944728738600517712) (lf 855775192826740774) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179)) (node (node (lf 10478164980977407000588) (lf 864791188308672540) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372703) (lf 1044951124778221630) (lf 106115691372703) (lf 106115691372703)) (lf 1908965) (lf 3228009))) (node (node (node (lf 10000375941) (lf 954870333990141982) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 9150404810258172526636) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 7231889365801174908940) (lf 61028331806735) (lf 61028331806735)) (lf 16577880247)) (node (node (lf 94567664820362) (lf 1117015863829921888) (lf 94567664820362) (lf 94567664820362)) (node (lf 12819193999) (lf 9372063005305799114848) (lf 12819193999) (lf 12819193999)) (node (lf 8120967257) (lf 10737909808) (lf 8120967257) (lf 8120967257)) (lf 3178761)) (node (node (lf 117108257235091) (lf 6862945483724127797272) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953443865) (lf 950352991003951142) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 882798990016872490) (lf 1876163) (lf 1876163)) (lf 3178809)) (node (node (lf 8191210140627843104910) (lf 1144030862041055260) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1581121) (lf 87970057519112) (lf 1581121) (lf 1581121)) (lf 1941613) (lf 3375481))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 9150593961442522431532) (lf 127554691580040) (lf 127554691580040)) (node (lf 53331750412305) (lf 801717703512834060) (lf 53331750412305) (lf 53331750412305)) (lf 136905708339416)) (node (node (lf 13892837519) (lf 837748699420655632) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381414440) (lf 122606285062156) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 104576584825608356753915930) (lf 8560036937906308562980) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3178773)) (node (node (lf 10671546503) (lf 7822284261949826400280) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550600218) (lf 950363986388828202) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 130849266171952) (lf 15906709733) (lf 15906709733)) (lf 3375437)) (node (node (lf 1008911880453079184) (lf 9150404802561591132190) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953567392) (lf 855758700152324104) (lf 12953567392) (lf 12953567392)) (lf 17114718439) (lf 878288798419763216)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 15369347237) (lf 7084324435803647606824) (lf 15369347237) (lf 15369347237)) (node (lf 15638077637) (lf 666609713886167052) (lf 15638077637) (lf 15638077637)) (lf 16443662515)) (node (node (lf 11342585993) (lf 1144021519950659638) (lf 11342585993) (lf 11342585993)) (node (lf 59926672416811) (lf 8265006138411358617658) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834406084) (lf 7010510423617259749390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16779149532)) (node (node (lf 114908697059469) (lf 9371720687753653223440) (lf 114908697059469) (lf 114908697059469)) (node (lf 11946721428) (lf 950350790772703252) (lf 11946721428) (lf 11946721428)) (node (lf 15101305045) (lf 936838887815741476) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 1946378259) (lf 1008898681950502940) (lf 1946378259) (lf 1946378259)) (node (lf 35738356211743) (lf 116012436029496) (lf 35738356211743) (lf 35738356211743)) (lf 16577781927) (lf 3408225))) (node (node (node (lf 2483101701) (lf 113262784528412) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 8265006128515753967656) (lf 1384489) (lf 1384489)) (node (lf 5033730061) (lf 7010501415318493364236) (lf 5033730061) (lf 5033730061)) (lf 16712114389)) (node (node (lf 24740957888523) (lf 1116999922857476160) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723149) (lf 9371900858127027437632) (lf 59927477723149) (lf 59927477723149)) (node (lf 1777815) (lf 6272631656766815633428) (lf 1777815) (lf 1777815)) (lf 211114286383168)) (node (node (lf 82814444134824463330082835) (lf 9150593946049359642640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322663) (lf 950352990869733412) (lf 135802505322663) (lf 135802505322663)) (node (lf 1013431976714698912) (lf 1062940778772791334) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326251)) (node (node (lf 10478164998020038557708) (lf 864793387331960860) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200686117023) (lf 1098994321514725456) (lf 140200686117023) (lf 140200686117023)) (lf 1908905) (lf 3178861))) (node (node (node (lf 13221666949) (lf 1116999920575774750) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 9150422824656682041388) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 8781415867995595816972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9372063017957968363702)) (node (node (lf 43431850270727) (lf 1144037459110920259) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583335) (lf 950349690455752712) (lf 16040583335) (lf 16040583335)) (node (lf 1777877) (lf 104464342564920) (lf 1777877) (lf 1777877)) (lf 3195149)) (node (node (lf 14295408773) (lf 6715389545532692463640) (lf 14295408773) (lf 14295408773)) (node (lf 11511056563710617518104) (lf 950363986120392742) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1597603) (lf 1071950177185005610) (lf 1597603) (lf 1597603)) (lf 3326265)) (node (node (lf 106113677910169) (lf 6346436652957855711262) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356228145) (lf 738665109706276872) (lf 35738356228145) (lf 35738356228145)) (lf 1941733) (lf 3506553))) (node (node (node (lf 1122313) (lf 954870334929666092) (lf 1122313) (lf 1122313)) (node (lf 10994736881380184383522) (lf 9150422830154240180278) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15101206735) (lf 1062926485121597452) (lf 15101206735) (lf 15101206735)) (lf 8523833403)) (node (node (lf 26939175854093) (lf 1143993478645252112) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 116007872364556) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2056413) (lf 7674611236765148987428) (lf 2056413) (lf 2056413)) (lf 3326229)) (node (node (lf 1253401) (lf 9150512885654113337368) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 1071972721200316458) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16443613413) (lf 107756703416376) (lf 16443613413) (lf 16443613413)) (lf 3408207)) (node (node (lf 352291) (lf 8264979101420431556638) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 1062924286098374664) (lf 1630403) (lf 1630403)) (lf 2089199) (lf 819744752043212816)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 10847144912192706764834) (lf 9150359772062875484200) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15638077577) (lf 765699906978791436) (lf 15638077577) (lf 15638077577)) (lf 66528306159701)) (node (node (lf 1006739467) (lf 954865386523361338) (lf 1006739467) (lf 1006739467)) (node (lf 33538124898317) (lf 8265096210403906191418) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002017000365523092) (lf 936826793187737614) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523833455)) (node (node (lf 88520417976457) (lf 9371765723749927010320) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 116008409333780) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 765703199339659302) (lf 778319) (lf 778319)) (lf 3309861)) (node (node (lf 10671579283) (lf 837764092583575580) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705591) (lf 134154579509304) (lf 69823216705591) (lf 69823216705591)) (lf 13282196222757368004648) (lf 3514795))) (node (node (node (lf 4630618117) (lf 136350381572124) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 8265096200508301541416) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529741) (lf 6272640659568023879692) (lf 7315529741) (lf 7315529741)) (lf 8523817079)) (node (node (lf 3020038157) (lf 1008919579315667022) (lf 3020038157) (lf 3020038157)) (node (lf 130303739076749) (lf 8265096221399022469198) (lf 130303739076749) (lf 130303739076749)) (node (lf 2023623) (lf 765693304540315668) (lf 2023623) (lf 2023623)) (lf 3219847)) (node (node (lf 1220629) (lf 774702701744455704) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 116009483075620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 942181) (lf 93462515286058) (lf 942181) (lf 942181)) (lf 3309873)) (node (node (lf 10551960982613777399822) (lf 1144016568389681180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 630578717843881992) (lf 12819325087) (lf 12819325087)) (lf 7315742763) (lf 3285391))) (node (node (node (lf 2617319431) (lf 878307491728326696) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 8265006130714777223212) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 76969840869388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121131065)) (node (node (lf 9731956875) (lf 684626310076760080) (lf 9731956875) (lf 9731956875)) (node (lf 130853293572238) (lf 116007603994632) (lf 130853293572238) (lf 130853293572238)) (node (lf 16711950553) (lf 114359947362364) (lf 16711950553) (lf 16711950553)) (lf 3162383)) (node (node (lf 2080579607) (lf 8264916047727113371672) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399027) (lf 1071972720931880998) (lf 34638710399027) (lf 34638710399027)) (node (lf 7047258181) (lf 104457765847088) (lf 7047258181) (lf 7047258181)) (lf 3244349)) (node (node (lf 123708011454623) (lf 9371702681051725103134) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575929) (lf 765686706665242632) (lf 4362575929) (lf 4362575929)) (lf 1957999) (lf 3359103))) (node (node (node (lf 9740061028098481635332) (lf 1116999921515298860) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550774955) (lf 9150449851752004452406) (lf 12550774955) (lf 12550774955)) (node (lf 1712273) (lf 936825693676208140) (lf 1712273) (lf 1712273)) (lf 2056427)) (node (node (lf 44533509398543) (lf 9371657637358869921808) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920813158002606098) (lf 76972189777932) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2056403) (lf 801730896981262372) (lf 2056403) (lf 2056403)) (lf 3522841)) (node (node (lf 10330573028832560988168) (lf 9371954879332323426328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227823600260169882) (lf 14965768240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 130849266171960) (lf 16443547813) (lf 16443547813)) (lf 3391829)) (node (node (lf 1400995) (lf 8265006123018195828766) (lf 1400995) (lf 1400995)) (node (lf 5704818693) (lf 8560226073697495678984) (lf 5704818693) (lf 5704818693)) (lf 17114718415) (lf 954852740864573456)))) (node (node (node (node (lf 1204363) (lf 107212987154460) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 7822239234749645635624) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476048404616) (lf 87970325954572) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 16712114419)) (node (node (lf 10403029131) (lf 1116994973108994106) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 9371954898024021098554) (lf 26941055082509) (lf 26941055082509)) (node (lf 680007) (lf 882783596854083598) (lf 680007) (lf 680007)) (lf 1148555360443547838)) (node (node (lf 720655664502898824) (lf 9371783738148436525072) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424767508519) (lf 1044951121959649300) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827023) (lf 91263492030502) (lf 1827023) (lf 1827023)) (lf 3227943)) (node (node (lf 12550627467) (lf 1008900880973791260) (lf 12550627467) (lf 12550627467)) (node (lf 12953575611) (lf 127557509644348) (lf 12953575611) (lf 12953575611)) (lf 16712016103) (lf 3228003))) (node (node (node (lf 9463472261) (lf 878301993499017246) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 6863008545114027376684) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802479628) (lf 765688905688498188) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 17114800375)) (node (node (lf 95117487743109) (lf 1008922877850550356) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983254668) (lf 9372062995410194464846) (lf 129753983254668) (lf 129753983254668)) (node (lf 1777753) (lf 91270203015206) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 10182728842672787832836) (lf 8264852997332330070040) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 950373881590972452) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 1062942977795948586) (lf 942187) (lf 942187)) (lf 3227955)) (node (node (lf 105014166282383) (lf 1116998268757737500) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114325175) (lf 639585917098639368) (lf 17114325175) (lf 17114325175)) (lf 15906726059) (lf 3195253))) (node (node (node (lf 4765048839) (lf 1116999921246863400) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 9150512896649229615148) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 1044912086343614476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1121531563521933528)) (node (node (lf 113810124972175) (lf 9371630615761105649680) (lf 113810124972175) (lf 113810124972175)) (node (lf 26941055115281) (lf 1044951121154342920) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711884953) (lf 6272640672762163413028) (lf 16711884953) (lf 16711884953)) (lf 3375377)) (node (node (lf 10671562903) (lf 8264961083723387158552) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487963) (lf 950357389318963242) (lf 33539064487963) (lf 33539064487963)) (node (lf 7315693605) (lf 107756703416368) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 123708011454609) (lf 8264916051025648255006) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567392) (lf 936823494652854280) (lf 12953567392) (lf 12953567392)) (lf 1648386740300070990) (lf 3277185))) (node (node (node (lf 10268778631) (lf 878307492667850806) (lf 10268778631) (lf 10268778631)) (node (lf 129205167038635) (lf 8265096208204882935862) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 1098955282677465100) (lf 1728707) (lf 1728707)) (lf 17114816699)) (node (node (lf 44533509398537) (lf 7600815242275805528080) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 950349690858405902) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956932425629850) (lf 1044925280483147812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693)) (node (node (lf 720660063086346376) (lf 1008893184392282140) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738221912093) (lf 950373882530496562) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 1071961172301299772) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 10773348923201055662114) (lf 8265096195010743402526) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1695943) (lf 720654015100207116) (lf 1695943) (lf 1695943)) (lf 15906709713) (lf 1144021517400522768))))) (node (node (node (node (node (lf 155655) (lf 878301993096364056) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 9372062969021915398174) (lf 11342749829) (lf 11342749829)) (node (lf 15638077639) (lf 720657313635139596) (lf 15638077639) (lf 15638077639)) (lf 1990771)) (node (node (lf 10268778629) (lf 1116992774085738550) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131685) (lf 9372062982216054931510) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762089264516544363790356) (lf 738668407435853838) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 137455329968348)) (node (node (lf 10035389090457605734408) (lf 7084324422609508073488) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12013838485) (lf 950363984509779982) (lf 12013838485) (lf 12013838485)) (node (lf 761941) (lf 1044925280483213348) (lf 761941) (lf 761941)) (lf 3473695)) (node (node (lf 972865490711117960) (lf 837761893560287260) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356244535) (lf 14965768248) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257831) (lf 1099005860212703292) (lf 15638257831) (lf 15638257831)) (lf 3539291))) (node (node (node (lf 1089541) (lf 107214866432028) (lf 1089541) (lf 1089541)) (node (lf 15503646887) (lf 9150422822457658785832) (lf 15503646887) (lf 15503646887)) (node (lf 647243) (lf 738667307924226060) (lf 647243) (lf 647243)) (lf 16712114389)) (node (node (lf 13624500363) (lf 1008911880586788928) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 9371873836529263165504) (lf 33538124849165) (lf 33538124849165)) (node (lf 1827033) (lf 855771900063236116) (lf 1827033) (lf 1827033)) (lf 8523817025)) (node (node (lf 936836693155217544) (lf 8265096187314162008080) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642841239) (lf 104464342736958) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709890896033) (lf 882796790993616934) (lf 123709890896033) (lf 123709890896033)) (lf 3244331)) (node (node (lf 10478164998020038606868) (lf 954863182198259740) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 140200686117047) (lf 1071972722542493758) (lf 140200686117047) (lf 140200686117047)) (lf 15638241449) (lf 3260777))) (node (node (node (lf 11074117765) (lf 1008895937332641822) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 9371765739143089799212) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 7674611223571009454092) (lf 61028197556295) (lf 61028197556295)) (lf 17114783975)) (node (node (lf 94567463469188) (lf 1117015865977405536) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040583339) (lf 950337595827666952) (lf 16040583339) (lf 16040583339)) (node (lf 6510288921) (lf 104464342564912) (lf 6510288921) (lf 6510288921)) (lf 3227913)) (node (node (lf 14295408787) (lf 7084306412609045069848) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023593) (lf 950357389050527782) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 936842186350624810) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 8191210140627843072142) (lf 1117015860944044060) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356260921) (lf 936836692550746120) (lf 35738356260921) (lf 35738356260921)) (lf 1639370194860933164) (lf 3408249))) (node (node (node (lf 11208417415) (lf 864785690951942188) (lf 11208417415) (lf 11208417415)) (node (lf 127554691563656) (lf 9371954890327439704108) (lf 127554691563656) (lf 127554691563656)) (node (lf 6510223377) (lf 76969840934924) (lf 6510223377) (lf 6510223377)) (lf 136905574121688)) (node (node (lf 7600770206283894702214) (lf 864770297587531792) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369121227708629008) (lf 950349690724188172) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1827037) (lf 765702099828031524) (lf 1827037) (lf 1827037)) (lf 3195157)) (node (node (lf 12282224791) (lf 8265006119719660945432) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 950367284923760682) (lf 105015911276715) (lf 105015911276715)) (node (lf 16443580645) (lf 134148203708464) (lf 16443580645) (lf 16443580645)) (lf 3391821)) (node (node (lf 1008911880453030032) (lf 9371765731446508404766) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1581216) (lf 882780298319200264) (lf 1581216) (lf 1581216)) (lf 16040911055) (lf 878294295977984016)))) (node (node (node (node (lf 1138821) (lf 927848735823216664) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 7600833269868454576168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027366537) (lf 666609714691473420) (lf 14027366537) (lf 14027366537)) (lf 16577880243)) (node (node (lf 11342651529) (lf 864793393975787578) (lf 11342651529) (lf 11342651529)) (node (lf 33538124898341) (lf 9150449853951027707962) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117540287063797563540) (lf 765690005200125966) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 137455329968348)) (node (node (lf 88520417992841) (lf 7084369458605781860368) (lf 88520417992841) (lf 88520417992841)) (node (lf 16376021156) (lf 950352989795991572) (lf 16376021156) (lf 16376021156)) (node (lf 1843421) (lf 1044925280483246116) (lf 1843421) (lf 1843421)) (lf 3195173)) (node (node (lf 1946378251) (lf 1116985074618007580) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956087) (lf 127557509644344) (lf 69823350956087) (lf 69823350956087)) (lf 15503777959) (lf 3440993))) (node (node (node (lf 4630585349) (lf 116559171977244) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 9150449844055423057960) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315480589) (lf 7674584201973245181964) (lf 7315480589) (lf 7315480589)) (lf 16443547861)) (node (node (lf 1946263563) (lf 1144019869408149568) (lf 1946263563) (lf 1946263563)) (node (lf 95119232770189) (lf 9150593972437638709312) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728711) (lf 738671706776043540) (lf 1728711) (lf 1728711)) (lf 3162371)) (node (node (lf 10403094675) (lf 9371954874934276915216) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 1004396186398179364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1013431976446263456) (lf 1071947978161750054) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178801)) (node (node (lf 1302559) (lf 927843783054671900) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 5239505895649074839560) (lf 12819325111) (lf 12819325111)) (lf 16712016041) (lf 3195245))) (node (node (node (lf 13221798021) (lf 1144003926154002462) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 9371783753541599313964) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929465358) (lf 9002776796880513089548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2039929)) (node (node (lf 43432789811215) (lf 1144037463741677664) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040386703) (lf 950350789967396872) (lf 16040386703) (lf 16040386703)) (node (lf 16711885013) (lf 114359947362360) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 954846693886673028) (lf 6862963498122637312024) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511308769138242404392) (lf 950367284655325222) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8929278100447367282850) (lf 1098971775351881770) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035)) (node (node (lf 123705863954585) (lf 6715371534432717832222) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592313) (lf 7674584199774221926408) (lf 4362592313) (lf 4362592313)) (lf 15906676909) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 1008900885470511148) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736873683535806474) (lf 9371783759039157452854) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027448465) (lf 1071933684510556172) (lf 14027448465) (lf 14027448465)) (lf 8255332411)) (node (node (lf 44531361898509) (lf 7084261372214724771856) (lf 44531361898509) (lf 44531361898509)) (node (lf 1466419) (lf 122604942131212) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 8560054952304818077732) (lf 1810587) (lf 1810587)) (lf 3375385)) (node (node (lf 31337759285257) (lf 8265096191712208519192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078618) (lf 1098994318964588586) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676933) (lf 114354578489400) (lf 15906676933) (lf 15906676933)) (lf 3457359)) (node (node (lf 417827) (lf 9150422816960100646942) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1071931485487333384) (lf 1663171) (lf 1663171)) (lf 1958095) (lf 878301992559493136)))) (node (node (node (node (lf 1138823) (lf 1116982327987077144) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 9371720700947792756776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638143113) (lf 87970325856268) (lf 15638143113) (lf 15638143113)) (lf 1675405039932162148)) (node (node (lf 2885787659) (lf 954870335869190202) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723179) (lf 9150539925943575281722) (lf 59927477723179) (lf 59927477723179)) (node (lf 729171) (lf 78069352562702) (lf 729171) (lf 729171)) (lf 8523735103)) (node (node (lf 114908697043081) (lf 7084387473004291375120) (lf 114908697043081) (lf 114908697043081)) (node (lf 34638441930803) (lf 950363984912433172) (lf 34638441930803) (lf 34638441930803)) (node (lf 1040479) (lf 765703200144965670) (lf 1040479) (lf 1040479)) (lf 3326245)) (node (node (lf 10671579275) (lf 864785690750451740) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 116011227922492) (lf 69823216705567) (lf 69823216705567)) (lf 1621353597059760168) (lf 3539297))) (node (node (node (lf 2483200005) (lf 136352529055772) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 9150593959243499175976) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315431437) (lf 747674507178983436) (lf 7315431437) (lf 7315431437)) (lf 8121147447)) (node (node (lf 3020136461) (lf 1117005970372755534) (lf 3020136461) (lf 3020136461)) (node (lf 95119165653132) (lf 9150539936938691559502) (lf 95119165653132) (lf 95119165653132)) (node (lf 1630359) (lf 81367887380500) (lf 1630359) (lf 1630359)) (lf 3227907)) (node (node (lf 46731190509587) (lf 954846689523630104) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220062870) (lf 122606552842276) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 827427) (lf 882798990016774186) (lf 827427) (lf 827427)) (lf 3326257)) (node (node (lf 10551960982613777367054) (lf 927847081589604380) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 630578718649188360) (lf 17114325179) (lf 17114325179)) (lf 7449960523) (lf 3342703))) (node (node (node (lf 4764803079) (lf 1008898686447255592) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 9150449846254446313516) (lf 92919941079177) (lf 92919941079177)) (node (lf 8191291231262545068174) (lf 855760899175481356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528306077753)) (node (node (lf 87420906365063) (lf 6198790635077291409424) (lf 87420906365063) (lf 87420906365063)) (node (lf 130854635782286) (lf 116007604027400) (lf 130854635782286) (lf 130854635782286)) (node (lf 15101272217) (lf 127554087092284) (lf 15101272217) (lf 15101272217)) (lf 3244303)) (node (node (lf 3691192343) (lf 9150359763266782461976) (lf 3691192343) (lf 3691192343)) (node (lf 34638710399019) (lf 1098994318696153126) (lf 34638710399019) (lf 34638710399019)) (node (lf 7047258149) (lf 127550328602672) (lf 7047258149) (lf 7047258149)) (lf 3277117)) (node (node (lf 106113677861009) (lf 6715389548831227346974) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362575921) (lf 765686707470549000) (lf 4362575921) (lf 4362575921)) (lf 1648386740300103782) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 1144008874291871788) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 9371810780636921724982) (lf 11611234443) (lf 11611234443)) (node (lf 15101206673) (lf 1044912086343712780) (lf 15101206673) (lf 15101206673)) (lf 2056379)) (node (node (lf 26939175837705) (lf 6346436645261274316816) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 122604942229516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728667) (lf 90163711967268) (lf 1728667) (lf 1728667)) (lf 3375389)) (node (node (lf 88520954929289) (lf 9372062965723380514840) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026797) (lf 116010422566962) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 882809985133166652) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 1466531) (lf 9150449838557864919070) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 8707800026287440527368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040960233) (lf 954870333050617872)))) (node (node (node (node (lf 1335435) (lf 94568939094044) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 8264961092519480180776) (lf 15503532199) (lf 15503532199)) (node (lf 1044953874094915720) (lf 855771899526365196) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 16712114419)) (node (node (lf 11476770955) (lf 1116999922454822970) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 9372062984415078187066) (lf 59926672416805) (lf 59926672416805)) (node (lf 581655) (lf 936826793187835918) (lf 581655) (lf 581655)) (lf 1148555359906676926)) (node (node (lf 7674566190327676371080) (lf 7822284257551779889168) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 1062965520469164052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2089183) (lf 1044926379994775590) (lf 2089183) (lf 2089183)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 1116987273641295900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405471) (lf 129756532932668) (lf 106115691405471) (lf 106115691405471)) (lf 1908967) (lf 3342691))) (node (node (node (lf 10000343173) (lf 878304192522305566) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 7084369473998944649260) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285802430476) (lf 6567806579146423091212) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16712130791)) (node (node (lf 774698310208405636) (lf 1117009266760155220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 9150593983432754987092) (lf 12819194023) (lf 12819194023)) (node (lf 6510288981) (lf 93469226172458) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 10182981044251920580612) (lf 9150296712871999160344) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 1044951123033391140) (lf 31339772715033) (lf 31339772715033)) (node (lf 942147) (lf 1071950177184907306) (lf 942147) (lf 942147)) (lf 3277107)) (node (node (lf 105014032031887) (lf 1144019866924613660) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200551833759) (lf 639585917903945736) (lf 140200551833759) (lf 140200551833759)) (lf 16040943787) (lf 3228021))) (node (node (node (lf 9597689991) (lf 819749701120606252) (lf 9597689991) (lf 9597689991)) (node (lf 92919873962120) (lf 8265096202707324796972) (lf 92919873962120) (lf 92919873962120)) (node (lf 1712209) (lf 1062926485121531916) (lf 1712209) (lf 1712209)) (lf 136905708437736)) (node (node (lf 13892722831) (lf 711647907975233552) (lf 13892722831) (lf 13892722831)) (node (lf 35737416605713) (lf 1062965519663857672) (lf 35737416605713) (lf 35737416605713)) (node (lf 761931) (lf 747687701318516772) (lf 761931) (lf 761931)) (lf 3457297)) (node (node (lf 10268893319) (lf 9150404799263056248856) (lf 10268893319) (lf 10268893319)) (node (lf 67624059232307) (lf 116009885696042) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 114354578489392) (lf 7852564549) (lf 7852564549)) (lf 3547567)) (node (node (lf 864779649745617040) (lf 9150359766565317345310) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1581246) (lf 7674647250169005228040) (lf 1581246) (lf 1581246)) (lf 17114718443) (lf 3342721))) (node (node (node (lf 11342520455) (lf 927848737836482614) (lf 11342520455) (lf 11342520455)) (node (lf 12550758539) (lf 9150539923744552026166) (lf 12550758539) (lf 12550758539)) (node (lf 1990867) (lf 8560226075896518934540) (lf 1990867) (lf 1990867)) (lf 16846315707)) (node (node (lf 10035244958226898321416) (lf 8264898028930557345808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12550824083) (lf 950352989393338382) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 1062939679261065252) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 7969714099905612644488) (lf 1116979577059786780) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11658630518499585654812) (lf 1044951123972915250) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7449927719) (lf 1044942872669356092) (lf 7449927719) (lf 7449927719)) (lf 3473751)) (node (node (lf 88255274378863047984037892) (lf 9150539910550412492830) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1892551) (lf 639588116121894924) (lf 1892551) (lf 1892551)) (lf 15973843176) (lf 107212584484888))))))
set_option maxRecDepth 524288 in
private def p25088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c3618009045a2f745f1830717862fa41e98dfb0e461ac4397875105c603a430c857f17f21a245e080ed01922ee23a9cbdd07a61b0c1c146898e7e2f643618bdd01360b445dc8bf103421a2230ccbdd17c637245ef800917d20f4c39f86c3045a37ec39186b10ea20c1c5e1861917a62f646e18bc101361d4a6fdc61901261cfc5e98bd903da1b0c004822d04d609bc6ee85390b722fc46e18df997f237de1688bc08c3337245ef8093001e1cfc5ec81ed0d861c6438d86b10d6a1eec392826f0a6614f42da8bf70ae20c1c1848bc30c322fea6e4c0930e7e2f640f686c31b921c6c35a872504d60d6c5f44dc98126373c39f8dc89b9f1cfc5e98bd903da1b0c004822d0a7214ec13787250e4e1ad435c8be30e361cf418c8dcf042537265e98bd903da00241168dc9042937d61838dc917bd1abe357800a8e7f2f745f1873f1be70f4c5f4473f9be62fc439f81eb1be62fc45f186c3001208b45ee82c51782379c6e64df18d6237c26f9cdf30d621c645f18009045a2b6c5e982590586180a6f9c6c3001208b45ee8df18e5e0b926f7c0ed05c537b60cd836e9bcb07ac18c82f29bc708140044dcd95b601645f88dcd042d375e38c87cf0e5e0b8a359c6b3001537362bf82c717f11b0e1428be917ba0a245ec82a10d862ee256dc1eb06360854109857f00b22fe41648bc091f3011c063473f857e2f4a39ccde505d51bd6266849080132f740f88009050a1bd4107804717720a845f446f580120a145ee857117ee0a941468bb917b21b0e023809f018d1a463e787388d130f241ab837e8ab31b0c37a400980122f8a29bc5b30af6171c2a087ad0f9e1e62174cded0e71013e34484ed0d2100265f4873f17f62f741e9800917720ba402785330a6e157c5f98dcb05622f6404b826f0e461ac43a8875317860c1c2ac475397722fa40d08382809f0ba42b8800917722f745f483d30e7e2fec2ac804f0ea60ac41838bd9178607b404b81a107061d443aa86b10d721c8c3df826f0a7a186647c8618809f00245dc8bdd17d20f4c39f8bfb009e012c5f98bc3034212141c187550d721efc32a861a8ab31cfc5ef85590ea6012c188455983de0ba45ee8be907a60ac46f18bd885d337bc02783eb17ba2fa41e9873f17f62fdc6eb820d0ab200245dc83f90906133456d830717be182430c87bd0f7e1ad435c87310eaa0e0c05982e895b72b6c6e64def97ee00245dc843717e51f0632a86168ec31d843da87c09baf00246e58dd680132f745f483d3008e1d4c1578bd903da00245e1830717be378e1ad8de31bb337641c04ded8f9e1d42004c0470ea61cfc5fd820d001223e6241848517e604fe1f583f880132f745f483d3008e1d4c15a873f17f62fdc2ac82af17b216d40f688f90b8e1eb43d886b10d721c8c37487bf04de186c0018009069604fa47cc73f17f62fdc2ac85b517ba1ece2e382e51ba61eba3a9c1f1041e15ac2b886048e7f2fa439f87b3055e2ee447c8bdd06160c245e18be317be068401883d303de04a41bf87510ea61d5435886b50d721ce439886e905e20b9419f813c91f31cfc3d982af17722f741848be317be0f4c1aa8bf1058a0afc5e0812117a603b411b831911f20e8c47d4deb8d9a374e3e887308f671cfc2ba8bdd03e2372c107830b0612003c013804717862f8c5ef8bb903420f4c3d98bb917e607c41a982830b7a374a3d9c1ef02520dfc3a887550d621ae439c86e905e204f418b833f17e2282c1ce8a0c8e7f15d45ee81f117b207b439f820f06160c240238bc317c62f7c5f48bb907a60d6c6ed473f97b207b45ee81f10f662fa415d873f008e378c391872706160c2435886b917862f8c5ef872f0e7a0f4c17482f105ca03a418a831904a22f4c5fa85870182005c115473f8e7e2f623d9cbd917d21ecc39fc35b0e7d1ece15a8bb917d22f640f68bdd06162f0c1eb8dda8d831b043d94de98f9e1c6238ec6b90e391e7e2a086c10f3d378e1428de317b9379e1728de58e321f3c397416982d20cda6f1cde304da2ee42da82b517ed378e04b828b04d5378638d8ddf8fa21c926eec35717d10bc609482f08e7f0c245ef46bb8d761cfa6edc1a1012e0a541bf826b1bb337543a846cb9baa1b2a375c3eb009e15dc1fc46bf8d7e1baa6ebcbb91ba62fca6eac7cf0e45374e21b8bf69ba31f4439d442383de08fc18c84231b9f001c17a46d18f121b426e6c5110921372e0f8804f0aee083a6e4c31917c5371e3d88dc58f861c422e0c5c1014e0a0a3cec6b90f3a15026e1c1ed00b2085a6e0c6dd1b7f1f5c3804943868e0cf41a4894292b70d041a5895a9b7b01542be82169b77179c2a74db98a3a368a1b4c60f03ee0ca4182836706d202a2340c6810cfe153a6cdcd9b039236de0cb80249b6b0f4c1a644238afa086220ec423095210726d9c4db030536c626d81848b371f4c3ba45998b3614c42cc4daf8a12121c0d287770f961bea6d6c505034a14946d5c6f90fa61e326d4c4270871369e33b8da584ea0dc26d1c3fd08b5368633e869e9b3f1c043eb86ee86db13740c241878e121e543ec417d830e12b40be436b86da13ec1b54d9d8b6a171a6cdc163032a07226cccd9913620ddc4ce4d9986f20df45254d978a32062c6c845d38b96174c2a74d958332070a6c9c08f083d36461c68d8f82b206ca6c6c09d014213f26c5c1e903fd) (q (ReplayFast.packedGroup 6 0x149273bc4bd02b2397450a833d1b2e1c043eb86ef0d56284c26b84cb1282284473ac13902e539b628d8df09cd739ac1f38a0c9cd7397450a8e6d142e147c3558e6a9cdb39743538a149cd339a47368e6f89a6284a736c4ad0956397450a8e6d0d4a390450b4e699cde39a450b8e73875a14843388e718bda1a7a737c5211cd639b672e8a150d562832734c5211cd239ae6f88a129cd339743528a149ccf052c2484e058d020ebc1b7837106063812732c46f08b5398e32086609cc3168c72c854e9cbf39642a786730d15382638087030fae1f4c37b87730f06069470484869cbb18a472dc5a90cbd39662e486750d0d39562908e549caf06540124e55873e36525f8c47b17e11c2e3af870a9ca713ec3454e518e0a0c7c3a1c7cb0e85393e3c78e4d8f961bca725c63f1c9318ec2a74e4788e214a2722c6770d151efe3e187be9c8717ac22a4e418a3e0eb40e184fb0d3938f60ab83931c7938fe2928e139c261c0271ec4c70a26064c71581b28cf319ec33c854e9c7711fc33c86109c73037422b4e3788f61242666cccd07a6331a08ec0ab0239123623d848c9c6b18a4719c63d17ed38c60c88379034d38be0d38e2d9be61bc26e6c18b02aa37340d94e2b9b3e05ca714c1551c01387628f83c11c393866338850f0d15189631e851f0c3a18943388e189c4f0eb470e4e25827237de23c8df69c470be41b54e218c7a387e28f8e1d8ce21a7270dc2f906dd386634d8e178bbe17942a74e1589ba0602709c7d70f15384629083a502ce070a0cbc19701a607026ffc4c308f237fa707c6411c1b1364705c5a90cc9382621684e48fab1f5c3ea4e0781d60692702c2810a9d380e1d881671b292f4e1d98bd29bf3146c6fc4e018a320e240c981b28eef1f2c3bb4dff891205cc6fec7750fa61bc26fdc7750fa61c0a6fcc4d51be137de24487770f961bec0d34df58c3a18942a747098f2a1c226f9c7d30df137c6287852a9bc71c043eb875a9bb3058432483329b9f062c6cb8dcd834e363638087d70ded2fe60ae8d9497e31444267849097bb131c29241ff807607fa5ecc349099205d238cc0730e321f3c362458f8b1e163425d4bd38cfa2f3e324869c9783154c329859480d307cc2c780689773011406340bf813e02fa56dc4b708351c8e348870c8e231c3c3e8873105cd1ae638887c30f62171a1c1c009179e07a45f18bdd04862ee46ec870d0f9e1c641c18bd30e462fc435c8bd9058a37345e046b98e462fc41c18bd31772376438687cf17c600245e78bdd0486363435c8df88e470e0c5e98bb91bb21c343e787230e322f8c0048bcf17ba090c0f4831b15b608541098bd90a72373a5fbc4d90cc10e0e1c18bf11772376438687cf0e4600245e781e9057e0b341658bf917b12ee65ee8009179e0a6c5f4438397c62f741e6838300122f3c12181f703d237c45ec82c11782378c5dc82b317ee157414f82e51b8607f26f1cbe300122f3c5ee82431bc50ace2de809f05660a0a6f8cbe317ba0f340048bcf04860a1c39d8dd89bc70a740768dd91bbb0b8c6e1cdd30e1d0e0e5f18009179e2f741a98dc317e20f345f4829b07063762361c6c30e4937665f18009179e2f7412180369b870d4c1b38be300122f3c5f48bdd17b20a1c1e982431b85372632c85948193029427e40c5818a003c0644dc3870600da307c60f097536362dc8d8c97f32fe45e08bfb8b72370a01bc009179e07a401b46b980b207a435c82170a6214e40fe8bc31b851ae60f487190e361f3c3e8870d0e4a07f42998dc2806f07f435c81fb0aba2fec01b8bf68eaf1ed43ab4dc3813209ba6c6c57f1bb12fd6288868a97e736340634bc39baa1c323d2cde90e191cfe1ff84208b0b16142a743f787d212141fb473b8e1e1b0e6e982e48917068434440378ada00245e78027007600dc5f98bc307d6122c1fc46b983d215840fe4689812a03b405c43838e221f0c3aa838080d301a4115400997d22f745f183d307061a2429c8533001209645fa8be30d8608b45ee82e50e661ae432c87a50b291a26004838304b22fd439d857b17f22fa4344873f17e1197e32f84ab0ccd1cee5f48009070609645fa8be30d8608b45ee83d30e760c245fd85530cae0b942ca87538e661d463e187a48e7f0b341c146898e7e2f646ee86888e771cfc5ec8bdf06b61a265ee868917c51ad60ce819b00491ac60f683570792376a30cc05100490e0e39f8bd317b207b43618009045a2f8c3a9838317be0c6410a871b0d6a1c9439d8be906b6379429e826c87072f8c5ee8df31bc61d4c30c873f17a62f643618009045a2f745f48207060e2f0c6e48bf70b6a3764358872f0ea20b8c6e183829b93002413285f717f22f7439f8be300123724361822d17b22f4c3a985b91be237660f687190e46085c6e7c00504dd37261ec8bdc8d9b1f44366475380120814004820717d22f4c2bf8bf90a721cfc5ec81ed0d861d4c136826f1bba02646fb8bf08ea72f745f183d30ea600245e9873f17b207b411687230e4a1ac435a87450e360d3c10980051b9e2f7c184865517f51d4e39f8be30a722f4c2bf8bf906362fc45ec81ed0d861d4c358872304de02646fb475397ba2f8c0048bd317d20f4c6fa8bc30c321b0c116872f0ea20b8c3a98dc381d2068405f8bb88d130f4c39f8bd903da1b0c6ec826c8c3337245ef8de3001e) (ReplayFast.packedGroup 6 0xcc425e86771cfe062c28c8959148e0d140aa81391c563642759c33109ba3acc43788711d7718a47454df78a1237da75cc4dd0cc13ace1988eb30ee93ade3208e0a9d6b07c41874eb389ba18a435486610c7a21e443b8e8a9d4f18f43304e8d8096053a3bac86514aa0cc44a084bd0c523a74027851114a612fc74689510eea0cfc32f8a3f0aca0be43e2c30f1d4e0c42198c7c5066229943538d8f14cd3ac6382874306451af600587890d7937661d98dd886633ac41988a691b1f19dc6c743318d521f120cec2f9075e386c0cd819d0661399e3198e669d631aac3e24eaf8aca153a751c15502e539c605581209b1f0edc74b4a0b8bee013a3e2c941035e295450581e30f8a07925e9c5190732363a506c51f17a51f1652b8c69097a250452b8ea3098a14140c585190cee147c5e98e71147e1c041a086370fae1f143c5852508be022c26d8a0d0cb6164c21084b51d5b17b434d4a0d8cee2832751c5050316146427384eb08ea3a8c3c587d70e0231a4738c67717a63aac51f4a0b94aa295c7388a0a9d4b11e409a84889843031405984671841282e4a08ea5120e1314282818b18d2146433b8bd3141628fa755c5191b1e3aa61c28e969ce339c452a4ea78096083a750c15506963552738ca5712823a94262818b0a3219dc25e8ea112a205541a58d550dde1f5c38081b3070a1a947388a589d4b147c6344ea188ea3a82751c4c50a4a1a942308a5914a2390e1fe8e428eeb144452984790a0a062c28c81550272355437886f30fa61f2c37c87750f1e0694243843317b93a8626d808b024e049404d80c70092011420d84b702fd39fe1db8e7e9283284c4a046e18ebe1b8274fc7d70ed53a7633b86290d15386e33b8e1a9d37184c32d4e998762386a4e6c50f0a36073c4e64e978a3e39c274ac4650a0a144c2138e930dba1b7c3eb87b90ed61e4422684990a493a4e059846302053a263538a669d0f1aa45344c6f8c7e167432e4c698d4a29624a0cc69128227744ec8677076e31ba6ecc2f91bb131be73f86ab13bd250633b83b90a3e31bc4a08e929cff147c31e869c9aab05cc663c1350272294c37ac47b0a2218cc37a4c6f8772147c33b819906e205740e482c91b4131a673f8c6914d227846aa8c6f0762059c7494c6f94b235540cc86770c520ed41b882811d2612b425c816518de331c0dd8877009e19742ce85f704560b62663ccc707963312637c165097212b443b8879097a0b8448680db18de197416c859d0455355625e8a591aaa14841da8bf90396243406280b318aa0f2c62b4d558a420b8448681cb076a2fe2634ce7f18d2355435489dc9aab0ed46aa8e870d522992743c67703323a241b84d558cee06641da837106de12f43548a4314ca0e3c6aa82811d263a1c0f3890905c2331a743c16501b612e4256887103ee3a1a6aaca43071e12f419c852117f2072c48482e11aa93a4e0cc85211b2a0724748c0db03cd3a3e2618e749ccf11ec2888e669d03057429081cb038206140c080d31d0131a673f8677097a276452b819918d23a3c1b78e9112a20cfc17c8a3e9d2319dc0cc83710a4205740e480a309ba0dbc43288690c520bfc07180250292060c02083129d1f12f41d88a3f067e2544746c4dd0c5221944348e8b809e19842e685c91c9531a60cc8677076a0dc46348e898c8239dc0b382c1066d31a633b819906e212f452a85210a0a145c51f8c6912a2055c26382811d12079c48381c500de03940ba8a510de611943e5878f17b93a2629080db0392059425c84ad10ca21a4743cc6f05b208ac742c59d0c521972637c4b9095a17a46fa804f0bee1972634c67703320dc4290815d17f207240e58907018a02cc6348697059231ba741c13914a62fc63148bf09d03050c5084e7f9cfe29643558a669cff1a9c73ec6a514a939ee1de869c897b12f4509c50f11ed2836309868a897b284c25e8a0c828f05340a380249cef14840b38199039139be05981a486630584197833309562844112818302920092197c32f09720cc2734c5090272391e0aa8dfe9ba7192470f47258e4a374c1714e2789a20602701c4ed09de0dba248c47b0c6612426d8c5211c05285628d89cc941b283472e8a150d56284a50bc08b1b6128460408077004912f625e8e5d142a1a9450b83a78a3e19c432483a70d39283e01e80c294131f5c3a049cd89ae14aa2f8c5f113051dee3eb877b0945260e32186470a9d250625c869c91ef146c23884d30a511dbe3dc876e897b28244c184bd1c8e283c25384ab128223dc71389cd142239ba713ce5d142a075450986a51c4e285a4a0c1d112822732507ce69139a250447b8a0f1423062c28c8e5d142a131428286a5142e19c4505c51f08ce14943c587d70e02363c1c28e709283397450a81dd03ae284c4a086a50686285c338851f142238f450583a11ce1284609c8a111cd718cc5fa4e699cba285429081d514261a9450b8671075a39c2723c983141228347238e77139a12ac72e8a15141a1a9c70e8a169c8f397450a8a0d0d56283e509851b0a1e391a25ec9831412397450a8e69139a14640c581591cd612f45078a1309ae132c4a08a11068604e428481731bfe1bbc30987d70e02143c6c78e450726282a507c4bd0956129c0c585050a32397450a86a5142e19c434d869d0bd60e145078d8f1cf31c043eb878b08c2))) (q (ReplayFast.packedGroup 6 0x2f743098dbd89b216bc20f8dbb896a198a6d7c99712a204e428484c307e6366c24387730ef2166c6df86ff0f1a149452a81d313b2062c0aa81b1034a36b60658e709b370fc42d7841c97bb0fcc3ef895b8b5e099a3efc209040e04fa3eec00b0d9d1f5e1fe841887e70fcc4cb47d3867e2f720a2c4d102891f462dd8dba8f9f14646e647cb8a1238923e4c1ed1bb51f0e2908d9a8f7b11e46d747b98a2636b21b4c01d06d11ede2348e428f6b147473241ff8ac607fa3d7c34712b50bc60f782f08f5709046de41b58a3206d2109c1eb04250bd60f782f485e707bc17942f783de0bda10bc1eb042d08560f5821484df07b4137426b83da09aa138c1ed04e109b60f6826c84e707b413941fd83d207f2101c1e90405113628a844c891311e424441b98a3206e20d8c519036106de28c81b68d33145c34c44518a2a1142227c515089d08060f4820083f707a40fd400b8f86002a374c7c30dd11b1e3e186c68f031f443c046b38fa21aca3cdc7d10f791b9e3e886e68e1f1f4438747998fa21eba36fc7b90dbd1ade3e586b68f131f2c3e446e38fa61b8a3b3c7d30ecd1df63eb877c825b1f5c096474f8fae1d3a3acc7590fbd1e1e3ac87b68f0b1d643d547638eb21d8a36cc7890db11b263c486c88f071ed43ee47498f6a1d222a0c7cf0a811abe3e786ae8dab1f3c36a45418f3215023c0c79b0a8113963c384e48eff1e14272477d8f021392371c78309c9128e3bf84a28d6f1df4251412d8dc604b2005c6b7001508660f582189d7b05640d9c51903653ab626385258a2614926c8c5191b211be626e86f89b4711a46d14e978ce23a5a6f8c51f1be12fee0f68bfa9b43147c6d0461188fe1842099c4810265083e0f8820e845707cc115452d8a3614b2295c51b0a5514a628d8528892b11ec24a448f88f6123a249c47b0925115e28e84568a5f146c297428383ea0a0a22cc51d08b1115628e845488b7147422d445d8a3a1172351c51f0d451a6e28f869a8d3f147c34f4bdf87062f7a182c1f706090db60b0836c838f14840e341c18a4207026cac5211b29070e29081c2838b14840e2469d8a3e1a72350c51f0d4139de1d88e769c77190c71d42b383ea0aca2e0c1f50b813986330865f18de18ec73041c98a420722755c3851c7d3aa61fe846b08412f760ab84c70a2605d47278bdc9d4318bc3108e169d1319c45e74e8782ce12ea73fc5c9130539f65db8c39048231da70ec63d1c3905160c08185028a28420cbc521032d199e19f81571bfd0fe626c88690b5211c43338665096a1064210857300860fe273dc6130cbd39e60b0818297e3147c33e8bf09cdf073c6d84bf98a36073c5fc4e3f8a3205540d94e398a1204e47184e0b8cea19cc2a74a0b9416197a3afc54f1bea18ec32e475b8b9a38fa198ce5d06611c0623983da8dff1d7c37f466f8a1e077a198c3f3066212f47058e390cde284c5258d9903221c041a38a648e03284c52589dd07121464438886f0ce2147c2f6869b0c92190c3238a431cde3644484875b0e0119be338851f0a261aac52689df03220de41c48e79067219bc5224e7993be21cc43a86710a3e3a5c2f683bd0d36291432186471b2239bc380890b0eb71f5c170875a9cdf11d430186010b4a38fe2e4854e8eb71d6c1ed4e3987e630847054da38bde368a705ca131b6f36dc7438a649b6f1aac7444d558ce23aa23c9c6710f2530863388794939b188c3e6c6311c2d1e5628f85ed1cfd1e4e28f8eac8e7b1f0c39e476b8c7a1d0626e8e0a87e739741f946f98c821992379c6290cbd0206610890680ef072c0ae852101b604940e08077010206546db43f3897a0cc452b83f30ed625441a584c9149206443528a590de6276475086ef0fae1c0437c46f38ce214142898bcf147e055c6aa86f30f961e3c292846708c2241c73e8a5087e70fcc52b83310e821dae5098a548e8329240c8850513b21a9452c8671098a146443288690e82241c3b58a5108ca38fc37c476b8a3e17ac1fe84690d36115421489830b4a180a3a0c67113b2146429b8a511cf21be6338851f1d5628fc337c6491cf514de28f85eb0d3612d406f8e6487e70fcc4e68a54889714841fe846b1c710fce52b8e6f14b219c45e78a3f097a131428285130662292450b890707e6112c52884650a4a1e343e987670166109c21e85c50d19112e2f584691b450fce48386370682131428285130322218c4338511018a294c059846708f236b4292878b0f1a1e4c3eb87d30f2a1d043b587810df21d9c3e681a918d611a452884271b5210f427283f3090a19bc1ac835f0cb60c7c29b849f08953ace2c9865a942f05740e58a169ccf13447334bcf8a420efc5e74e7f87821a7a73ec5210bd6037434d84b51cc939d6081824f0201368e29080e51b45121e23c84869cdf295c4e68e7c97eb02cc0d44bf1876e1a724a0c1391bfd11ce6f9875c820f02cc08341df8a3614ac294847303bd0cc650983308eeb142c7374331928219dc25e83310eea3acc73f8955068a055473a87010fae1bbc5f884c314be189c5fa4e75831614646cb81b314860e445068a6697e339d40b98a5f026a2fc273fceb3066239fc25f84c71d7e254a73fc3310eea39fc50686a910ee18a417c830f0622012c1078571009d39fe19887750cee1aa475e8e7f14c63afe2888e9c9d7b25043ba8eb30d52) (q (ReplayFast.packedGroup 6 0x1e3c726878b1412055c0b98175026a01b4188826505de084419047bd8326366a1fcc8e303a225e2040c15702aa24140e889d6809b01344a984c714bd013626184bf12a900de026803709ae39b4026803703b2241c4cb80b3039e27640c584d711ee0cc4238808f0b5a143420e842114a60fe41f8808114ae04d426087bc97a7062c5e94a55831606ca528c6f71b7e3a7c524ca49036101360268e67006d1a8e33e86a290cf12d4210486587fa11520a2c1970289218e0c581a68eab173473f4577884e1df21fac63b0c2105fe25584b902fd060625c81808703033c0da418f89ba16ac33240e38392038607080e3004906367098524824b19c408fc63d0d3503361818610810312a425b8182809b29545298501097e265c19885ad009a033409a8e3714ae020422f84750a4a241c062878d0166308c2cd84890cae306a040c997023e0202066c037011e05f2026c997066216b401b808f09b629545298501097e219c4318e431cf604d402689070166119c3dc8525031a063c0c8878b0f1a3a7c6f98865035a0fc41fa8381083a107c3aa8469024a002c0668a50809b16b423a841d04ce01342bb813e9cf700dc72bc08f1b65390e26d84b702ba108423a81e49c6f16b43794e2588ce14923c8c76f0f21374e0ae81849b6312242cd878d0a49292624f844c92a30e4c0c98ebc87e7138c0d84037942600da0a3c4d31cd900de52a8db1028e25444cb8037120e2954732878d0ece0fcc52985110a0a131c05987b909c6064421e8a490b8a31a633b868c828f0fcc0a34a3f9c9e3992357c4b508b90fce52a89970d5e00dc6e983f314ae265c4a88e650f1e39346de8a3f18d2377633887778c920ef434e43f3932e254409c8505006e1abc1f985ab0eee1e3c7328dd388be02026dec15706863a3a6d8c03708ce241a6cdc3971c7d331e04d80c2995712e40e14ca988d216ba5f1cec909112f7e269852a97bb088c32585908eef254426187771cf612225e3c69d0d360e142ea81b7089e29663b7870690d3184c75246af94261aba432c50b1be61d9c0d284e308711e0632282fd0c211c8e13f83708d8b06640e446af806e079a30ac9830d3516be1fe84568a5b31bc72f412587f60ff409241698b2a1e043d141258c2a294208fc08d0b5a049c092841d0092037604d80c6806f284c01b40d389aa14a201bc03708be0fcc52a846114a202342d68ea9083a13340698127009204fc2b7860481a700dc52a845f07e602342d6841d08c229440f1844b01ba10ac0908049018d020e0aa818b0361015e3c58dbf036100de01b8477023d00de01b895114aa020c761878b1d3e015c0a8849f02ae055451f89d90d4a29641df8649038e070c06580dd09f6294429686a280af331c4a88a55023e020c761878f1c9a1e342cd8df30f1636fc2638513006e0fcc116817102e60d0c51f89970a0a05a44ec8db1149206443dc81a700ae294c31980d30caa32aa0b4c18b02d111ae0b180248107254452a84c7023e00dc1f9886510d211ac761878f1c9a16bc0368079010604440b8815102aa27640cb8e57038116be52a846b0b5e294c7128a568b5f295c4cb850512a2131c761878d0b360fcc24484870c260fc46de452d8baa1142235ca5712a204d47418996823f047c28780370a5a047e36286af14a6254452a84c708d600dc1f98ca90b5e295c1a18a3f132e39943c5878f1b7e393406989d902aa047c036817081a70534432886901a516be3578a5307e6133c31685ae8d8b2544235803707e605bc39146af94aa254426386af0d8a11ac28085250f1a166c76046c58d8a00dc1f98723811a2f1a362ca570d5e29542808951098e0fcc03685250f1a166c6cd8486823f062c3dc81b10156032c08f452f89aa14ba357c9510272265a328cddd1b151856213844c8923138c226446b806e333a1c1c163026505a60b481b2828f294c096c511099a051a057c5c5009d015e0c884790912194435b805708d602bc528812d084e0d7e1af877c82a719c434f4147826a124201bc475006d02be01480e910ce218c03986c5015e1aba01bc99712a22f7452b84c907e6051c01b81d30a1e27640c5815517c60d0c51f81691c7e1c147268171026a04e452984cb092100de0a3899712a22f7452b84c907e629542828e650f1a1e3c2cd8e4d17c60d0c663817102a600dc5298633011a0e0c004830e806f08b42448615011a2f7c01b872305e9331e4a88cc7132d36b62668e3697c7051c1f9808d17c5051e6d6814682d30e140b48dd314b136b628784d30a5105a61c283971c862922069c0d318d1051e1f98ecb14a625444cb8a551cca14140368dac81a7059c1df864902d21f0c06981469d9725444cb8a551cca1e342cd850500da2f7452b84c907e604e424383f10b5a1072764cdfd02e13b1e10d833682d308840b44ec58a1a132c2944dad8f1a1d9c3c58e9f099a16b47548421083a29441fd83f1084e11346d684389d87140c7564ec18caa122275fc5eb1d4319c434d4e779d421a6a738c30704b20cd229bc6710a6d39962828eac9c87086c6ddc2f9065d16be04685af1b7610825eecbdd1c4b0fcc3138ddb8b5e197a6d7c0db1ced2f764cb895114a6130c2848daf02362f726d7ca5307e602346d74dcd84360cba5eecbdd0a4a11dc52a4bdd92a2294c09c850909860fcc3c6859b0912) (ReplayFast.packedGroup 6 0x6b66d581a88357142c05b81aa8347068c27081ac8c5f14442e6862f0d0d3bee2278ef989be1492329cc7d0ca631da77bc0491deb026c0604ef3813e030273bc68d1cee1a2a190c1eb03de0c82482c9050f193bc626481729ddf174c3464eed83320782775c275057110ae21580249dd313342104e778ce21d5473b4ee781aa03640124a3f947e3a3a2f8c5f10d3d3b9623485eb0c053b8e3098eb29dc316b430141c58332071276fc4ef1b4d12de25684b7083d390e0468e4282c706540b181c2870706541c14ed984ea0aea76ac4bf0a0a1c0c6df8df30b361e2c76f4ed1897e142423380b30a4a1ee43c684e30ece166c21e8ed909113b262cb80730f531b243d44a818d4a2a0275ec5d10d193a9613a836a88d719dc1b7416582ca11aa731c0db038938ae09c84c3031638aa720c3a91957036c0e3452b995614ac25584ad1c8132ae27784ed075a32ac1d6869c9cb717b42ff49418a12055c4a04e49831638fa723c5d1009d1f4e3e981b89c5705647158ebc9c8716b423a841c9c27174415e4c25984a390c7098d35054e30f2721c287053a0a6c6214e13851e0a4462a4c25984a33e4613829519cd30967098c25054233aa70dc287053e0a6c6a54293851e0a4c6b14e1385160a246154e099ace318c14a8d409bff14047234413898a104a637c5d10571298e0aa8e2b1c7d276e0ac8157127d104e26084c912dd101e20984070975253e4b884c7157d24ee2b38e0a920b1d9c21e45678ace3b42061c5d1018520160ab8172900718d431b8a848fd70e746d247e99bbe1cc23e6c4c50f71013601b804d14261f323e8c62909aa39823e6ca5f0f9a29843e886a514c51f46338886b10da3b5c3218755009e18c470b8e428f9b18a4435886d07f31364745439b9be606a2026ca13009902060aa87bd0e0a19547268e8e809b00dc04083f9009a25541cd894d074e25643e6895487f301344aa839b129a0e9c1fc43fb8b3a197a1cdc39b12b20fec3e6c6a50c52255a1fdc39b07f3256402785cd0b92201440186a512ae13645fb8c6f1c910e6e40188050ce23b5c3218755009e1f3434f83ad074224ec300894f08be386a097ce131cfd020602683f9006e1fa4040881f0736383c532804d13ba04bc32a8e628737013440f8e0f07be0e6c35285170272142423c89df149a062c3368e090f79020628b81390a1211e401b808110e221bc52181570c721fac53283431b7a37fc37786f10c2636fc3bd8df30ece2f4c1fd89dd009e07442e285cd121202cc0d2818909c6064421e8a4b08be118c33b8e45073e0dbc52d84eb06021f4422a47eb82ae1fac19f8e3709791fae09c85091cb637fa040c0371cba02040e889db0272242c3f5890506860f7c1cf8a4d032237ee23380b30f71242e352890a93b7055c482c6a514891fae74786a51c9a1fac4854081806e39740f080e9010204e428480370d4a29144ef818b17a63b8c38185251be6166c0d28433090d1fa61fc804d006e39743f483a714d2207c4f0818b02aa3a9473147e9827214243f4887110de290c5328a6702ae0d0c31b8dbd0ce237fc37786131412013c2e687551c3e1a6c1c28e17063e0bbc71d47e993b6142409c87e907be0eb476a8e4d0fd71e3c76447e983a21fa43f58081121a24146ff83ad1c3e184c3aa804e93b704e428481e101d202046fd89e113be275c28f8671068636f46ff8e4d0c261e3c29284610d16276c27587b69d4b19547478ea50ddd37ee2848ee30a4a062c09c8ee11d2e3b941c284871bf606ca770c1391dc23b52772c18b0272142474b838503661c0c6f9843303493b8e0c5878b1d4b36fc7524e5b8c26396a770c18b0a121bc47268df30b361e3c76fc1a5090e10cc2924eab89b216a420c4e63831604e428484890ee636fc703ceab07bd2f8e26a8e628dff05540c584c3027214245f184890ee61de46df86ff1c0e06c276ec4271db71df437b4ed98c2602ba76bc3ab1c3d04be0aa818b027214247478dff0dde184c6df8e3f0f7a0e140978a4a920b24141a1890a9dab29a46de8a469da31594027499b875a38824ccc0e508b90fe650983f892f3141c371482187360f7a3e9ca5908a114a6275852887f300dc4ce83f9074e26843e986a5133d207e1d283de8fa7383c1fcc99d133624d402683f9133e1f4c4bc86a5184226823e9c993126a01344cd899d07f2208440f8ec30ce21f4c4ca89511b7e1e2c73f845f08c226642f5869b0fb31d5430047d38ce2208440f83a10e13387c34f86430eaa385c221c631009d0fe64c985011042207c76989a108860fe4314865f0b5612f423387d2888718e40ab85130a0211e4768899503260e4c4a887051b7e1c24385878b0fb239fc22f866d0d6e139434c83fb088610942ea845513313b4e33886250c7a282c34d4ed19042207c314804f0cbe17342e485ab0b3a1f14180854e9d9b3b344ac4ecb9d96298a767c3a307bd3b3635289569d971a945304ec988ce39fa761c99f0d4a2682760c31f14121bba754c3ef09f93a960d98e8d870a0f7a741c39d07bd39fe28085249cf717ac22a4e4387561a7a70dc501031a25426cdc2250049308e2c185670a9d306e0cc8e1a825f0be470d8311061e04bc7464a5784360982529c21d04bd27666df87bc8adb15b44cbc5bb0a9d0fce06783f3089d1f4e03787d31325241e06781b082eb)))) (q (q (ReplayFast.packedGroup 6 0xf346624fc99b7e38027e3cccd19a10dae0fb81f506d53f161be8fb88f6b037c2f787b49f87019411547718ee21c2c0d84fc1840a3baa7d0c4b5095616b47d04fbf81760ada3efc08d0b5a1f7c7214fbd80be0092239c47303513eee13a82b68267066c099417d810a05240be45418a821eea7dcc50b016e06a26e0cdc103693b7e1db8ede926b155c101438183260e02499c935040a24ca7dbc0b103513a961d78ea49f6b0d2453142818502170a7d9c4750c092946067842714a206a27d8ce671581287e1a3833d143d3ebe15780be876719241d986a29eab18c47aa4da988c636a2082c6dd02093eb610d8dba9b8337040814fa98a323ea27d5c6490d353ea621380cf08c629640d8849d0dc61c0a7d3c391071a2a1238cc7ab00aa1c627d2c21b18c53e8e1028e129ed319c47b487929f430234210458f8b1e08aa326c5470a96193405e4f9f881e10343ef4f139e260c3a26fc5bd050510fe0f881f5056d10ee21d84df087d3e7625584ad0669114e22984fc9f37017c04842e985d20dfa7b1c325060915ce2b98f6286530554483432786520c9c25d4f9985de0c326dcc0df1b7118562f586149f2f09d416b4ee581460b6230ac1ff1dca13e421485a50c2936861d08da09b370b646cd82d694af081452b4f698eaa1a326cfc1f10619296621380cf036229642264bd9871205547ae8d9f17b136ee1d78dba9e3733fc1498d3c9acf18dc31a8a7698c7081412f40bd87da11f425d40bb817602f401247df8fbe099a099c2ff0265056e6318485181904ce0ad8132830312ac0c0406b82be01aa200c4011ed115a66ae8d67090a32da09fc421083615a409f497988f225e2412c82f10620092411c82510460092786c5ef10c93b1e1de864902c23b1a41ec313061a1834182483b907620f401241c5876a07126cac3b51b2926ae1c5838713553c160b383bb038d17d606f85f508b52fd62858bf49cab0a2c78d403f807e3c326d8c5011b610a4e1438292929f104c4a748638a0a218a720c51f1f2d306e0ae8f048f6f074472043b18762306a0ffc51f0f6d07a60f481fe9663057472a44cb89962cc2781c4d71e0514ae0ea852a81a7143c0694e3b8cee39aa215c3011c75101622d8459080a10aa110c2f90412081c1104e55839a39520c2c1cb02ba06140cb8a109f2f11f41f684dd0c7a12ea666cccd078e0f246614f959ae6319c21b8d6c9f2718a4027450d899614342464f9189f61a327c4c6a51035311e23a8f8885230a446234f8f8b5609924ecc5ad0bfd1dce4ec87729b27136c1f583ed0b5a364a7c6c51f08fa0fb45b1c64916c50e061cb83809f17117c75549058a06118421389051cfd3e261f583ed0116136c20d4f8788de39ea7c2cf850d561aa44694f85915a3e0e35288b09cf70fbc1f68e7a9d570fac1f68eaa9f0314040d68e7e9eff223475bc4dd1d6d2dd626e847d07da19045b1c161097504be09781b296b70fac2f34b37816e068a340c3a306090cbe1ce83e084470eac74b4221865e088411186b50d020dba3ebc4690fad2cc6286848e8f97130c3e549d7948e275c1cb8a3c965f2cc459b8b6305362cba59bc289166d2cc65ba8b31051e2d6a7bec39d05653dee767825a9ef30acc16b4a53809215be2b7813e80f301e45294f778bd2178c2a74f75916222a435288ac9e2b027c78a4f73955a2aa43528aaa9ee32a4454686a5151d3dbe16682649edb07dc0fa83729ed7170c2a747ab83d61eaa7b4c21d00d53d9e0318090966f0a1c59b4f658026031a784c0471e113d8e024813e9eb33d641004f6192ee1aa44b94af78ad62bbe023820e95d33d845778af705362ba27b0cf6116620a8459b4f61853a0a9c5ba4f5f8d5228da7aec1931c7d3d6e2b5825d1e8f0104107425b84b63d1a7acc6c90e293c7e1458f1e891700c42454f57857e0f7a7aac6230a9d3d4e47588ed1ea31a944744b87937626f435289be96e32dc45c34f4f8b0e08aa6cdc2771b352bee0678afa9e8f161c031822a89e300c40d08f4689cf13c42738ebc9e9b046c301498d8d4a26320c3c1870d313d2e184868a9e930c644c2435f8f4a3cda1aec35d06bd2dc61ea83d716e13d1e36880b8845308a419a4b87970e0f645ba4f45931a1aa44c84f4391f623fc35489029e83015479942f386c20c5c1794f3f8636085279ec09904dd3cee02a82189e7316e41374f3780b23cca79ac0630049379e6f382149e6715fc10b4f318b723c72797c0590afa085a796c78b1cfd3cae2ce8df49cff12fc73f4f29945a11845144f278f0a1c8247ec46111f93c7678e82e29e4b00cc0fd4f2389ba1992790c02d1b153c7e04b85b905ce3c763f4826e9e37025c1374e63875207447314f19807a042477a45e7899e1444313848c8807179c20184549e2f315467c82ab1ac53c5615788f899df33bc6a48d0f050e3582677cf1505120a6c6774f1599fa0a3c69d4c319862343c63b829d1ac130c678a8c5d053630c278ac2a7054233f2148cf151a1a0a4463a4f15852a0a3c6174c479a8e311c1538cec9e270c4c098c131060917c670f86710be13c4611a823b19f13c3e0108015018d3c360bc80909e170104784c571041d36c625f8db09e0f196463347978cb2350a370c6e10f2d3c160e681c2825f12fc0974f0383b639b2780c1391da10e6e1cd87029dff1bc477ecdf30345) (q (ReplayFast.packedGroup 6 0x29344ef819302b204bc22f86008c4b348c312886d0c6621aa436c6251a4621b411180370d5621cc43a8e810eaa1e4a436c6251a4621ae53086ab20991896719862710da21ac31250558676414a691cc211a45414e0ab90519c7238b67168e8e9a4738d46918792a09b088c01b4d239b1e292c4ee864914860e4c532887110de1d544ce904b14be413469182230661413e2ef85c2a09b25541a18706a09718cc7404d23933a192452184b9095627746c78a4b1cce297c2848223006e3f546e781350302060c04481e497e318f45f8416b8036008c0b580bc9a37348c1238d1a836306c43c5849b0a49378e1ed8de31b2d346668a8d1d06b63462383c18b09861c1a824c3311339411e43c86a510e94116761899ca07340e4439419f8042008c0cf8ea894bb100c52e486588d22192821ca4714853b367668954a083076c4ce503f93c21a944ee44518a12114281ec50b14a140ee7168804948f29143528a46a07321bc3528876a06f062c5314e778a2219c473b503588c23992800c5030a4919be26a866e8f53014c03987a90b312fce0248bf284e70264222900104e501d60b7802b00e91e6e3cd87c0a0670c6410a50318cae1d8601c876087ef00e41fb4f3b82523cea817cde90f753c9e18a830480b315f402c8f26997f02d48174c15a05a305465f502f816e23aa60acc1505420a2c6604c15983a0a2460a4cbfa05a32fc60b8295198940b614280c4a0571d44393476d81c21f0a0dbc76d0e0606da7afcf5f14753c1606d8f049c570e3419d8e2aa053142409c838906f21f3a813c09b01852fe61da8bf88f0319cc3c044878272121a812c0b712092a2e2848a8aa04718cc2865021802e030280fc50902720692736c1d51cd936a628580b31b5140761da86c49fef07646fc418589ba0612508c15d0396065c7fb8a1094a3062c059846314a1406e1528beca03302240c141c581b60712703c18b1c0d405e26c8420800b15fc2dc80049e4f085c7938594a02b17446345013984a0adc01b4fc993061e4a064c5c10b7a03241414ed3809a0f9a6c3ce37066105c60758170813b02740604b63871a0e245364a2783ee07d41ba4a238a3e2d8a229c1f303ea0b520dfc1bf08a50a4e5118e1b052634d2511ccf91a220a34675452d899e144429643a5873e0e94182492b8cb219546c344438b9a110a494c5e110c9187e24d8fc90ded0fd630f830107e9249e5128a270d56288a1d0c3a11d2d1fd63fa8a13124d247e0ea83e48feb1fd44958ed30446247a3fbc4ab0f251fd63fb87f50d4a24a41fcc62907f1404626e8eba9b4f06646d34ed39426249c3fb87f50d521aac4958ed312513f1e2e88f929b4f0ed46d3417382ae0d0c0b947d18a1e1fdc3fa87d08c5718ac2b2865e9d23059c0e1c1c31d2207221e3cfc7199a0f1c6654f3785ca1ccc38e8f36a01f0e741414fd586f23f527b5c47d08fe13cc27a8f6a8ec3157c3b04f3d8b6a3cf23b0c48507ee1d8430d500d957a2a9c3558aba86bf0d7c100500b85623d6a804ccc5045e32f2803c017001e0242802cd5d1a1608bc69350038c120bd2800c0d10db21caa7ffc00f04ee083a79dc3191e75001610b800504dd3ff627d81c89ff70e443e74805867620127fcc50308ce3ab27fbc111032a070250ac1db14293f8674f8dbf03163f8206bc15f0396035c0e04ff5825204f21ffc3ff083d3fce0f881f304bd1b8637081029e7737a43488f3b0a760bd2772c26b1bc208521f2c3a907c906e60c98159072606e2619c0f717890aae1558c328ee73b94141408189861424040877315153cfe11b8f3e9fe30e941f04ef98c7e18ec2a78df51df13e862f581249e2f00c40d080b89a0f33dc683823b19c10aae1558f1705360a7463c4f178556317c1538f1685570aa4155829f18a930ce6198fa1184e0ab478b4fa185463fc2619ccff18660a846884f2d8c720c8a77dcf770bfd292674f8dbf14913b5e28a85030aed3a0628886710d0d1dbe24e84470dc514be23b852e830b3a040ca81848e0f04e4531445182721f3a1f9ce9f1b7e0fca200c7071df61dbc24c845080ff01fc2004bc788ea3e82066c645019908860f882208fa718f476b477188ca1244796469d819e1dc422744e18d3a0e14067846509c2126c24c8bc709c61f4a248c46509211a8e1db86a29fe30a946154fef9eee180264acc0501ee32522a0c5410c2d3fa677381209df3168c32f44919d3e36fc06781b7836e06d424f84909c0b0ebc77c8e04896f023c2d684b68b4b16947f44fed808e3eba25bc4db096e060a7f5c73705cd3fa62cf854e9d5311f47544fe782f209926ddc2251b75367e0fb8d9e843b01f46d9406b843a01aa20cc5ad08313f96699829518a53be611382d887e7033c1f9479181e2325a1f9c3f3093e1142226c7071b7e1dbc3c58ef90899138634d869d0baa0e1477d81b509c2138c2928791089d3f8e23285030a4a1e2c6df8e9f1fc138962818e249fc3109c524c0cf14913bee3838dbf0ede1e2c77d4fdf823218127eec3fd0f692a361bd8a8c9fb708940354fd98ce23eaa7ebc5d505a91c8e35a872300493f561bd8036951704e42444a7195160e4c5384fd3859e09927e8c37b1f7110b621689789f9f28b43528a309f9b0cf41a4895c8e431e1c3904f97875e3e5a099c14302653a9617c8ea49f9708e47a043c7878e) (ReplayFast.packedGroup 6 0x1fe20d5c66f0262132c44083bf10fe233c33681ab039620cc3fc837903221454213850b17ea1bdc3be8479101d06ae1df887f119e19b40ae851510660de40c884270a16256470a88bd026a11e43be86f70356133a440c82d102921fe0e78df890c719bc4168848903f179c422466f8cde207c3548e3510a1207e431838903261aa47c5887f1c6a207a43fc12f02a205647208f7e90c704c4337880103260e241f58f8b0bce1aa4408881b025e38840ac83bd100d19be3548e1d103e20e47c581911cfe1e346f98fc5099f3f1c37c43bf82ba3902098c66f105a04c40ab83bf10fe22121dfc66f105a04c40ab83bf02a21aa42678e391be61e347c58e7e899f148440f863d017a133c74488808263218c3168863105a203c0c8882d1f163f1c73281310f1a224e6f98fc490c719bc431887f89b219021dfc8330d520efc41c4863905a218c41986a91c6a20e2431c37903221f2c828861306760d146ed8852905b11c4755466f8cde0d4c41688630a36143c0cf8671103e40a441c486390c6203c814883290c738a46df878b10c618b47c58e6490c7064c1c48a6290871184800482d899619bc1f588510ce2179c28f884506a620740cf8e390a1e37cc424878d206919be0b683c50d5220b43378848905b05b41e2866f0d5220cc431880e904711d4755481f87d6179c461480f87d6179c45e462d87d6005401180210036179c41243bf802a008c010801b10460efc710450d87d618b4286476b8cee207a249c4cf0c5a124a265c82d0996228c3b5880f07d6284c45a84c70d521aac28288b9116e179c7c588b31d5a04e43c6878f1be6393471888051126283443f476b8ed6284c45a476b8996228c42188b70d521dac45c484389961aac451481f8a42066475444cb899619dc40f88b717be203c5f1887f06862ff44598a4d184e184c52588b50a363aa441681991cd2210a613ce4509952ff671d84ca97c720842654bdf89960e8445c881f116e3c0c35288b48997292c45a851b0a1e132c45c8b5b8a56296e338819e8997207c45b8a4b116a3c0c40784c914b621fc1a1850f11260e5441684cb206e210c0ea8bde94b72d6c52d88b496b73c0c4078893103e22dc4168a5d11660e9c45c8081108607547f84a5d87d6408a52dc81f074e22e435288b6903f296c40f8843105a2974449819116b622cc31483a71d6e2f8c45c880f116a0e5c531c1551f1604ba52dc81f108620b452e8b5b116600542a5802310fe0c143148311026a053c3b58f031172296c45a481f94ba2d6c40f80230a960c1400a862906220f940a74a6183a23c1252fc1d107cd297674e8a4d8a1e29321cfc1d1073d296e0c58ed517a519063208a4f8a42059c05e4a4d916a292e11188b90d4a397445b44cb87d604d409c84cb1165291e288848e948716cc2ae85c71b8e3c82370c6e10a4927861bd8fb693bb13bc7c845dd8cee27722edc5db0a7217724efc0cf0dba3a4a49dc93b0d192776701868c891b144472c848d07d6153a4d0c1190189267616283de8b6b16d472a49598296389a3e2cb5b14c108c661b8c530462309a3cfceb50f8907ae0f5857f0f3d255e5e6823919c50e7e1cf83e0921b0cec19e8956921708c46ab47818c461e022a0ca8b090e157c2a049098c262a2a181c64506060cca483c1490301238e0ae81cb1b2921de3b2843c8383057406d81c08a5f074c297449d8a16062c28b842708c62964483869d093a1c0c34a86e290cb3b4c01b48638a1204e41c88ffb07aa1c1a3fbc0b317f9077e28787f703bd0e6e28580b303160e6c6c8485f8e0e0f5422846f9942604c2312c33b128106ce0c587ca82eb062c4318d8d036504c637c862510be3974432813110be0f9c0e68e5d02ea056437c88770c4a41140c581d711c6119c746812e90ef39740988e670df21894765486f83ee3ad242fc85f0df121967678a468df321dc741886f14ca21dc3128a670df2290c31c85170262292c3368395121227740ac81931cce297c23c84c107ce41045e985090e061c1438586b70fb61a642ea876f10ca296a484c87702620f960e683e490df21c44379011026121de312887110de04c401b8db72092063e0c785ab1df217242f185fe8df318940988ecf006e36dc37c85ab2091219623c850909ca1094432463f8c7e3a12430c6050ada180a098c625026200dc6db88611b0e2672430c13110bf00dc31286a91b6e361c4d041319d0604c20bac625207e277a098c909078a0f9c026885f0c4a21844ac84c7149e21dc43c8e6b0ce618cc18a84430dea29847058135026229a43e286370686168471e817513c23fe40e8890c90c30f141f3804d1cd619cc319890910be0c5431286a508861bd409a8131029a0c3c1078ddb149a411443084c71d99218635283c507ce0134312819110c2277c0e88dfb11c524261e283e7009a217c3128a6712aa26745258191072a055c438886f14c21bd4532813509920d0c7788a630de227746f981d10eea2422471c90b1219217e767885e90c31894766904720721a943de8dbf0f163b0c732845f088639ac27c8e0b08c2297242fc6252086217c4308a6111c62902530c511099e189c73048e3878a120c769487383ae0f9a436c1d711c5189682685ed0c4921ae0ac8461025d189669186ab024a21d475088730eaa19c434f83851f5629143128d8f1842))) (q (q (ReplayFast.packedGroup 6 0x1a941118838835706ac43980bc86b31a9441c43278d4a1ff20d5c4e50996008400d84db1b2606ac0d7819301ce0c9c26286a51fc6210c3fe878b1f1a1342193c193002a0084060842710661fe442c80b308c6033c52486dd1cea30020d5c1ab07ca1f920d5c4e503560f9442441ab8356136c00a80210182132c21380bd01a614542a5847d00460fb400d84c50a06210c3c5878d1be60c9c40e852106b20d740c48979091e20921aec447075a306a1acc66d1ce620e2193c353032202cc5fa8ae515c60d743be8c1906b20c141938c1e8357132c21384e5017a14540e681ab10921314421878d091e21144bc866d04462142268cdbf12a21fba247c4e509960fac2688511091e04d41f287e508c6141a1f2c3e50179141e0d5881d109202cc3e644e5817a3c0c27244479c22111a272c0bd028e07741d244cd92a2201c19487ee8523353469f829b19e504166a38d39053633b205ec291020a1aac27280bd099a284c0c88379110a205419e83871b26311c42c87f905c20f6c3ae84e19be62fd2266c4cd09c20efc50988bc89c30d24828815714262212266c4db09a6133435584e5110a3f3440a9053117902f627086ab09ca284c28386490a3e205405e84cd117a40a47448848817b13241a4819107d602f45278151109241441c48fb5117a04d452343a587d600541f6801b09a604c423883a48a0f284c280c6a7119d1396509883289c311f41f684db14461a9c3558a13119d124e0e5815d09250a4608280d30996284c463883703220de424b88c105221fec23284d581663e02148c3eb188e390c40c885d20520d14426905102ae0a444444497899a0efe2a5854d0a8e15141df4493878232aa248c1cb1e09111e0ae864c8833174437c43bf8c6612320b5cc211f0904160828c2102d50e96048841a82d7034c7c2816a820b21040c981050fe6034c45684cb142622a41a5c4c51fc50416082816b942622a2082c0d31f0a034c08284cb184221544568c4708ea20340b5834b08c2333a148ce891f09041608287f307d6390a0dcc50f14b505ae29181e2820b034c0828f7502630fac1f6816a820b0d4c0828131115105ae2698471083104c628f86710a1e30840cf410581a622b42658465098a0414292878b1b7e377443e895118422102082c5051055034e148863d0a3e04140698131037222a41d3899b09b205aa0dcc291037204c426581250baa19c431e822309c2387442041ad8322141473280b106f606b2148c4cb03720e94232813101a60414223866d0a2a0fac213850305222034756878d0bce22944bc819110550a4626581b9074a1194098810501d20d4c1f580150a9200842a285e71f2618a47e380c31bb6197c1f38283041e17f4148804c874b132c09880d3020a06e4223854b004615144548815101e18a41df884907be3f1c6ed83a50f3d0efe33680e9077d111e40d88cf08ca111c41c432983260ca2223c1911cca1e346f984910ee906e60dc844710461ff2248c3eb026a04e424988c2888f088c0988446837304c40dc844790461fca1c0c78b108506e60dc8447002a008c010801b07be0ea41d1883a83730e04248844703721f940eac3a907bd06e60dc8a5f103906e606984cb0cda131c31c83950372055c28a81911f163ab43c5878d0faa1a643b7877b08f207540e883a9164d124622380d30ff2297c42444478702034c2658ecf092e12440dc863902aa0e5c0c9866d0a2a203c23c84c30f7a1c0c382870b0dc61adc3ed84470d3112461cb819301a6124224bc3970326034c4428491898e38fc6df81b90f163e2c2924381820a1f840828ecf100e0e0452f880087030e5408280d3102a064c0ac83eb1f16179c0978810820b04141a980230a960c5418285451f8e38dc314879e836f03dc78f4105988e137406981310996008400d81050fe621f45ba86411082039c0f28afa820b364c62381b707ca383c2a3801b10a608ac3f780d3110a132c00a80230042006c073883b020a0e5c3e9888c820b033c2328c99191a124411e8237020906de0db84b91c1906de62383a30fde034c442838509960054011802100363904446866d036e0ea441d41b78a06109c23285150326033c0db8fe3092e1b8a0c6c18d14a907561f5881e837306e44198509101d06e628285010c5906ae0c981911039034e09884cb01a606ac0dc8ff70fe506e60dc887f108106e628d8b7510fa0d4c28a83eb035e064c06781b90e16179c287882b033e229433484790a12109c27241ab9e06034a08fc0cf0fed034e26a81310996034c08f850d035639b442241ab8996034c098811f0356109c00a850d0046053c28d83530a2a008423c85071bf207540ee881d01821f940c8813908c602cc3ba8c110dee149c3be8669033d06ae26a8e6d1001047e420850d114a20344158139004600540a780210a5e1fcc060846301663044603852711ed034e09884cb01a6117c1c0880d023e11dc3f9411f87d6179c452850702aa109c0c981ab0d3a19a433685d5023e22c21c0cdf90a1e0fac2f38193035e146c1a981dd033e19a43388381077e18b43e8850b03550efe21381930a2a141c4bc81ab0e061ef43fe4381884e064c28a88110fc2206c4bc8703070106ae0aa8fa8826320b40d588630cde04c42658815077e38d446743bf901e19b421381930a2a25e43818381188e) (ReplayFast.packedGroup 6 0xe8633d904e80d701ec035439f8986121a1c9c28d1e790e060868ef686bb130c5454359885224a21a5c55f07ed0ca615a8f08864f39ec00d426d9f0e006a125c4531c09076e2298d9a83a3143c75e41cf9b1a2fd20dcc3a304b50636282818c8363089c19b41ad86fa3eda0b9c03d198d033633f80cc82d70aac0b4c2bd0df1051e1e882e482633ba452941038b721c9413640af8aba362a040c0af0102341c11b823f19f902be0578d1b0486092c68f40af99c2337c1288ce4810308bc11a890a80af1574790402384a2165200dc0231426020400d867700ae02bc098810310e104c600d80570102284c01180af074204c43528878826319dc081c5d113ba1faa057c8a91b1e3e0a011ca130102006c05781af00ae132c0118131031602dc0a383a102d21fe41c080cf08c63f8436e8d9302060b7442c4169831613147f18326828f22a41a587f28047008c098c82b07420d644194023850a3c3c0c583eb002a151405b8c471c8611d424b8413041e008c2308843185e1e346f98fb90536316a011c0150046053c1428f0f117a205409c8c0f181a0a6c60440819426015c04086ab0a0102066c7801b815e06bc02b808100362244098889b0a361a9c0dc88a08263020400d88910d56015a00dc0570102006c44d86a504462282057c0810262051c057889b02d2247c4484169835a020405781471136015c0988169104e20242958891069229743388bcf112e21ec4a086131c3105a635388a0815f051c0d681690262015c05788a9076220cc40a816b117a04e4264888502e61bc46f98da710e20df459b40af80ae051c0d68169102a04c40b58833117a04e41d88885068606643b584ff0992132c0b989410de2184c3b38e630ff2118c057416982d204c20d6c1310a42015c327815d035a06c40e784d71cde19320e7c1b1026206b4598814700ae140445441b1984204c20d6c131028e020444d84d7039e37c404088a100ae06b43538890835b148426b81cf0c9e0d742778a14828f051c09840af8996109c05980af087905ae288876a828f015c327816b00ae1a9404081471ce622820a3c0570d4a2cc4739883910360e7c3b587fd0a223c044614131810220fc098884100ae1a9c6c7885082630204741883e8037134c1f5801507da006c0a3813108e2106c0ee81db0121068e0c581b4830f0e6431c818717a5015e72e805682d3143c3b5411f811636ca069c55502d102f609c880480af015c62384cb00ae020444f88191426231c05e8461106e39943c687671be61e2c6df8503084e0714426818b023e22246cb80d31159047e41b80150a8a3eb4752820f10ea3c3c05b8fb9087a0aa460940bd9032132c02b8a13118e118441b8e650f1636fc05e81d11c0e2132069c4611cca1e2c6df8bd30742234a05ec4cb0102227c02b8a13118e11840f18199115a206446388371b5e036c1da88890392055c19d84ad147e0efc460405780ae02f41d240578102227c02b884d0332034c06587fb076a072425688c7017a20641df88371e022302069c057109a1fec05e8819118e132c2328081113e1dac6d388370a2221d473280b31d2a23043c68139120a37cc15181a280af1fec05e8819118e132c23280cf02aa20dc0c580571cc902f6040889f0996008400d80bd01ce034c42687fb118e11940678837031606ac2ea811f03ca06b446381ab0baa368424e88d2835b126c24f8159089a22240da83b30d2e234a0d5c50503161194067840107e606c2069c4cb017a213400d802101ce034c08fc8370ff60054010811e81a71fec05e884d0996033c00d802101ce020444f801503b622b441b80c10a162944059846306fa301443a8527202902f6040889f017a2fe446340bd8102227c05e8d8f11a502f6040889f16621aa44564081810202f406984cb075a06b440c81ab11a61ef46df878b0652284c4634329898e210a0d5c1ad10320d4c0d58329118d06b678188c7035a0e4c44483a711a619b40d681931cce230423c8e7f1dae1e2a1c9cf03118e064c1c98159025e399c46043ad8102034c42681d50179047e060811e8653131c421878b1b7e37744a88888835b119462387fa8357143c28d8b5a810306b427280810ff220cc0c881ab102a02f41a984cb0a2a109c28580b30652125c46788bd0cda11e476d901e8703005401080c10ff220cc265801b03c2039c08f8848810302f40d584e5035a20541a98329119e02044248381072a2984442438183a22054419801500460e040a788bd02720ea46534381877e12b43db4081835a13941a980bd0356205419488cf1066020424b88bc865320cc28f8e731d2e0e9c3388849070a22140cf83430a221c1c45e41ad835602f41a984cb098a0eb40d6832907ca147c7398e970ce20e140cf8511088e3d746df8380888f13142238e4f10850f9619484c50d4a210c3c58dbf07ca297c42843e59d1a3d72194c2231f1106b605e81ad04460c9a0d6c3ad0a0a13140d580bd09961194292878b1b7e1a941f281ad103639cc1d384cd100106b628284c508ca14943c78e4d0f1a166c3c58dbf035a0ca42238879118624247234447802a008c010801b1ce60e9c4228dbd10750f9628284c508ca14943c58dbf06a60f940d683290a220efc25384471ce621e4247c6331c8d111e52d885087cb0d4c40d851f0a2239cc52d43ad817a)) (q (ReplayFast.packedGroup 6 0x5020dccdef03722bf459582cb167107ae14580971e72375439783d9173a075e12882e48373050412c8b4a82833d3c5a5410387a612cc252818302061f245644103851603dc1278945020605bc590402b827a00ac0a081b9086e2b7a0dcc0ab00020a2c15d84bd049e10dc5c8414180020814087c28b0df100ae000828b027a157c1f4809703e211ec25984a5093e043c1168259040a05040158135090a060c4a9816f07ee2b84565857f1e720134393833b0e3a0852015c259045a00041458097005616e479c872d03722b24567830703d6182456941b98516025c07b81b88057081412c800109ee13d425884b316422e845aa8e71060e0dcc5c1835b005506e61d68f3107a62d2a0a0cad517260eb45a4410f83e2127c000828b027a157c1f480970ad607b423f847d021e05045898b9300960c1c2dc8f39041e06e45bb4141827a000414581f1093e043c04b8141043203dc0eb8307162a2c841e98f3083af04f40f8849f0002043c1458141043203dc25e809709ee13d41b9826f07a6075a137c56b03e211fc23e84b109663cc45d08b8306b63c742d8854f0b0e0cd45aa831914310866000828b012e2b845648ad70b723ce418383d31e3a1c9c56980ed0e7a0d6c3048ac705e6379456c82cb159d05060f8856b08fe11f4127823715922b3c02585870ba6083a087c613090a1294259813503060a2c04b847b0622043c0d086b1131624dc0a08ad5172603dc79c86cb1e2d050623d824f088e08dc19f8acf064a269a087c4a50966060c23d8b8515ae10041278948806b121401a80010342043c3b1834a821f025c36986ed0e5a1a240a08f3916522c240b6810e83fb0b2c054413d827a17447ad41d783e2127c142855f07d207b423f847d162a2e8418385b916f209bc0dcc6090e4e1e742bc85d2827b184c268400183fa2cb426b800080570c6451e400189ea13a434681b903fa2cb419482b500022d845ac84b109662d7c1e9802b06122d7409e8f5b04ae2da45a28335063218a432c8a74827b2c3c0fe8b2d00560c245ae812909ea13dc1b9800103720ad45b08b5916be0f4c01b847b14a62d9c01c8329045a12cc2528ad1030605bc4b0837b0c5204f44b486e50cb23cec5b48259168900ae5b08b5916be0f4c0dc847b14a62d9c0fe8b2d06520ad40008b0f096612945b7802b090a157c4b281d7030500060fe8b2d09ea13a47a5800083af08b40dc81fd165a07c42298f5b04ae2bfc5b48b450cae3cbc817861a80572d7c0dc84f508f613a40158b6714a61a3a015cb6f09ea13a434781fd165a06e40b78ad1056a3d6c8188b6880032c3c5ae81d7000208b45af83c5037207f459681f102de2b44229825704ba2bfc5a28b6906323cbc38f87490cb20d3a000c1d7045a107c5878b5d02522d7c1e2802b168a0c641a687450e8e37a434886e705ea3fd429d8001043100ae0eb822d083e2d745878b5f16b207f4596825704b22b445b4802b1fea1afc3a5848685d30c5c1aa82e905e1107e0eb81fd165a08145878b6116ba2d7c37c837b089a0c645a2825704b2107a226c1fd165a08141168b5f078a2d845ac82f10d221d141a78db50cb205bc5b48f5b15a1075e0fe8b2d037213d427483290d1906e628381fd165a075c5ac8b6115d60a840f8847f08fa2d7c28682bb08ca06e411b85008373075c23d846508222d9c5af850709ca2bac5b081fd165a13dc27a84b10966113458781a1131612145b7830916ba0dcc4c3835503722d92226c1fd165a075c020844c837306e45a283351e9111960fe8b2d03ae010423d848108ca2d645af8b6904a2141c5758b610962129458781a10cca19644c7450d96b207f45968f5b097a09445b4450783ae2d645b08aeb054207f459684b1094a081412b825d16be2da42838b0f034214341848b6f0cc6195c4cf450d968a2d7c25884b316ba0cd418c89928a0f2da45a28b5f03fa2cb425884b3094a0c2c1838b6f0cc62d7419a8657063229120ebcb5916c22bac15081fd165a075c27fc2050df1075e5758ad116b203dc27283c516c20a840fe8b2d08f6120425884a50a0e0aec1058b5f049e14341858b6f09fe2da43318657164a24040eb814e89ff2d6412784fe8a1b2b445ac8b5f049e2d8457582a103fa2cb425984a5161e060c0d0816f126513fe5ac81fd165a07c42fb84ff16da2d146eb8fca89ff11fc23e84fe8a0f2d6425e824f16bd043e0878f9a89cb2d8457584e5161e06845ac82a103fa2cb40f8847f08fa2d7c1e98037057608144c48251046e2da4280cb4509ff161c2e944e583fa2cb426bc4f5061613a4345441f88f612bc25286eb083d134627a84e90d1d1336021856e8997155c11a857d0b2d127e2c1849e894f40342308ac483fb2d7c01dcb6116b20a6c121803b0e1e1cc40fe449f88fe11f42b2899683fb2d645b083d305c900ee5ac824316c20a6c0fd81fd007615745b5403b88f600ec0198b6714a62baa24bc2b70df1121e32c83d906a111960a78179164911362268b2488a700f423e848101363ef2226c47b090205e40a74447962e05bc56c4401962a05bc56b43f7959e05bc58643f3851231e214cc3f3053230f414b8c5485330ab414c8d3487e7317c69e82951ac50f96106830e877f11b40f243b38ba631a2057c1e9015e36021d6c5b91e82378413743a58c8a16120adc15b18b1) (ReplayFast.packedGroup 6 0x2d1c5a58b4d062e0d5450c4043846e09445a8402b896613dc0e4847b042e1c6c38f8de90d9a1d24397802b079a0c6c1718985143a0d3437f89ce80572e5c58b848b160d002e00380010b7e07d4055848100a20a1418982bd0086002c2bc858b04c2020405c802b107902e6186800700020d4c17c8367017206e459a8b0b16562ce40d0831b130902e638687131bd21d5c0818f3f172e02e458b410396962c3405cc3d303420dfa015c4b1096600aa054cb1f086e2c62028c007000216fc0fa83130586010c0288097853a0a8459a404388fe11f4611402b85860b1c19b40078156001c01582690086043a028c261010212f2021c5f9057500ce01980311615008e1288b32800f001c0fb802b0046014424f8b1b08f612bc2528433163215bc021842080a302ac14582690151008e1458269015602a400381f700560a2c13484b1094a127c0118b9b1756068409e8309171a198c5d682510cae267c102898e8047001c01580ab051609a407d80230342125c0fb849f173a16ec23f847d0ae206dc2a78b850aa6195c2bc82510b2a1e147f5402381f607dc24f85bb00620a2c04b847f08fa02e43678dc50ea201445ce8935166a15c40db854f170a154c32b85790045014604b803101f60a2c05c86d10e6a02ac37c81f7093e16ec134847f08fa0adc106854f0b1601445c78b5107a608dc171405180a208ec1288b4880a30f5c17640078056001c145809704d202ac23f847d16222de40288b7d01f63c5c3688735020616ec37c82b7041a07c42a7849f0b162dfc5a3823b05cd040e5be843517010146015828b04d202ac2fc80a8806b11ec375402b80a2001c145809700562e0c5bc8b471e7237543978b7707a608dc172402b83f20144145809704d211ec184810f040a082c081802b16262e4c5a48b951e721c9c38e8fcb15aa00d40a0402b80a207e4081810f040a11fc24083d300562c845aa86b1034208dc5d387c9040e2622015c05103f2040c1e983090516025c134847b1e72375439781d704262d5c5a8802b0405084e145805103f2040c1e980971e72375439781d70e4e1c74184826908fe12042bf82371f960854798831501f60c141a987c916462c7410c84151635040e184828b012e09a45a58ba117462e1411b8103075a2e7456b802b08222e62103c3530d0107e61458269027b02ac24b4051800e01445bc813d036e0a2c04b8ba1170a2cd479c8bc3037106de1848ba2827b0144134847b027a06dc5ce802b0dd62e620dbc613062504f614580970207154c5d08b851e7240ac2bd82510cae1652028c00700a20f4c5898b7707a62e4c0d0803107920f4c145809704d211ec79c87270e5637143688f170d1203dc1708f2502060c243758ad5172a2e2c12b80410069040e59c82cb15f90146003828b012e01442c3810316422c7479c8dd50e5e075c58941038516025c35887c906a604f479c81031baa2dfc39781d716ed04f623f8481036d01460038051027a0d4c3e441b797063d8c5d3413d83421ac4018828b012e040c5c18b7b1e721cac368868905962c02081c6b10516025c23f8481060a0c945c48ba71e721c9c3958dd51b8a1b4439781b91e2e075c59c80f7174a0c2456c813d17510146003828b012e11fc2408b1116423ce46ea872f02060c14028832506ae2c5a081c26909ee13d41b8839d000e2c4417c826909ee13d41b8828b015600dc809820504562c4c165806315f22b241278dee80a3025c1458b211e72375439787271b8a001c5888269162606e40eb8b0b163a0c2412c8b23020600ac2088b18800f0a2c04b826909ee13d423f847d05de001c1ad837300a22c4c18683111b3e0f4c2ba81b716423ce43938dd50e3a1cbc0fe81d7161a2c742c382591ed6040c2e98f5a836f001c1ad84f7015613d413482ef06e601445898d9f06220a2c04b81b70af2160c2c58b1d161a094418c8ee4836f002c054c2bb0df101461458269015606844ca82b7040a261c145809704d61f2439582e109e1001e00381f91f31002e23f847d0ad9001e59a800b06c201440038b97059a2e82003cb8505de12c4259833500a22d2c11b831904de02a40db86bb2006001c0948213163e1c6c6ef85b4836f1c7c39481b70a723952054c26f063208dc0f8800b06c20d8c1458269015613dc279847d08f612042578ba1172e0aec4c984bd14821f2c10382d1129a02a4035c06b004909be18c81f108fe11f42b88ba10b76153c2bc81b70e3637446ef8e550a7a0bd40948b1480a32e1414580971e721c9c38e805103fa2d2a101c6eb169d07f611b831903d715fc10a41b7846e40ca028c09705163ce439585d500160d840db820d041601442c381ea80a307c404b826903da02ac27b84f308fa11ec2408f6b0ade2c545cb8b99006204a41f486bd00a207f401241b7836e0a2c25e8251049e2e747ad8ad6836f08b412b81b715ad05063758b8a80172e14145809704d207b405584f709e611f4240814104de1c340dc8b15006204a410182f705e214fc29e831506320c5c1388727001601445a581f30b160b3c11580a9059a00941038b3884df3754135414182822e82101c6bb0e5209aa0a0c28b012e3ce43938dd50e5e0f640f58141162906e6019824303f5050639e8dc50516025c0f6803102520bc417b831506320c5c29a853f0406002c02881b9045a))))) (q (q (q (ReplayFast.packedGroup 6 0x14441a9831503ea170476783df07ce0b1416382bf0426110c3198e6b1b5a3c4c705814d041e1684200c603023609921fdc1911fa10fde2f4859f0c050fce1b185fe865f0cbc14143dd8bde11521edc3150a9d0f4e2df809f079b3a0c14143c99c9638321bfcc7118ae0a6c6164363858e0f7a1b0c2f10c010d5e0fa82f086ab1a944f843538ba20f7c1a7c2c7069711d43004335866a34146a182871aa50cd619a8d33053633a219ac28f051233da18cc6010b06181218bc1191fbe160c30043158a2219cc310868a8623337466f828919c50bd617a8d17050e347217ac29b051e3452109c3ed0426006a179ca010d4a27fa178c5ef00363dda176c5d11dd50ba60c581551c5a407a171c01f1ec90af631483fa8533382414c8c7d0516353a14cc2a10512313a13bc277047608e45dd42779762094c61d4241976a30dc1208c5c84e30484164860084df31046278c0b043a3112135c28b0512319c6078c7d18e6087632a876084330a6410c821d05160fca10ec2191a960a84625421985460a941468c42842b007400880c6842711bc22b420d89ba18fc6fa8ef91d7108262888494840f05840c184ab0665080e7dc81fb9b56210a0fcc6a5136107be352897e83af24640e7c6a5123906e607e80f1192906de13a86f8835b17cc32386a283430554263818c82bf057c10e4169860218420a0c1cf17a504f60ac818c825311cc1ed410f8e0206b2081cb6313ca0e1c4f740e3812e250c1a2833912bd02a60b383bb01c5025e04b89471286252a04bc09714360d0c51740978676250c510402980521c62028c28d01e20e4c3f482e68087253c20984bf098625ca01ac2b70067309437c403185720a4c37c402b85c2354a011cbdb04823582005c3b501c5001e0de811303c90006011802b006600c400581fb0e1e1cc40038001006a0f5c1e88b97058a043c5824035804600c4015803300161cec0fd400b806200ac0058035161600cc011800700022cd40d0805115fa025c02182c11655025e160826080a303b40944035805600c401a8050812b0f644c44051815605a201ac02b0062008c00380350001010e5a184f509621a6c4c883d70d2e3cdc59c82c515f900d602186f9166a161c595857909020f5c6f38275062a20f2018c0970057002c0038001095e12c401a802b006202a404a403189fe00ae0058023006a00ac0038001006212f415885fe806312bc25882850542025458a8b9d0ae2040c018820f0b2201041608ad7160a03dc3d4402b806a001c00084a50056014414280951b9615c4081820f00820ffa028c0070002008c01584bd056213a4028402b840a00ac04a86f882531a246f582e6812b0a841528b9e8057081401a800b000e000425784b109661294081859117ba095c0c1809500562e1204ac47b012a0a8432c8b9c812b193c04a88648153040c10f8590812b0d24486894c806b13a401a805189ea1a3201ac023000e000408182b10b4217f425e8dcb05422e642198b9a8047001c0008051006a0254011822f046e2cca01ac023045e08dc5998023046e2e4401a80a880a3008c11b82a517220a140118239045e08dc1168b331e162b52011c02300a20a845a5405180a211ec375802302522d4c21b8b4e825301440038001012b0ac437c405180462cac1218b488047001c00080510046161c02180950486091456a8b91082202a621b8b8a812b02a459d84110129010e0fa847f08fa010a054c433086e2cf42fe8b40804701440548023167d02a61218247171d0256566824f166501461168007000207d4054810300a2025409482771b962e7c21b8b98812b014456b8051049e2e12028c007000202a4028822d03ea0a840d08095027a0c242ba8fff02522b4c56a83d305d20afc56c413d82061342094c47d0902010479a40958206093c26881a1054200c41848b7703de04a4160803516062e2c04a80530d120fa43ee410383ea11fc23e85bd0ae2153a054c5870152093c1298b8e8153161c0548add04a22b52054c22d000e00042a18041041e11f424081f500c609dc0124051800e0004028822d01522b241278b12815307d423e84810082018c01282771ffe372c2b880a880a307d423f847d1616091c1228b1d1592161c20880a9008716f4757400b8016001c164800080570a8437c400b805600cc005804302060142087c0ed05cd040e1428b33160608bc076871103f50146005800700020b0c5a4404380a200ae0058b85001600ac5c48b13000e000423d82a103420f2402182c9006e2c0c1ee80ed10da0132021c1f508fe11f41068f768057001c16380008017001c00082c7000e00040fa800b08fe11f401585751eed00ae25884b3000e0004005802b05420a940218211066e12941ec866117462e5c1ef865501730c6c53a404383ea11fc23e82c316a615c47bb402b800e0004161800b000e00042df81f508fe11f4015854f041208342b58043097900ae01586f9000e09d4000402b800e0004163800700020b242c185790a86002c0fa84f708fe11f424084b109660cdc0e483050056081470b80b9168e2d2c5a6831706aa28f205cc47f09020c1405c831b13ad02e65bd8b97162e0c640d08992805711fc24084b109660cdc18283110c26010c0038001097a082c05c84bd03ea11f4240802b04ee186205cc47f090212c42598337060a) (q (ReplayFast.packedGroup 6 0x2a8423081a0888f057480e41d383220de40d441c784ea04cc03c41c583a607120a0c22f1a19000e0a08003105e20c40e390111385107621485c2838f05040018f0313821a940e3433589ba18a47c986f31b3e282c74585fd07b90bce09a8db282833a0c0ea80031e06050444a8897152a088c54c86a520222a5a0a0c0031e0601343fa80b3028227f42338223083a0bca0c3c3411d65050602687f50006088c0a084671d9e02cc20e804d0fea119c223850b066a1c0c6df8df30f160fec29286f90936126426285d114b222fc460804f0886188c55b84691fdd05067678f03009a1fd42238a7d158205640a0866d093a0dec0c38ab50df217542e884690c01117613c8f54889b173c2264455801a4082229c0b30a16109c7f088768007284c001444d8ace1812223c18b032227aa222cda70df101e610280791f7d10763148f931f8e197c37c80c50bfa0dec63a440589d613e4345400380060a4e0ea829287c723042308615156d071e11189c482c7058c07081c687a7082c709435b84f2260a0c0c1e503010cd6179833512a22a0219aca7f12a227fa18bc19113c10c4606587c2810b25c4355896480f737347d282fb010a01ec3b642f588ba006a171c2f50d520b8a17acaab0d4a2ab2171caad0d562b0a15bc04d052707841f34291984a0adc25e428f9bea013a11ac2351ebd0a1e355889c84df3f3c51742358d561a9c51c422b85ea08bc119826e829b13bc1b94105820a05341478446829b1134686413198de1be2026c8730007053400185d1057631bc02781f107ce046418b810b0c0201cc2f18f548007000c0268131008e110c10783e70232045430182199ede0f7a098c04d07a604c41158003009a1be410c814d052617343018f0f05c63ddc18a8a530839086608a8cb8826308ac001814d009a1be467783c501d20a440988115022e04241f18603190a0b34188823b046904c6148814d00061be4677822b078a03a45e4828700060534767804d04321be41158293062201a41e9813085230534001804d1d9e086437c8cef052608ac1e280e905120a445e6828706220cd41a9c11919750cd60348130850f094c39c87aa846b1ce4797422b9d9e000c02682190df208ac143829b029a33bc14984750c0608d417a8069059a0f8c08a81318262107211ac2470aae03a426587a11bd23cbc648810917ae00b419a422b809a0f4c0a68ecf0006013410c86f9052209bc0168cef046a155c0748603066a0bd42c5822b018f003400b80c6866b01542be8ec8852304541f34235846a093417a826f022a045c1f182cd0c0509be5ed828f17a9086600183e704320f7a026c14d009a00ca10cc26104ce0b347a6408d981a2ed40b78c52809b01340018475011a3b847e98120842719dc1b941dd805e1ea2039c3ef042501366e58443041e0054025826f009a07c40a682190b9217e42f48f5503ba01cc14c42739aba316414a8d3684df000c135c4750c0502663a982ea809b0f141f386f50099000e001856701320c2c18385ad0f3d08766af84331ab903465eb8d4d1f96345a050cbb718f63f2c61c409980060f9c2b3814d01322bdc023810b1e1e168412c80c70142034402785f705a903460f88e0b1eaa188c2e482f10b8502661a980030df207c40a682190b9217dc37a83dd0dd6034404c81dd853209ac13782a11a86351410e8cb481a3086437a86eb0bee0f742e481f100e60a6404cc59f1ea901ce0398099052a34e42198d3681333034629821d18b101ce6a98cb7043a3572001c14d000600ca01dc2f105a5000e1a9814d1d9e0f1407483e703ba042c08a86f91e1e159c19a82930b9217dc17180730076000c147829b052204146478bd5088a014c016824908aa003c00e809308ca10142b08a331a8216847aa4003889a000c6738d01190e2f2c2dc8099088a014c13980d106f61b6c4d489390eb20d0c356407380e633e46898ceb1a1a2f34644824f00a6026422282eb01a21b6439a4073888e01cc1438d6517b6324c029802d04920264222845301a101ce69a8bd71922090c029802d05d61ccc363807280770a4c597835b051e00ec14d8291020a323c5ea844500a600b41248455012611942b085631a8234dc341868517e51196100870d0daa034222ac249005a2ee40638cb3009205bc69b80710ac63d62229c6d70db637143c382010a6214cc2ec435b85c611340018ce71a02321c5e585b901321114029827301a20d6c36b86db19ea1efc3c385db0bb21a942bc85310a76153c30b860d1a05000e1448cf3179232141278053088a0bac399872f0d8e1b54068809300062ee4038816f19591136082828919f5111e6a382871abd107e1bd8a2487e732ec660828719890f761f683ef08aa006a1a9c35307a704641f342978df20a4e14983d3052e0a241518cf0852f33fc14b8ce687a70a4c70d82a91e350d4e2fe814d04e3086437c414d878a0d4c1ee83e7009e05346348511009a09c41558309073a17720a6c3dd07e60534138c3dd07ce0d4c4d083d30c0105361f38353078a053402683dd05563d6c23a82708803100420f8c53054631b220fc2ad05423562200cd5318ce0a946b943dd87ce0d4c2e485cd07ba07d476783df1efa403c007801d1d0605340a782c7057e20f410784010bfa09747f4441385fe37b21eec3ed07de006c23783dc829b) (ReplayFast.packedGroup 6 0xbbc10980c989de405201dc0770d5200ea021c18b032227ba01dc03b078a010c05ec1e50571010e0218e5d00ee00ec501839108a225cc0b088c5118e067454d80bd14ca391c309848b026a047a05ec0770cda0e440c585171cba142423c811d07f61bdc6df87d50efa29540d184250942032c2d7869908922ae201dce5d007624b403b804307622a6c1c583bb1ab60b7c05e8a64807739741e2804316e20ec454d81910f0223144638491077625cc1d987cb09de13dc27d86130d0e391c2e6875b0192089c01d40bd918a231c17082fd146d010e03b86a900ee3974541838f00860f1405e80d7034e0f0c0f28cd0834f01dc72e80d7153619b40c880bd125a01dc28b8e5d0a1211e45fa86f70efa109c6d18ab881af39745418077017a24b41c78677073602cc50184cb018a0ed463840bd80ee3974541838f0a2e010c2848479078a035c54d81910cda02f450183c31b2e1c0c6f986e303520fec2178a650ba235ea05ec0771cba2a0c05e842112e504762378ab91dba0fea06bce5d150601dc05e89730a12238c501818b1b2e1c0c6f981a91f7202ac2728a64817b415405e40779cba010c03b80d706f20df454f8ea514d1035e0218e5d158a035c54f8191023a010c72e80d7153e064403b8781158a12fc0d38a6904063f7455e41a791a2174422182f10695035e03b80431cba2b141d88a070316035c08ec4831261035e0218e5d0762281c46888d301ae06744bb40d78272069a03bc0431cba2b1425f8509150e01dc49880d706f20df454f8a6908ce14943c58dbf1b2e369c50340d79cba010c03b8931158a035c54f81910905035e72e804300ee24c45438ac5079625dc06b839b140d035e25f8e5d0086142476884830166119c09a84e30a4a1e343b3843907e212dc51d82e10dc202ee065844680ef010c72e8a87158a12fc46888d3078a01dc1bc837d153e29a42e8811d12ee02ec503838d02b2063422f8e470632180425385e11ea902ee09981cb033205740cb80d701760f4c012411d8c4a184c7234077808639745438ac5097e0f142748a9f070e01dc503815909e2063203bce5d00862a1c54f905512ee064446888d3039601dc06d845f142204747c044e9808639745438ac5097e14241e283cb12ee13a429284f19fba129a274ce5d00861e2c6df8d9711c6281a1e5c0431cba2b1409c83ca89cb174476c44d781623152105c14904160c3206cc0d91dce02ec1058fba898719dc31487410de63a742d18a0b009e13bc2e485fd1eda0f74725433782720cda1f4c38f0722278a069c57b07d2034a190ca39150a2a741c38339064112be17883ef1332006a210c1cb05710c860c88128825716a43eb40bd8a2e130c23c862502ae02f419d8639071e12bc37786f11c9a1dec1f4855f14121f542cd8f2d064204ac18f43cf8b5213645fb84210c0618742c488608797055c05e833b095e28fc37884331df90b6e53382db147104ae2c0812a866f217c1e581a7831614240d386fb1c9a130c3e783cf1d4508960ae83bb06660cdc17d82250ed90fd633b83f480f302247f9807889ab21a418642f7840a3eea095c6090986145c28484790a82185c33587bb0d321a442db82f702561dfa265c199076a369224bc0e5088d0ece1dd8e90817b130c05e41d383320ed40e1417f8b5a3eca021cddd1426308424b81d300860f141ad81e51c8e17443c985ed0c2617fc300845f1b6204d420a817e86b717442f6834a83a7125c71a8c210a122a0c5018d970e0637cc1d98a9b03a602ac46388c50ba21e4c221835b05750ece71a88c7118a125c21581ad1dbe0eca24bce3518421be41be8d8f09aa135c0c58497097e080c2418a790a6e244a24bce3518421be41be8d8f09aa132c26b4181892e060226bc9ef032212fc101848313f614dc47944d5984238d437c8a831406132e0c58d97097b224c3814497895612e480c442b8c4610aa241c46709a907ee25e81df892e054a081c7990b8d010e02183c503bd010e6ee8e350206308449f89730906010c4af89db071a063440b881908c218544b64103984238d424180430206192450684cb1c3e0e1442f89ef1d7e38e40fd89fa89972a6c8148a028207308471a84b31b1e040c42f89e50676132a259c4b31505134672386f8899738d40ab84cb20a228fc75f85eb113a227c22f87d8899738d40ab9051147e118454944bd8cfa1c22259ce2b140512c62e98fc0895f14247478dfd073d12966528cd3090a336a24fc4eb0b851276350869f09723ff21bac3b903320dd2229c46308a512662aa805885731264665429785720a5a24cc3d91989125e2f5801a892b354c6ad831b1a39122e0c58509034e187c6fb44819f7236346cb447b8a160fec0e986f901563e8a17ec21b14ae37342d085a705fa153c13c803a83bf077c3ca84ed11ed01be509806e87c717447238ee30bfd01be001806f07c601bc0018f7280df3084001806f08cb3dcc1f1c0850d4e0b8c5604085957e1aa4561406f800617b41f187f508ca363c6ee808500de2afc4ff810308ce0682037c6ab117a22ec4fe8a9517b21e4c037875513b228d2042c08512dd11961f187f50006259455489f308ce35540d043e388ca363c6ee847b12e222fc55f89ff02060f8c0d0447b84da17b435588bb08e71e4c3aa834a88cb000c4b28aa913e6363c6ee853714e2))) (q (q (ReplayFast.packedGroup 6 0x2a54177859b0982047a06cca130df210ac1db836b035a12c417b83c707da006c3fc81190be902b61be837914260f141988d8f06b6246203cc0c900560df41bc80bd01c6284c01d88cb119e24bc54e8a670cee04cc03c80d9033a09d454288031f4e287c056817504220bbc16a8373034e04ee31881378c460bc2056ca1300762a14401833d02b23ac46cb402b8056377401580bd01c6284c49780ad0112086c2d68264815b284c497803b142628e41a388cf11961e046a982db0ba20ae422182f11df6180408c840d1f2900ae05e8a13019202b409b802b028a2442015c0e30056284c1e287930a16373c09a8180826f284c01d8a1f026e24444428883040504de0ac803b0c6e0e346cb87050e860c8c3c487031be609f40718e6703161e4c323850b035202ac09b826d02761be472385d1057610fc22e413b83163f1209bca1300761fd447f80b7098208ec0af86f8815b03240c58519017a038c509803b119223344978a8510063e9c19e81591b2e09f438187051be61e243a1832304223ec423c84c10a121adc6e781a90b02017409b813b02c608b40448c63042e1be438d80ad0d65058e51c82db0476057e74d8e46828b2f1c3c940c9942600ac50280bd11e221244238202817b00ac0718a1300760f1407481e50192051405e83791b322a747338a950982057c53583bd1999057e01d8637067a365c38287890bda0f8a05ec02b14260f1407480bc828b03240158a13078a03a40f280e3007627b4502814513c63b1c4e9834705c2330a0a2c3790056284c1e280e903ca00ec19e8cca819300ac50983c501d2079407181330192058417c8dd9075e36ec19988cf0cee241c19d40c9828a057c1be8d8f0cee284c01d8a8510063e9c533833d02ea09d417780c906e5057e6c78a1307362a120a2ca13005603fa087d0150df103fe6c78a04805700ec353802a80f7050c17d838280d72f6c0758c9280570e44071802b1842284c46588cf00f624bc07f81c1032a036c0e5815d032e071c0be84a900d503fe509807b125e232c467828506fa051456085090922238c16d80b7064101ee50988cf119602c416f807b07760ec47d88a9d0a120c5c37e86df01fe0eec0ae8149028608940b180e10eda12d40bc8fda81ff05740af8db300da021c18880fe80f70b7c1be8a1300762a1419e8fb10a1201ec54e8191070e043a03dc199088e0ed433b837105821252015c39101c6111437c83e51d120f942488a130076232c4678a9d125e0de403d8a39068e00aa1f2cc21142600ec46588cf153a200c54283790322174419e8e471f62110c4ee86130c46130477d81c10b2624bc32d84e10f8d01ee1dd815d00f50f5e2bf82170e42175a0d7cf0718ed038e01d86a70722284c0d780e312ea255449e837d03163774240895c835f00ec353839114260f5a071c03b0d4e00ec1f283e907f61aac3388a13102620544b180e31f5617942ef8f551c8d038e1bc8a13078a06bc0f18e5d12ba365c3818df308f6038a1fdca1300761aac4ba43e98722284c6c7897487cb00ec3558a13127a0f5e610897481c7038c665427d80760cf413e43d59eaa1d6c343410f85be043a0fdc3b903f5058e0ae83bb02c501fe03f876c87a715fc2ec41c78396071a071c3c501c50f2e2318fe087830fb41e043758cfa0dd20b4c67f02d105ce0848172873f14241cf43c3800626e21c8c6ab00750e2e2f285df0bd6006c2a74389824a177c2f28fa1003637d21b2c6270a590cee1b58722837f14740df42fd847a3cea134c6a70077284c01d417582b239446cb41658c861e4a094d03b1c6102160b2800a807705d40428e5d00760f14282826902522a5c3fa83790322119c5fa82e30dee37cc6df878d0a4a126c7008c2113fd04a6733812884d304a47338e5d0076230445f86a91586080e2f68472810b04a473382030d26397401d8084840704a47338e5d0076363c56141759cba04a401d8e67157d04a672e83911ec205d43548e5d0252080c01d806f14062a6c71487031be618cc72383fb0df105d61018129072200ec72e806f158a281c54f815507120de409681748407397401d8e3b00dd04a61c88e5d1ec200ec72e806f072238ec3198e470df20df409486a9153e064426382031b462af2094ce5d07222b1401d806f078a38ec54d838b032218cc72386f906fa09a40f3892d01620b7c0948a830776031460f41298676142c09442699cba0e44562803b00de0f1471d8a9b0cda0e2c0c888c50c66391c37c837d01b60fec37b874f06ca09a417e8a830f020eec1d982d709f618bc17842fd87160cec0ab86390cda28243a787d506460d9417e8698878315142a584ae872319c401d8e5d1cd601ba1acc3c10bda036c24e4339891e1be218fc3ed07de0bd217ec21104d23f5a0e8ce0b03a109f61c68de284f7006c23783dc845337d46ed400b83320ed4513800a828b05740e581448427115c00d41c18396070201dca13007501e613a813300f1071e0448dd280ef14542bb403b80ee1aa401d41a789de394a0d1c46906b2100c7aa411f89aa0c3a08ec27d04f6153c012864b0451035e31883e4807700ec72e837d14ca0de454d83c51b4e035c0f283d507ae330a06bce5d00760de454d837d14ca3a945418da71406365c3828743096625cc0ac80770c720fa413a88c5118e071c51b8339063e) (ReplayFast.packedGroup 6 0xbc62a8437081a357201cc4371ab900be0488d5313b217fc3008d631aca00bc78a8af7081a34d41428d5d0ab6013c6ce830b06121eb43d88cb71aa23754374803917f6065c6498f1917b5024e0238f15018a030469a828501260eb204acf85119e22a435388c6812302542ff406180c202440bb83e6812b062404a419589d613e4346400180022bca04ac34b012a10343004095812a07442d6820307be07a415f88e10422065210dc90112061a9447f42038b5216b4017809503a2080c300421783b60b0400d821a840715ac0f8846900361034238821703b60b04101821b81ee30e4633823907b20b142f8826e842f3e541ec88e68423093c7ca4203976e2fb421b8be683fb2edc07d800883d30b140edc1c7176e03b45df41d1857609c20e5d01b176d071e07880f71805025604a85fe836337d472586650952164204ac189069600bc0238faf012a06b6060809b05a906a612982391a5506565e880ad846e2f82054c24f1a410276234801b0b4900165eb8bef17a20b94399872f0e3a37540024095805e011c04a80c50182027400b801d0042026c057822d005e07c42c3856b1e9e02a40ed83a3015a0ae40e881e4815b239c4bd81950c022efc5e283bf0159066e0788bc4832b093c3c840af815e2fac1278d70815f094c1288be0812b00bc0238faf018a030400b809b032a17fc16b8f4f074602540574195840a00ba0becbd717da0e4c5df40af97c2325c6b980511a8500be017817d02d602bc0b58175005f05f467c802f17b609246a9417d82fa17fc0c4c4150c0106060c08bcd04a6343a0c0c247048a2faa0bec02f02fa2f341278d0482fb00bc122824317c102fe4ab8245045e2f42057c115198900be300816b005e02bc5ed803d0062027c05f40af815e18020bac03d033502be017803102d6027c0578bef007a02fe08b80c0815f00bc0b580af0232045c5e240af805e00c40b5809f017e0a140608027007a01245e68bed015e16cc2ae86b8817f1be405f803d02cf2f3414f8bec828f15ec2bf8d2a8207349c0f4870f0e620b941ec8d2081ff0fb417a402f8bfe05ac017860080e303f40788c9e80af042c1f3402f805e015c0fe82030df20a7c108405780aa1034142805319f2359401680af0e1a37a47994053850a01c402980571946344c07f802d1b8602ba02bcfcb0e3637a4387872f00ae03fc64440719b1234447e5802d0f4a02ba029c28500a6342c689855b0b663f2c081871a80a70a14018802d015e1c343878de90e623f2c0a382c51af900be029840d036207f4018809f02ce342c6448d05005e01c20b3c6f90396071a03ac1ad19c5014e142816702fa1034018809f032a103404f802d015e1c5436481751aba324c6a98053031203040228075196d05d60ba8181057e06a20cbc16f1fe9059e01881670582338a0b3c285081a00c401680af0e1e1cc40b381971a3908461a980c480e3014c07883d905d61ccc363807102de2ee46574203818a046466c41fd934233120e5c02d0df203c414f8d731b020f642b182eb0e66371410041c799260a7c65041b1821a03120d6cd1d053e34b20becd1d19c634b4645817d00ad06a664e8c93193607a46e1814683373bcc0184197828e0b14692419599f2342c6828c8901e200bc07f80530e661b1c038816f195e32ec02281190181062608c8c83030233120bac02d1b0235b46ae8c9d0aba0f640ba418183d205f6387873101fd05d6078865082cf0b04018416380be028c01284df03360bfc33b82c506dd057e2b281f500c6096c160803d05661ad412541458aea0bc2096ce6b0dd504a62b881f107b5047e7e5872107a503fe07882e681c737a40fe405d8b02017410b40c9819226ac4da838f134503264d689bf072a2692056c8e7019e26da03cc4371afd00ee6198c1c80570e440648ddd015a062c03c802b0076284c35386f901c62a7425e8e2881c700ac056815501c50326509802b02da02b472e811f066e01bc31980c9110604b2064c0ad1b2e1c1472680c8815b0e4405686710eee284c0948847015a00ac0b68e5d13c603fc4f6905500de18cc096c6710f2618bc25586470c86123207fca13025202b434980fe815b0e44056812980f200ac0b68a13007639741e286ab0d4e1be41be812902ce0eec1d984ef031213ec5e788cb119e1e040a2806f0f96184c72c812d07a905163c086330c5e39642a7812d8c9606c2094cc21023f00ec35386ab005613240b68a131cba2a140ab80e3153a415403785110c66142c09481351b59038e01d8e5d00f21be41be802b069205b471d806f02723a3c05b8efe81b3354c14e8d04819300ac01d84c902da39746de8805025a01ba056ca1301b101e61c8802b02da397403c8337015901e603c87810192284c01d88470d4e281405ec4430ce202f206cc2691409032603c802b02da284c1e285d113ba0eca05ec38b1f5501e601d802b02da284c72e82690d5601e45428c210ba2278c19b80bc80f300ac0b68e5d00f24154056c48f00dd01e601d802b02da284c72e86ab00f202b45358c210ba227b471580bda09601ba056cd8f00f33974509803b0d561a9c015834902da2a7427290151b4e02ac2888a0505d201ba015c39100761a9c07180bd0056032403c8ddd06fa0de4509803b015a03645358d990c6e0cf46cb838d1cce08140ba87030a16)) (q (ReplayFast.packedGroup 6 0x772016ce4b1e45009e002802d058600c416d8005005a07cc013402f80e2014c5ed402d800a17fc300802d03a205ac2b5804508ea00140e882c1005e00ac20a806b1f2609f2016c60108ea00e401680050bfe159c022c2c1063e07cc15f85f0807317fc2d685ff0ace00b4002802f005617fc30082c1063e10542c381f3018a115413c8f4f074a153c23f8039008a079c0f281610a42101a01cc921124a013c30e8038805b180423a85ff000a00c412c80470ad600b4048858703e619e47d584551e9d00b601880471dea17fc002803104b215ac0238601082a161c017802b03e60c7c16b802d008a07941dd8049a0423d3a016c921124a00b401cc6a5124500b649d8e0b093e0a3a002cf93007234b468e802f00560014116802d0092074461c82a500a234ac690899d0cb2322c6f787330ea21662028c2e11a59012601680391a5a00bc0158005045a012402886050bfe045c1308fed07be0b4468e8d17051a322c361839280a300e468e8005045a0974671807507be025c2068102809300e45e8802d1a5a3474002822d04be0f9c1ef80490232042c3008c8b00a20b1c68b4049800a011c01c8d2d1a3a08b47f68d1700a23bd4645402d80723474017802b000a012401681d102d630e412e8d2b0bfe34841648659191603b40bf892280ab0ea40f0403980aa17fc01681d106c600e2035c1db00d5025e11f803080f315542ca40598e72016201cc00502fe00e202ccbb71f9631ea01cc02d000a0154024816b045a00e46ed85750bfe074416485bf005e00ac12780591c1a392c05987f2807317fc0e88605059200e202ccc7718f2300c783855100b100e6017802b081e00e403c82030166024e63b8c031e0e126203cc9231f2a19646c2807918ed00e66b1803918a9012602480558b5a0012016c00502fe00b2024c265000900b60168005040a0312016c02d0091014e1388d5e8093097c002404583363312002c0050bfe013c127813a805b05d40b54005849e092c0c48005005a093c13a402d805a00140278623028900b6017824f04220014027802d06c600c2016c02b10aa273411a40058bfe3e4c108800517a2347401685fb1a5203f41278567009223fc3f3821b0c2a23f2016cf93005a01340028d2f0c0234b468e8bd1042200bc015804f008a0c2c6908cb102de014c10d88d71d4212e46d940538b6603c407b8c8b18720e0457b8d27050a156c3d940459a5a01d45218ce2805b3e4c0028211005a08d4008804f09721924690830b1b66025a002cf93000900467508234800b0014008856b0422093c024834a800b0014008856b049e009e09b804e800b001401380110ad60844127802f005601140e8805307be0b140e383ab0435014e42a823511f6185410b404580222bdc1578047035900160138011042200bc0158be1000a17ec00482b3005e00ac0238af7050a0abc172872f1baa3bd40be400597de15fc00281d103963cdc6f38bbf06360b145f2400595ee0a141578004804f009c00880450ad608441278049809a08d40278623071501166b18601008a05dc62a4045821a3c5416a402797b600441088027008a0f7c2fd8d5f17b60b4464980f30bda086a022c583049e00bc0158855046a013c2ef8f54804f01546b18d650b66009c6ad809303a231541628c9301d6086c34983d6804f16cc34b83d6802308440138011009a093c017802b145a215411a861508ea28a42308d8280230844008802717da01141ef816b006203140b38ef2808b05ac018809f005e00ac47d80fd018203146c185fb00a5009e1088011005a0f7c108802d006205ac0268ef3004e012402280c502cf0b1c029c16b0092014a022cbcd02ce2f9c2ae8d8b0e2e1b042e384310b662fa42fd8bee805b00c4127802f0056215411a85671cee17c45158615145200b41a788fa805b08d40158a2d090640f40c889d10772249a008c03102d62f6c67c8d53005a08e41ef83e7009e358c67c855d005e00ac0088ef3023208fa008c02d0022011465b816f04021c3438982fd0e9235441a6860d06ce3c9a11ccd630aba093c017802b145a215411a804f1cee15cc6ae84310c2a357c51484750bf623ec6b2835f1d29008e011823b04722faa170cc3905c230e469684351a510b8620684371a4d02a668e80a917a108fe1638600842308fc1708bd11a4234741288d2b1a5a1054208821085c308fc0548d1c847f02b4170823f047608dc20a8d70847f0b840568d53047e10546b042e1815a181420882e1046e35bc6b984311ad90b866b18d5f08623572056c2e1047202b2170cbdb047a354a119c0bf046633e216dc575009d0aee61c8c67047a2eda15cc62904690ace5f68435176d0a7e68b8d43047a2f5a13ec923124a1a94490426f8cea170a11ac23504dd09d62f485ef0bc6006c147423384662f6a035c06b18a909c60798c9284db3d144c4402f809e093c09d802e84d32e1c129c2530d561aa44e54253938e1a9c4e4424f83e207d4018424b8bde006c2f185831eaa013a124c98f131a2642122c245018107f60f481fc848b00f412f4243848608bc11d8d0e8487338c1238d2a828b07c40a242119a5210c4693420398e603b464e41e981fa03dc63a407180e22fa407a8bbe8337066c641419780823d9a0bbc437086a35742068d5e8123008413d80c0805f02442ff86011ac6) (ReplayFast.packedGroup 6 0x17dc04b80290bde006c00285cd0b7607d411a8e4b0bf217dc16385ef0bd237d4029865d09de12b426e826d0386078c0158f2919a900a600280070bee025c2e886f90bf204142f780f71e51001e0028007007600a2024cc9301de357a01dc1f5021a054c1f782c501fd00b662a80f518e900a602c826b00b201240148293011e0992014c049045a001c002802d00b207d47f6805d00b60054020818f03ce00ec60e8bc519ae00a465e405d805a001c0028fed009208b402c860305621be40fa8071012a0994020840f02c602d402bcc39012631ca024c007000a00b41588571041e003c26f8e8300b200b40038005056215c4107804100460054024402d80b2098402c8097000a174437c85cd000e16f40fa8057009a017403a83cd004200b48034075800a038c02683c50ba202b4073405d80ae013402c80970c0600142e886f901c62ba4078805d1d06103c10d86f900b2001400385bd0ee60a0c2e082c5001e401c030840909b612ec1b48249016201d202ec059012e086c00280ad000d015e02c80970c0600142e68057000e08d402c80050b7a07d402e4049800a001c02c823503ea02fc7a185cd0b7a392c15c865d09ba012202ec1b10cbd016600380050122402c2fe83dd00b203a40268f150242049c06d805d045a16ac0c0405d85621be40fa81e3202205f411a40598b5200140038091056217f41ee8fed015e0f1480580a10df201741168059016e3d4a02ec05d043502be80585fd014202bc2d58070815f17f480582b10aca16f40fa820f001e137c03c859d07ea153a048c0050ba2024204fc0fb01da327a048c5ad0df200142fe83dd01be024400385bd03ea013404f8ae901e2040410680050df216f4026809f01e22ba420885fd03ea102c20b85a5010e01f418a80610976182c05780030492086c05880a9007e3072057d005022210cc0574101809a17f41ee85bd03ea401c197900f09be102c20b85a503c20b6433b8eed0376183c1b740df8b5216b400285d10df2024411a810101be04ec088cc55187208bc6154101846a00142e880070282027e04f8a0e81e32cd45b9829d15e502462d48090815b02b41ef40e780b202dc470409184be0242050c0e70142357c0f48be8814303e407d8bda8123001404885fd014201342e8821b0df2038c12480b101cf31540f48bb681c7013405f40ad8b7a3df480780a300d50286048825f046901e62e880c502e901d662a8c7b1872319c03c8c6501c61e8202bc4690035001e00386f3000a015c00380750ae207c47ad85cb0bfa0f741e4407580ea013400386f3000a015c03a80071f1e0ca42fe818907ba0f140f885c90f8a174402d8f2b0dd61fd437c804b0ad202a4050828b0159016e2b885d11c6e083a011c02300b6347203ac0070de6001c092800500ae16ac2e88f5b00ba01d2000c00116e50346132832880b7008c02d40ad9a2e08dc6a1405b83522f42003c00701e2001c026805a8153303c639848518f9028617587330e3a028414580d080bb02b4054405b800e039c0bb806d028a180c22f822d02220f1400285d1081e1be40cd82d50196051c3d087a70f0a37a43a487830e6e0bac05a8af518f630e4578810118ee319c799805d03d61b7c783848700b60c7435684c70945051e03c828b1a9a35146a48d43028e15546e4407998f631cc63b81471e0e01e20cdcc551ac2354c32c8cbe82ef051413280e6828b16b4073411f843a3152073c177000a015c16a8111000e15c42e886f9041e00340078041028a086c12482d3075202c40738c550882047a0a2c0231cfa051468b411f98f630e46218bb70b72047a0c4c1fd17b6315407c8d5e82ef00142fe80570222174437c8f5b02ee086c12481fd09ad05de0bb86f88223001402b8047856a0312003c00500ae07c4003804704f60432023c00500ae001c16a81f10ba23a8437c8755003603940f28c14800f015c00282d5000e03a40bf822d008e060412e81110c0506062e886f904d204ec015805998aa016461c40478ba2011c06e417f800a174437c85710652083c11a804102fb04ec15d4177815a0a7c15d814585163472003c00500ae0b540a285d10df20b4c0bb825d000e180a0bbc2d3000a015c16a85d10df205dc003c007182905de002816702eb174437c8269027600ac62a8bb703d209f20b3c047204d05160028329046a05062e886f904d204ec0158c5505ba09f209dc0b704d101c613e802b04d1015e038803500ae0b54084825e826f042c1f940f187560b4a038c057006a0b5404d824480af03c401a807100ae0b52086c7551d41040e2e8800481e3001405f803481bf04548048cba80eb16a411a4071800a0b5403a829101e209ec06f810d0c0615942e485d10df2041479480f7024a01c47e440f7805609b2078c0750522001405fc5d1018902be6af81411a51025e1218d1d1e223582048c233017e347203ac00505aa174437c8c25013601d40848a0e80eb08cc1158ce280e3215c355885a80a737d472f405188ce215c3e2846314660ff480b84d9099a1f5a024c1e7007700ec6624031815e35846a9825517b5009e0c08cf917b609346b04005800a00c401382cd07bd00c6013804d0061011616583de806300140138f57004e00c42ff800504b207440238ecf009100c600280311eae009a01ccbdb1926354c6ae8d610cb2)))) (q (q (ReplayFast.packedGroup 6 0x16e13b824080af039400d80e080a30dec000402789b6009a023c15d1cae050c0a480e100fd011655386a5154901066108f70807f119c492403b906600ac4544039930200ac4fc4031911e22440c2402f83ee07d41ba888e805b140c05a86e080530d74001402782c205240438182804711341b04019832626b2005c1b30caa002a00bc9170056239200ac8ef0056237a008c16d0f5e0cfc53a400d831627a2005c1550316142409c8e2f1d1d001e07a80fb175d001607c8bfe800300340038001000a0b040058035007a026c08480c28017002c0028057001b001c00082cf00223f641138005001a07cc00a8095003100560038011000a002c00a832900020b0400685d10df2031408580db06da0222008c00500160054194800700020034167806503e63f0c7a7858d004e00443e28a5300590056003800105820b3c01a8017044e3f64002800d0046005402d80948047001c0f9800500331e043ad4017800a000400382c1006a15c40f982cb00163f0c2a385f100ca3d3c006800b000a1744011400b8002001c00282c10016005c12b8035007a409a00bc001000e0b3c165800d002e002c10f82c103e6001400c82670aca17f41ee85f100f10066116800704b200142b88001000e07cc0a985d10b92059c04a80710df2153c09480b50c0e1bac6218c7718e631ec78381ed0b72034a00bc95b00ea001a006c007008a0002005c00700020b3c04b4001800a00a4002800703e600ec00b8001001600642e8802f0df208d416e80b518a9002e0178070800300ec00280bf000e002c00c803b000a00340318571032e01047a3806109b60f9c2738ecf007e00042c7400b800a002c014c03b017d002e00c8017001600ec03582230062086a00cc007002e002c01d81f3000a006412b85d1005e1be401c83df00e202d406283df005230c41bf8c550bf23c1c16f805d18f500e62e882bf018a00d200cc007002e002c01d81f3000a174400c802f00e20314035402f8bda0c7c08640198032011c13340198b92174403586f9043e08b4133821907be0c7c30182bf02523e7c01c40178de6002e01d800703e600142c385ad0bee17f418f800b0b5201cc028802f0652057c12d841708160b5c195832d0ba21d6c37c847f165e12ea006cf570069002e0038f7b000a16b4003803b0ba203142fb831f1d9e15942c385c903e61d6c18a8e0b0ba217f40348f4f001a005c00c8067041e04fc01a84db09be0cbc00581e080e70434038403b807601cc002809101320ca400381f30142027c3018117004e0434029409f800a0244003858700e602640f985d10eb61e0404f40a1807609ac01d8073000a024404c80070aca161c0f985d10b9237d43ad8e0b1c9618440638f4f019a0c947bc4053809a08d201dc053000e0b0c2f680050bee024404c83290ba2013437c803b0469014e00382cd058600142fb858b0b7601cc0488099065207cc2e685d1009a1d7c02986f9095a137427781c9011100ee01d8026813f031c7a7409981320c7c00381f3000a04340268099063e024408180a100461be461886f3046a04ec04f4023800e07cc0028571041e01040188235057a172401140a182061be40268099063e001c0f980050bfa04840918f5b04b600d40788ae90aca16f41d2808b082e102c74381e2813f31541238c2a8133024400380050bf2048416180570069024604880978b5a09aa049c02b04a5017634b8ab2807300e402e80930cb20f6404c8598812735d46338f1f1a850246002800703e6162c039875b062a17e416185d10df202445298e428123309412b81208113078c1f9407584b21bca011cdf50cbd001e01185ed000d016623184671545015e2b880410ba2083a028c029082a01aa024c967068629ca016c4d907fd008e00285d1004500a6016809f0091008e014800707be0b44014800707be0b1c00280070bf2016403a80230082016c014804d00a215c410786f90bee16ec2f483df07520f9c116800503e204a47aa86eb03c2000c02b8fe70ad20a2c65f892b1a8501d600280070df2014461285f7012e00a4130804d000a17342fc82c900b207d437c85bb00ea392c2f48df517ed01d610d8249016200b202ecd49051631da011c05d000a001c2fc85f7005203440c4802304ca0134379821a80bb001c00285f704c6008c37c80290bf216ec2e6804d00a2309405081f50fce086c72583ce80a300a402680c4805300142e880070bde006c2f4802905920b4400285f90bee16ec37c805100ba07c42b8804105e2083c11483151eaa1e0437580dd04d204ec03a802b1872319c32980b880bb05cc01a40518df2001c2f7801b0bd200142dd805100ba07c4044405d800a1be40288571000e07c42fb80230bde006c2f4802905a217e402e8e0b01d2035409688f900ea047c1e882eb02761ccc61c8c77176e1c743d540759af231c42198d7680a3001400385f7004600a416485f9006a0414131823500a204dc7a14029800a17440148005000e16ec2fc80590bd207c403a80899bea282a03ac029000a001c2dd85f900b217a409486eb03e21be42fb817f045a01d40208f5504d204ec02b8047042a022408a814f094a01ba03ac029000a001c0bf85f704c901760028071008e0622014c005000e17dc130802880b30fb41f78212805b00b4601403b822a0fca014c007000a) (q (ReplayFast.packedGroup 6 0x92203cc0130df201e42c380b50176030c12a8fe48187317414a8d3a816b0a841448c4104a2312203cc0130df201e405f82dd00261be4060801f1a3202ec11e80b518a502ee05d8bb48183004c37c802306f602dc54d8a6b0682314a05fc0130df200c47a9837b03ad02ee14a8bd4815300c47a9802311fe0d04488404b8026372c37c804f0ae20ca4107879f001e012c10483df000601bc1b384de80ff2a6c1bd89c680e7078403f824880df0a64037856901520a2c65a84851a8901be037807302b5014e029821a80fb16fc020401b803601f2016c01b0059011e00d80468173006c08640af8036068a056c01b0339028600d820c813f006c725409d803617c204cc01b0eb5025e00d8f54812b006c1b2409180363bea044c01b0b49021600d8f688107006c110407580363a2a033c01b1305018600d86788083006c2a740258036009201fc341135100ce15482ad185100860fa81f1087e00ca00dc0610042006c28e854b08fa15342a28511008200fc338838b03be01d46c7819e8083006c2f7831f009a008473383e707be06f40f0402180360fbc0ff8061004200fc0208067106e1a94419406780c200fc0118e830026021437c4061803611b4041403f8042025201dc0670e0500861f6801b0f6a008401f882d007500fe01f802100363e84458802b107100fe354803f00422104008882a807f0184263802107d61aa43f985e7114a389401f882a80c30084044880d00561ffa010c01300421be4044801b0a9217bc03083dd08da07841978c1481130fac26e812b00350216028889a810717bc1ee407f9cce008a03ec27f010901ee547802b136501e67ce8e7880ef031415540738512302c2428c4480df0a8414a8cb3090a34da009c04d0025019e2cd8df3203e10b41cf403191d6008c49640139c8e188c22185d100260bc42ff860105e217442cf8469013a006c33a8279093e00c2032cd530cb2358202ec98103de25f2020c8390046233a018ce0b1ddd00b60b0830305f2388c09980d704160172014c6130c6600a2013c8ed004624ba00fc9b503f226ca009c01f0026030421f4023844600c40168003097e004429184431d9e3a0c1ef83850082064402886f91c8e17443098623004e1dc403286a508ce06340ac888b004629ea032c771097e119c0c68159110e29e4011c4690045009e25f80650d4a213c4f388511c4a3bec31b878f0b261e242d680270cb5019625f84791096281c178866d1c4a18043c58ed708d227ea020c0110082019c352806514dd019e536806588ce04f2020c35513dd00c67418030807f1e3c726878d1be61e2c6df818b027205540418171203d00b67418223005a00c40268072805b000c25f85050a4600fc016804d088601041d38e97070a014437c8e470ba2184c311806512a20564381818d0b36117c2448601026a367c1c540658fda0e2c75086010bfe12e422f841505e636c2020c443009a00fc0188003097e141429180510df2391c2e883df0c26188c1c28ecf00de25440ac8703031a166c22f84890c0204d46cf82f0807f00c4008804d11e61a9411188f4806f184c2684031805a00be19a86291d6e3e4c3a08fc71c6e050c31d830500c900b60088523056d009e1a089d480230044733803f1b1e00b4033802b007e004403c802d0056019c556802f007e3b4409a8031156622bc008815d004e395c01b8a3105ba02ec74a403f807e019c01580310a460102017c03f00ce00ac03d8077005e07ea03bc01100ce00c403b407b8a4600c401f8067002200ac7b88493122d00c600884c3006101e624b8aa6806300fc033802d00563874548402d8022399c352803f00ce00ac72e8a8f1b4e019c2918e5d0d26004401886a500562aac0ae8ed1026a395c11a803f151e12fc233803705ba02ec016403180ce148c008803f0d2600c403c88e300e101e6291801100ce00fc34984c3006300ac7b88031002d00fe01f8067005601e445586a5184222ba03cc03f0c5221ba03ac01b064e06fc18f403f8022399c01f406b89ba0e2475340579faa000201fc0670a4600047ea805700ea3084013c0111c8e188c30984430ba203a435284c50c9e019c0ae85050a4600ac1718f85007e14946d8878f026a1e2472b8235004e3bec0358d67030d01de2918a1700e101d6291801100ce00047ea80570ba22774610864f0a460704038405780ce148c0008fd50322141401580571f8e391c5558479097e38943c58c21115a144c559866d0efa01dc21281a30089015e03380110056397450b8922804f009c03d815d0776089402b876d096a01f47ed4073839e246a037c9130d4a2452033c3a9002207341f040659e2615c43cf401183aa00440328c210a4600ac7e3806900e2391c3198f0100dd01961ac806500ce00440ea802b0ba2391c309863300de04e46d88461008a0654225406780220754015880b00ca01a42e88e470886188c1c5834a80cb3f1c008cc2103aa1414291802b00ca019c1d88e3b00de01a409c8ed100e201ac0ab87df046a00443338a3f0c261184202844b008901ae53b86a514e901a64b486a512d5019e291806503aa01841da81d306d612b475d40658056075401b852300ca00041bd8f7080cb00ac0ea80370a4600041bd8891111e0fe2031c6711cd501267e6804880230d1400840618a9a0f0202ec1f50239) (ReplayFast.packedGroup 6 0x13401580b500ba01546c78ab300c2078c00d8a7500ca01a200dc003005602d44fb818b155e2acc1cc8159025e006a034c4751ad5019634b83af1ad204640898c57016e0202030c4751991017e001804d005602d449181e50166305c8168009836e043c26880950612002202ec003009a00ac6c7805514262abc02cc00308be11842338aa51b72001202ac00300aa00dc2f185e9014d0156001804d005601542f78aa480ab000c026802b016a27dc55785d51b1e00dc0d5800508c211d466481e3015a29d4001815900562acc1cc818b155e04bc0d0802f0037399c00d40538006071405a404d800626f4025cd8f1426024a01fc5ed1d2e02e41c2803508be063200fc00300ae133a009c30906e5000e01f801f0026000c0268076807f000c0278013009a110c311902d03a20d5c4ec403d83320ed41b84037915600ac41a40358bda180200bc017005623a45f88034802f0f1400b800106ee133c01588e9006b1aac4754007807a026c00340338956219a018c07b06f60ddc4de401982d20262006c0190322003200cc01912f500be03489668037270c0158aaa801f06641da841300360dc2005c00f122e239c3f88921016223bc3528925005e1fd4005837b00620d0c4878781017900c609c80371bfd00be49086a500c62492013c02700e100a603083a100ce1a6a013c46308ce016455c86a7157500160028924804b16fc2dd8296804700ac00288ec801f003c002822311b9003e46c802b11a9001e02f8024800b284c002802b0d5223a2002c0050fe21a4c50980710c52110c02785c9013e2fda002c003000a3e4c0278007142618cc01187f50026236c4968051005224643bc88210ab236f4488400791d6284c7a840059cce00bc78180310d4a00bc009869311d224b4028800112322cc44108911000640b4039800500a6007c1a08032800b004c816800302d61bac00340038006003c07180050026013471b8cbf0b5a0192001c00501c6004c01380350bee0f7c05080c300060c2c18382990aa600fc30487c10f7637a43488423059a023201fc05d18c9000e00980350b76009c071800503e21bd400186eb00de17a404b40358026038c002803507ce009c04780c3045a0f141ef80a3015202ac2fe8065014215ec01f804b081e046c05285550b2a1e9c3a4835102da015201fc01301860f1403680bf00ba031414c830b007e0d443a687850b3103162a98bc10c121e6c3d140bf80260f14184829917821e9c3a48307007e0d42046c08d186902ae770808e8153009c04781f108e2180c2d085c9014f143c04b80aa814b09cc1448c44806b00d462640a3811e00042388ee0814331240638c76811f007c013408d986e0a2461c403598c20a2463d402781c600d4002c1d514260012003cf53004e142c011891111e22f4c0c587031be6069409a84b6800b000400385bd003e0f9c02681e11cce0f7c04680a303ea028411180e3073a0afc05f808f04ca17f40024073816e004a003c22300e6038c00980c515d216f40fa83df000e19640468c31014e0294341868509fa11fc044407381c6004c57483e7009a07842de81f507be000404680a7014a001c05086830d0a32fc27e8aed05362b9a003c3df011a029c05183a30026038c00080c507ce01340f0831302f205ec187814b06ce0afc1b4825f0cc2003c054800700e5031606280d9054e0a8467b40c598a6319c14d8c2881873104629828918cd019603280c505420a5406186591a65019603281af05161e5c6a440c5818a314c1448c40818b031432c80c785123172019c03318da0a9c68440c58cb23122046c5bd011903062f580b88077062c01d8e4881571a2c055804e803707d400d407590de01d2017c4c3005d01f60fa807c811b023400940bb9aaa0322055c67301310026276814c800f0b741184005800a002400380ab1779020e23680ba800b020c00240bb88b611642548528800f001c0dc8008816b26f40088aae800f06e4003407d8b0601f2058c9210022239a055c0f501de2ed2041c0f30105001664a80fd0009020e0dc8c9501d6316a010c021151a26ea016c2f9061a081c0168083015501de1428076805b00b437c4057850a015a009c0130df102ae1428f46812b0bb437c408d850a403a040cf970df101fe142879e80f309e437c4021850a366200ec3cb08a640f406786dd05463a4a007c00f00f2004c37c8223142609240588052801f02ac010801f00261be41558c250b7a18ac04f8741003e004c37c80ab055618ac0108095184a16f41ef900f003a003c0a78629062501e6767801f00f2020400986f9003e02ac7ab8c2480f3004c37c8079054e007c15080ab184a0aac2de8021142601342fe85a9011233ec18a80130df201e415382a1003e02ac61282ab0b7a088c1ef8cf7201e028c64380ef015101e6509800080bb01746288289187d017615082951a6100fe01f804b81760a841448bb2807f012c1508295007d012e0468289188205bc605401f8446284c00f403f9a6605bc659401f8026012c2ba8f470616075402683e703c2000474183df070a18cc001820f001e2bbc31486230df201cc03c84df06ae10043008ecf08be02fc16e8db30182054402e801f032604bc01f807e80f30134009804b0aea2bbc7a386330c520c24311830b03e2074403c809880e7004c37c8073083e))) (q (q (ReplayFast.packedGroup 5 0x121421280af07fa11a4654813309b63204003841a801711d47ee860100be171481284188007363c000c003000a002c00f8001001200843558443001a0dec00880230086027400e801500590036000844300421aac039809d001a005675f85eb01820054033400d8002110c01086ab00e602741c2806307860014030877118420132001c00b00c6007c0008537001200843558ddd1842000c006837b07860184041805710d60132006c00b0012000400f80210d560032011c899050e0162005c00b003f007c01481f103ea04c200fc419009e188c22180090126005c0ca82f1003e01e4137401f8832013c0048093002e110c31180890121005e02986a500dd005633d841d08521a6c16286ae80170204049805100f50016509800b00460012005c0171b1e015400a80690016007c0044015805601c4035800900560194262805500e2308400a8ddd00da056401f402b80561f8c474806b0d560022006c47500b205941fb80990069000e001800c805f000c01740278006009a002c0030009002e001800a810b000c232402180060082022c0030089020e00180ba8073000c01c401580060052024c00300910206001826880f7000c7b84077800608d2039c003105101c600187f080df000c453406d8006243a034c003122d0196001892080c3000c4db405f80062a9a02ec00315450166001888e80af000c4d240558006239a029c003115d0136001897a8097000c4fa4043800627a201dc003156100de0018a728063000c04982691c763dc402b8338805b000c4d7802b1511006e0cc8e988013284c0018009003600c40004029883200a200dc003006e106400d80298bda3a840428e5b02ca191c2758567008201e4014401b8006013c004807b006e024c13480b5155e2acc02189f70a2614143368397088618cc3118aab05e211e4300845f1cfe04bc3c584a11b7e1f543be81b50d3211242348aa480130024001801b0096284c5578d8f1c762aac25f8ab3137a02d44fb818b00020a841518443120a2a942f780591cfe1ee43c58135027236fc4b48bd314ea0ebc016401b800601340158d8f1566015402e801b00be0014029847713ee33246b581d912d2000c28b802b0d2e1a54762803b1555017e001804d0056006c02a8d8f156603a4059806101062a9402f89f7076a0b5c0db902d18c21a5c62b406180060134015801b0166017402a8d8f1566032c03089f70316017c6e08aa50d2e11b46b540618006032c026802b003601746c78ab3076a03945528061084e3a7c227869708e235a2030c6dd0eca3a4c0838da9019601b41f884d308e22b6c362405f8796277a00dc00300be) (ReplayFast.packedGroup 4 0x25c1788280800f000c22180930012005c003804f0c460242003c003010200040058005016600440498007006202142858009002e19dc2e28419205a0034234805d084e114c21e804b0ed2006c72680371b7a00bc1da803d001e111c02380870582016c03b400d98fe1964635400b88ea00347d98603002a002a006c4750886000c0498009002e00042cf85ad0026106400a800d0131004e2218677009e277430086230025004600889dd009e117c00180930012005c00086770886188c30083190c0a004e020807d00260092008c45f0022005600180930012005c2e483f7012d004600184190b9a172422f80930012005c00084051e1a009c00586030b5a0224006c30100fd002e00080030126002400b85f70016136c04580330e7e0062005c001034e000c04080090126001c01d86350062021433b802f00160034163846a801b000400185cd0126002400b830105e1002e1b88373070a0bbc17c8037009236f40ab8ec0800f000c049800708ce11840028fdd0089001e00180810062021400486a50126004401c84c10a16005c292878b0886001c02781950c4602bc02f83cb000a0bc40054007800602040048031010a1304000850b0d4a024c00880390a4a1e343b38df30316005c2e28419016e24143dc901f087610f4022802f07e2)) (q (ReplayFast.packedGroup 1 0x2001c4d90003000c04080110016001405980070b5a01dc00084190bfa40b416e8c5a8003000c003859f0886024c0048017000219dc02781950c46) (ReplayFast.packedGroup 0 0x14260004314800300ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25088 : (runProg 6 (evenMask 217) (s25088,get4 s25088 0) p25088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h100 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u36 := (R u100 Z1837 100)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z907 u26 26),Z5302,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 (R u100 Z1819 100) 107),(R Z6891 u92 92),(R u107 (R u100 Z1819 100) 107),(R u107 (R u100 Z1819 100) 107)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z178,Z4492,Z178,Z178⟩,⟨(R u87 Z1083 87),Z5697,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7025,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z375 u16 16),Z4796,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1287 90),Z6126,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2330 45),(R Z7431 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨(R Z614 u92 92),(R Z5072 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1541 u26 26) u62 62),Z6518,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2591 49),(R Z7778 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,Z5360,Z970,Z970⟩,⟨(R u100 Z1888 100),(R Z6926 u16 16),(R u100 Z1888 100),(R u100 Z1888 100)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u65 Z227 65),Z4552,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1109,Z5768,Z1109,Z1109⟩,⟨(R u43 Z2224 43),(R Z7141 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z402 u88 88),Z4863,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1384,Z6222,Z1384,Z1384⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7522 u92 92) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3506⟩,⟨⟨Z688,(R Z5101 u78 78),Z688,Z688⟩,⟨Z1602,(R Z6590 u94 94),Z1602,Z1602⟩,(R u120 Z2661 120),Z3793⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5448,Z999,Z999⟩,⟨Z1996,(R Z6961 u92 92),Z1996,Z1996⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4684,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),Z5856,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2245 43),(R (R Z7323 u16 16) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3328⟩,⟨⟨(R Z485 u26 26),Z4937,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1422,Z6334,Z1422,Z1422⟩,⟨(R u49 Z2505 49),(R Z7576 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3572⟩,⟨⟨Z772,(R Z5178 u78 78),Z772,Z772⟩,⟨(R u87 Z1618 87),Z6742,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2726 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4324,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5496,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u38 Z2051 38),(R Z6979 u88 88),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u87 Z340 87),(R Z4752 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1218,Z6018,Z1218,Z1218⟩,⟨(R u45 Z2301 45),(R Z7401 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3399⟩,⟨⟨(R u107 Z548 107),Z5002,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R Z6414 u94 94),Z1477,Z1477⟩,⟨(R u49 Z2531 49),(R (R Z7655 u88 88) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3637⟩,⟨⟨(R Z825 u78 78),Z5221,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z6839 u92 92) u94 94),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u120 Z2816 120),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z924 90),Z5315,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u100 Z1870 100),Z6902,(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R u49 Z2902 49)⟩,⟨⟨Z184,Z4504,Z184,Z184⟩,⟨Z1097,Z5710,Z1097,Z1097⟩,⟨Z2178,(R Z7073 u94 94),Z2178,Z2178⟩,(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩,⟨⟨Z380,Z4808,Z380,Z380⟩,⟨(R u90 Z1342 90),Z6158,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2336 45),(R Z7449 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3465⟩,⟨⟨Z618,(R Z5078 u78 78),Z618,Z618⟩,⟨Z1575,(R Z6538 u92 92),Z1575,Z1575⟩,⟨(R u113 Z2613 113),(R Z7791 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5375,Z982,Z982⟩,⟨(R u109 Z1930 109),(R Z6936 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨Z244,Z4572,Z244,Z244⟩,⟨Z1113,Z5774,Z1113,Z1113⟩,⟨(R u107 Z2228 107),(R Z7182 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u1 Z414 1),Z4891,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z6282 u16 16),Z1399,Z1399⟩,⟨(R Z2482 u128 128),(R Z7533 u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3522⟩,⟨⟨(R Z695 u16 16),(R Z5133 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u87 Z1606 87),Z6622,(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u120 (R u100 Z2671 100) 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5454,Z1003,Z1003⟩,⟨Z2012,Z6966,Z2012,Z2012⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4705,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1190 87),Z5962,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2252 43),(R (R Z7337 u16 16) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3357⟩,⟨⟨(R u90 Z499 90),Z4946,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1432,(R Z6362 u92 92),Z1432,Z1432⟩,⟨(R u113 Z2516 113),(R Z7600 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3585⟩,⟨⟨Z776,(R Z5186 u78 78),Z776,Z776⟩,⟨Z1627,Z6780,Z1627,Z1627⟩,(R u126 (R u120 Z2762 120) 126),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4332,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5507,Z1042,Z1042⟩,⟨(R u120 (R u100 Z2081 100) 120),(R Z6993 u92 92),(R u120 (R u100 Z2081 100) 120),(R u120 (R u100 Z2081 100) 120)⟩,Z3105⟩,⟨⟨Z353,(R Z4763 u78 78),Z353,Z353⟩,⟨(R (R Z1225 u23 23) u56 56),Z6044,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 Z2314 109),(R Z7413 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3415⟩,⟨⟨(R u107 Z558 107),Z5018,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1504,Z6430,Z1504,Z1504⟩,⟨(R u113 Z2551 113),(R Z7661 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3674⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5258,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6850 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 (R u87 Z2820 87) 120),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z5321,Z936,Z936⟩,⟨(R u100 Z1879 100),Z6911,(R u100 Z1879 100),(R u100 Z1879 100)⟩,Z2942⟩,⟨⟨Z188,Z4516,Z188,Z188⟩,⟨Z1101,Z5716,Z1101,Z1101⟩,⟨Z2204,(R Z7098 u94 94),Z2204,Z2204⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z386,Z4844,Z386,Z386⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z6190,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7457 u94 94),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3491⟩,⟨⟨(R u45 Z628 45),(R Z5087 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,(R Z6554 u92 92),Z1582,Z1582⟩,Z2626,Z3761⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4168 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z5381,Z991,Z991⟩,⟨(R u38 Z1955 38),Z6941,(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨Z261,Z4588,Z261,Z261⟩,⟨Z1128,Z5782,Z1128,Z1128⟩,⟨(R u107 Z2233 107),(R Z7206 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩,⟨⟨(R u65 Z440 65),Z4902,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),(R Z6304 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2490 49),(R Z7567 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨(R Z746 u16 16),(R Z5143 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1610,Z6717,Z1610,Z1610⟩,Z2681,Z3813⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨Z1007,Z5466,Z1007,Z1007⟩,⟨Z2021,(R Z6971 u88 88),Z2021,Z2021⟩,Z3056⟩,⟨⟨(R Z323 u23 23),Z4726,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),Z5978,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2272 107),(R (R Z7362 u16 16) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3378⟩,⟨⟨Z512,Z4956,Z512,Z512⟩,⟨(R Z1439 u26 26),Z6382,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u49 Z2523 49),(R (R Z7634 u88 88) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3598⟩,⟨⟨Z811,Z5198,Z811,Z811⟩,⟨(R u64 Z1634 64),(R Z6797 u94 94),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u126 (R u120 Z2775 120) 126),Z3868⟩⟩,⟨⟨⟨Z162,Z4352,Z162,Z162⟩,⟨Z1067,Z5666,Z1067,Z1067⟩,⟨(R u120 (R u100 Z2092 100) 120),(R Z7001 u94 94),(R u120 (R u100 Z2092 100) 120),(R u120 (R u100 Z2092 100) 120)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z359,Z4779,Z359,Z359⟩,⟨(R Z1275 u26 26),(R Z6065 u94 94),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 Z2320 109),Z7419,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨(R Z587 u16 16),Z5044,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1516 u94 94),(R (R Z6456 u88 88) u92 92),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2555 113),(R (R Z7736 u92 92) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5267,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,Z6857,Z1731,Z1731⟩,(R u87 Z2828 87),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5352,Z960,Z960⟩,⟨(R u100 Z1884 100),(R Z6921 u16 16),(R u100 Z1884 100),(R u100 Z1884 100)⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨(R u1 Z206 1),Z4534,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1105,Z5742,Z1105,Z1105⟩,⟨(R u43 Z2212 43),(R Z7129 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3237⟩,⟨⟨Z394,Z4854,Z394,Z394⟩,⟨Z1362,Z6206,Z1362,Z1362⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7501 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3498⟩,⟨⟨(R u109 Z660 109),(R Z5095 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1591,(R Z6574 u94 94),Z1591,Z1591⟩,(R (R Z2653 u36 36) u56 56),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4188 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,Z5411,Z995,Z995⟩,⟨(R u38 Z1965 38),(R Z6950 u94 94),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u43 Z3018 43)⟩,⟨⟨Z268,Z4672,Z268,Z268⟩,⟨(R (R Z1143 u88 88) u94 94),Z5844,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u107 Z2240 107),(R (R Z7295 u16 16) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨Z472,(R Z4916 u78 78),Z472,Z472⟩,⟨Z1418,Z6318,Z1418,Z1418⟩,⟨(R u49 Z2495 49),(R Z7572 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3553⟩,⟨⟨Z750,(R Z5151 u78 78),Z750,Z750⟩,⟨Z1614,Z6725,Z1614,Z1614⟩,(R u49 Z2694 49),Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,Z5472,Z1019,Z1019⟩,⟨Z2046,(R Z6975 u88 88),Z2046,Z2046⟩,(R u64 Z3070 64)⟩,⟨⟨(R u87 Z332 87),Z4741,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5998,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R (R Z7366 u16 16) u94 94),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3388⟩,⟨⟨(R u43 Z531 43),Z4965,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1470,(R Z6402 u88 88),Z1470,Z1470⟩,⟨(R u49 Z2527 49),(R (R Z7648 u88 88) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3613⟩,⟨⟨Z821,Z5212,Z821,Z821⟩,⟨(R u64 Z1643 64),Z6812,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R (R Z2810 u23 23) u56 56),Z3885⟩⟩,⟨⟨⟨Z173,Z4368,Z173,Z173⟩,⟨(R u87 Z1072 87),Z5690,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7005 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z366,Z4787,Z366,Z366⟩,⟨(R u90 Z1281 90),Z6102,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 Z2325 109),(R (R Z7425 u88 88) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z602,(R Z5058 u78 78),Z602,Z602⟩,⟨Z1522,(R Z6498 u94 94),Z1522,Z1522⟩,⟨Z2575,(R Z7770 u94 94),Z2575,Z2575⟩,Z3715⟩,⟨⟨Z883,Z5276,Z883,Z883⟩,⟨(R Z1782 u102 102),Z6871,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u120 Z2869 120),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4062,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z908 u26 26),Z5304,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u107 Z1827 107),(R Z6892 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z179,Z4494,Z179,Z179⟩,⟨Z1093,Z5699,Z1093,Z1093⟩,⟨Z2155,(R (R Z7059 u16 16) u94 94),Z2155,Z2155⟩,(R u126 Z3189 126)⟩,⟨⟨(R Z377 u16 16),Z4798,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1293,(R Z6130 u92 92),Z1293,Z1293⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z7432 u88 88),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3462⟩,⟨⟨(R Z615 u92 92),(R Z5073 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1545 u26 26) u62 62),Z6522,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2602 113),(R Z7783 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5363,Z971,Z971⟩,⟨(R u100 Z1889 100),(R Z6927 u16 16),(R u100 Z1889 100),(R u100 Z1889 100)⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨(R u65 Z232 65),Z4564,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1110,Z5769,Z1110,Z1110⟩,⟨(R u43 Z2225 43),(R Z7142 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨(R Z403 u88 88),Z4865,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1385,Z6226,Z1385,Z1385⟩,⟨Z2435,(R Z7526 u92 92),Z2435,Z2435⟩,Z3517⟩,⟨⟨(R Z692 u16 16),(R Z5127 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u87 Z1603 87),(R Z6594 u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u120 Z2665 120),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5449,Z1000,Z1000⟩,⟨Z1997,(R Z6962 u94 94),Z1997,Z1997⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z296 u102 102),Z4692,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1187 87),Z5861,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2246 43),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3339⟩,⟨⟨(R u90 Z488 90),Z4940,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1423,Z6338,Z1423,Z1423⟩,⟨(R u113 Z2506 113),(R (R Z7588 u92 92) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3575⟩,⟨⟨Z773,(R Z5180 u78 78),Z773,Z773⟩,⟨Z1621,Z6758,Z1621,Z1621⟩,Z2731,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4329,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5498,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z2053 38),(R Z6980 u88 88),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u87 Z343 87),(R Z4753 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1222 u23 23),(R Z6037 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 Z2310 45),(R Z7402 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3401⟩,⟨⟨(R u107 Z551 107),Z5007,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1483,(R Z6416 u94 94),Z1483,Z1483⟩,⟨(R u49 Z2532 49),(R (R Z7656 u88 88) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩,⟨⟨(R Z826 u78 78),Z5253,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R Z6842 u92 92),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,(R u120 (R u87 Z2817 87) 120),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4082,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z926 90),Z5316,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u100 Z1873 100),Z6904,(R u100 Z1873 100),(R u100 Z1873 100)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u100 Z185 100),Z4510,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1098,Z5711,Z1098,Z1098⟩,⟨Z2201,(R Z7086 u94 94),Z2201,Z2201⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩,⟨⟨Z381,Z4810,Z381,Z381⟩,⟨(R u90 Z1353 90),Z6174,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7454 u94 94),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3467⟩,⟨⟨(R u45 Z622 45),(R Z5082 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1576,(R Z6542 u92 92),Z1576,Z1576⟩,(R u113 Z2614 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4152 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5376,Z986,Z986⟩,⟨(R u109 Z1931 109),(R Z6937 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u90 Z2987 90)⟩,⟨⟨Z247,Z4578,Z247,Z247⟩,⟨Z1114,Z5776,Z1114,Z1114⟩,⟨(R u107 Z2229 107),(R Z7186 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u1 Z423 1),Z4893,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1403,Z6294,Z1403,Z1403⟩,⟨(R Z2484 u128 128),(R Z7534 u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3524⟩,⟨⟨Z696,(R Z5137 u78 78),Z696,Z696⟩,⟨(R u87 Z1607 87),Z6654,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u120 Z2672 120),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5459,Z1004,Z1004⟩,⟨Z2017,Z6967,Z2017,Z2017⟩,(R u107 Z3045 107)⟩,⟨⟨Z300,Z4706,Z300,Z300⟩,⟨(R u87 Z1191 87),(R Z5966 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2269 107),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3372⟩,⟨⟨(R u90 Z501 90),Z4949,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1433,(R Z6366 u94 94),Z1433,Z1433⟩,⟨(R u113 Z2518 113),(R Z7601 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3586⟩,⟨⟨Z808,(R Z5191 u78 78),Z808,Z808⟩,⟨(R u64 Z1629 64),(R Z6781 u88 88),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u126 Z2769 126),Z3861⟩⟩,⟨⟨⟨Z139,Z4346,Z139,Z139⟩,⟨(R Z1063 u23 23),Z5658,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u100 Z2082 100),(R Z6995 u92 92),(R u100 Z2082 100),(R u100 Z2082 100)⟩,(R u45 Z3119 45)⟩,⟨⟨Z354,(R Z4765 u78 78),Z354,Z354⟩,⟨(R (R Z1226 u23 23) u56 56),Z6050,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 Z2315 109),(R Z7414 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3418⟩,⟨⟨Z559,Z5020,Z559,Z559⟩,⟨(R Z1513 u94 94),Z6434,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2552 113),(R Z7675 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5262,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6851 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2821 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z957 u23 23),Z5322,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u100 Z1880 100),(R Z6917 u16 16),(R u100 Z1880 100),(R u100 Z1880 100)⟩,Z2946⟩,⟨⟨Z194,Z4528,Z194,Z194⟩,⟨Z1102,Z5735,Z1102,Z1102⟩,⟨Z2205,(R (R Z7109 u88 88) u94 94),Z2205,Z2205⟩,Z3211⟩,⟨⟨Z388,Z4846,Z388,Z388⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z6194 u92 92),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7458 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3493⟩,⟨⟨(R u45 Z634 45),(R Z5090 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1584,(R Z6558 u92 92),Z1584,Z1584⟩,Z2628,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4172 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,Z5398,Z992,Z992⟩,⟨(R u38 Z1956 38),Z6942,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨(R u38 Z262 38),Z4652,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1131,Z5787,Z1131,Z1131⟩,⟨(R u107 Z2234 107),(R Z7215 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3319⟩,⟨⟨Z455,(R Z4905 u78 78),Z455,Z455⟩,⟨(R Z1409 u92 92),(R Z6310 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2491 49),(R (R Z7568 u88 88) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3547⟩,⟨⟨(R Z747 u16 16),(R Z5145 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1611,Z6718,Z1611,Z1611⟩,(R u49 Z2682 49),Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4268,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,Z5467,Z1008,Z1008⟩,⟨Z2026,(R (R Z6972 u88 88) u92 92),Z2026,Z2026⟩,(R u64 Z3063 64)⟩,⟨⟨Z328,Z4728,Z328,Z328⟩,⟨(R (R u87 Z1196 87) u88 88),Z5986,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z7363 u16 16) u94 94),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3380⟩,⟨⟨(R u43 Z516 43),Z4960,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1466,Z6386,Z1466,Z1466⟩,⟨(R u49 Z2524 49),(R (R (R Z7643 u88 88) u92 92) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3599⟩,⟨⟨Z812,Z5203,Z812,Z812⟩,⟨Z1636,Z6800,Z1636,Z1636⟩,(R u126 Z2778 126),Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4358,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1068 u23 23),Z5667,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u100 Z2093 100),(R Z7002 u94 94),(R u100 Z2093 100),(R u100 Z2093 100)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z360,Z4781,Z360,Z360⟩,⟨(R Z1276 u26 26),(R Z6066 u94 94),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 Z2322 109),Z7420,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3434⟩,⟨⟨(R Z588 u16 16),Z5048,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1517 u94 94),(R (R Z6458 u88 88) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z7737 u92 92) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5271,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1748 38),Z6863,(R u38 Z1748 38),(R u38 Z1748 38)⟩,(R u87 Z2831 87),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z967 87),Z5353,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u100 Z1885 100),(R (R Z6922 u16 16) u92 92),(R u100 Z1885 100),(R u100 Z1885 100)⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨(R u65 Z221 65),Z4536,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1106,Z5744,Z1106,Z1106⟩,⟨(R u43 Z2214 43),(R Z7137 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3258 u128 128)⟩,⟨⟨Z397,Z4856,Z397,Z397⟩,⟨Z1365,Z6210,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7502 u88 88) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3500⟩,⟨⟨(R u109 Z663 109),(R Z5096 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1599,(R Z6578 u94 94),Z1599,Z1599⟩,(R (R Z2654 u36 36) u56 56),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,Z5416,Z996,Z996⟩,⟨(R u38 Z1966 38),Z6954,(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u107 Z3028 107)⟩,⟨⟨Z276,Z4674,Z276,Z276⟩,⟨(R (R Z1145 u88 88) u94 94),Z5846,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z7298 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3324⟩,⟨⟨Z477,Z4922,Z477,Z477⟩,⟨Z1419,Z6322,Z1419,Z1419⟩,⟨(R u49 Z2496 49),(R Z7573 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3555⟩,⟨⟨Z755,(R Z5152 u78 78),Z755,Z755⟩,⟨(R u87 Z1615 87),Z6726,(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2708 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4302,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,Z5489,Z1025,Z1025⟩,⟨Z2047,(R Z6976 u88 88),Z2047,Z2047⟩,Z3076⟩,⟨⟨(R u87 Z334 87),Z4746,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1212,Z6006,Z1212,Z1212⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z7368 u16 16) u94 94),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3390⟩,⟨⟨(R u107 Z542 107),Z4992,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1471,(R Z6404 u88 88),Z1471,Z1471⟩,⟨(R u49 Z2528 49),(R (R Z7652 u88 88) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3614⟩,⟨⟨Z822,Z5215,Z822,Z822⟩,⟨(R Z1646 u16 16),(R (R Z6820 u88 88) u94 94),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R (R Z2811 u23 23) u56 56),Z3886⟩⟩,⟨⟨⟨Z175,Z4472,Z175,Z175⟩,⟨Z1076,Z5692,Z1076,Z1076⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7006 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z369,Z4789,Z369,Z369⟩,⟨(R u90 Z1283 90),(R Z6108 u16 16),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2327 109),(R Z7428 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3454⟩,⟨⟨Z604,(R Z5063 u78 78),Z604,Z604⟩,⟨Z1527,Z6502,Z1527,Z1527⟩,⟨(R u49 Z2576 49),(R Z7772 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3716⟩,⟨⟨(R Z904 u26 26),Z5295,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1784,Z6872,Z1784,Z1784⟩,(R u120 Z2872 120),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4064,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z920 90),Z5306,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u107 Z1828 107),Z6895,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨Z181,Z4496,Z181,Z181⟩,⟨Z1095,Z5701,Z1095,Z1095⟩,⟨Z2175,Z7069,Z2175,Z2175⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z378 u16 16),Z4801,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,(R Z6134 u94 94),Z1306,Z1306⟩,⟨(R u45 Z2333 45),(R (R Z7444 u92 92) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3463⟩,⟨⟨(R Z616 u92 92),(R Z5076 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1572,(R (R Z6534 u92 92) u94 94),Z1572,Z1572⟩,⟨(R u113 Z2603 113),(R Z7787 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4144 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z979 87),Z5368,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1890,Z6933,Z1890,Z1890⟩,(R u126 Z2983 126)⟩,⟨⟨(R u65 Z237 65),Z4568,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1111,Z5771,Z1111,Z1111⟩,⟨(R u107 Z2226 107),(R (R Z7179 u16 16) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z404 u88 88),Z4867,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1397,(R Z6242 u16 16),Z1397,Z1397⟩,⟨(R Z2457 u16 16),(R Z7531 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3519⟩,⟨⟨(R Z693 u16 16),(R Z5128 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1604,Z6610,Z1604,Z1604⟩,(R u120 (R u100 Z2666 100) 120),Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4232,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,Z5451,Z1001,Z1001⟩,⟨Z2006,Z6964,Z2006,Z2006⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4698,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),Z5867,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2248 43),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3351⟩,⟨⟨Z489,Z4941,Z489,Z489⟩,⟨Z1430,Z6350,Z1430,Z1430⟩,⟨(R u113 Z2509 113),(R Z7598 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3581⟩,⟨⟨Z774,(R Z5182 u78 78),Z774,Z774⟩,⟨Z1625,(R (R Z6770 u16 16) u94 94),Z1625,Z1625⟩,Z2734,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4330,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5500,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2058,(R Z6983 u94 94),Z2058,Z2058⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u87 Z346 87),(R Z4757 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z6040 u16 16),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u45 Z2312 45),Z7406,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3412⟩,⟨⟨(R u107 Z556 107),Z5015,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1490,Z6418,Z1490,Z1490⟩,⟨(R u113 Z2549 113),(R (R Z7657 u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩,⟨⟨(R Z827 u78 78),Z5255,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6848 u94 94),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u120 Z2818 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4084,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z927 90),Z5317,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u100 Z1875 100),(R Z6905 u88 88),(R u100 Z1875 100),(R u100 Z1875 100)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u100 Z186 100),Z4512,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1099,Z5712,Z1099,Z1099⟩,⟨Z2202,Z7087,Z2202,Z2202⟩,(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩,⟨⟨Z383,Z4812,Z383,Z383⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z6178,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u109 Z2356 109),(R Z7455 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R u45 Z625 45),(R Z5083 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1578,(R Z6546 u92 92),Z1578,Z1578⟩,(R u113 Z2616 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5377,Z989,Z989⟩,⟨(R u38 Z1950 38),Z6938,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u90 Z2988 90)⟩,⟨⟨Z255,Z4580,Z255,Z255⟩,⟨Z1115,Z5778,Z1115,Z1115⟩,⟨(R u107 Z2230 107),Z7189,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨Z429,Z4895,Z429,Z429⟩,⟨Z1404,Z6298,Z1404,Z1404⟩,⟨(R Z2485 u128 128),(R Z7535 u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3525⟩,⟨⟨(R Z697 u16 16),(R Z5138 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1608,Z6666,Z1608,Z1608⟩,(R u120 (R u100 Z2673 100) 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4244,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5461,Z1005,Z1005⟩,⟨Z2018,Z6968,Z2018,Z2018⟩,Z3047⟩,⟨⟨Z307,Z4707,Z307,Z307⟩,⟨(R u87 Z1192 87),Z5970,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z7354 u16 16) u92 92),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3373⟩,⟨⟨(R u90 Z505 90),Z4954,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1434 u26 26),Z6370,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u113 Z2520 113),(R Z7602 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3587⟩,⟨⟨Z809,Z5193,Z809,Z809⟩,⟨Z1630,(R Z6784 u94 94),Z1630,Z1630⟩,(R u126 (R u120 Z2771 120) 126),Z3863⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨(R Z1064 u23 23),Z5660,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u120 Z2083 120),(R Z6997 u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u45 Z3121 45)⟩,⟨⟨Z356,(R Z4767 u78 78),Z356,Z356⟩,⟨(R Z1227 u56 56),(R Z6054 u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 Z2316 109),Z7417,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3420⟩,⟨⟨Z565,Z5039,Z565,Z565⟩,⟨(R Z1514 u94 94),Z6438,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z7734 u92 92) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5263,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6852 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 (R u87 Z2822 87) 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z958 u23 23),Z5324,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u100 Z1882 100),(R Z6919 u16 16),(R u100 Z1882 100),(R u100 Z1882 100)⟩,Z2949⟩,⟨⟨(R u1 Z195 1),Z4530,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1103,Z5738,Z1103,Z1103⟩,⟨Z2206,(R Z7112 u88 88),Z2206,Z2206⟩,(R u64 Z3213 64)⟩,⟨⟨Z390,Z4848,Z390,Z390⟩,⟨Z1360,(R Z6198 u94 94),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7489 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3495⟩,⟨⟨(R u109 Z657 109),(R Z5091 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1585,(R Z6562 u92 92),Z1585,Z1585⟩,(R Z2650 u56 56),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4178 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5403,Z993,Z993⟩,⟨(R u38 Z1959 38),Z6946,(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u38 Z263 38),Z4656,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1140,Z5838,Z1140,Z1140⟩,⟨(R u107 Z2238 107),(R Z7218 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3320⟩,⟨⟨Z459,(R Z4906 u78 78),Z459,Z459⟩,⟨(R Z1410 u92 92),(R Z6314 u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2492 49),(R (R Z7569 u88 88) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3550⟩,⟨⟨(R Z748 u16 16),(R Z5147 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),(R Z6719 u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2688 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4276,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,Z5468,Z1009,Z1009⟩,⟨Z2043,(R (R Z6973 u88 88) u94 94),Z2043,Z2043⟩,(R u64 Z3065 64)⟩,⟨⟨(R u87 Z329 87),(R Z4733 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5990 u92 92),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2274 107),(R (R Z7364 u16 16) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3382⟩,⟨⟨(R u43 Z519 43),Z4961,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1467,Z6390,Z1467,Z1467⟩,⟨(R u49 Z2525 49),(R (R Z7644 u88 88) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3601⟩,⟨⟨Z813,Z5207,Z813,Z813⟩,⟨(R u64 Z1638 64),(R Z6806 u88 88),(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2787,Z3880⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4360,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u87 Z1070 87),Z5669,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u120 (R u100 Z2094 100) 120),(R Z7003 u94 94),(R u120 (R u100 Z2094 100) 120),(R u120 (R u100 Z2094 100) 120)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z363,Z4783,Z363,Z363⟩,⟨(R Z1278 u26 26),(R Z6067 u94 94),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2323 109),(R Z7423 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩,⟨⟨(R Z590 u16 16),Z5050,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1518,(R (R Z6460 u88 88) u94 94),Z1518,Z1518⟩,⟨(R u113 Z2557 113),(R (R Z7738 u92 92) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5272,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u38 Z1749 38),Z6869,(R u38 Z1749 38),(R u38 Z1749 38)⟩,(R u87 Z2833 87),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4124 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z968 87),Z5357,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u100 Z1886 100),(R (R Z6923 u16 16) u94 94),(R u100 Z1886 100),(R u100 Z1886 100)⟩,(R u126 Z2973 126)⟩,⟨⟨(R u65 Z225 65),Z4542,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,Z5746,Z1107,Z1107⟩,⟨(R u43 Z2216 43),(R Z7138 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z400 u88 88),Z4858,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1369,Z6214,Z1369,Z1369⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7503 u88 88) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3501⟩,⟨⟨(R u109 Z664 109),(R Z5097 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1600 87),(R Z6582 u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u120 Z2659 120),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4208,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,Z5443,Z997,Z997⟩,⟨(R u38 Z1967 38),(R Z6959 u88 88),(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u107 Z3031 107)⟩,⟨⟨Z285,Z4676,Z285,Z285⟩,⟨(R (R Z1147 u88 88) u94 94),Z5851,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2242,(R (R Z7311 u16 16) u94 94),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R Z480 u26 26),Z4932,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1420,Z6326,Z1420,Z1420⟩,⟨(R u49 Z2499 49),(R Z7574 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3557⟩,⟨⟨Z758,(R Z5154 u78 78),Z758,Z758⟩,⟨(R u87 Z1616 87),(R Z6736 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2714 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4304,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z5491,Z1031,Z1031⟩,⟨Z2048,(R Z6977 u88 88),Z2048,Z2048⟩,(R Z3099 u128 128)⟩,⟨⟨Z335,Z4750,Z335,Z335⟩,⟨Z1213,Z6010,Z1213,Z1213⟩,⟨(R u107 Z2278 107),Z7398,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3392⟩,⟨⟨(R u107 Z545 107),Z4997,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1472,Z6406,Z1472,Z1472⟩,⟨(R u49 Z2529 49),(R (R Z7653 u88 88) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨Z823,Z5217,Z823,Z823⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R Z6823 u88 88),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,(R (R Z2812 u23 23) u56 56),Z3890⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4476,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1077,Z5693,Z1077,Z1077⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7007 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨Z372,Z4792,Z372,Z372⟩,⟨(R u90 Z1284 90),Z6110,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 Z2328 109),(R Z7429 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩,⟨⟨(R Z612 u92 92),(R Z5068 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1533,Z6510,Z1533,Z1533⟩,⟨(R u49 Z2579 49),(R Z7773 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨(R Z905 u26 26),Z5298,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u107 (R u100 Z1815 100) 107),(R Z6885 u16 16),(R u107 (R u100 Z1815 100) 107),(R u107 (R u100 Z1815 100) 107)⟩,(R u120 Z2878 120),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4076,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z923 90),Z5311,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u100 Z1869 100),(R Z6901 u16 16),(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2893⟩,⟨⟨(R u100 Z182 100),Z4502,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1096,Z5706,Z1096,Z1096⟩,⟨Z2177,(R Z7070 u88 88),Z2177,Z2177⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z379 u16 16),Z4803,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1341 90),Z6138,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R Z7448 u92 92),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3464⟩,⟨⟨(R Z617 u92 92),(R Z5077 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1573,(R (R Z6536 u92 92) u94 94),Z1573,Z1573⟩,⟨(R u113 Z2605 113),(R Z7789 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3741⟩⟩,⟨⟨⟨Z35,(R Z4148 u78 78),Z35,Z35⟩,⟨(R u87 Z980 87),Z5370,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6934 u88 88),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u65 Z239 65),Z4570,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1112,Z5773,Z1112,Z1112⟩,⟨(R u107 Z2227 107),(R Z7180 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z405 u88 88),Z4889,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1398,(R Z6261 u16 16),Z1398,Z1398⟩,⟨Z2476,(R Z7532 u94 94),Z2476,Z2476⟩,Z3521⟩,⟨⟨(R Z694 u16 16),(R Z5132 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1605,Z6618,Z1605,Z1605⟩,(R u120 Z2667 120),Z3797⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4234,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5453,Z1002,Z1002⟩,⟨Z2008,Z6965,Z2008,Z2008⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4700,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1189 87),Z5958,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2249 43),(R (R Z7335 u16 16) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3353⟩,⟨⟨(R u90 Z495 90),Z4942,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1431,Z6358,Z1431,Z1431⟩,⟨(R u113 Z2513 113),(R Z7599 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩,⟨⟨Z775,(R Z5184 u78 78),Z775,Z775⟩,⟨Z1626,(R Z6773 u16 16),Z1626,Z1626⟩,(R (R Z2756 u56 56) u62 62),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4331,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5502,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u38 Z2064 38),(R (R Z6992 u92 92) u94 94),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z348,(R Z4758 u78 78),Z348,Z348⟩,⟨(R (R Z1224 u23 23) u56 56),Z6042,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 Z2313 109),(R Z7411 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3413⟩,⟨⟨(R u107 Z557 107),Z5016,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1503,Z6422,Z1503,Z1503⟩,⟨(R u113 Z2550 113),(R (R Z7658 u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3672⟩,⟨⟨(R Z829 u78 78),Z5257,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R Z6849 u94 94),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,(R u120 Z2819 120),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4096,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,Z5320,Z932,Z932⟩,⟨(R u100 Z1876 100),(R Z6908 u94 94),(R u100 Z1876 100),(R u100 Z1876 100)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u100 Z187 100),Z4514,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1100,Z5714,Z1100,Z1100⟩,⟨Z2203,(R Z7095 u88 88),Z2203,Z2203⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z384,Z4839,Z384,Z384⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z6182,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7456 u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3489⟩,⟨⟨(R u45 Z627 45),(R Z5085 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1579,(R Z6550 u92 92),Z1579,Z1579⟩,(R u113 Z2617 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,Z5379,Z990,Z990⟩,⟨(R u38 Z1953 38),Z6940,(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u38 Z256 38),Z4586,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1127,Z5780,Z1127,Z1127⟩,⟨(R u107 Z2232 107),(R Z7193 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3317⟩,⟨⟨(R u65 Z437 65),Z4897,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1407 u92 92),Z6300,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2486 u128 128),(R Z7536 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3545⟩,⟨⟨Z724,(R Z5141 u78 78),Z724,Z724⟩,⟨(R u87 Z1609 87),Z6713,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u100 Z2674 100),Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4250,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,Z5463,Z1006,Z1006⟩,⟨Z2020,Z6969,Z2020,Z2020⟩,Z3052⟩,⟨⟨Z309,Z4708,Z309,Z309⟩,⟨(R u87 Z1193 87),Z5974,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2271 107),(R (R Z7356 u16 16) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3375⟩,⟨⟨(R Z507 u78 78),Z4955,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1435 u26 26),Z6374,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2521 113),(R Z7603 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3589⟩,⟨⟨Z810,Z5196,Z810,Z810⟩,⟨(R u64 Z1632 64),Z6787,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 Z2773 120),Z3866⟩⟩,⟨⟨⟨Z158,Z4350,Z158,Z158⟩,⟨(R Z1065 u23 23),Z5662,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u120 Z2085 120),(R Z6998 u92 92),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u45 Z3124 45)⟩,⟨⟨Z357,Z4774,Z357,Z357⟩,⟨Z1254,(R Z6056 u88 88),Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z7418,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3432⟩,⟨⟨Z579,Z5042,Z579,Z579⟩,⟨(R Z1515 u94 94),Z6442,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2554 113),(R (R Z7735 u92 92) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5265,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6853 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 (R u87 Z2823 87) 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),Z5326,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u100 Z1883 100),(R (R Z6920 u16 16) u88 88),(R u100 Z1883 100),(R u100 Z1883 100)⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨(R u1 Z200 1),Z4532,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1104,Z5740,Z1104,Z1104⟩,⟨(R u43 Z2210 43),(R (R Z7128 u92 92) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3220 64)⟩,⟨⟨Z392,Z4849,Z392,Z392⟩,⟨Z1361,Z6202,Z1361,Z1361⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7492 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3496⟩,⟨⟨(R u109 Z659 109),(R Z5092 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R Z6570 u94 94),Z1588,Z1588⟩,(R (R Z2651 u36 36) u56 56),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4180 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,Z5409,Z994,Z994⟩,⟨(R u38 Z1962 38),(R Z6947 u88 88),(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u38 Z267 38),Z4664,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5840,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z7229 u88 88) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩,⟨⟨Z466,(R Z4915 u78 78),Z466,Z466⟩,⟨(R Z1411 u92 92),(R Z6316 u94 94),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2494 49),(R Z7571 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3551⟩,⟨⟨(R Z749 u16 16),(R Z5150 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),(R Z6722 u94 94),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2693 49),Z3825⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4294,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5470,Z1018,Z1018⟩,⟨Z2044,(R Z6974 u88 88),Z2044,Z2044⟩,Z3067⟩,⟨⟨Z331,Z4735,Z331,Z331⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5994 u94 94),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2275 107),(R (R Z7365 u16 16) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3385⟩,⟨⟨(R u43 Z522 43),Z4963,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1468,Z6394,Z1468,Z1468⟩,⟨(R u49 Z2526 49),(R (R Z7647 u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3602⟩,⟨⟨Z820,Z5210,Z820,Z820⟩,⟨(R u64 Z1640 64),(R Z6809 u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R (R Z2809 u23 23) u56 56),Z3881⟩⟩,⟨⟨⟨Z172,Z4366,Z172,Z172⟩,⟨(R u87 Z1071 87),Z5671,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u120 Z2095 120),(R Z7004 u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z365,Z4784,Z365,Z365⟩,⟨(R Z1279 u26 26),(R Z6068 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 Z2324 109),(R (R Z7424 u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩,⟨⟨Z596,Z5055,Z596,Z596⟩,⟨Z1521,(R Z6494 u92 92),Z1521,Z1521⟩,⟨(R u113 Z2558 113),(R Z7769 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5274,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1755 u36 36),Z6870,(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R u120 Z2867 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4130 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z969 87),Z5358,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u100 Z1887 100),(R Z6924 u16 16),(R u100 Z1887 100),(R u100 Z1887 100)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u65 Z226 65),Z4544,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z5751,Z1108,Z1108⟩,⟨(R u43 Z2223 43),(R Z7139 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z401,Z4862,Z401,Z401⟩,⟨Z1383,Z6218,Z1383,Z1383⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7507 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3503⟩,⟨⟨(R Z665 u78 78),(R Z5099 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1601,(R Z6586 u94 94),Z1601,Z1601⟩,(R u120 (R u100 Z2660 100) 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5444,Z998,Z998⟩,⟨(R u38 Z1969 38),Z6960,(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z294 u78 78),Z4682,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1185 87),Z5854,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2243 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨(R Z483 u26 26),Z4934,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1421,Z6330,Z1421,Z1421⟩,⟨(R u49 Z2502 49),(R Z7575 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3559⟩,⟨⟨Z764,(R Z5156 u78 78),Z764,Z764⟩,⟨Z1617,(R Z6739 u94 94),Z1617,Z1617⟩,(R u113 Z2720 113),Z3845⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4322,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5494,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2049,(R Z6978 u88 88),Z2049,Z2049⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u87 Z336 87),(R Z4751 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1215,Z6014,Z1215,Z1215⟩,⟨(R u45 Z2299 45),(R Z7399 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3395⟩,⟨⟨(R u107 Z547 107),Z4999,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1473,(R Z6410 u92 92),Z1473,Z1473⟩,⟨(R u49 Z2530 49),(R (R Z7654 u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩,⟨⟨(R Z824 u78 78),Z5219,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),Z6833,(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,(R u120 Z2815 120),Z3892⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4488,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u87 Z1082 87),Z5695,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7022,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z374 u16 16),Z4794,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1286 90),Z6118,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2329,(R Z7430 u88 88),Z2329,Z2329⟩,Z3458⟩,⟨⟨Z613,(R Z5070 u78 78),Z613,Z613⟩,⟨(R Z1540 u26 26),Z6514,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2588 49),(R Z7777 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3721⟩,⟨⟨Z906,Z5300,Z906,Z906⟩,⟨(R u107 (R u100 Z1818 100) 107),(R Z6889 u88 88),(R u107 (R u100 Z1818 100) 107),(R u107 (R u100 Z1818 100) 107)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z4052 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25088 ok25088)
