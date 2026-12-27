import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33503 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 8707628889501600137224) (lf 57349)) (node (lf 88520954929301) (lf 1409091) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 1008889886931681304) (lf 106115691323553) (lf 106115691323553)) (node (lf 1728667) (lf 1008911881727639616) (lf 1728667) (lf 1728667))) (node (node (lf 13745036271621) (lf 3195197) (lf 90170691354660) (lf 13745036271621)) (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 119310502109321) (lf 112157702848540) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 1116994970223247418) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3309923) (lf 1062963868517138488) (lf 918828891648401546)) (node (lf 130303739125901) (lf 86871082516496) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 9150593953745941037086) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 1004380791624548364) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638256168252850316) (lf 1008913528579162128) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1107986125593821334) (lf 810734804546076696) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 105565599039546) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 1044957720505810986) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204359) (lf 3490073) (lf 7674728314962298044424) (lf 1204359)) (node (lf 3959676955) (lf 1474627) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 1409052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810645) (lf 123157382938720) (lf 1810645) (lf 1810645))) (node (node (lf 9731907717) (lf 3342661) (lf 1071953479075741744) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 107214866989114) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893214411) (lf 954857689606422558) (lf 13893214411) (lf 13893214411)) (node (lf 1062977070777794724) (lf 927847083871420480) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 113810124972175) (lf 3260783) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 109960827043856) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 102266662387770) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574823) (lf 122605076414478) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46731190509587) (lf 900827138058944536) (lf 46731190509587) (lf 46731190509587)) (node (lf 8254873643) (lf 100065759117336) (lf 8254873643) (lf 8254873643)) (node (lf 1728663) (lf 12885934144) (lf 1728663) (lf 1728663)) (node (lf 8523833451) (lf 127558314950712) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 7674584201973245181964) (lf 2483200005)) (node (lf 10551960982613777367054) (lf 13422362691) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4899528711) (lf 102266661453852) (lf 4899528711) (lf 4899528711)) (node (lf 15101305041) (lf 900819988549009462) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3490125) (lf 1062963872007028816) (lf 9597722763)) (node (lf 11879637129) (lf 109962102554696) (lf 11879637129) (lf 11879637129)) (node (lf 100344827885064449117683724) (lf 10604232734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1008918474234003532) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 3408249) (lf 26939175837705) (lf 26939175837705)) (node (lf 102816619585683) (lf 6863008529720864587792) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 105564660023360) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 14966587448) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 107214597963804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 173727132631068) (lf 954862087250280472) (lf 173727132631068) (lf 173727132631068)) (node (lf 8120901705) (lf 136353267253326) (lf 8120901705) (lf 8120901705)) (node (lf 2040033) (lf 1071984269629177960) (lf 2040033) (lf 2040033)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 7674638246268285353998) (lf 4764803079)) (node (lf 106113677910169) (lf 16643981379) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259970569) (lf 918836583665713180) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 8265006138411358617658) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 7674728330355460833316) (lf 9887580933094851559428)) (node (lf 1342130965958639626) (lf 6715299469142098378768) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898132676) (lf 819742002056183838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 122606285029384) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 918813496337596432) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728707) (lf 13825900622) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 1004417077119418404) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546515) (lf 13087522846) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405495) (lf 837753102030815256) (lf 106115691405495) (lf 106115691405495)) (node (lf 680011) (lf 927841590876684342) (lf 680011) (lf 680011)) (node (lf 3416479) (lf 855771899257929736) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 90119) (lf 3457297) (lf 7674647250169005228040) (lf 90119)) (node (lf 720660063086346376) (lf 102266124582947) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624206496) (lf 1116976278928293912) (lf 106115624206496) (lf 106115624206496)) (node (lf 9224371956932425629850) (lf 927851486481334344) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9739988966106397196292) (lf 3350935) (lf 936839992696242214) (lf 9739988966106397196292)) (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 116555749425180) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852630117) (lf 7600959383852160712768) (lf 7852630117) (lf 7852630117))) (node (node (lf 17043571204107) (lf 3211625) (lf 7674728344649111994430) (lf 17043571204107)) (node (lf 130303739076749) (lf 11543904272) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 12215222326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329750628) (lf 1004399483322499084) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 3422724115) (lf 107212584484888) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 711652311524687896) (lf 66524816023607) (lf 66524816023607)) (node (lf 778263) (lf 116560715481146) (lf 778263) (lf 778263)) (node (lf 66528440393833) (lf 1004400585250062384) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1335435) (lf 3440925) (lf 936823497069035528) (lf 1335435)) (node (lf 12550627475) (lf 12214362166) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 12214255644) (lf 125908377215173) (lf 125908377215173)) (node (lf 778319) (lf 7379535399074901999670) (lf 778319) (lf 778319))) (node (node (lf 10268844169) (lf 3375433) (lf 114359947362360) (lf 10268844169)) (node (lf 1324114369164140578) (lf 927847087293972544) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 13893197963) (lf 94568604221470) (lf 13893197963) (lf 13893197963)) (node (lf 7449927751) (lf 1008911877164236864) (lf 7449927751) (lf 7449927751))) (node (node (lf 7600770206283894702214) (lf 3441009) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105564995944592) (lf 123154966773776) (lf 105564995944592) (lf 105564995944592)) (node (lf 62127843418185) (lf 12081004656) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503521126143666995278) (lf 1004417075643023374) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10182981046450943836164) (lf 83570400190488) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015911276715) (lf 112160387203096) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023623) (lf 123158724870216) (lf 2023623) (lf 2023623)) (node (lf 2056427) (lf 1004417078864248894) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 8781442889593360089100) (lf 10000343173)) (node (lf 105014166282395) (lf 13826023502) (lf 105014166282395) (lf 105014166282395)) (node (lf 13490512007) (lf 12080513052) (lf 13490512007) (lf 13490512007)) (node (lf 15101272225) (lf 9150503894947532996662) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403045515) (lf 3457359) (lf 1071984265401319528) (lf 10403045515)) (node (lf 15637815461) (lf 112158642372643) (lf 15637815461) (lf 15637815461)) (node (lf 130305886871749) (lf 900818892124389406) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642313) (lf 1008919573745631310) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10035244958226898321416) (lf 3506553) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 7527109330774125920272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 116559776301140) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129722695729) (lf 116012436684880) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080579607) (lf 112163272884252) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 6863008534118911098904) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 136353669906516) (lf 14564368585) (lf 14564368585)) (node (lf 16644833472) (lf 720652915320127496) (lf 16644833472) (lf 16644833472)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 8781505941087655018510) (lf 9597689991)) (node (lf 123708011454623) (lf 1032259) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754491495030974873608) (lf 102263037575196) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876163) (lf 9150485882748046737466) (lf 1876163) (lf 1876163))) (node (node (lf 9887797112474035109892) (lf 3318163) (lf 7674701309857208188966) (lf 9887797112474035109892)) (node (lf 129205167038635) (lf 684626315713904656) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 837756400565698590) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255299691) (lf 74772361183240) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417976457) (lf 878288798419763216) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104703966975552176150) (lf 711652306021744664) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 16644472952) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 1004396186532397094) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 878307491057238046) (lf 12282159239) (lf 12282159239)) (node (lf 864796144299327646) (lf 7822284261949826400280) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 614427) (lf 864793395116638266) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 6567779555349635563528) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391763) (lf 936823494652919816) (lf 548875)) (node (lf 972865490711134344) (lf 123156846370912) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 614467) (lf 837756396002066460) (lf 614467) (lf 614467)) (node (lf 6510321693) (lf 112162266546252) (lf 6510321693) (lf 6510321693))) (node (node (lf 9740205143287027277828) (lf 3473729) (lf 1044928582776586282) (lf 9740205143287027277828)) (node (lf 1315106069256880132) (lf 107214598553654) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443769480) (lf 136347898544156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564517) (lf 900825487046672448) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961593089371192508422) (lf 3178861) (lf 8781587032269226901566) (lf 9961593089371192508422)) (node (lf 1062944631225090188) (lf 1008900884195442704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 13691617356) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 1004410478438940684) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695606) (lf 98967590469656) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038938879508502) (lf 12483280954) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 1004417077924724784) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 8781289767206029213708) (lf 7158066364012550996100)) (node (lf 1946378253) (lf 12482797626) (lf 1946378253) (lf 1946378253)) (node (lf 8412670172896167502018) (lf 13690830876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827023) (lf 837769594705231926) (lf 1827023) (lf 1827023))) (node (node (lf 7379382255801213173892) (lf 3490121) (lf 882809991307231294) (lf 7379382255801213173892)) (node (lf 12282290311) (lf 105564055928896) (lf 12282290311) (lf 12282290311)) (node (lf 42336231399437) (lf 105563719991326) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118569510) (lf 7822347338732888768584) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 927828394254614662) (lf 3539313) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289920813158002606098) (lf 819754097892048912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843418129) (lf 1008906383632629814) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040935654) (lf 950356288330924052) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283283) (lf 89620399243288) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610987) (lf 10201464856) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777753) (lf 116561923440716) (lf 1777753) (lf 1777753)) (node (lf 2056429) (lf 950373883738456132) (lf 2056429) (lf 2056429)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 792721504877281294) (lf 11074183301)) (node (lf 105014032031887) (lf 15033172035) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486430125394151096454) (lf 864791188308672540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876645) (lf 9150539923744552026166) (lf 876645) (lf 876645))) (node (node (lf 13624500363) (lf 3391829) (lf 6567788577942053109796) (lf 13624500363)) (node (lf 127555161342116) (lf 116559172321364) (lf 127555161342116) (lf 127555161342116)) (node (lf 130306155323589) (lf 1008905283181477918) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 1008922873220038740) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389090457605750792) (lf 3277179) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 99517749035156) (lf 7379562399781945344016) (lf 99517749035156) (lf 99517749035156)) (node (lf 8265082710607389065360) (lf 136350985551984) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312605488510795824) (lf 129756533358700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691175955) (lf 123158389325852) (lf 3691175955) (lf 3691175955)) (node (lf 35738356211743) (lf 8264961083723387158552) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711950553) (lf 15033417824) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 639585917635510280) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 792721505279934484) (lf 10134610055)) (node (lf 864779649745617040) (lf 107215270084672) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595147973) (lf 105561572507676) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 9150503897146556252218) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3473761) (lf 936845484885475376) (lf 112711552835723)) (node (lf 1053936882281627786) (lf 837748699420655632) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 7527172388865490616350) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 1004407179635572744) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817677) (lf 9664225296) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505322675) (lf 837753097467166744) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311307415701) (lf 109963377180726) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 950373881725190182) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565935550622) (lf 7600977376260437671960) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810643) (lf 1008908583192756282) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 6272640657369000624136) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 74774575775752) (lf 1204357)) (node (lf 1946378259) (lf 11543756835) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 1008893184392282140) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 1117005969366122574) (lf 15101305045) (lf 15101305045))) (node (node (lf 10268778631) (lf 3195205) (lf 882802294725836848) (lf 10268778631)) (node (lf 12148056197) (lf 954870335869190202) (lf 12148056197) (lf 12148056197)) (node (lf 7181279307) (lf 837764099294576670) (lf 7181279307) (lf 7181279307)) (node (lf 15638241445) (lf 918839884616663104) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3309933) (lf 8781713142954398154832) (lf 87420906365067)) (node (lf 167130062790672) (lf 12080775184) (lf 167130062790672) (lf 167130062790672)) (node (lf 44535523155985) (lf 1409136) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906480301) (lf 122606285078542) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 837753098071392280) (lf 12013756563) (lf 12013756563)) (node (lf 4228341803) (lf 1008900884732313624) (lf 4228341803) (lf 4228341803)) (node (lf 2023641) (lf 116561118134336) (lf 2023641) (lf 2023641)) (node (lf 16712016089) (lf 122607358607408) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 87970325921804) (lf 4630585349)) (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 917532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738600517712) (lf 8265006136212335362102) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5033271307) (lf 3375437) (lf 1071961175657136190) (lf 5033271307)) (node (lf 1035927981061849222) (lf 107215269642304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 116558836432926) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 9150539933640156676168) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3277173) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945179827) (lf 918833289694380048) (lf 133602945179827) (lf 133602945179827)) (node (lf 62128917192721) (lf 1008908582655885370) (lf 62128917192721) (lf 62128917192721)) (node (lf 131407344877774) (lf 122606956314666) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283269) (lf 548892) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998013082) (lf 837768496938434584) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385241) (lf 13691240524) (lf 5973385241) (lf 5973385241)) (node (lf 14093884496544902398014) (lf 1071972723750453328) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1071944681774759950) (lf 1105927)) (node (lf 8191210140627843104910) (lf 917571) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259986953) (lf 100063074762780) (lf 57729259986953) (lf 57729259986953)) (node (lf 843843) (lf 1116992771602710582) (lf 843843) (lf 843843))) (node (node (lf 42333143932939) (lf 3359063) (lf 7674638258362913259556) (lf 42333143932939)) (node (lf 127555161325704) (lf 13087260784) (lf 127555161325704) (lf 127555161325704)) (node (lf 130306960629957) (lf 6863008537417445982238) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 136347898544240) (lf 15638241481) (lf 15638241481))) (node (node (lf 97316511015053) (lf 3408255) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 864770300809052176) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 12483723322) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8255348851) (lf 1004396186398179364) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893331) (lf 94568603475998) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 7822257240352062128152) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711884953) (lf 837769598329110582) (lf 16711884953) (lf 16711884953)) (node (lf 3285391) (lf 7674512142180183867400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 7674638249566820237332) (lf 7305658333200028598407)) (node (lf 1008911880453030032) (lf 13087703152) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 119311039013061) (lf 1117002666804314140) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925283) (lf 8265096210403906191418) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 3162467) (lf 8560226095687728234544) (lf 112711552835717)) (node (lf 97318390292621) (lf 79172353622032) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644899552838074382) (lf 9150503881753393463326) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1004417075240370184) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844690577) (lf 878301992559493136) (lf 114910844690577) (lf 114910844690577)) (node (lf 135802505322663) (lf 83570400133144) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217428) (lf 123157516910646) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798647) (lf 122606955462698) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573028832560988180) (lf 89620801896478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592305) (lf 8265096191712208519192) (lf 4362592305) (lf 4362592305)) (node (lf 2056415) (lf 900825490670551104) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 8707610875103090622472) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 792708304966385672) (lf 90117)) (node (lf 88520954912905) (lf 1597612) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575601) (lf 9150593950447406153752) (lf 12953575601) (lf 12953575601)) (node (lf 2056395) (lf 105565196779584) (lf 2056395) (lf 2056395))) (node (node (lf 40133315338245) (lf 3244349) (lf 855774099891798052) (lf 40133315338245)) (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 1008919572671741980) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 102263038017594) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891447050372) (lf 3342691) (lf 1071971067906097208) (lf 918828891447050372)) (node (lf 97318390243469) (lf 810734804009205776) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 86869875228702) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 1004392886252634124) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252850312) (lf 107212048302096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 6715326495137909162008) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 109963645616186) (lf 729111) (lf 729111)) (node (lf 16577781943) (lf 1062972119015325738) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335431) (lf 3522841) (lf 8560226073697495678984) (lf 1335431)) (node (lf 10671579283) (lf 1597620) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 12081004572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1810637) (lf 136351522422896) (lf 1810637) (lf 1810637))) (node (node (lf 110510650499205) (lf 3162439) (lf 855781796473192498) (lf 110510650499205)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1008900885134966814) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 927847084810944576) (lf 1892455) (lf 1892455))) (node (node (lf 113810124955787) (lf 3285391) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 112159850332176) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 105565197271104) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574799) (lf 1004407180038225934) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190542357) (lf 918841536568459288) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 102264782405656) (lf 34638576050203) (lf 34638576050203)) (node (lf 1827015) (lf 112163608428616) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 130856849883192) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 7674593209172499939340) (lf 4630683653)) (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 109963242962972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 9150485880549023481910) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403029131) (lf 3539277) (lf 1071971071261786192) (lf 10403029131)) (node (lf 15637815463) (lf 109964250038344) (lf 15637815463) (lf 15637815463)) (node (lf 100344827939109294114947084) (lf 819754098831573022) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1117004865827897420) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213631667) (lf 7084369458605781860368) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 109962706419784) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 122608298491966) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813060) (lf 107214866432028) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 21206925370) (lf 98966247964696) (lf 21206925370) (lf 21206925370)) (node (lf 5973286937) (lf 13825458254) (lf 5973286937) (lf 5973286937)) (node (lf 2040001) (lf 127558315049064) (lf 2040001) (lf 2040001)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 8781442890692871716878) (lf 2617368583)) (node (lf 123705863954585) (lf 16644595832) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874249) (lf 1008908577555300380) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 864793390553235514) (lf 1892581) (lf 1892581))) (node (node (lf 81000833945388945089052676) (lf 3440987) (lf 8707800041680603316260) (lf 81000833945388945089052676)) (node (lf 10994736881380117200906) (lf 6862873421732043227152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8117504253868195217548) (lf 7822257243650597011486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255283307) (lf 1004392885984198664) (lf 8255283307) (lf 8255283307))) (node (node (lf 97317584773263) (lf 13087260707) (lf 97317584773263) (lf 97317584773263)) (node (lf 93694038668630720082395158) (lf 8265069165716397735952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 14228553812) (lf 1990867) (lf 1990867)) (node (lf 16846315699) (lf 1044957720103157796) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 98966986539038) (lf 12282159251) (lf 12282159251)) (node (lf 106115691405471) (lf 7379562404179991855128) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 954863188640956470) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 936836692550746120) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 3490065) (lf 8707664918298619166728) (lf 155655)) (node (lf 7969714099905612644488) (lf 109962706092067) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1597507) (lf 10603446300) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 109963243290696) (lf 1810525) (lf 1810525))) (node (node (lf 9740205138888510980100) (lf 3375425) (lf 801734202898137130) (lf 9740205138888510980100)) (node (lf 160531180961796) (lf 107214598438966) (lf 160531180961796) (lf 160531180961796)) (node (lf 7969930299079227113608) (lf 123152819290140) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693637) (lf 7822320312737077985344) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204103) (lf 3228009) (lf 8560172060188781084734) (lf 17043571204103)) (node (lf 792728653582860428) (lf 98967590404112) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125297806) (lf 12483657786) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429734148749317144652) (lf 122604942196748) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 3422740499) (lf 878288798956634136) (lf 3422740499) (lf 3422740499)) (node (lf 66524279136281) (lf 9150296712871999160344) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 123157785346106) (lf 974919) (lf 974919)) (node (lf 66528440393785) (lf 122607358115888) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1597579) (lf 3473693) (lf 720654015100207116) (lf 1597579)) (node (lf 12550627467) (lf 13087719478) (lf 12550627467) (lf 12550627467)) (node (lf 117111478853765) (lf 12482723868) (lf 117111478853765) (lf 117111478853765)) (node (lf 1040479) (lf 7527109351664846848054) (lf 1040479) (lf 1040479))) (node (node (lf 110511187435657) (lf 3408201) (lf 127554087092280) (lf 110511187435657)) (node (lf 1324114368157466630) (lf 954870336271843392) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634004080183119200394) (lf 12080889886) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927719) (lf 1008911878103760960) (lf 7449927719) (lf 7449927719))) (node (node (lf 927820697673220230) (lf 3457393) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1466419) (lf 9664593936) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 136351522848888) (lf 44535388905489) (lf 44535388905489)) (node (lf 13503584177088541573198) (lf 1044957718626762766) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10182981046451145187332) (lf 89620399128600) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015911276699) (lf 113259898847256) (lf 105015911276699) (lf 105015911276699)) (node (lf 1630359) (lf 13422690376) (lf 1630359) (lf 1630359)) (node (lf 2056379) (lf 1044957721847988286) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13221568645) (lf 3260711) (lf 936825693676175372) (lf 13221568645)) (node (lf 88521357582479) (lf 14228676692) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503843527) (lf 136351522422812) (lf 15503843527) (lf 15503843527)) (node (lf 15101206689) (lf 918834387998048310) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476787339) (lf 3490127) (lf 127554087190632) (lf 11476787339)) (node (lf 15637717129) (lf 112163273293900) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 918833290633904158) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282196226605860044900) (lf 1117005965742243918) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061900174174208146) (lf 7600896307069098344464) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 123156845953120) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722499121) (lf 122609506451536) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1677910023) (lf 116559171977244) (lf 1677910023) (lf 1677910023)) (node (lf 35738356244535) (lf 7527091320773662916632) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 14228111444) (lf 16711885013) (lf 16711885013)) (node (lf 3162371) (lf 630578718380752904) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 7674728318260832927758) (lf 10134560903)) (node (lf 106113677861009) (lf 1597566) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877768) (lf 927847081589604380) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 900822188511789114) (lf 1876131) (lf 1876131))) (node (node (lf 9887797112474236461060) (lf 3375457) (lf 8707664936990316838954) (lf 9887797112474236461060)) (node (lf 129204227498123) (lf 684626316653428752) (lf 129204227498123) (lf 129204227498123)) (node (lf 1695823) (lf 7527136360068471586846) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 116007603994632) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316510998665) (lf 94567663951888) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 10200776728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 1474686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1675405039932162148) (lf 1004399485067329574) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 6715326495144419672198) (lf 900827138461597726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565935583414) (lf 864774698855563288) (lf 105565935583414) (lf 105565935583414)) (node (lf 1007643) (lf 900822192135667770) (lf 1007643) (lf 1007643)) (node (lf 3383707) (lf 738665109437841416) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424531) (lf 1044909887320424456) (lf 77978150488493595035746308)) (node (lf 972865490711117960) (lf 11543642147) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1614019) (lf 900806791724777500) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1117004869854494796) (lf 6241820749) (lf 6241820749))) (node (node (lf 84122371432583) (lf 3506497) (lf 801737501433020464) (lf 84122371432583)) (node (lf 12148121765) (lf 900827140340645946) (lf 12148121765) (lf 12148121765)) (node (lf 8560262142083443753096) (lf 11544018974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 7600977398250670227520) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961593097067841052682) (lf 3195245) (lf 8707800059272789360708) (lf 9961593097067841052682)) (node (lf 1062946280693858444) (lf 94567664582672) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523156041) (lf 13825835086) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726061) (lf 1004417075508805644) (lf 15906726061) (lf 15906726061))) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058732695576) (lf 819749700382408728) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1777875) (lf 109964048269376) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466033208) (lf 1044957720908464176) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1089541) (lf 3473695) (lf 720657313635139596) (lf 1089541)) (node (lf 1946329101) (lf 13087752250) (lf 1946329101) (lf 1946329101)) (node (lf 7822338331541218279556) (lf 13825064988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826975) (lf 7527136373262611120182) (lf 1826975) (lf 1826975))) (node (node (lf 1138699) (lf 3244363) (lf 936853186835775550) (lf 1138699)) (node (lf 15503646887) (lf 107215269527616) (lf 15503646887) (lf 15503646887)) (node (lf 59928551710733) (lf 109961766567966) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927463) (lf 8265069196502723313736) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 11289920815357025861650) (lf 837768496401563664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192777) (lf 100067101769782) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407344877774) (lf 1004399483859370004) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 99516071190661) (lf 107212585287704) (lf 99516071190661) (lf 99516071190661)) (node (lf 855786745484361882) (lf 136349643374616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 123158993305676) (lf 6510288981) (lf 6510288981)) (node (lf 1941725) (lf 122608700784708) (lf 1941725) (lf 1941725)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 855771899660582926) (lf 13221666949)) (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 918834384642424860) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 954863185017077814) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 6567806592340562624548) (lf 7453250302387237781643)) (node (lf 1044931881714614408) (lf 116561319805012) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 114912724033677) (lf 98966650617886) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 1117009263874408532) (lf 16712016103) (lf 16712016103))) (node (node (lf 10035389090457605734408) (lf 3416479) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148162724) (lf 7527136352371890192400) (lf 12148162724) (lf 12148162724)) (node (lf 941365585509941392) (lf 11543756912) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13577312605488242360368) (lf 129757338665068) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2080563207) (lf 13087146012) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956087) (lf 819738703521300504) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272217) (lf 16643981424) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 7674485120582419595272) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 87970862792724) (lf 11208351879)) (node (lf 1008894837821472912) (lf 109964250480712) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 918844280247222300) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 918836587021303866) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743109) (lf 3490145) (lf 1044931877552980016) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 900799095143366672) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 7600959365160463040542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 936823494854443016) (lf 16846266603) (lf 16846266603))) (node (node (lf 114910844559501) (lf 13087408144) (lf 114910844559501) (lf 114910844559501)) (node (lf 100617327796375) (lf 918817891967795224) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 112162400469046) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 1004417077253636134) (lf 8523817079) (lf 8523817079))) (node (node (lf 48932092846101) (lf 1008895937332641822) (lf 48932092846101) (lf 48932092846101)) (node (lf 105015844192414) (lf 8265060162915189489688) (lf 105015844192414) (lf 105015844192414)) (node (lf 1810635) (lf 102266661896250) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 6567788562548890320904) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 7231979435594699227144) (lf 1335429)) (node (lf 1946378251) (lf 13087637630) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 86868935032860) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 1008922876843917396) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187370119) (lf 3227973) (lf 936845490254381104) (lf 110511187370119)) (node (lf 15369412773) (lf 1008908582051905594) (lf 15369412773) (lf 15369412773)) (node (lf 5167996939) (lf 900814494077878302) (lf 5167996939) (lf 5167996939)) (node (lf 15906676933) (lf 918839885556187200) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431691) (lf 3342701) (lf 1071971068308996176) (lf 113809185431691)) (node (lf 167133284139057) (lf 100065222246416) (lf 167133284139057) (lf 167133284139057)) (node (lf 53331750412361) (lf 16644407416) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 1004392886386851854) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 878304192119652376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8254906427) (lf 94568201453592) (lf 8254906427) (lf 8254906427)) (node (lf 1777815) (lf 123158187999296) (lf 1777815) (lf 1777815)) (node (lf 136905708339416) (lf 1071979318806954034) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 855771899526365196) (lf 1409392645)) (node (lf 10551960965571011592206) (lf 13087801408) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 16643981340) (lf 1630279) (lf 1630279)) (node (lf 1585320401457348696) (lf 864791191529979958) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 2885804043) (lf 3391821) (lf 104464343007294) (lf 2885804043)) (node (lf 11879637157) (lf 918844288233209928) (lf 11879637157) (lf 11879637157)) (node (lf 59929625468941) (lf 123155906297886) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577847527) (lf 1117002666804641864) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3342709) (lf 26939175854089) (lf 26939175854089)) (node (lf 102816485367955) (lf 927840488949137424) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 102266125025338) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 116010289201200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 810731505810817156) (lf 1597468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126002723126591642) (lf 864790094702706712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288969) (lf 116562057658446) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544365527102) (lf 1071979320820219984) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 7674584203072756809742) (lf 1006706695)) (node (lf 8191210140627843072142) (lf 1597552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874309) (lf 1116992771199516700) (lf 57729796874309) (lf 57729796874309)) (node (lf 843811) (lf 7527136375461634375738) (lf 843811) (lf 843811))) (node (node (lf 15944059559941) (lf 3424599) (lf 8707664933691781955620) (lf 15944059559941)) (node (lf 1400875) (lf 684626310076760080) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 7527091324072197799966) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712016073) (lf 1004380791356112904) (lf 16712016073) (lf 16712016073))) (node (node (lf 114908697059469) (lf 3441023) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772796967) (lf 864770301748576272) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 12886376512) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1004399484933111844) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 10603487262) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 8264979098121896673304) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 864791196093382710) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 8781316786604770230280) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3359035) (lf 855765297222058004) (lf 1122313)) (node (lf 303139) (lf 12080627747) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 927853678659469340) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990851) (lf 954865384040333370) (lf 1990851) (lf 1990851))) (node (node (lf 774698310208405636) (lf 3195235) (lf 936845487301591088) (lf 774698310208405636)) (node (lf 130304007577771) (lf 1116971880478375952) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858300559) (lf 918821193858514974) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1062972116733624328) (lf 16040943819) (lf 16040943819))) (node (node (lf 6493974569610265067656) (lf 878304191582781456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 855784546461073558) (lf 83571339657240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 972894631594852500) (lf 12214730806) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130803) (lf 1004407181917274154) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252196339615170568) (lf 107212987940894) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356228145) (lf 954846691403137048) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826971) (lf 918839889180065856) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 6567806576947399835656) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 7674638242969750470664) (lf 155653)) (node (lf 119307817394325) (lf 12081004579) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 1116976278525575192) (lf 12953575585) (lf 12953575585)) (node (lf 1663131) (lf 1116998272784728128) (lf 1663131) (lf 1663131))) (node (node (lf 40133852209157) (lf 3277117) (lf 936838893184614436) (lf 40133852209157)) (node (lf 1368227) (lf 918841538581725238) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 113257214492700) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1116994970625966138) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891648401540) (lf 3457383) (lf 114356994572344) (lf 918828891648401540)) (node (lf 130304007577765) (lf 9150296708473952649232) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532684431) (lf 1116979577463177246) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722712141) (lf 1004393985764278284) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7674638256168252833928) (lf 107212048416784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 6862900447727854010392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 112162668904506) (lf 680007) (lf 680007)) (node (lf 1117028513516142774) (lf 1071979318270083114) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 1597575) (lf 3375389) (lf 8707800026287440527368) (lf 1597575)) (node (lf 10671579275) (lf 12214255651) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 123156845821980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 12080627824) (lf 1826911) (lf 1826911))) (node (node (lf 10268778629) (lf 3227975) (lf 936846589766008882) (lf 10268778629)) (node (lf 56628540137479) (lf 900827140743299136) (lf 56628540137479) (lf 56628540137479)) (node (lf 13758980235) (lf 94568604106782) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 954868681635692608) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955783) (lf 3375473) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 113259361976336) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843434513) (lf 112162267037772) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438291535) (lf 1004410478573158414) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190509573) (lf 954870333587488792) (lf 46731190509573) (lf 46731190509573)) (node (lf 67624193450027) (lf 105563317338136) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023647) (lf 113263120072776) (lf 2023647) (lf 2023647)) (node (lf 13946306040905086091322) (lf 14966227000) (lf 13946306040905086091322) (lf 13946306040905086091322)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 792710503989641228) (lf 4630814725)) (node (lf 88521357615255) (lf 13690830883) (lf 88521357615255) (lf 88521357615255)) (node (lf 13893181639) (lf 112162266251292) (lf 13893181639) (lf 13893181639)) (node (lf 15101304993) (lf 900819989488533558) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476770955) (lf 3359055) (lf 114359947657296) (lf 11476770955)) (node (lf 15637733513) (lf 954875284275494988) (lf 15637733513) (lf 15637733513)) (node (lf 100344827939107644646129676) (lf 837768497341087774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1117004866230616140) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 3449251) (lf 44533509398541) (lf 44533509398541)) (node (lf 6863008549520194945170) (lf 8264961079325340647440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573265) (lf 1008922876307046484) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 116011631378500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 107215269134364) (lf 1237015) (lf 1237015)) (node (lf 21206876188) (lf 1116991673835913240) (lf 21206876188) (lf 21206876188)) (node (lf 8120901657) (lf 123159530176596) (lf 8120901657) (lf 8120901657)) (node (lf 1843393) (lf 1071986468652433516) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2617434119) (lf 3195187) (lf 936826793187803150) (lf 2617434119)) (node (lf 106113677910161) (lf 1032227) (lf 106113677910161) (lf 106113677910161)) (node (lf 99135754527527676485877828) (lf 102262098051100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 7822320309438543102010) (lf 1925349) (lf 1925349))) (node (node (lf 9887797105876965343236) (lf 3473755) (lf 6567806593440074252326) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 7526956208386795044880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132620) (lf 8264979101420431556638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 1004396184519131144) (lf 7315742795) (lf 7315742795))) (node (node (lf 114909770817679) (lf 878285499884830736) (lf 114909770817679) (lf 114909770817679)) (node (lf 93696104730989123407855654) (lf 927820695592353808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 15033860192) (lf 1728659) (lf 1728659)) (node (lf 1126035163082014898) (lf 1062972118612672548) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10671546503) (lf 819744752982736926) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 7527136356769936703512) (lf 106115691372703) (lf 106115691372703)) (node (lf 679963) (lf 1116992775226589238) (lf 679963) (lf 679963)) (node (lf 3482023) (lf 1044923083607834632) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3522833) (lf 855758700152291336) (lf 155659)) (node (lf 972865490711134356) (lf 112161729380387) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 565315) (lf 98966649946140) (lf 565315) (lf 565315)) (node (lf 6510321749) (lf 1117002670831239240) (lf 6510321749) (lf 6510321749))) (node (node (lf 9740205143286557491204) (lf 3408193) (lf 855777398426681386) (lf 9740205143286557491204)) (node (lf 160535408844834) (lf 100064014286883) (lf 160535408844834) (lf 160535408844834)) (node (lf 8560226109437932765320) (lf 136347495825436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693605) (lf 8265042170506912530496) (lf 7315693605) (lf 7315693605))) (node (node (lf 43432789811215) (lf 3260777) (lf 8560226103384309628990) (lf 43432789811215)) (node (lf 1062946280693907620) (lf 819749699845537808) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125265038) (lf 12886310976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639370194860933196) (lf 950363984375562252) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3422773267) (lf 10200834072) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 711652312464211992) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 12483166266) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 1004407182319927344) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1335443) (lf 3359007) (lf 639588116658765836) (lf 1335443)) (node (lf 837756402512576650) (lf 12482723875) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377247941) (lf 12885426204) (lf 125908377247941) (lf 125908377247941)) (node (lf 778271) (lf 8264979114614571089974) (lf 778271) (lf 778271))) (node (node (lf 13490069641) (lf 3424585) (lf 129753110380600) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 1008911880586788928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679437) (lf 100066161770526) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 105561572900928) (lf 7986798631) (lf 7986798631))) (node (node (lf 927828394321764490) (lf 3482023) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289668611578869858322) (lf 136349106503696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192781) (lf 12081004670) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584176538450182222) (lf 1062972117136277518) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 99516071190675) (lf 83570400452632) (lf 99516071190675) (lf 99516071190675)) (node (lf 138001528610995) (lf 116558433779736) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023575) (lf 13422805064) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 1071979319612260414) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 7674728317161321299980) (lf 10000375941)) (node (lf 105014166282391) (lf 15033172003) (lf 105014166282391) (lf 105014166282391)) (node (lf 13893165191) (lf 12080627740) (lf 13893165191) (lf 13893165191)) (node (lf 8302034753247350751392) (lf 9150512902146787754038) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624270987) (lf 3539279) (lf 1071986464424575084) (lf 13624270987)) (node (lf 15637815433) (lf 1008922877850550356) (lf 15637815433) (lf 15637815433)) (node (lf 130305886871693) (lf 927840489888661534) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 1008922872280514644) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 82209907429028706310520840) (lf 3187075) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8929061901273685835922) (lf 8264979093723850162192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085524113) (lf 1117015864433901664) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 127554087092307) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 116561319460892) (lf 3691192343) (lf 3691192343)) (node (lf 35738356244511) (lf 7600878297068635340824) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368537) (lf 15033303136) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 7674476113383164837896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 8560226076996030562318) (lf 11208302727)) (node (lf 123705863905425) (lf 102266662314042) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485861384) (lf 954868679756480540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 8265060181606887161914) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3408225) (lf 936842186350592042) (lf 95117487743115)) (node (lf 837764100167843978) (lf 711647907975233552) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028331806735) (lf 7822284265248361283614) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960491) (lf 74773166489608) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697043081) (lf 9663963152) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642841255) (lf 98966247276568) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 102266795671606) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675403390463279188) (lf 122606687027238) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1253401) (lf 918821190502735902) (lf 1253401) (lf 1253401)) (node (lf 864796144299327646) (lf 864774699795087384) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 104576584825608356753915930) (lf 918836590645182522) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 7674584199774221926408) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1062924286098341896) (lf 1106053)) (node (lf 1269787) (lf 11543642179) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 918821190502694940) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 112162266660940) (lf 6241820701) (lf 6241820701))) (node (node (lf 9731907719) (lf 3522881) (lf 96767761121328) (lf 9731907719)) (node (lf 11611185285) (lf 918836583665713187) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 98967590518814) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 7822338327135587500096) (lf 15906709733) (lf 15906709733))) (node (node (lf 9961593097067841052678) (lf 3244397) (lf 8781587035567761784900) (lf 9961593097067841052678)) (node (lf 1450033) (lf 1116987275252531216) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 14228488276) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 1071979316256817164) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 837764098891923480) (lf 1531963) (lf 1531963)) (node (lf 1827033) (lf 112163071557696) (lf 1827033) (lf 1827033)) (node (lf 13872496543862660726840) (lf 1062972119417978928) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 872488965) (lf 3490079) (lf 7674512144379207122956) (lf 872488965)) (node (lf 6241361933) (lf 12885426211) (lf 6241361933) (lf 6241361933)) (node (lf 8412634141899923931268) (lf 14227767324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 7600923349557583544374) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3293515) (lf 1044939577892864062) (lf 1006739467)) (node (lf 15503515783) (lf 1116998271643877440) (lf 15503515783) (lf 15503515783)) (node (lf 44535388872717) (lf 112160789856286) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 927851481917931592) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619602099) (lf 864790094165835792) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750363153) (lf 1116992774689718326) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040935630) (lf 1044957719029415956) (lf 16040935630) (lf 16040935630))) (node (node (lf 117108257235077) (lf 107212987154460) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998078634) (lf 10201579544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 13691125836) (lf 5973385289) (lf 5973385289)) (node (lf 16779149532) (lf 1062972121565462608) (lf 16779149532) (lf 16779149532)))) (node (node (node (lf 13221798021) (lf 3260715) (lf 936836692953399310) (lf 13221798021)) (node (lf 8191075032088930599054) (lf 917539) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729259987013) (lf 927841584031383580) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 9150593966940080570422) (lf 876647) (lf 876647))) (node (node (lf 1155085) (lf 3473749) (lf 7674611236765148987428) (lf 1155085)) (node (lf 127554490237064) (lf 123158389456992) (lf 127554490237064) (lf 127554490237064)) (node (lf 121510062301325) (lf 1116991674238566430) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 116556689178708) (lf 15638257865) (lf 15638257865))) (node (node (lf 79724190736521) (lf 3359103) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148162708) (lf 7600923328666862616592) (lf 12148162708) (lf 12148162708)) (node (lf 1008921229322190992) (lf 136350985601144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 130856850292846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3691241495) (lf 136350381572124) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 7379535382582227583000) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711885001) (lf 1032304) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 720657313366704136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 936836693356052500) (lf 13355835527)) (node (lf 1008911880453079192) (lf 123157383241824) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035271) (lf 927851479636181020) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 9150512904345811009594) (lf 1990891) (lf 1990891))) (node (node (lf 112709673787525) (lf 3514795) (lf 1062946276330897456) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 918813493921284112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 900806795349000222) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 950373879711924232) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773257) (lf 98966986424336) (lf 97317584773257) (lf 97317584773257)) (node (lf 135801968418983) (lf 927825091356753944) (lf 135801968418983) (lf 135801968418983)) (node (lf 990910679573217476) (lf 113261912113206) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147447) (lf 1071979318001647654) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581121) (lf 918817894384107544) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 1116994974249844794) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 747672308692598792) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 7674701293364533772296) (lf 1597573)) (node (lf 3959660571) (lf 1474595) (lf 3959660571) (lf 3959660571)) (node (lf 46734412128261) (lf 1116979577059786780) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843421) (lf 116560313057364) (lf 1843421) (lf 1843421))) (node (node (lf 13490004103) (lf 3260741) (lf 1044931881311469616) (lf 13490004103)) (node (lf 99517413499013) (lf 1008913531397734458) (lf 99517413499013) (lf 99517413499013)) (node (lf 7181295691) (lf 918828892587393054) (lf 7181295691) (lf 7181295691)) (node (lf 15906676901) (lf 7822347334334842257472) (lf 15906676901) (lf 15906676901))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 167133284016144) (lf 102264245534736) (lf 167133284016144) (lf 167133284016144)) (node (lf 62127843434569) (lf 1409150) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 1004393985898496014) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 878307490654584856) (lf 1220629) (lf 1220629)) (node (lf 3959840811) (lf 94568201568280) (lf 3959840811) (lf 3959840811)) (node (lf 1728711) (lf 12885819456) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 122608297689144) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 936836692819181580) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 13422362659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 1032220) (lf 5302198343) (lf 5302198343)) (node (lf 1585320401457348688) (lf 864791192469504054) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 2885902347) (lf 3440973) (lf 936856485370658884) (lf 2885902347)) (node (lf 11208532105) (lf 954873085252239432) (lf 11208532105) (lf 11208532105)) (node (lf 100344827939109294114947140) (lf 10604118046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8265069198701746569292) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 133603213615283) (lf 98965711093776) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573325) (lf 1116994973712973882) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946257) (lf 122607358967856) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 13087703068) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 918833290231250968) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120967257) (lf 123159127523406) (lf 8120967257) (lf 8120967257)) (node (lf 14093884494345342271550) (lf 1062977070374420584) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 7674593210272011567118) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 16643981347) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 100064014286876) (lf 44535120437257) (lf 44535120437257)) (node (lf 942187) (lf 7600923351756606799930) (lf 942187) (lf 942187))) (node (node (lf 42333143965709) (lf 3490135) (lf 936838887815708708) (lf 42333143965709)) (node (lf 1342104577679573002) (lf 83572547584016) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 130305886822541) (lf 7822239229252087496734) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129425608) (lf 1004384089891045384) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 88520417992841) (lf 3473791) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638441930791) (lf 7600977371862391160848) (lf 34638441930791) (lf 34638441930791)) (node (lf 679955) (lf 13423247432) (lf 679955) (lf 679955)) (node (lf 7986896947) (lf 122606552809508) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268893319) (lf 10940039198) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 837753101091291160) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 900819993112412214) (lf 1007709) (lf 1007709)) (node (lf 3326211) (lf 792721504474628104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3391803) (lf 8560226080294565445652) (lf 13745036271623)) (node (lf 319523) (lf 12080930942) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 954875276826345500) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990819) (lf 1008908578629353530) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3228003) (lf 936856480001851448) (lf 918813498284261508)) (node (lf 95119232770189) (lf 79173293146128) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 927828393113272350) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 1071979315988381704) (lf 16040943787) (lf 16040943787))) (node (node (lf 7674566190327676371080) (lf 878307490117713936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220161190) (lf 774706007527112728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 990909030104334484) (lf 136351656640566) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130791) (lf 1004410480452206634) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988168) (lf 1409059) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543153) (lf 9150539907251877609496) (lf 4362543153) (lf 4362543153)) (node (lf 1728715) (lf 927847088434823232) (lf 1728715) (lf 1728715)) (node (lf 3293453) (lf 765686707202113544) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3408145) (lf 801715504221143048) (lf 286725)) (node (lf 119307280490633) (lf 100067101294627) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953460897) (lf 83571340345368) (lf 12953460897) (lf 12953460897)) (node (lf 2056347) (lf 105565196894272) (lf 2056347) (lf 2056347))) (node (node (lf 40133852274697) (lf 3162431) (lf 792724804620124198) (lf 40133852274697)) (node (lf 1400995) (lf 954870335600754742) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 113258154016796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 7527172407557188288576) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3178857) (lf 1062977062656868408) (lf 1171471)) (node (lf 130304007577741) (lf 711647914417700880) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1474732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 1004396184787566604) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1204243) (lf 89620398440472) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 7084261376612771282968) (lf 35737953558553) (lf 35737953558553)) (node (lf 679959) (lf 113262180548666) (lf 679959) (lf 679959)) (node (lf 2039929) (lf 122606955954218) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204363) (lf 3391773) (lf 8781587002582412951560) (lf 1204363)) (node (lf 12550660251) (lf 12215148598) (lf 12550660251) (lf 12550660251)) (node (lf 125907840344261) (lf 1474588) (lf 125907840344261) (lf 125907840344261)) (node (lf 794719) (lf 136351522472056) (lf 794719) (lf 794719))) (node (node (lf 13490004101) (lf 3342663) (lf 104464342564920) (lf 13490004101)) (node (lf 1324087979878400006) (lf 918841539252813888) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15772278987) (lf 1116987276192055326) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 954868682575216704) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 3408241) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953460881) (lf 116557896908816) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 123157383315552) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573222) (lf 936826793389326350) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10182728842672787832836) (lf 1008895936929988632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124557991190806554) (lf 109961363914776) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826967) (lf 116561655005256) (lf 1826967) (lf 1826967)) (node (lf 2056435) (lf 936853181668393022) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 7674638245168773726220) (lf 9463472261)) (node (lf 88521357615247) (lf 13691805772) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503794375) (lf 113261777895452) (lf 15503794375) (lf 15503794375)) (node (lf 15101272273) (lf 8265060179407863906358) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3440975) (lf 1062977066146562152) (lf 13624254603)) (node (lf 11879620745) (lf 112163273179212) (lf 11879620745) (lf 11879620745)) (node (lf 100344827939109294114897932) (lf 864790095105359902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 954876378217087054) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273753084066) (lf 819734305474789392) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709085556937) (lf 116559776186452) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722695761) (lf 122608701145156) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910035) (lf 109964249595932) (lf 1677910035) (lf 1677910035)) (node (lf 21206925340) (lf 98966248079384) (lf 21206925340) (lf 21206925340)) (node (lf 15101272277) (lf 14227996756) (lf 15101272277) (lf 15101272277)) (node (lf 16711950529) (lf 129757338304620) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 7674701296663068655630) (lf 4765048839)) (node (lf 123705863954577) (lf 1335422) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135164195684672269221896) (lf 1116994970222805020) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 8265042167208377647162) (lf 1990885) (lf 1990885))) (node (node (lf 9887797112474236461066) (lf 3490139) (lf 936839987327336486) (lf 9887797112474236461066)) (node (lf 102815948431499) (lf 8264825971336519286800) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 9150422816960100646942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 1004399483054063624) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559503) (lf 107212047613968) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 1008885488885170192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1474672) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 1071979317867429924) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 878301993499017246) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 7600923333064909127704) (lf 105015911309471) (lf 105015911309471)) (node (lf 1007691) (lf 100067638755382) (lf 1007691) (lf 1007691)) (node (lf 3514795) (lf 6125057697579801018376) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3358995) (lf 882780298319167496) (lf 286731)) (node (lf 972861642219094152) (lf 113261241024547) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 819741997224149020) (lf 581699) (lf 581699)) (node (lf 6510321741) (lf 109963243405384) (lf 6510321741) (lf 6510321741))) (node (node (lf 9740205143287027277830) (lf 3440961) (lf 936842191719497770) (lf 9740205143287027277830)) (node (lf 1315106069256880132) (lf 100064014393398) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262138234951729288) (lf 8456634396) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852564549) (lf 900825486107148352) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789794823) (lf 3342697) (lf 8707800055974254477374) (lf 43432789794823)) (node (lf 1062946280693907596) (lf 837764098355052560) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092016033906830) (lf 13423181896) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639371844329701452) (lf 1004407179904008204) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 82814444134824463330082835) (lf 10939990040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405158271937331224) (lf 11543969816) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 974871) (lf 136351925076026) (lf 974871) (lf 974871)) (node (lf 66528305946681) (lf 950373882396278832) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1597587) (lf 3408159) (lf 7674485122781442850828) (lf 1597587)) (node (lf 1946378261) (lf 12483584058) (lf 1946378261) (lf 1946378261)) (node (lf 117111747289221) (lf 13422362652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843423) (lf 9150422830154240180278) (lf 1843423) (lf 1843423))) (node (node (lf 13490135177) (lf 3457353) (lf 130852622024760) (lf 13490135177)) (node (lf 10847144912192639614982) (lf 1008913531800387648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928551710789) (lf 102265185058846) (lf 59928551710789) (lf 59928551710789)) (node (lf 6912794663) (lf 918844282663174216) (lf 6912794663) (lf 6912794663))) (node (node (lf 927828394321764486) (lf 3506545) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289920815357227327522) (lf 9664708624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750395921) (lf 837769597792239670) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407344877774) (lf 1071979316391034894) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108257235091) (lf 107212585173016) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 123155503644696) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002143725928598) (lf 113263388508236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 122608298131518) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 8781587004781436207116) (lf 13221601413)) (node (lf 105014166282383) (lf 15033720928) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503777927) (lf 837769590141796380) (lf 15503777927) (lf 15503777927)) (node (lf 843877) (lf 927841587252805686) (lf 843877) (lf 843877))) (node (node (lf 11476885643) (lf 3375445) (lf 6272640672762163413028) (lf 11476885643)) (node (lf 96768164659336) (lf 116561319690324) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510062301381) (lf 954862087652933662) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282196222757368004680) (lf 9150593983432754987092) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 99517816152213) (lf 837748703044780048) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322191048) (lf 123156846067808) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577312605488510992464) (lf 127558315409512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563219) (lf 123156241842204) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956091) (lf 7822239225953552613400) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272265) (lf 136354475212896) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 720654014831771656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 8781587005880947834894) (lf 13355786375)) (node (lf 123708011454617) (lf 105565197197376) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455614661) (lf 105560632983580) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 918836586081779770) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3440993) (lf 855780690384846896) (lf 112709673787531)) (node (lf 1053944578930204834) (lf 9663905808) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028197523471) (lf 8265006123018195828766) (lf 61028197523471) (lf 61028197523471)) (node (lf 7181262891) (lf 122604673761288) (lf 7181262891) (lf 7181262891))) (node (node (lf 97317584773261) (lf 10939924496) (lf 97317584773261) (lf 97317584773261)) (node (lf 105015642841239) (lf 819738698689249304) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 105565330604086) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932047444) (lf 1004410480183771174) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 31337759301641) (lf 918841536971112478) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565935583390) (lf 900803495874592792) (lf 105565935583390) (lf 105565935583390)) (node (lf 1827037) (lf 927843789899939898) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 8707601867903835865096) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1071931485487300616) (lf 1138821)) (node (lf 2080612379) (lf 136350985551907) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 954849988058529820) (lf 1663171) (lf 1663171)) (node (lf 6241755165) (lf 113261778174030) (lf 6241755165) (lf 6241755165))) (node (node (lf 110510650499207) (lf 3547567) (lf 855780696961564720) (lf 110510650499207)) (node (lf 15369347237) (lf 918841538850160698) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 819749700785061918) (lf 5302231115) (lf 5302231115)) (node (lf 15638241477) (lf 8265060184905422045248) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961593097067773902854) (lf 3260781) (lf 8781695128555888640080) (lf 9961593097067773902854)) (node (lf 62126769446929) (lf 94567664697360) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 15033794656) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676909) (lf 122604942688268) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 837753097467224088) (lf 12013723795) (lf 12013723795)) (node (lf 4228341811) (lf 954857689203769368) (lf 4228341811) (lf 4228341811)) (node (lf 1777863) (lf 113262583201856) (lf 1777863) (lf 1777863)) (node (lf 16712130793) (lf 1071979318672736304) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 792721504743063564) (lf 2483101701)) (node (lf 10478164980977407000588) (lf 12886237248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 15033171996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 7822284278442500816950) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 2885787659) (lf 3342667) (lf 1062953976402378814) (lf 2885787659)) (node (lf 127005875298439) (lf 105564056043584) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468997) (lf 113260301500446) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257863) (lf 954873079682203720) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 3228021) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617462112403) (lf 900818891184865296) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843385361) (lf 100067101884470) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040902862) (lf 122606553661476) (lf 16040902862) (lf 16040902862))) (node (node (lf 117110136316053) (lf 1335324) (lf 117110136316053) (lf 117110136316053)) (node (lf 1126004372998078618) (lf 819754098428919832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901717) (lf 136353133035596) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544902529118) (lf 1071971067906121808) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 1044923084010487822) (lf 7231862348606289805445)) (node (lf 8191210140627843104918) (lf 1335408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 1008906378532012060) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 1008906380545622070) (lf 942183) (lf 942183))) (node (node (lf 15944059559947) (lf 3539285) (lf 8707628904894762926116) (lf 15944059559947)) (node (lf 127555161342088) (lf 123158389571680) (lf 127555161342088) (lf 127555161342088)) (node (lf 130306155323533) (lf 98966650732574) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016101) (lf 1117015861346893920) (lf 16712016101) (lf 16712016101))) (node (node (lf 88520417992845) (lf 3383707) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148048020) (lf 8265006115321614434320) (lf 12148048020) (lf 12148048020)) (node (lf 1008921229322158224) (lf 12215287862) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1990771) (lf 1004393987374891044) (lf 1990771) (lf 1990771))) (node (node (lf 3691175943) (lf 13087260700) (lf 3691175943) (lf 3691175943)) (node (lf 34638576148511) (lf 7527109335172172431384) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 16644030584) (lf 14564270233) (lf 14564270233)) (node (lf 3260675) (lf 666607515399782408) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3211577) (lf 1071944682177413140) (lf 13356032135)) (node (lf 1008911880453079184) (lf 12080930928) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614601) (lf 1008916274136809500) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925315) (lf 927843786276061242) (lf 1925315) (lf 1925315))) (node (node (lf 112711552868493) (lf 3539297) (lf 7674701315354766327856) (lf 112711552868493)) (node (lf 97318390292645) (lf 927820693310242832) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 918821192918990878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 936823495659749384) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 107214464483344) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015642742935) (lf 1008889885857382424) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 116560447045686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 1004399485335765034) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573011789929414664) (lf 107212987826206) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592313) (lf 918817895323631640) (lf 4362592313) (lf 4362592313)) (node (lf 1827019) (lf 102266662010938) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 8560145008904202862600) (lf 1138823)) (node (lf 2080595987) (lf 1474723) (lf 2080595987) (lf 2080595987)) (node (lf 97926681079912863791333380) (lf 86869874556956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832804045) (lf 116560313172052) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432581) (lf 3293509) (lf 1062946279820984368) (lf 84122371432581)) (node (lf 125906229502117) (lf 107214866874426) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 927836091842150430) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369543845) (lf 8265069192104676802624) (lf 15369543845) (lf 15369543845))) (node (node (lf 113809185431687) (lf 3211631) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155863667154960) (lf 105562780467216) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535523123217) (lf 100067639132214) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574827) (lf 1004399483456716814) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 15944596496403) (lf 900809545872900120) (lf 15944596496403) (lf 15944596496403)) (node (lf 3959775259) (lf 12080840728) (lf 3959775259) (lf 3959775259)) (node (lf 2023635) (lf 136352327729216) (lf 2023635) (lf 2023635)) (node (lf 8523833459) (lf 122609505796152) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 1071944681640542220) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 13423108168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912811079) (lf 100067638165532) (lf 6912811079) (lf 6912811079)) (node (lf 1585320401457315920) (lf 7600959378354602573878) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 5033517067) (lf 3457357) (lf 1044949473497514064) (lf 5033517067)) (node (lf 15637733541) (lf 109964249923656) (lf 15637733541) (lf 15637733541)) (node (lf 100344237589254090412032012) (lf 136350046027806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 927853680941187148) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398543) (lf 3375481) (lf 44533509398543) (lf 44533509398543)) (node (lf 133602810945683) (lf 98965711208464) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858316945) (lf 102266125140026) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946225) (lf 10738098232) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087250813074) (lf 100066497314844) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362559517) (lf 927840489486008344) (lf 4362559517) (lf 4362559517)) (node (lf 6510288921) (lf 13825343566) (lf 6510288921) (lf 6510288921)) (node (lf 115457101795695841518534718) (lf 1071984262045827155) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 792711603501269006) (lf 2617319431)) (node (lf 88521357598865) (lf 16644333688) (lf 88521357598865) (lf 88521357598865)) (node (lf 57730333745221) (lf 900822184887795740) (lf 57730333745221) (lf 57730333745221)) (node (lf 876579) (lf 7822284280641524072506) (lf 876579) (lf 876579))) (node (node (lf 42333143932933) (lf 3359067) (lf 7674701308757696561188) (lf 42333143932933)) (node (lf 1342130966965346338) (lf 810731505474273296) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 130306960629901) (lf 9150404802561591132190) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 116009215262728) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 3506559) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772698647) (lf 8265060158517142978576) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 13691682892) (lf 1745107) (lf 1745107)) (node (lf 8255332403) (lf 1004407181514620964) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282175639) (lf 10603749406) (lf 12282175639) (lf 12282175639)) (node (lf 11732696719620923899934) (lf 9150422813661565763608) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 761883) (lf 918834391621926966) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 87970057486344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3178813) (lf 8781587009179482718228) (lf 40133315338247)) (node (lf 352291) (lf 13087703166) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 1008918473160097820) (lf 128107668906181) (lf 128107668906181)) (node (lf 8929278100447367282850) (lf 9150593969139103825978) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3260771) (lf 1044949469739221048) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 774706006990241808) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 1008893185466564638) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 122604674252808) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674638247921714299016) (lf 900827137522073616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1107989974220161174) (lf 86871619387416) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 12214845494) (lf 729159) (lf 729159)) (node (lf 16712130743) (lf 1004417077522071594) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560971784) (lf 1409187) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 954846692342661144) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 2056403) (lf 954868686199095360) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 7674611221371986198536) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p33503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136626c84c90c11208e4a688628fd31fa441151c5895a4712488c6e10d4a1c243308911129a23e28e4cfcd04660f1a8e3c7970b5d47162b38569238710e481051c1882610e28dfc0770b5d46f64918938a377253c42e51a98f9a46a248dc7df123546e64a6884490931f5442449038cc21f7c48146f58dce0b7a379c6f30dea18228dbc6f10e6146ae422894d10b5349633f8031056e19fc0188783126f07a41c14907804e0b9c1a5489d913a0b7c7e686e70612409244ec0b705b921a64238815929e2142071c2bb01c51fde37b82f08fb31f644344681846602dc1e082dd234e21fa071c0e32051124e42887d1108e4662071cff70926038c164902288bf469c3fb40e3a0221a9c3c686850d023f6407186cf08a620543b789330f9a2114808878d0d0a1a047ec86a701c61b3c22988150ede24e43ec889d06c20d7c1ae8907121a117c810490d8826015434f843488bf1a047ec8453102a24dc808878d0d0a3bdc7798ef5081a1064021845f08aa108c2c888d911b61fac3f188eb118e256c4868dc91a4a409425b86370f823512692c91d11f21a9c342827d1dee1a7438d86df0de21bdc33090271ffe1d648cc87b90e5a125c279490d8c4215f2483c6811fb212b44839021081a010c2114907a0220d7480e86811dea104c02a869f086e187c2bc85cb0b8e100c3e448158ace15a481081a78826015434f843681c724dc808878d0d0a1a047ec89090fa21fe440a8881122624d43b7876b0ace15a432e90210826015434f8439095a038c386902481c712b426e8fcd04660f1c119803b20220fd41c381a7001a038c099832889273fdc13e86811fb224dc80882c920461a143c686a72356159c2b490210826015434f843708a61b3c483890d0f9a1f6442288790926018c6928fd28e0f1b8438351ab85923fdc81186a720221e3413e91ab0f9a21141544d25a0220e441fa8d251fc546d62e5857aa3571a14499876ea34f25344274d2582c60ca2340c9370506014434090250d3a0a84164834f2046402481486851a49448e4238689929e2192340c6890d0134963ad8281234e4042340cd251f9a014449b901105060a8434086990576408c7fb91231ffe40a43c691ab01f646b60b78fe2a3571a9c01380c11fa6466442287cd126607042b3876ea24724dc14191231a4a3f3406282f09a4b3494344d011069e402481482810eb61a248d3c2bb05923fdc811835b0f1a1dac49987cd108a218c249800b80160cc2692c0d500a224dc14182a10d3e408425c87031a4a13a631184e8926f0c1418182f7204a3f347ff86e7016e469c8d590210d3e46b415d82c91fee404481186a7236a3f648db81c10d06104c2b390290f1a1dbc49a89370fa21f5448489150d9e1c3422984ad086946de13f8187032a40241ce835b05c6214c49e8867065946d67e68233184d46ce1278270a35b46ac810869f060a40941818fcd05ee3ffc8d380b7235a40a43448fd9007608cc05b86e71dea46cc38680e912321ff647487fca367104c2568435087246c62e491af8c4215e28d6c6e704fe0d3c808900920520e74344875b05c6213c42987cd0faa21fc499886707861dac1c4832e913724f444d51ab86063f34182902509721a2c17b8fff0dce46ac3e689110e1946ae8128fcd016e1b9c13f91a9909e0b828d3c0b70066015402890211fb2103434584b9046603a43fd87d51136108c2b49028a34b0ca48d1c4011fc5468648a919f927a20f247ec7d511fa19828cecfd3204e032c37e82f0a33718642e3864ca33309fc03182aaa32f20148cac957105904be2c88831128a236a096c12d003e04ba8c9c05f0d4e0aaa8c8c2d7059e1a6436e518f8dba0b2434a8310a31b0344304518b81961bdc17a51898d7e461e3788738a30b1dcc3ca87e787fe250c4a2888e8fcb251c4a487e50fce22bc410846b0b1a07ea8c1c92d115d460631785cf0a9a19328bfccc919aa1b24669517d862e2ec28bdc62f0abe171c2d751798c5e14f42508508a2ef03f430d8276a29718c48a5447f88fe11c42d751758dfa1cca786cf0d1e1e16ba8b9c3a9069a19d417a51078cea0bba87ac6ff05e143ce879874d0e96441a879d0f30e8e43d28b8c3f11ebd45be8b3872ea2db1ebc3d6867ea2d744f412e9169844a00c2249c6a70559123624985970919459e37d86f90c1145962eb820ea2c7175c108516191da457e4a988d081a70894069515d8c2a15b411b88d322b7251441451598c2208dc31c9157904e254c4765155892e12fa8a9c283050a0b52465c7e7119545362e78541088a45248a68491094e454635987308b13163c2c487b8a29f18c422284a10a7614228a6c62f0a82452e222850ca293111431785410a11451e3d587b48e6f1bf417a47358e6e19b439a5145905a255c40c51438bb208428a0c62d04421e8c11f913f8f720ed641a88f512bd084e38086088413084c2cd820887670ed430383b2a27b0784111825ca2771c4438a867e984b30941df8d38a2730c5c29880dd029d44de3168217225d44d638987170cfd44ce1138256a26317141c58792a25f0f44895512d8c4e16cc306863a9c0b2f1470283871bc944ae0ea823ca253183c29784bea24f409c812873f2009449631385390b7e18fa063c0c3018e1822891c6790cca0144150512184fe0e6416f511f84f60a3a88ec04d01f9) (ReplayFast.packedGroup 6 0x194804835b0552211c3e8885110ca0e748eb865d05bd01961798fff04fe3fdc071800b2022019480e835d055221143e6887f200a0fec0f9c399078501960719011200a0ff4032800b23ba0bcc0718ff71ffe40146838299069e3f640f990250dce0a843e6885b10fe0c648f683c683e7038c0f986f122a20b5a0f9c0650016038c80891dd05e63fdc7ff9005204e1bb40f982a10f9a216c43f83190266476c6918299069e3f6407d91c8854309fc422884f0556002417041f381c60ff480240658016404417980e31fee3ffc13f900500ca409c37681f305520aac8cc836100120164170884f10a21f343e8885b123e0ff47e982f31ffe409c3768293052a0f248ee80e304fe4014141831b0632449c09983091f9a3f8c12784050252331c53884eb00621cb40ca91410d023f620f9c2f31ffe409c376827f01c6401442288470f9a1f4442d885105c202dc7e68309224e06661fe831a80cb0a4c00580e305ae0bcc7fb8fff04fe1acc03283590552211442387cd0fa2216c428889d072a06647e980bb05c21b9c812830923a506661ac8293052a0a0c150802123d1019607182d700ca07ca0cbc94f0ff1019607182d70d660a4c005901123ba0bcc7fb8fff200a0a0c42788510f9a1f4442d884723323f4c1fe831902660192005c0e305ae40447fb90050d56409c0cc800b06b20d6c80481f3109e1f3442d83fd032d07ce14982f31ffe09fc141889d072a47bc1a34197a0223fdc005835d203a0d6c804835f06b2066414986ab204e1ab435786a30caa477417980e31ffe09fc80282831dee3bcc18c813300ca3f4c05d82e11fc6213c3e6887f080a381c3de895b0fc6236c2c8819723aa0d120cbc5b1202206540cb8fd9041e07cc5dd40659ab64794010812707c61cc433a83468017066414982951fee1aac813865701c60b5c1798fff04fe0a0c0058009001a02ec1538fd3108a211c3e687d110b62144432889d06620e541cc9009203a0a848a880210cea0d2a005c19905260a547fb865505e63ffc13f800b05c2402442788510f9a1f4442d8847054e01640318fd30542019480e42a1a3ba038c80282831446355c018834123a20c646ad813307ca049a032cff705e6038c7ff827f0caa0b8442887d1108e0a9c0328063109e1f3443a885b03321aac35686af05ae1b1480890051dee3bcc1fd831b06320e441c785c50b2223643f58805124a052c06a874f0e060c3a0ccc1990532341a0ccc19901c63fdc356865520220bcc7ff827f200a0ff415082df05c20e6405d901d1a1a34241f28d1d2282324a150c0e3200a40441fe81991fee1aac35686af0caa0bcc7ff827f1dee3bcc42788510f9a1f4443a884707220e3c15385c500ca164446d87e312b63f8c8f5839907421eec80e84051a81066614180e305ae1a641508ff70d56409c35686a30cb2195c32a864f20220bcc7ff827f200a3bd477c835b054a0d748f090091fb240a41fe91eb07420e7c8f8802f030e0cfc0cc867f22ce182c3f082e1109e214c3e687d510fe24cc3e983c70eda069400947e185e63ffc77b8ef3017e17b447087e11a3a25643de51f181c6404416b86551fee1aac813828306b640248f5839506b20d348f7c67522a147b6099823301f63f328f5c0e3200a479e1fe82f31ffe09fc16f884f0f9a21fc1e1400b85e63fdc7ff827f0caa195c170885110a61f443ea9011108e219c1ad800b054d477680891dd05260bcc0718ff71ffe40148f3900906b6355c1ce83fd1ab2356c1f083b2a3cf477414982970166009c17980e31fee3ffc13f9005050647ac1fe91ed068a0d2c1ac866f0552211c3e8885123ce0b843769026a3db02cc1798fff04fe0e5416e884f0f9a21fc8ea51eba3ba0a4c14b8ff70d461aac81391e7804e0bcc071900505060ff46ad91e723d3478c1a551e78056009c115916d07720f848f2c34923c719d439851dd81660bcc0718fff04fe40148ee839505ba213c3e6887f20220ff41e151e1869e40241ad9010a3bb40441798fff1a160e6480e80e3200a0ff468691db880a3f8a3e5c7cb002547461fa919d9fc6441e12783ee85e7038c802901107fa4744071900523ba0bcc8f08ff685e70bcc80e91d120220a0c8ce835b20120ea417682f3203a40448ce835b20120ea41ac91d10506009c883834ca33b4744071900523ba0bcc80e91d105060bb468683e11a110bce8e8901105060bcc3e6884523b63fdc13e835d05520a9c35580632339476e8f080c50196476a8f0d1d11a320afc81191d101c6401414187490fee40928efc07305e219b415c51db9f9a474407191db2009477606280cb1f9a476e0bf8fd3026e2c22179c85b05e6038c80280c501963f347e991cb826e0c62179c87f10b6038c80282f323961bf4893831aa39747448e542f3a3a20a0c37b82f323ab0e541e151d181c6401417e82931f9a475406591d0a3ab038c80282ff204a47547fb82bf20461d241498d66a3b308a41db51d585fe0a4c14191d50e6e404414b82ff0526038c15182d723aa1bf4359900507fa0a0c5118d5b0cfe4764804835b1aae0f843c0837ca3b30ea41a1901d06ba355a8ebc27d06b60cba8eac0e3224e359a3e7c7cf0025474e7e680e3200a47467e9817f026e2c628e7c93d110547361278fe284a7094c09351cb85060bc2431c6ff0c1110e620984dd0871)) (q (ReplayFast.packedGroup 6 0x3ffc17d90250d1a08d4813827b20220be47e6803d052220f449e89150fc2408c370870d0972408434b8413095a220c0f982891dea3be48f483c31fb20fdc0ca8053203a3f8c8e18435075208040db847f08471d841a5423585423ffc17d902505f23f340f981ed062a08d4814800b1fda09ec346803d052220f449e8883122a20ec4a788770e121c3425d84b30e3a404477b8ef31df2108c80e83f7078e0f0c10e839b0bda23844a989270ea61e341c9423585423ffc38e901100163fb413d82fb204a1a3417c8fcd007a0a4441f8923127220f449e8883122a0c5477b8ef31df2197437186e5084640741fb9029078e0f0c3b5876d043a08d4119878d0f1e17b447088df12a6255c49388cf0ea615b425c870e88471bf414483a905ea1cc439a80cb01a21af428442a188463fdc8d18839129a0a848138323064240440058fed08463fdc8d988511fa60b6c77a8ef9110a1bc418880c11fc6093c1f78127075600548bb916692171bc4188442380163fb413d8323234620e44a6884f08461afc8e690271fa61f4637691ee884707cc0f691a31076253c43b8423107225343ff884f06420a2415c805900e63f4c3e8901d0176002c7f6827b05ba0b841ca86df0dda0fa448590268fa302ec1e487d0884740441ac836d071e0fdc80e41f38512108c7ff919d1fee07cc03983210646479c8e682b8a3cf46747fb84231ffe40441b6901d07ee0e646ad83351b01473603991a310722534427866f05661afc81386ed10ca40748f380272399479e144800b1fda09ec1a6839505c602cc8e641f39fa6108c7ff80bb233a3fdc0f9828900163fb413d87d106da468c41c894d109e1ffc17082dd0dda0e5481386bf0e660ae4275832100b2045c11c83e8a347002c8d18fec8fa3002c7f6827b203a0e6416e8853109e24f44a6883d0fa20a347e6868d060e40928cec4231ffe40440058fed236646747e9885180c609ec42882ab0c9e195414691db23dd214613d8845108e25344a7883910a20a3432891eea367002c7f6827b203a0d748f3894d1072468e3f19028a33b468c8d98fe2910b454416a4699924622120f9c4231ffe40440058fed04f61b7c34c8fcd060e409434681f31fee0a3441c894d108a213c157901d23da47bc7e98159234646741f382711fc547be05d82e0a3db108c7ff81f31fee40440058fed04f61a647e68307204a1a341468839129a211442782af203a0c847f186df00163fb413d82e10dea02ec1ca91ec855f0d7415741f380163fb434c8fcd060e409434684231ffe09ec14686df00163fb413d8839129a213c0f982e3072a46a20f9c83d127a220c808866d051202ec7e9807305720db480e83f703e546a636f800b1fda09ec171839923de407234cc6df08463ffc0058fed04f600f405b91a90d3147be1b6889ca367058c8d951a9a35220e28f6cfd3049e0fa28e2c6190af145ce3bf89078baa1b6c3cd44238512002c7f6827b05f60be48128fcd0d1a00f4148883d107e24f44918915102e47b42118fd9046645cc483834d004e0064017818705ea06a433286df0ace1c348e1c4ad0972470a8b9c23300163fb413d868d007a0a4441f8923127220f449e87fb0512199c33a867b0eae0bd4814801701661db48e280e8920f002c144917306ae241a8b9c2f91f9a3f6411982fb204a0a2417a87370cca19b433b86df204e002c7f6827b0d1a00f48088291107e248c49c883d127a220c48a8ef51df20f1c38687e107ee12b425c9023203a40841b7837108fe10c436e85670f0e1dbc814442380163fb413d82fb204a1a3417c8fcd007a0a448f6883d127a2454144902923de108a2b8c28906da0d348b9866f003e0ae2211c19500163fb413d868d007a4044148884111d2227c41f8923127220f449e89151072253442282891dea3be40de856708461dbc3b690210f1a1d5c32e8657082615c4811834d0e1a1a5c1ac84ad086a11c48f88ff706e60dd42d751f184f60aa28f7c00b1fda1a3400b8053204212e438686df05e947b60058fed04f61a3401e9011052220f449e8883072a0ea480e83f7078547ae06582f0a3d30be47e682330789479e422884f055d4796370870ca3c31a3488f4423881a12e421151dd802a47368e68126a3b7469c41c51d391d2227a8e8c6630e61472644183c2a36f46e441c44df899a137c3045121809a06ea6a0c0c505d90abe1cc82df05ba195400482ae9a471b9c38647e18e761f82488c73b122111262248030998f02dc074493b881a15a4210491f81761f52485c733047213ac08b489d851219b433a82b900420d32432c6ed22411fe641d91bb06351fae144801f004e0ae4337834c8fc709ec348828c85431aac37682a08fc31b8438447df816a04dc07047d584f60b723e8c83900163fb4365c03d0d011ab62e485ae8d33002c7f6868184f60a2a32cc687223d0bce35f91b681c71f7c49d400b80160bcc7ff80e30dda409c35f86df0e61038e00582bf2046038c35290270d021a6480e86ad072a1962071c00b057e408c80880e3200a0ff434090290d0a1e3434c901d0cb20e5435690270e860c6c365885f0f9b24f448546ad80160db414186bf057200848f1834c8d330bcc7ff83990cb11a061798fff20120e7432cc0e3200a479c80842a5845608a4018406580e60ae2005c2f31fee3ffc13f90110016) (ReplayFast.packedGroup 6 0x18b48f65231839207e22bcc55f0c4215e28ced1371a1144ae31683dd2255225e0ce80d5046d203644b880c918b255c46247f78f5646720ffc2870fed07d60ff858303e948be8e8888ea35f157c8d751b38abe46ca495c0dd0a32053a259c55f096515d6496892a885310a42ba51b18abe46c2916c88b07fd48362dc920ca40f157c3109206a457076c319825f04aa08441068119035a4852887c73b0e82443a8adc3db227f18ac89f481d8c2e037440e915b046d485e90b8792a45306e40d88030a44f18cc0f3822704b94896364846aa44706741aa52218c421ed290fc0dd046d0df6250860886f70dec2d6837ca43b47ec3c8513fa27e08f290dc5cd041924e631989388deb08f437a83fea04b17d42f79024a43302ac8b15217a2be250290ac09f012600c243ec95310f921be4ab886e91b3255c46c8590a427224c1ff4d418bd635022bcc5cd0af1225644b8894a4232574464c92d1191483e04381fca41b068c0fc520b8b7a184431d52098c4e1dd43d183d90f723ffc31d5207836e15e2902c5c124071b243ca5201866a0d5231bc5bb0a6618da8ffc335070147f60638030a3f7162c23551f98b1a07da8fbc08703ed47ce31991f2a3eb18cc1f2902909be088c01851f387c644ca469c61111a547c60d68030a38b157c8e251ed91a6072447b823d106f225c41b51e98c36152c3264871928a21c28f3c6110b7e234c0fc91dd91de47464a2881ca39f1df43bd867e8dc71b8c4aa5127a24e20b2399c4ff0e6546d62af91b4a39b048428451c38abe187c2bc51bb8abe15e28d9c4250ae946b685383fd212d46a62af857491e723d44794345832a0d128d2c78f103545168a281f89157072445551a3866a0eca8cec335076d466e2ec820c904f18ac413512792ae23aa814c63307ca40960f38256904f18ec4758957105a255441350218bb22082802c2250232095241ec5b90ab620f2449c8f311ea224a7ffc8eb1fdb255c4aa4fd98efe079c7e6c33506fd3bde315877707a61ee2779c8eb22593506315877707ba1ee249cc3e703ce44ca469c5bf0c7523462228490915718b41e682210479227e236888791a222164a988aa909f251446948458ab616cc2b79161225920f62b781f9106b23444a9881a904f08f42c787b89043077c10647f991ea20d23c7c953104d1c3e47988f512911bd641686e392ae222a361c3d10712429a360c1db226515c6317919a89bf089412b428f808a0a3a259c61f084a15da1fdc38d0b8a07f21efc4a922910e960458845129a1fb21d1c6c30d8216ba179c6fd0e610b8e4a482dd91ea2082148c823107103fe13d832d000a0a42008c011001603fc16741f38dfa4542008c1f3234620e44a6884f01fe0a240058fed04f6004480e836d113a1fac16e82f51fa63ffc3e8902722a20b6216ec06505b100461718fff01fe00441ac91a310722534427828900163fb413d839905ba0b6405d80651fa500461718fff234620e44a6884f002221948134011896640440058fed01fe40141718fff07f6468c41d894f10ba0c64099831b10ee0e443c3884111d2227c41c894d110e213c144827b1dee3bd47798ef90e3a1afc17990250d1a1d2437386f520460b841d183a50006004405f80bb1fa601cc032812706e60dd411c83df0ee61cc43db866512b21b744a9845308fe238481085ed096e107a259c2e31ffe002c7f691a31072253442780b307321f52171d01101fe40141fd84b31fa60b8c0628fcd026e468c266c28b06310b8e0f980ff200a0a2439b82f50dee0b8a259c1f301fe401414480cb23161cdc171d1270ff2468a145d1bb107508d61ae86ab23e1019635c806483e70e5480880ff200a0ff48d1883d127a472207fc00b1fda03fc7e6803d046a07cc13d84b3072a0ea47ff828b016e20e441e894d127a213c3fd82e30dbe1b9c3769025204e133425680e502664692266d1d10e3512ce8d18839129a211426684b31ffd133611a81f30512002c7f6827b05da0bbc01380cb0cea0d342b88fd306b23fdc03182a6896708d420191a310722534427800b1fda07cc13d83291fc6058c7e988510fa23fdc813836d113a1afc3984105819e182207fc28903e604146a08fff01fe056411a81f323490eb635982d481ff03fc8128105234620e44a6884f046a07cc144800b1fda09ec77c8fd3017621447fb836d23521f4481386bf05721ccc0108077069a142433384cd0e3503fe8d18839129a213c0058fed04f61b9c07f80b305c103fe0f983ad046a03fc37391a310722534427800b1fda09ec8f743ad8dce002c7f6868d234620f449e8915095a1c32082c23503e6002c7f6827b072a0ea47ff91a3107225344278105204a1b9c17180bb1fa605648d240ff81fe3f4a082cef91dea08d41d683ab09be07cc08240ff82b2477407f4105a35a040608080170209108e8e7883c846b08d480e81f320220fdc68643e983462e3a150c6f705dd08d62038fe283e707cc144800b1fda09ec77a8ef905423ffc17d82f9204a3f34346803d052220f449e8915110608d481386e10fc21c3481184ad09724084209869709660e541f483c704663f8c7ec819500a608048e186e3036e108a1f4d0111dea3be41fa83f7203a12ec37181db06de0fa2371c697082611fc21884350b9a014c10744bb8d6a1d841b887970f0912ce0058fed0542))) (q (q (ReplayFast.packedGroup 6 0x1eda963c90905c6491a962c22704b94b0e01381ba928720c44638942a5831f2c41c52bf8b1a1e340fe52bd8b9646bc0ce91a903ee10642c68466a57716fc364846d08d616342c581f70ad21e4295cc7a3256f1dcc3dc52b5a2ce140c25552478716491a959c4450a114ac625284e2921307341c581fc91bb237448452af809610ca90ec6c924394ab62518608928b07a44a252ab8392085c11d5161a2c215aa954c6110c76085c475919504754a9e7ff863aa54b15b4951d15f11da18ea950c41b0ada12f445f88d4a53f15b48af929d91da18e2443c6130836221c2b648cb89e21d3c465892e910b119444284bca5370784018529984b64a5e12a822707d54a562df863ea3cf175436d91e7091d4a4e2508506a5231e8c1eb913e863f447c145831ea51f17a4279528d83c2066a945c6bf05714a262be890d06ad45ae30b81a3241a106c8b552878fb6237a005c01100160d4a942c69708694a0e39d84f0a483474445d85c52482483249bc2b1126d4a06364846ca4d749ac20c857ca4e31c3c31f526b915a22ec36484650b161e52924c49709e1482e1a782bf0701482622c8794a3eb184493d51ef866a0dea8f3c5a90f35477e8d491bb037210d28b8c0530869255e4ab80e4a2d720d42b648758f9621d28aec72309e1456636d848ca2831a5c21849578fa61fea4a9c77f0f352546024804b0aed253e03785ae929b10b48d4494583c600c24a1c62924e124f62e6926a926b079c8fa42af8c4e479a13fc27f055d1f962e187e4925b18cc8b549238ab6457248ec62722b1244e1109248908b1834422490f8b7a4822482c63322e124061ed9140851f1a4c14748ff8c4e482a47dc28723bd1f8634187e085430a1c15048f984fa47ba47ac3e3198108fe316823e854f09f4153463f8c4e18fa198c28106610cbe140832e86670a04199432d85020cb2155c27d05550aa613e82a885c309fc17042df84fe0b7a172c27f05c9107e206841e88431034210428d84f60a32279c62909e515be2ad856e8ad7156c2b5463d8c4e18f23dcc62b0f71090e3168242847718b411d42418c5a09023ddc62b0f751ede31587b68f7f18ac3df44f98c5213e227bc62909ed13c631484f089eb18a427a48b791ea22da453c8f5114d202e47a880a916323d44584813927a204a3e9c93d0fa51fc649e87f091bb253c46e47cf929e1f3a474c94f126922664a788989103253c440483b929e20ea473c94f12251ac649686b0917f24b445f4809925a20222c8c9450b21063e4a2818e917725144a148b392a622ca3eec9530fb922d64a988ba9147255c45a480f92ae203a43dc95710f5222644488a29023222440848e59112243a450c8891141127e474849e8fe723a43f947a592461e9243cc92310f1205e491881691c325344704443929a110a3e5c94d0f95238e4a6891c8fff25343ff47a592a21e92358c9050d61198647f866091c323e433048df9202198246ec8fb0cc117b647285ec91b7238c2f648b791ce17b245ac8df0bd922ce47085ec8b23236c2c848a791ba164224fc8b5093d2296459849e914722dc24f44439146110a409c8a5088520464538442831f204c0c7480f901e063a3eec811031d004e3ee80128faf1f5c00947d38fa6004a93fc77322b71e8c110915a855b09f415646378c4e18da93ec1d5047b18b411e527b8b7e18e63138638a367172430f91b2a4f3076c12b47bd8c561ef2898c775226144be316912e8853188421451e98c5e47a226fc63309bd0d1614483448d8318cc3604065850a01923e8c27f0fa147ae14391eaa3170a1c8c5511d8d7e45d287ac28721e91cde14387368863104c2184437882610da3b2c5630ec9066e2b2819a85730a1415c42ed850e0bb2326c62f0c9915f62af857c8aef157c2bb457b8abe15ea255c417095510ce20984328187030c88e4435882610d2284c6310a11114620a845085eb0a1c17a42ef850e0bba178c28705e1142e318850a8a0f18c4283450d8c621432287c6310a1d4026008900886970a241a5434d85120d321a4c28906910d1e1448346a4ef077c8a1425b8c66096a12ac63304a944ce319913284af18cc12b42598c660962933c5cf24cd489e1f39226a27b18cc89e527583b2082a12ec63304b949ce22385aea4e308ec2f484f2a4df128427241fb80f607ea214c55f085149b631884450b5d49ae1068211035e4852802c633200949a61f381e706fd499e317861b0a8e1932460c8f51181221644288baa4cb077c1074887910e1192469c62711a522be496858b115e11aa931c119023a00c231dc6270c7549860fe82e30f29497e1318938a4bb18bc13186c0a4b718b40e4823c9a8f2e6c0d18d46a4b3146c91f46e38dc60ffa92bc19d237549563d487a70cfd494e2fa86070f6922b64a288aca4a30efc685524f8f2a24fc4aac9570c5625543dc4867927a219a926c7a30c560f643bb87b8a49718443d1821d07b6209e41385830b0244fa924c5bd0f460f6c41351cd8c6611142a191cca48f1dd43ca52078b9a481a922c0f5006115b62ad856ca487068c41e46f58c5a1bd2416c62d07fe222c4478957128a20b44a1823d2483163c3ca523f887a11aa90fc617243d48f63aa8943128a24a291dc26d230146be2e591aea4730a0c1a952378836119291ac05103791f6e00988e90fb548ce308821723db) (ReplayFast.packedGroup 6 0x37439192bb26bd1f5e5878a090a72276411b83c301b61f5a4ecc21513b2097406d92da902718540d1912d11da457c2b6840d11de47443c788eb1fda189c2ad81f711b2115c0308a071a1608743d1823711461edc06e80d70e461c8438f8813114927662f5821913b21c843db4a07807218542ad896b01162c3c3f7821d0f46244c0cb82371146003425880e491f718540d1912d11da457c2b7856d0d1e23c42ba88ef23a222b445d878f162e34fc29c92bb043a08dc06d80dd083e474c48c8a07028207dc0e381cb11f5281e3aa91e50ea5281689688ed081a23bc8e8878f11d63fb431381a30c2a343415781f52482163c0e381cb00f600e436286c90d8e282c1ca87af161634b45028a06941710642068fed0c2a23ec50b821d0f46244c11b87b712d6282c06e8723091a283429d8a0e942f2c3c5048a0793b208dc1e187d781ae1f5a4ecc5eb04361edc3ed937a91f7103458b8a191a7e087411b88a181ba035c20f88a10025226661081a31a8a185489688ed22be15b42068d0d26fa0fa444082651aaa2c5447d8d2b142e18540d1912d11da457c2b7856d0d1e23bc8e8878f11d6189c1ac8d0d0f5e34f410e823701b6037444c81f70b1e071c0e589129133021c1c8841f113221da47dc265162a355450b912d11de4744476878f11d6189c0d182af03ea163c0e381cb01022e6469e87af1a55220661083e926fa35141398d170266068c68686150ab6189c89688eb11da23bc3c7915f23a215bc2b6868f11f61d9c503878b1102071c0e581c913b232a464a891319320f8491a4913881a3fb430a855b043a1e8c11b88a30f6e00fc05c84b116f9220631381f711b200e422b806101161fbc4408899083e47543138c971226326410e87a31739244e48983c2992f189c6548d3f042e48cc1cd8b9d846e12c44514a078832103489688ef23a223ac462813303460abc0fa92410b1a071c0e581c900f600e436286c90d8e27646548c9b011612343f685110a8615243e588e1193e327424d871f09e123ee6538d5524664d941e48d3d246a34aa1f4d37d1a8a30841f48b8f1a1a345c47d8a071a112c36390871f11fb23f44524a078716346a47dc265225a23bc8e88b0d03464dfc30a88ed22be15b4206878f11d6189c0fc81f5038a163c0e681c7039601ec0408a071a6a49043628b991a5e0f8c47d840705ad2e667f686150ab608743d1823711461edc06e80d716fb1c8c38f931a91f71eac11383b904ba032c47d4b0d961a4bdc58a43e984e60fa45cc8ca31a62353497b8819232a3fb46a08d4e87d3185489688ed22be2df41f4856e96fb44b44758fed232a325c5be8b931a822e7264bd12d11de47440998d0d26ae4dfc89688ef23a2068c0fb88ed22be18542b68039055e23ac8ca86270ab64e0469a8c970f16085c11d88d900b6115c04587f126ca47229c0cfed232a0e2c6a08ca6a6ff355497b8d36a6fb1f0c686407d920601f400947af87ca1eba9bdc71f11bd4de622b88d8a6ef03141785375a3d623aa9b9c04b23814dc620b8608a6df183431c536da24e44b21dac3b50f794dae3628752a57714e495d52c7810e1b2496353698e020344178535fa6be107a7e6c59b0b320f847e6487390e621c43fc936792b635023fbc2270fed48d619a87f706aa0d4c0c99234a6cb08841ed87a3104d4d8e3b98792a6c31b5436c867ea6bf226c4525305821a4c1427a535d8bd2130a9adc23904e54d6647791d111d621bc0e681f903fa067403d835505ae0cac1518368a6af07340e48b0d04ca325a6a2d357172e16fc6a253578b7216cc5cc53559142210a9a9c69b08694d46018934f844a048c12a534d8d9217043b9862b092e10f439184f1118e232499e895d0bc61eda895c21722554d2e10b823ca69311442d7529183aa4a42460c8c112bd4b3e463895b259d4cf6456859108d6071499e48a7914e25229a3c59112b54c36986823aa68b24ac39f84c2a68720dc4a55157a2ae18ea9a0c94911e618ea99fc10d20a94cf603d8210a677077c1085339888a141a99bd2f911d94cd62f384c2a66723cc31e45ad8b5a0832998c10d047d4cbe21e9248a65b18342d9852708364a7a995c11f00614a8e951856ea65310dc34d84e4a64f04840c152e7a5ce1ed2992c49b09324a1a991d1270c714c860548208a63f02a4108531d86861d92382c70509854c6e4448012a6331b5c33f53178bb2083a98ac69f23814c4e2d68210a6232324478530f83b60842986c58d09e54c2e28a9248a6130f5c110927ca60f1c8c27b84f50b1a4c162f4823aa60711142aa5301883215b297fc06d05a14bf620c91a8a5f71e3c11b52f981ba4b5295dc08725754bde0e6838b24194bd630187b4a5e7106425f52f1919225743de489f8836184c44f856ca5df04344805217a42e15ba976c04f08694bae227917aa5d313c490887b6a57f47444a151f988da11ac2b491f88faf1a643eb44678b8615f420c846d257e119a973c60309cd4b96083825ca5c71b6c36b8434a523088494852dd8ee64b72970d2550c114b7e3cd86c508d54b7639187b6a5b7041c0a552d98096011c27452d78832138296ac6170f1e22d411b85e9097d4b4e41a81f4a5a31e0419c8764a59f13c4966c5e70f6d4b2e053842b091547ae8ca8fed1a83350489547af844e0cd491383b707661ebc8f552c98ee6)) (q (ReplayFast.packedGroup 6 0x4b4a048f1aa81b4fe41f754098c6218cc6608dc3021a2cbaa03c26b263d46ae2fd85f90c6624141f883b91ecb18cc64b47398c6218cc6578d87021a2c72385c2930e163c0a394c0630d4e0aaa385c2f91eb60c047b280c50c6218cc38587391ece1cfc3948f570d56501c78d812d026204cc02c91aaa80f18c43178063235604cc09d813f1dc63d843e6c4870aad1ca639c8f6705f23d6c9f98f1b06023d9439f82c51dc604ec59587391ece0be47ad83011eca1cfc31894071ec213b46df470b85f23d6c1808f651ec61d24a0493f31e36502c7b386e10d4a1c2c099831d10b6238c39484ed1ec205b416c470b9ec63d9c3528f5b1eca1b843a48b2b0d061d24318862f027e3d847ae83fd0636217c42e87cd11ce1b343858453095a1542a05c6312239502617c82d08e7318c437e86b30e71501e0b88f36a80b032c39b5403842e184411b54018bf217bc3da53ff841e09d29fec8eb26dd4fe62fd85f927f14fee0968f28a6df16cc9b753f9866a0eea9fbc06902514f9e9f38318a7eb18c439a53f38c6218cc065913d80e604c21b2d13d080a09521b1c3650b1e0d8a9f8c037223d01de03b80730a114fa605b93e88e671bc435f8732a7df00f488f53ed921a10d402582d8a7d711f448653e98dda0c749f3c81505c146ae18e91ab05554f962e9826d23d14e2e21e851b09e53aee2de85bb1d753ad6023815527153abe75a8eaf0a363afa75ac5150a4e3ad29f1c5cb27c318848d440d38246034a970c62325c14f1e2ec81b723864f1c2bd53df8b76146c31c53dd8326032401853db8b7618fa488c68312214f662bf858d0c72449c11e53d79aea49346c353d583ce0f94132825aa7a7148439193d10f6e16042c58639262213c29e8c95d12be232447984f10afe18e29e7c7231a7a1ddc97853cd8b9a027c0da820aa79716ec29981bea7930bbc17a80c506251b5e36b879aa78f1dfc0ef879b041e4f160258697090610d2880d10121e21d2487f469d8dee1a7417f871aa7874334850874921914f064e986c9138d4efe0b4817709c54e162de93850c7d4ef62ba88f0a70b4e1447853bb8c42188c8e053b988a61b7294ec52725394ede59580dd1b694ed6229841ea7670d5c9d8c19506994ebe0ac81730a114eb600b802703794eae00a802103794ea612380c9024d4e9e14d8352a74b135c2aa53a380060b929d0c80d11ed4e7e1308256a73b03740a94a0b94161e529cdc04d03812b96572852f0a722fd2572cae90a5a2b929ccc5bd0c754e5e27a93958bb618e29c9c60f0c714e46307852d0c714e3e092812300614e36027938b818203f29c4c0c501f924262df8535010e18fc8ee890891bb23743665387850a0a0c169537580a201542bb49d983aa1dd42de83dd13b249c69ba863aa4af474492b52038b7a14cc9389202850309f41408368a70b15d43a853838bc213c29c0c82f01ba185c97d537f8b8a07e2963c5c5258d495e2e29256a6fb179c2785257a4ae07e29bdc95d119234f29b6d1a926da46ea9b9d1bb235206549b6c05303750ed61ee83b522554d7e2d581e50a124d5e25480308967172425950478a6203748235263809a013c2bb5169a28a498c12cd14504b609640f29168a6ab028404a8030a637030409552db8b7e18ea95dc6cd11ca210a951c521037d4a7620d860d22aa22d494e52a18f4606fa94dc3e3044e0eda946c22704b14a0e9b6927ca48744c438788d2a3cb07243d751c9889a047c284515d815a122a8a2c22303c2095a87ac60d254540ce9aa841e9d9f088c9464d5583c247ca450c0db1141354e0e682ae9aa3011c07e4d4f892e13d26a6c9610f79351e39187bc9a8b1d8c1a44d4183ca4a6a69ec529092e10f48ae4d3b8a52125c94192a09a6b037481948a7914e1e52697c54520e9329e30a81cd2485328e10b925a993f072489f4c9da33e1fea64dc30b23160c4a0f5c19103d5325e5fe8cad07b635b25fec3d907ba32ba242c5bd09092fe60e4914524b52e7602991c097331ef47ff8638890b16dc2e28bf888eb121423a85ae96fb1adc35a85ae962f14a444f4b1597fa16fc7674b13916a130a587c28d0847108c1e34b0b8eee06fe0df8638942f048412a4a15839a07e2509c41b0ad9283e1ee8d76941b1e4c505c70f0c7128262e288bb23a21e542c781f8940f0edc87a83b2940b0c040ff49d98bbe177489f496b86420c4a489c2e90cfd205640a885c91f740ac7e7814120a1229629c863c913316f448e4881815e204e0ef9162800f001c68a41c3a6e61222003cd0d0f8a001a0dfc95511d500660e18019037d1f5e29780dd12391ebe0d182ae8cbf1ae415c40079a8a308430a855b000e343420287c31736351c5098a151a9635446a98627225a1dcc47588ed11de3fb43c7915f23a215b42b792f71a521a3c3b38d33246a34ec10e924b0f46228c11b8ca50f721edc05c86eb09620e5c01f82651626197c0e381cb0fa61f6c452872511bd197e06d88d903ee1f74030845711410fa600b80b0800f34343e28006801f16d495040079a2a2e3c68b8d0d184235141f4888104ca226400387af1a0d001e30a81a3225a23b48af856f0ada1a3c3b38a050f1a1e2c20688f7101a23bc8e888ad11761e3c4758fed0c4e079c68683e50ab623ec40981c7039607bc3eb821d0f46244c11b88a30f6e001c007865f12d6) (q (ReplayFast.packedGroup 6 0x121c241831a890f18c4317873f0e8610842ab84871f79120e0c3862f0c660fd41fe82771e8106a618086510c6218cc0d48421063a04cc09d814727f510863a2873f1f6906a601b868110821fcc8e980c5060219440d484530842120c099815b063a022c39f805b1e59120e318862f0aa9108601b86310c6612b407b84d308420c74045873f00b2016c2414421806e18c431786330276108413b827307ea07b418d808d0e7e0164241c1291e5910867a98f470d1a107a0d4c6310c5e189407b8556817b1c2c0c386e70ca20c54149830d090620e442091b9234e238c8e987f303521b343498045017a1084393845d0e56135c312472b8c6218cc7bf86ed0fa20b8479480b30012504489e8f728e4f18c4319841f095a189439381330276051c79480c10252016403994111ee51c9e18e808b0e8a00247bf86a98dda0b82312c6310c5e153a210c07b0c62168c317859508a6122c26b8555026605c40ad808b00b63c6205ec6cd008a1a4c38186510842114c78180bc8843189420f87270e8a108426b80f70d511c9e318862f063a04cc39386a90a3e14d476447278c6218bc26b85508d5318c431986a88c4b18c43178633095a108418e81330aa21894354cf7f1df21bb43e882e11e5202cc9fb46258c6218bc29785190a563aca210c6310c5e18cc3a2854f1efe3be437687d105c23ca4059815527ed02f636684530842107c2ad86130c4a1ce437687d105be0b8405f80bd0d521d1426188b90742228a354c625063a1f8426188b9118a228c3d1872b0e4e1aa427947e18c6218bc29785191d911ce67728f81090e3dfc3a2831b07fa3de2366cedd0dda3df20d4c483009e137434d843508a61b3478181a889071a043f0828c83531a6c02784dd086a120c37684390c5e18cc41c883f234e205c17080b3000606a439c81b701fa04cc18c831d07ea1d1413a8f4f278a11ec77c46cd88a63c0c24186ed006e1b348ed868089073e0478284829e071a1c3a186a525760a32366c453006e1a0442088430fe6239478186870e861a943664f0d80e603040984f039e063e04782c47b1efe1d140a3831c9e07114c02782e1016600240458eff826603f276ec6310c663df43e882e11e4a02cc0049411227a3dba0d4c04f09ba10e421a85670352120e77284831f0106a616f82e1016600340d480fd02660efc18c47e18d221a1c34980371f6613747e193c51dfd1ce676e84831e69194642f885b233e469c340828d00061944348868d1f8e0c041708f868dcf061c18a870b05260c4c373828d108220ec8e9885d0e720ff478547398c6218bc18d83190e8a04cc78985570aaa134422984ad1e22011420f46e78d223c5a0c3c70b0526168c2d285a70c66165437381871e0620e48dc873905f23c343f08f0508063c061f8836d06a51f8617c86310fc23c0464f8f078e6a3c5264fc06328211f8617c86310c66032c0968131064a01641f8873506b23c5435582ac8e731c2c0c38f031072469c37386310c661f847878f7b27ea3eb43e887391e451f86201875d8c6650341f841878e1618c43198f09030e3ddc3f088392372469c9fa8f970fa23c7c060813100e60164a088f6a843f055409641878dce3c24385829306023e34319818706b20e441f841879f2a1a341468843123620e441180c51f1a18c4319821f195a27846608cb7030e4f2439b86df1f2e1c8c384421f9f2a1a34146883910463e34319821f1afe29ac0c383ef0723101479e4187818a0a1c2d285a7072a0ea47c4838106a20cb4158804d030e00c210fcf950d1a0a3441c88231f1a18cc1c883f507de0e541d48f89065e0cb43ae818b8ebe062c10f913e87233e54346828d107e1a6443c91d51f160e3c1c887731e0e1e8c1108c9e9e0f18bc1e092331b151b9e38582930bf617e431983c90dce0e541dc83b7066a3c1c78483011f2a1a34146883f0d323d946bf8cad07aa0f0a7b2c6311ed20f746e18f3d1f160d747b593f328163c7c7cb940909da3d927b4c63319820f4c1e14f0785f60be43198f071ed233041e993e69ed30f741e88f689e0f18cc6bf8cad12d60f546b746e785261b9c78382fb05f23e0c6c891ab1f060f544b58d80a3573e0c3198cae9f0718cc7c191ab079e4f9e4b58cb0a3573e0c3198cc09f070f6c1e68f6992d63682783c6e70e163c241808f950d1a0a3441c883f237221e47834f6582e23e42783c0c5050e0bd439b866d0cea19dc7cb8f071ed63da401082b1069a3d947c483971b213da61e485a50b4e0ae41ac837f1f160cdc1fb838f0062011c0268ee703e23cca783c6310c661aac155805900c604c478f46e78e1618c43738f770fc220e48d388650e6a3e5a3f0c7e31f311b9e38586e71e0620e442191b9234e246c78388651eb21f847c04f5985863de411a8f689e0f219478383071f053c0e14686910d1a3f1c1838f168e73056409646e78e164fd478a8f85060e0e647e286e70d1a0a3441c91a705bd1c2e1498f030e161ce2482c4051e6d1ce631994130e723d6c9f383f91ebe50344824739a8260c8c7ac86310c6604b4a078f1b23564fe41f7873907323d7aa09c3f506424f9e7ac86310c5e18cc7ad830d27ea3d9c3769413025a3c6c05d93e7027e4e947b054138dda18c4319813301da4f9c18c80090176217c78d8849026201cc7ab94118d560aaaa07c6310c66) (ReplayFast.packedGroup 6 0x217c42d865d07ea16942d386330fbe065c7718d3927ea0b2c39589051f320d3c7c4875b057e482c7b583ed1db6327a771c3fd032d3b6e1ca88470d12475a482c62f0b4e18cc2ca93fe832f216c76d83f50fc218bc4828d3927ea1cac3e482cb1db602d4099810702fe3bbc02d86310c5e0afc36d8f6d0a9e50442568847032e039269cc5a50c5e16543cd87c8920b1f843178633006a241477747df90be197442d8edb1dc63d7401e8f8b07920fd4044862f0c664fd439587c90f0e0d4c7d28691223e20e441f8841234e46f43fe87d10ed61dbc3ef8f790eb218541df8231075234fc69c882719313b8e32e885b1db60fd41fe8ee30c663c02771cf5b1ed61b2c41c93f52372327c3954edb9e160ff4784485b8cba0fd442d4eaf866a0fc242dc63310b5247e2d2862f0b2a1f24164879a8cbb197478783f71e15197632e8ef90cba3272482c0a904e919761fa87e102f205d40998905007a197448f8fa91de23eac02d84630d96022c5fec7f31081247e2d18595092202241fb8f9f1dde3e842318d0e8cbb02d41fa862f27ea1f24a0087870d2a00f40998089123e1a4488f8839107e21048dc91a7237a1ff43b580e501c2197425683bf05ca1c6c37b8f851eb23dea48fcfaf07ee3e92482c3f50b4a18bc2ca87c90f3624141fb82c91ebd24161648f5c90bf1f341fa86331e820fdc7a1885b8eba3b941f7873905760d4a3ffc03d016a1c2e48f911e89db05743f04483821a3c62088c1110e150f06456923e872316942d3838307023b943ae433983924982148c32d0522447a145c723186508d61ea83dd1add044631981111b220f5465741118c660f341e78cc0817b0f6c605408981120ce405e80d505260c841858111046a101478c4235920a1b2c41d885d07ea472c1c84111a7e6032c24182ce81130ce41fa80bd01aa0a4c190830b08124fd418d823501123d6c78d81372396217c42d885d10921fc43ff8197193e3d5c08882c51ec61d0c3188dbf165613b40bb8f60822302d47ad81370c6218bc771803500b6022c072811108a612b4289854f1ec108d61458f96811302f4365883b10ba21043f987fd107246e401e829306720c8406a830b27ea102418d83f51e2608d48e58f8b07822ff4773813500b63c140f6808897fb1b2c41d885d239620e48dc8c9f1ed621043fe883f10f200f431982c51f263abc0f680a9071e2ff4a0443c186720c8405e83f5052603544b5830b27ea102418d86cb107621747898839237208d48e58c9f1ed621043f987fd107e1a6401e82870dee17ec2fc8395076e0cf41e082331e663b6c16282031d5e3e4a76dd1cb05b23b9c34a86b9026a3c0c4b9867e8637032c78642359e423c7c18d823506323c740a082c51db53c4e7af8f8d0d9620ec789885d0196472c7914f138c6218cc7af86cb107621748e583191e4604cc0a0812900d23bc2145cf671e5e1b2c14591ca9e231ddc9484f0d8c6218cc9f982cf02ba4fda757c0b50c6218bc3198f0d01ca12b413980ad02ee3e443a08eaf09da3b22786c62f0c663c1e099827286373c7c7958f2f0e860c6a782cf051e3e3b6c0a083189e0b18bc31982731e0702d406a86310c5e04cc0bf831901ca3b9c256805b01163bf6229854e890f46dc64f43399dba02f406a8293090e0c2c77283391df7327477cc3f907ee3e2a772c63307520fba243c339090e1d7419187e11dc33d0c328c3f71e810ce614980bd0c6218cc19c83230fc204b439a8f371e323d543658839234e1f4479c848785f6500219cc0bd01aa0a4c18583131dba18cc51d8339090e0b9c38583ef1e850ce637b82890c5e18cc3f0827501520b3c16c86950d7219fc19c833d0fd60bd2243c6310c663cdc79e86cb1076217418c81330282121c9fb86509d1716ec7454edd85260d4a759c3d507a60f3c66c4c9d9f1a0ff47ce491f993a0382471c83910460cba3f0c62f0c6609da3e6cf3d07fa3d0239cc5fb0bf216942d38633076e0e041f8472b9f2e0ff47d142b7856e0e02393c1ad04e91c2e31986e79b0232c41ed8da08d9b017ca0846518c5e18cc09982771dc1121e3178633026604dc13b8f18843f199417a41a981760b820c3c63307dd02f631880bd1e0e061c05e81a90e1600dc3408839237220ec42e8293234e087c18094008843017c156421f862a0c34185821f08424fd4318862f0c663dd402f82a705560d6432a82df072a0e647d683ed07ea0c6409981470ca1108631886331e1a18cc2438f2f0276247c18c8395073a0e641fa8f9b1f5a0db41f6421fa7ea3e120d4c0bd030e0c54385829303520c3418593f51f0a3bf4210821f1e5e21447ba86310c5e18cc1628fc10d0e0a3441c883b234e217448f8395073a0e647cd8fad06da0fb41fa831b0e9a19469d28fba843f18c4319821e8c4b04cc09644878c6246220d4c0bd03520c049fa8f14835302f40c383150e160a4c1898625107621740d444838c6218cc0348130835306a49fa8efd084305a47aa41a98c6218bc0d4831b27ea3bf47e287490e963f043e68fba83530fe431983f50b4a169c1fe8f9d07de0fc41d48fa328160e0205ec70b030e1b9c32880bd060206a424384210905189614687e30d1a3f1a210c13302da108418e4483830e1c2c3738651017a0c040d48483090f3bec39f831b07fa3bba241c70b030e1b9c32880bd0602))))) (q (q (q (ReplayFast.packedGroup 6 0xeec75783b8a7ff1c5c3da4f95a32a3fb47ca53fb8a86452a9fcc2db06154fde338867b0f0a3e12339c66b0ce61b729f9c6690ce21b72032c2cf00ca0b6278ac671082a19dc20b8f14a7cf19ac339828505061b7416852178b6e485a9e9c5e7097d4ece0ef8382a74b01a409353159fda1ef202ac05526294e7e2198431121a012c34b82d8a72721cc1ee8366a71706748d55367815a0b5a9abc19d266b0a4c1ab5331a7660d4a995c0c1024d4c7e0ca834aa6331e0c3c09134a38b171c8e2530381a20bd297fc09505620b3a263c283050e0c2a260c4c10bb6131a95dc3a906194ad61ed8dcaa5670a4c4b5528588f64a1294fc4fb0c114a765e3838b1bcd4a4637b82f4a51316642cd837ea2c3166c2cc83811ef2458293ac54509554986930830c80db0b4403682d8a4c319949e45247809e47021b8c37106de16ba2cac5950c1148f634d857ca3e74f443de51ed8a2a4e4a8ebc11b2655475617383b8a39737441ed8d8a811f0d9c1b583330d5e023a8d6c83126cd46ae1c5877510e20d9c19583548a1f11342874fb585463ed27d5c7731f55464e31884450d5945861588030a2bb1814284513d9c52021c5a051019dc60a4c97f80b0a1e70f6c95c4fc7891e4c0c2464fc58d362e7264ec44519393f0e293841b22c218e27e0c50b0a1e11142ac4fbb9f7646ea7dec32108113eee2e4928880db01b415c4fb58b8a07f43ca807b0d8a0b5a7d9c19d1eb93ebe2d187b89f5b25441054927924e1d527d5c1c922b53e96364933c9eb70f441e68e309d673acc7ad8ce89f47005400b81269f43173c2a088d092ab0f544aa858323093e7691e87949f2f46547f68f96924f24944938fed116a1ee47cdc5dd26693e663c1844b22f525563b983d507fe1bd444585eb12a92c4e2f48b129f2f0f547cad2b70bd6496a7c9c3cf0dc63d1a7c8d1951fda08fc2f592b69f1b17141c687948673171419c4f8b892e10f47b44f898eea1dcc71e4f8785260b3a7c2c4150ac216ba7c1c66b0ce61b749c34f8181da03cc0184f7f8b9a06bc93a4f7d8676066e0ec819a8b5b16642d64f7b83ba01e2704ce0b0e4638227bcc289050a0e027adc3cd1eb53dde248848b1eeb1a5c8e04f738bae02bc1054b638a6214b428b8b62937f272c4e680308cc327044df8030812306dc990408f8fb21982000c08f0002024244fc5290d92227a7b7c7731a9f1c8c3de92111a9d3db60ef931e93cf27944f380309ed7150c9594f698ee61e8c39192e89ecf173c2a0864c9ecb0f3c1e58c5c9ec7165c3264f618c563fb446c85e3256d3d7e2a2864d0b2e166c284860504a93d763098a129eb70f2c1e78ce09eb318449384b17a1e6440258ac5b5162d227e2da889e910f16d4443471b8dee1c6a1b2c1e106c9203e2428b148abb1714923418f8aba063a3eec55d0fb9127e2ae880e8823104424f488988222222408c40f1021110e20784429eaf076c9cf40d38952034a7a9c0cb05d91fde1f387f6851f09ec1474f4f8b66183494f4f3783b63cda48fc5c7123d10a62e484289e8f1e8c1e792b69e831c8c9be87ba9e7b1434285844d26ad3ce647885750ea934e619a829b053234e279bc26123e51ab62af86ac89e3146c21e84f09e6b182406692b49e6701bc23984509e5f089c31987ab0c461822796c22704a93cae12f81db0422401490a4f29892e4e2a792c7a327a53c8e8d683f707f24252790c77727953c7e2e3861923513c7620b8677082a19c42a28f169e37104c20a85cf0a9a457278cc5491dcd3c5e39885069e2b1cc42874f1380f605ea787ca5b1e1b1c8c5354f0b8c1a06fa784c413082a175c2474f0587b61ee4781c58f04790ebe1d786089e034f241864efb8f56182277cc3db26613bc645f88f09dcf104c20a80ab0bae122a772c5d90ac210543bf81df0b5d1c6e17d871a9dc70a4c19082d89dc32a9c20d8aaa9db72b2c561841b15a534ee1c6937e9a730dec15882b3054a45b41db4c9d823612a42844a05887a185c2e1841b034615b444388cf118a34ea48fc6190aed241636993188ca3194468947cd87ae48ca3aec8d31ffe4932393c62f0c6609ca328c10d1611168e2ee85eb23d910e6027869b087113b603d8152832f0224686816f82de13b40cb83f528020d4c19a85fb0bf218cc1f887e1077105be0b787cd07ea247a0b7c6510b4619dc27680890bf617e40b782f1077505be0b78efb09da0fd43198eae8ca305bc77d819707ea03143ae45a38e4e05bc77d84ed120a065c1fa862f0b4e18cc2ca865102d2055c2d18031009a4ffa2d1c5a30b4e18cc03c82b107e11c9e27683f50bf618bc2d3863306761c9c0cd49058bf617e442fc289050e0eea3f0c0c5140905be0cb816f0ca1197613e919289db0fd431983ef09d919461fa87e089db13b477045a58b6649c2276c19707ea18bc3198efb02de09da1c8c2c107050c6e0b48276832f065c328831b1e323d0c1fa85a50b4e18cc0c383f1066a0e049f9875c863719440cb83f50cba217c2768905193a17ec2fc863306360d3c0c383bb27e60e441f8431b86361d7242fcf2107fa3c7a32ec3f50fc219440cb81631e4619743ae8ee506a519460cb83f50ca23be43f0816307ee3c8242dc16302591f7e37682de8e7300f438540e381c6210a395c7f110a519763f08175120a0d3c0c382bb0e710afe2e0929c832f) (ReplayFast.packedGroup 6 0x8da5f8c19d28060354a34484b8a5234f43918497087a231c97485e30b2120b68dd857d0b922432361cead24fe398a351cea724fe397a339c5330a5a3a1a2f2c51b1d411166339915287f71a6c8e043cd831630b2154cc6f03171b0c2f2818b05521a8c1e684591bce523430e93e50ba6377c3268529269a15146f043cd8eea0e249a142a9831602a42f286c30f0e0aa435186c9079a0c8c1fd8d08879b114c11c8f2307e24c8405481df1eda16641e646a38d8617940c580a90552116435183231a651a8e11c934688b3062c3c383fb9eda174c3e443cd9e461164159836d274e1b749a090aa8553170431681d50eea0e2489b8fdf1e7e4824418418b879a0e345cf86c30bca0f341fd8389071a50ac11c882d077e0ff45f8818b17260c8ca32418b8ee61b242298787066a4e9c0c58323171d062e84e90930dba062c35182b30fb2421c42582a897e308e45ca832307de425a416c3cd071a2ed21fdc38d17610f362f286c30b82085ca4683cd19121b24416831507f62ed43b98e3f240a24fc4a08947232a3fb4a4588b5230608f43de81070b1a1c8c3a2873f08d601ec0c1817b0a96151406a8f9b17e10fee10b85c107f62fe40ce81a3238a372a644c3cd1762085c2e083fb17f206740d191c51da90f3664486c928720f541e88d7f079242ac79182c323de0f32644c3d51ba932161e8949298b31a341464c53871a2e822f2c6c30bca4c2c62c948d0c3a4f942e98f6d0c9a14442a28c8507123174629934d18a932162f285d31eda5144a314c598b82322c647861d27ca174c3b983d519023db43268c590a8a0754642843d1ec2233c624920726423ecc644549581ee05ea7cbc2b100f11796a4a8b6b0d8630f41fdc1c90b8218b43b983d51f2e377449f88190bca17ac1fd8794a82f1dcc7cb9416a93746549edc53327b55266299863e85c70b8c9025495871a2daaa2cc5970a114d1e1f88f2288b30b5c90582ce87f70fec95b8459268d2dbe4ec8b6ea7b723ac9ed541b8c6a1f229a1d137268648129a0c3fd21394c2e31a948ca49f10f49ed88eb118a4c2a8cbc3bf1b2139063b98e3f0f2a17749a04e3f8ee6493a704c62301ee1c64a2c4ddd871a07242e0862d0ee63e5c1ea913f127e206492d85e30f2a0feca0d88309a9b4b44560d13b0f691b0e8cb948d0c3a174c8c0864d0a8a3db4a4c86c31c1e1dcc1ea8ddd226e20dc7048d4c8d87465ca4685d30c3a4604326854501523db4a4c86c30f56085c317945d1efa08440e285a103ba2b043b983d5047a20dc4b087bd28c60e2472087231c7d2b065618ac11c8a0a9401883890dea1824063831529291b0e11c83ed04221b0c0e28e2924fe3912a4cd48d0c3a46046174f7d835a3df2a4bc17b030a150c0985495819a05eaa49c3d51afd10ae2eb81b5085552461df8c26902702ac4094f5b87aa3d6a8cbd48d0c3a46045d3838d0b8a523430e9181232e30bc10b8bf9033a068c8e28da6a32f0f546d643cd879a465aa47c19d240152363c387c8a91746547c8823f042e2deaa44c3230305521e8d98bd6a90b0a2414383b2a86b44bca1a8830a90718847dd5481a30623c2a3fc07b033a0822a3ec29328bd51ee2e98f6ca8f33dfc01854778d3646a2a3ac04d037923364668837047551ce45d855ca8db041ca36547185260c8c18948a78b8a0e2c3ba88a6a8df10fc943546d864605eaa35c49725e551a60bd83231a193ac675885330a363b1a758ceb70a423ac2217c42f09c5519e1928408942714a4509546587e2425aa31c23907e2429aa30c0dd0836248a7bec2291ef9062e196818b065d4ca699484e2a8bf02a4191821105b20b3c0ee865ea8bb02940d982088deb0f440ea86f4a8b7152c2b848e191c224ca8a0d141047d50d60e49434a8b3128429f84e4a8af06745045455836e18642e991baa8a70b9c1dd545187a230a29bac1891061498e039812692a3498c07e442b88562544931937500ad4cbe289932ea89f23aca20913ea89b0e345fc4f638c3614f47b19292a8970e345cf54498a7a1932a23c5d30c9951162168f1ea88703040c254418bbe18ea506c5bd141949d62a59274a4630e34918543f8bce12f2a1ec317163545f68be8adca5fb1b242e088bb25fa162c902543b984e068c5cf543987aa35aaa1bc389071a2edaa1ac77507a2062246bc80d11ad4f4e46788d51fda22fc9e987b8a4e71e0c9395433862e3732904c59111764822a18c1df015e45922b5c5c10c26106c2b5878d08c9505622285410b9e070ca0a87b4a46f14a491b4be9a83e2fa2a17c19d06ad230e1ff8895118550b65ec9423172d1f9e3f38792a8570f545da54298e0212aaa13c51922a9509608587caa8470cd476e5421915a1192a0fc41b115d50762e784450a82122a224c4150891506e22c8590a8330e2c6ed4a138c261b24509888722be162c4a09204a82f24fc90241c38a8211142e781c31f41505634d869509114bf645692fd08c9504e44783fea32f0f546c85141a32e053a457d0bd228242fa19cc339115e207a2c2c585116550462a291c8a81f15142b84de99bd249fc703540d85660e02a05c77507121e4aa04c3170de94bfe34a86dca2470a4c19192fe8cbb223c0c4c38d11764744438855d226234ec1fd836706d61d6c0c4865c9caf0f541e88e568cbb0ccc891865ca803211c34483329d5f)) (q (ReplayFast.packedGroup 6 0x342c49c8d0907a61ef43918d130a8a4b1c5844d3987c234e2a34cd1726b3342468d9359192551967a48f4b0c11518e2de863ea8af23147f684f4a8a306748e2544f8a0e142c2268126807700ec11980e0a84b02d4072534987464d22a0fc3f5286e3812a0cc77706d550360ed826122c54f4e307852f0c794e5e0c981baa52f098c0ed9297272d3e860578fa098d714d4635534587ea062a27ac4f709ea162c966528f82423d7c13385f30bea14242d582548bbf23ac7f68f4711de1dcc0e683d3031113e62918d2f11d6177c9474241848208fc2c6858f0bd217ac27c92110f7d233624b8519021a185c06e8217047623344178833116a20249a2539783b6098c12d539587521cda9c5c6230ba6193429e8f8b9a3a4e2c68c484b8c3a346468e8d112302343c29486c9272e2e3c4258d130a8a4e52425c5c10a521dcc3158f8b087a212c6858c8f038a07241e4913319254e5e8c08d0f0ba64c3432685451a254e566878d110ae2507c68a522ba456088c795538b9a261cd439190a0a6e3492c685535f862e34629acc9d91a394d360d18bf8a68f09ac7b653438c22243a9a0c2110582102299ec6110c754cce0ce81f108cd16261ea8588a63b077c98ac77f1ef116267f691950b1134be46291951a5d1a8e41986a3119215fc27b528f8c7a18fc2ed928e9eb701c40f5494d8b962532759cf5b1d653d7e1338f5e833708a40cd53038f024c727aec5b51eb90d9611183648e031c04981489d86da0ea43f5889d05e94c4e2e0933ca57b188495e52578716495a986c517269947e62e191f89a730a0c69c516b83c24d7a77cc5b922d5281628b8a0489e70f6c110810d0a463be49ec84f2a60f0424a124f0584423fb48ca87a31e094c161ea87231e054bc635f82f2a43b075490e52cf87a20f54729528f8b0623322efc5df0c79233608688cd09e94a068f592808b1308fc12085eb0b114596291863d22ca23aa781d1951fda1eec3de85eb1e054a06475863ca24f449c31e51dda3ba07da470c8e10ed549ae3de858b1e81179603d91e68a1f128428742a98552179474742a98a660aa22d1c5bf03920f743bb92710b46177c89f521d8eee44fa8e1c5cb23854826999895ea3fb1a2c9435165918a46540868241047e16349475157a8322eea865c38d178d425e2d181c90b7a1dcc7ca944ea12707141074c9d8a863272843c41b25013ed614983509f670a4c68e4fa5964e14e46e34f89862e36327a6c56126e13cfe29c863e9d134c544754b5196a2148c7444e9d9d3a2d4429c8e8e9d5b1b243a74ea189ce13a4250855696ab14d428d8b549d3b14d42998b5883370d040cd4e9581364592731c4a10a15397e38c87b49cbb4bd42724e5b89da083a1bec63106f938ee9c588ee9c0304349834de98b7a1b24a4c853311de515c9354d2f821a34ba1b4cfb506d13786043921c9a5f4c142c684f699131b149ac453b894214ec99c4c6b810e05425f8c07b24c913ce4199195119223ac9ca84f297d3125c086930c8d4720cc8ca88c911d64e5a0c5c18b17e1179629985e483172fa40c543cd8c22455ca0142a98a423a220c5c6a3031618b41e68c6b1a5e17041548e971d2a18742e9864d0ab63a6c74c85110a8a1dcc749843d0e463e9496742a98d4632242e98d2f0c3a193428885450552185c10b818b1bc23e242e08c6b1bd21b240548e01269a3a7471a9321083607541ee819d1eba233c9e9919501aa090ca368d0c9c033a9c7518d339a664c826f4cc890c3a1a8c2e9864d0a8a062c6f08f891a5e17046358ea51d5a38ec75083dd03aa10f47b088cf1f664c826f0c6a328f63222699c43d033a221a697c18b191218746994c718b4207748fe4c6b879a1a8c0c58d2e85531a8c0c582a918e24d346354d3d889616ba699d1811b2534be2e68621240e38046fd91810ae2381c7018df90a2215149a68dfc879b062c31a83cd1ab5323e39192f1249132261e68bf18316356a5f5c59926250f3664783cd0d46481c0c59321033a36649968d94879b0f340c58c891b361a8c0558217031616f4308863b11d623b48ca878f17d6075411d810717e24c825f5c6a30156175c99d8bea991f062c6cd4c8b83b206b41054beb831635ba171c2e3241915be0d1856e8d47062c6ad86a317d3062c6868be38e3203dca3848af834637fa361c01b005a06ea351c18b291a18748c086a317ca2fac5f185290d922fb43618be70a8a15c45f446c38ee61b242948497087a1c8c46592e90e061e743da46a3831636540c583cd291a18748c08c8b1b2617140e487870c5a1a8c6ce85290d921b0c3b9884b1a5e323c6998545115e106c71b9473235934ce2e28e9d1c6a0e2c8b54d2f803237fc6fe81a31a5d323e294861d23020cd49d38d970a8a193485f85990b36503436e46c38a523a9c20d8a05115e151475146a3831618748c08d9303921a8c361841b0a521b244578a050a8a34f2645d48d039218748c0818b0b8e322c74d927f1cb637846fd4c8b991652342e3861d230234cc6478de19e3e451c34d91de991f062c2b885451bfa18b40c581c90b8a380c6478e069a6715c42a281c9031634cc69ecea324fe3972699c18b03921b0c364862d0b8a10f46f485710a2247140dc8f1f08324a142328f4d219642ac454878b11b1323e3b9884a9917523430e91811913062c6c94c6f833a) (q (ReplayFast.packedGroup 6 0x8ec47585830c7153d60298432a69b085c2dc934ca9e7085c5fc54f184a20324a27812ca9df134c94254ed8b9a46a249dc043127546de8db86cca9d7012c9a954e988a602c2a73c0a922850ce60e485c5071a1b2429b80870672483aa72c26d0315538e043838d0a6e1b241ff888f115a4744a70d417241d537ea2e8030a6a3076ca2e90f9042208342a98099035a4d42a6ec2671271536e0e69256a9b30f5478148c9a04e118488a44f5906e258441988c9021a1c8c27a408180e604aa03ec08100f9535e1c68f92919f233c7ae54d584f209dc0ed92c4a9a735042d754d1864e02a40bd44f7887a147c27b54cf86be0d842c854cd8f461eeaa55d4ab26dd532e3bb92a0a5a31e9c96852cda59a13c2a64c1a30ad9531e1ea9232a98b3a2446954c380b6072c0fb48cf919e231499754ad864a525e13284088adf18542b7548f808e02c400f80fca86b18540d182369187230c26254278c2e0374a13446788ce06740fa81f70f1a4bf2a09c6210c114e7e0ed825f1e594e2e2ec922a814b029410752d383b6097c80292d324294d7e5f48824a5cb0714972535da3a2504a936c5d524d94b9e311871925cd4a7e269938c86f713fc39a434f869e0d12142c289050a0dea8ccc6ab0dda525a47cd1b9234e466432a88f8a3371dcc3de4f39862e229429c8f38a2c703749ae891ca1f302bc8b1506183b206b48cd5037826a07da37ac2170de93f66144828707793e46664841b199d3d1e25e873b08c9345e18b8b2c98e303340954bf1a06e04d47ee470b8d1a1c2a23bc47700de11424ffc69127e125566c08cb107ae35ba328c1d918e10b8e128929e8293037490f8149033a2fc2137cd171fb22e3c171826d04c609bc61089551e8e1944322864b1a1a2c2450189ff0f82347468d8d1906520e2418b8d091a0e0efc9038d0b0f563df419a93a71f22041c830935f22f2453c35e8d0f0dba14dc36490f8a6bf30845848d110202411a830d4ad22963cf4080939f014a0a640d980569f232c241df8d0b0ee6324c10b823f1f2220dc402896122721ef4688871d09424a4ca27859d04560df2328c2e30c9634346498b091a2604b43288d1906520c5c29290609e8f343464983d51a39255668e8f4705c609bc686826319260f541368b090c963464194831712aa0ffc4458f030e8243c27eccd171a3a341c3e08d1b05c63f6464982691a1a0e341338b0918421dcc1df938b1a1207341e98189111e4d7c1ff538b9fb2324c17182691a1a30841df87f71a153f6661087c11a36085c68e8fd90f8a34327ecc1c924fe342c2e283d5286a341ca26948f1a113e2e2e18a1490970f9c7ec42e39a321f0468d884b171e1f141718d1c9097212c7a3c7c11a35212e4258b090c3a3d1a425d3e510953d1e9c58d091a321f146868d1d07a60e247a38f8b1a1d530608392969e8f0c5c7a38d150b6e1b248c2538b8f82346c2e987c51a1a53048f4938aa9831f0468d884b0f82346c3e28d0d271734744408d0f07ea077c2e9820d033a084403d8b091a320ca418b8f471a2a227c9c58d10a97f04849ea4411846e487c06b8410a97b3eac6c554bb844a09528eac031054a475242dc6230e32451a148c24f10b503fe07f885305ca000c006829081ff467c43380fea22700dc21091b7223d438e34693eea1c3444c871868b21c1444e349868d222552e60ed82631e5952de4628fed2492162c3db54b58ee61c3aa24c61b289152ce296863ca963408493b8049038152be2cc9492a93b527412d54ad8a7a398a0fdc19d03f552aea2b88ea8137077404d916283f307341c581f8a95303c407c8030a94f0efc6864493892623e291ed23d0afa46ec26e85c925d9529623d8430a48f1a5c923508d872e0e748464487890e447aa51c139206d1c1e39f870686631d6c1985497855600241705111a222192c85c4a15870e2852907c5c3241d51f602984e2a5a70584958c22304a94a3e9698f5c97d323148ca821717d115262a2928e8967077412f811d04a9112605585d70c3e109425985490856122c0d7844901de4ac29c9c7772725353e28b8d4e9eff0084013812a991f145c6474f6f8a2e3dba116c19304590246048826b0156175c9a39163041207647bf80f328fa07027bfc26b01560c94048916303ba0764a0682090bae4d1ca3e9497002e070263ec60d0c1e184463e409181560c94048813185060a14167409184d604c40488a22826309ac0558f7f02623e040ee9218a9430c343da91470f520bd2505c5bd14154f7630894030f1e23b431e4131815609ac19281850a8605ec2af86210856458c104940d0812169c0ee81df02624f740668efb07e5527e1339180a7434f4c9d0814e8e1f16f436486370e1e1e42a4ec5d929270844106806900924f72a46c5650abe07027d6c5cd036a3eb2a45c1db200a09540c18223242951ee02d8035026a022aa39d229238951b600b812aa82f160c2c6846aa5fb170c2c681ef08d50b8ea468d0d071a4bf4687941719260b8c61052fd8c3a3e2e68691811ece3e2a171c773077e342c49c8d0907a60b8c68a8f471a2e177c46942e3839a0e343d782e31a2e0624687861d111e46041ff831716113d1e2b887c51a1a3d1c687854d0a823e2e5848329062e3e2a7a3c7c51a1a3d1c5c792071a0d3d1e2b885110b8e18643b9838d282e4bf4649895b1e8e) (ReplayFast.packedGroup 6 0x2cb20ebc1fb249a075a0fdc95f11e64dbc3e18dc883af1f0c6c740bf80fe1f143e18dce80ff1f141f183e507921dcc05f807f03ae35e46c58403249a07341c587a312b638fc6b291d110e21b14a0c836705460cac16b81fb06a9075e10383e30792075c6c48b2725720d967ff912483af1dcc3c3820707ca0f2430681d70f4606fc29c854e83af0f8c1f28d6d039a0e2c3d78c2a80ff1f1405f8773040e0f8c1e4807f163a28cc5178d8b1b122e8c29c81db26de23ac7f685850f7a361c6ac871d21f251740eb836504aa3cf411285590a1e00c20ebd45d145e28cc0918125006206b40e8c3570526342a05fc5bd0b6e371203fc3c92572257c47987c5040e01fc6e28f3f164d01fe1e487a30ee61f14103807f16522b7430693cb03b643e4590407f87924ae44af88f30f8a02fc9b7807f0c2a30da05fc5390a6e2ebc90d8da880ff156c1e492b912be23cc4ad88ad1176256443e895d0f461dcc31587c507ca18e46bc8a51149a2ebc0ed8d6521f230dc6d4821d0d92481445987910ed21d9c03f856b0dde02fc47e859108d607440eb835f0106004c94388890e4a1ac247ec43d087e23f22b5c21d074e0cac24dc353052609ba03fc95b115a25648af8f5d210e15ac24d84990342069403f946ea437076c87c4fc9826e3f227c1c1c1002a51b2785c8bf097d38ee0db921a9b7f1e8c95b8fff2731289e5d08a27176928fe1e48d7f187a375c51f8d6a944f2dac9a18bb28a9f2c6c57793431659081e2a782070f8a3742103c54f07c6545c3e187a3040e153c1f283c90f8a35e46e781cd0eee49341c585c512b638fc45d88710d8a50641518dcd240a4d9c6d442078a9e081c3e28bae8a9f289c1038b9f144e153c1f18c271ad636963ae8d58944f0f8c3e1854f040e289c2a78207079236945da8a3f187936962de854f0eea0994193820707c60f246d28b6b185630e40e6838b0f46493471f895b0d8a1b244388c2f2a1a0daa6d2c5bd0eea184451f8ba317621e8c9e581bf174e144429080ad264e2eaa51fc1cd0716234c71d82ae944f2ecc6c78dd70eba30ea2a7c3e50a9e281e3e18d7c8a9f081c1f28ba11afe0f8c6b687a307924adc4af88f311a630a2103c3e307ca0f2496995151b4a54642a782071ada35fc6be8a2b0f461dcc2db922b0ba63c2c6bc42078a9e5464a8a8da503b60994969900507c60f941e482070c1a16cc5138777299628cc50383271f060474a454a2787920f8c0ed82652a2a48646d2820725a618342d98a270a9e4014535932128ba06740d6932d006236e408e8be32a21289e6d694cb1b05081e0ed826524320f8c6df8dd11b1636a43d1862b2a2a4b4c481821d0c2a36fc2018a530a9e156c13281db200a49344ac915f11661254990945d033a06b41038f5d006236cc29f91c88a9f36940ed826524324b4c1f183e50792299c5138a2f147e26dc3bb87a30b6a18540df854f149d54666d281db04ca486496983e307ca0f24a8c8a67144e28bc51f89b70eee1e8c2da8615037e54643e38a4eaa3309940ed95151b4a486496983e307ca0f249c58a2b146629ac52189bb0eee1e8c2da8615037e1f14529551584ca539c1f195151ab1545e3e28d8aaa2b0f946ab8d692a2a36fc6b25515a5a6309c30a890f1ad54b4e969826503b640141f183e507923694a8a85bb2a2e35dc6e58d890eee1e8c0df86111869545e0ed94078b9a501aa8ad219147e290c49e8da6a5a709940ed90051b7e293c529893d1b8936fe0ed854f8ba6501a103ca53149e48ac0ed82652432401410381b3035a00c4259811d0bea181ca45817b0a9e135c3da49038f8a30da13ec27d0d56240a6d2c1db04ca4864a8a87c51b4a4b4c6d48dbd0a2636cc07b826e9b4b54540ed8265243236fc6d285211b5536fe299851b1b7d545628881db04ca048412a8605044614242858597082a112c79586790e614b4e2888265080602a40c24a0784ca281c0ed9219200a14441f183e5079206fc31c87a311d628cc5178d831fda4b4c49e87bd041236246c68723033a4cb49eb853f1b09281e0ed92190b6216ec1088a3f14864b4a1a4ca0705e219d41a4551396fa1e6a32fc2cf0cbe0b62a88c32703b602a499094d1200a09540c1804d0206135c9294f8381524864990945d1f0606b4018867123230ae48c8550f864e1022a73c1db29cd54361519366aa17148439194aaa39b095430291cca6fb1b2471f520f87a607349078f61103148be3ba83d103aa3c440c491aca45b0ffc917920ea3074d740fe4f93862e0f4c2c2922c8cbb0e2c0e6877507a63e4c32e83fe929310f428e872326fa4b224a3c0870d9214dc90289471292460c16e94e09f2b3e5449f8f8caa13041c89c55078d924322a6cc56f2992238634788e08f031e041a1837e8af706dc2bd4ef3a9b23bcaa82c3890de94d069a091eea38706dc8e1526b83aa21cca0c42418a4a09022c2cfed118a1c8c292926a84830f5412044f59ed216144ac42418e4613d40868240a69b0f549a648dd8ed21d9c46e5503839223329afc21726be487aa80c107228147de2e191f6a9ff037482552bf821a147c21e81c9257e483aa7ec0dd205553ee31a826ea6930e349a64ca7a37e4d2246bc387194d0ef60d180871eba235c9ce421384260ef2a7cc2c906a553de337878306960dfa8d2d1a524194d9e19393668477)))) (q (q (ReplayFast.packedGroup 6 0x160431c491d949225cc2918635082610542aa87c3147e04344f789f713d247a418b891d26de27ec4f588f10e461754244857526d528fe3e186350aaa00940158129149225cc29186770ce22a14397906f0e4627ec51f8aca950b18d44fb8ac7147f09dc85149f19e1e41ba2d2ca630f8628ec531823b0bde29244b985230c6a104c00e8677005619c49f18c7d01fa16942aa872f13e218f44758a3f158e2a141e98584947f148c4dd80dd1e1e413a4f8c01d005603f42918acb15b2275c06e8f0d209d279e2ea848e8b4b18cc49c8ee504f108ee53185a5047625ca241c1bd090508ee52489e713e2275c836823a93e3279c52489d109f1279e4f08d2f0bdd27463918a5a9317021c4c549b58e461ddc3db498b83463f523d7c723259916962d285ef844228ca2d2c5a50f5e17bc2ec9347131517be77285ef03be1764209841720424efc107498b8b4a1ebc7728413003a00bc0cb93e303811ebe00e802f25a606f42d28725a402288a241c72320ee120c4c945a5803a00bc01580250f5e262c4eb86610c6a27442d2872493171ebc524898b042e2a4447e928307a21f0c55c498b8c6a2744209898b1af61f0c39193e315023bcc543498b842e0f747ac91eb0b464a0c2dd88eb147e3c6455e47af9a5e292400e802f005600944fd89e70f5e1f0c4f447af8c6a27441e987af1e3227ac21e851b27be23ac4628fed1e8227da3d7c9b513164b4c0e683870f5e27c2969c4132547172c30f91a8a4b30fdc3d75127a26e1484893525783462852697c4170ac23cba351c555206908ee30882170a4604343518d2f0475459601580250256489a110c22122ca298a927c8f3272145964dd91650c2229242de8a5b0a4218e44758fed23ea29aa90cc5d708261054057848aa3eb1e8c96e5165a2ca294a83fc64b20fd45963e2854e83df07bc2c84ac5950a4bdc56251258b92432631084132351428e28c933ea0db3c3456c50579e1e41627e1c31707fd3d1e291852113053b8612f8a2783b6486250dcad701f636e24b4c10d20d92476290936f11de22b447688b50c1a16ec21e849708363d1c92748a7839a229a3e3c4131e3d1bbe86490570e4604344c2454f8dde28ea279c26728b503ee209801d082e00ac30d854709c6138438c80fa84431f0c11044838346292a110ca2709061bbc4ce85bf0442292429187c7123a104c9f18aab0c1a4dbc27988eb13d23fb49268a810a9e175455289691389281e2d98fc293034234851491d93662b5c29189d70b7e104c10e91f511da1e3c4c0921f123a2b2c06a92e7143508863e182209303104c0ce81a3236a2b4a110c2210dde2ae24b4c4130a364f8c4c0422189061f1c3778a490f4625a4557899d0b7e08844f48a0715021ddc1ec89d125462aca503c633155e079c2a786b10baa2a9428d89c513032aac2df8413043a068c48e8f4f01aa3b8497394a68443120c3778969133a1f1c1108aae92d344945138a071302120c3e38a49003a19dc01786710e5e45944bc896912ce260c0f3854f0c66148439186b10baa2c9c0de8557034641fa8b2c9e1145618cc0f393d514b61ac408385210e4652ac52551259302289c3e38a490f4616fc3bb83d913a24a8c3ae89d2940f26043e38a5304430f6c110925b232a20dc4758961149224ac8968a069303264c241d12524b2120c036925689071f1c4e88483224a2924991848325a61f1c89289d1149245944c08967249626128b2d309106e2584926916515ad4c8e4fa896913f6148c90452d387ae0f644fd52598dde29243e38483224a25f455c8aaf0a462744904d2092499120e89285d90f8e1bbc524802b004a1f0c4be8a811dca153c4f4812904ee120a784c0af0db63c2292bc02b004a09840ed812b04b5486e991934aa3d3104c9f189f0944f1f1c52949d1944e274430a8790957b104c9f18abca24b1f1c52486ef0f86104c55793e3155618348928aa51e322a9c55984971e4a2ae2892caaf08264f8c555860d23d23fb490d912513d1486e2ec854f1502493455c51e9955e146c9fe8aaaa24b4d9455c4fff821a53f2567c26723d11f1e37787c714752b3612f94e6947f18f429089ae944f18443068724940f104c9f18ace92571e8c39187ba91fb104c9f18ad28f23104c9f18acc8e4b104c00e802f005600949f189be8ddf0efc4dd457b8f5615ea358c5cb0efe3e122bbc5cd0aed15ee31982271e9915ae2e6857a8a9f1dfc31981e71f090d9610b93812695081e2dd925883f70434402892a83af1dfc3e440bf815a5222036c4050f8a0f8c1f280bf00da37346bd8d8d1baa4d0c61c406d80da1f1405f8621040e0f8c1f283c903ae481c6b281fb1ab10b5e87c8d8283f7309c58c86110b7a14e431c88eb1fda4ae46b541d78f0e0f240fd81d7144e2e8a0ebc7870792075c16b8a3e83af2c7489288ef1ada073496381d71b050b5e3c392b906ca153a0fdcd791b1637445948baf0f46073496392b71b52256c0ebc5c924ad02fe03680bf0f8a081c1f183e50f86363c6e78b2d1afa375c926895f11e644945d9807fa40e35a2036c7c507c60f940368dcd1af636346e3807f017f1f0c6e9407f8c1a243c6ea406d80fe1f0c6b584030f8a37441f283e31b2228fc51381db21f23ecc1a983572762199c33786dd00d901fe03f80bf040e0f8c1f281fb03ae281a0fdc5390f86) (ReplayFast.packedGroup 6 0x188c6a649898b8237824c2c1cd2355260e19091008b87170c95e497f850a34924becf6d28bd25ee30e94149143103445049798b6e421a4b4c5c52899259e2db8a1292cb1dcc7b0461383aa4e4a007c613001d258e2dd949889ef1edc90884f692af184490d49198a5e4e823d6c1db279a45a2392cbc703463132377c7ad26051a8e8e989190e1919ee3499033051d17be1f5806d07e5177e28a8b648a3f2b945738c010a622fca27cc287002e00ac065825889074f0c241873f0e86431a241d09f0e76427215fc45308a108ee85b90b90e7a42ca110c6ed073a0b7a087c0b5021e255a10ac5d904c24c3a06dc61501b6069411b412983be501a07dc26b2a1d030e52d8a490476030c10a80fb0cee19c439789bb14d6294c391801d005e16f499e84f911d623147f68949044225cc5218813224a120a07dc2150cee19c439780fb057e030c11c823b149200ac01287c515721c8c0c5812912fa043482c42bf8f8a2aca07dc0c30476292407d83f513a6275c0c5824112cd03ee33b86710e5e030c11c823b149200ac01280fb268a04a44c1810d20ad03ee06183f50cee19c43978635047208ec524801d005600940c58129057e03ec07e851f130a3ffc50d451f848225ca15fc3f503161e1c9f986ef0d922b0c120897e842b1c942ef82bf0bde030c11c823b149219dc0158671004a1cbc33d8ad515b2274410a864b0d462afc6ee89af04da04a428f8983021a27c233dc6770ce21cbc39285df057e17bc061823b149219ec3918ad70c96292411d80c30bde0afc2ef87250cee19c4397867b0e462b5c4eb82390f0e007401786a327e62b0c28e86c912c653943e389b3037a2b4c0d1907c92c7030c11c8a49005600940948969130919ee11c896315ae192c33d86a31585258e3b983d50482351c4af87f90ee608e43c387c90c96274433d8215047a496c2c68c8f0d4626844bf93e515751c962ef82bf018608e411d8a490cee19c45598aaf15721cbc391864b0cf62a94351cf1b243209c233dc78708a6147436493f3222d177e15f930b04750afe3e28a530cee19c42f7872f018608ec52485bd057e264c1358f470c7e23ac8ca88c50bbe261478784f88bbf3d1c52d8e0112e50afe2de81c9057e432489285df267a23ac47788c51fda22ec33d8ad914fe2b0c3648fcd0aba2a4233dc9d90cf625245458fcd14f119ee5418fcd14e5177e3c393f30c524f044e989d7138e1c8c3b9843d0ba23efc2c842bf83da007401781bd0e4a088651589d914d5030e06182210bbe266c4e182bf153a1f1c54c81a3003a00bc0de8a4913c22a8433b8671153e1cbc391907704ce41fc292897a8bbf177c4f0822713a1147e28e851f1305030e4f0863304761e1c0ed80c30bbe174c92f93f68bbf0afc52940c393c20afc1108a9d0c3a29241108aa1153e1c8c33b86710e5e08ec3c381db0c66174c7c2867b0f0a098c32685df018620822efc1db0ba6098c015802504aa04ac0b0c161261d030e54f878701862a4c9f995068ba3231c4ad89488187527c933897b0186174481f42bf93c20afc11085df1e6e28ca2efc5ef0bbe0f8c132950e8bbf17bc2058a491e8e17bc35185df003a00bc015802512c626fc11d85bd0c7e23bc8e891650c6a104c20b856113820e2c0fc8f2f0ad2155487e49638bde4594351823b003a00bc46981bd11de47444b18b2725ee25e24b1c8d311de474431a91650476105c2b08f2f158a007401580fd047603742aa90350346412c1c58a868d47177c2f786351492007420b8561005e00ac4b28523081626949b788ed1e5e22d44d180fd037a2624a1380dd0ad21a8a2efc5ef081617bc11d8a491326177c132899d22ca258a4cec23b0b7a154489688ef22ca22ec89889c08bbf24e42ef8963950e490c4e645df927216f4306855113821dd41c58a0d0a42274a2a8c1a321e90afe4f085ef057e102e310857a857f15ec51d84170ac23cbc4ce860b047629242058a47057e27bc51542bf9376292411d85bd23da0e2428a84170ac23cbc31a801d0056177c4c985d7148628fc15f80fd164e1544a7f42bfa65a08cc15f440b882e158479785bd0816258c5698acb13ae125c28a91ed11d623b447788c5116a22ec8e88a7f0fee2a443ba838928164bdc3ca87671366175c76d8ac3097a2444997499d847616f43198787149234bc4ce8ad3159647b447791d113ae29fc3fb93f71522076c97b89b2933b34bc11d8a490b7a18cc3c3899d138a27248f689bd27ee27040ed85df131126f63fb89bc938b292c47f88ef23a227144f7c7f714452716319878727ee07140ed89ef132526762de86330f0e2a9c4e28aab23da23bc8e88a710fee4fdc0e281db13de2672542d4d5251927de475863893df068c97b8d3b1501274631784170ac2187477d491d842e08fa2e8c9c301ba2a5a11dca630f8208ec52945a58ba22b3a11dca6b0bde298c11d85a5123a291c52485150c1e125c4fb89ef0eee27448f94a3f8b761454307863911d623147948107273e264a4f7c9ef145527de4f783c9147e28ac1e989f6947f1454307928d0d82264c08385bf0c7223ac4e8945693ef099451d49ef9096288a4f5c5150c1e16042c586392622492248ec23b148e298c52d8a4913c21f0c28a860f0c7a23ac51d930514d5169611d8a630b4a24724f4c60f092e4f44a5b87b711d6)) (q (ReplayFast.packedGroup 6 0x1eec376840322a21e5c3cc82c906520bcc37c83110f6a03042f885af00e301c412947bb8806506c121c40304860c8c13742438e6a1b1438e8005020e0c541e482cd0fb2373459487c91ba245646d485370ea624948ca8fed0f761ef42f587a30b1e1ddc1218d8b1af224e465d47d9a2a21994359941d0f821b7218ec8150639121640784850b6616e4601472b8a664ccc6f446df8b8e4db2344c2b30705194e00b92c2870b0e8c1c2464f8d2e46a2322c26b1025190e58c83171acd190665383828b430f4c6ea4595872a462a2b7c697294913ee00b82f488430db494544018d22447a1fdc5f10f690a4602583fa82c7014c0de400d8b261652002c00d049e10041f8816304e200141488277238a080c8a9832903be3e641f7864508421bbc0a4d135228d0036127840102c60a44002827104ee192c322800c81930a7c1a9400d87de0fc419685d31f4618c418a83c9020e1f043d594fb0ade451c06580c9019a1c5c38c8eaf0c1213ec8e0871d1ad2357c0068c27042e24744178833106e1e3c40489610292466c59f456f85be3e8c9d2926324ca0b5414981c08a0315bc3e444fb8a0e53c417244bb8cc619943984421804a00ac093432d8bae02bc46842e58c621674280860885bf00840138126855b1cc4179890a801b157c7c88b03199214ac7d840058802058c1668291049e09c413b85d3000a083c2d080712752049c0668972800b260c2008163049e3e8c14880050196032406689730bfe3abca4640058802058c12782710402260c13b82c3132606dc002859f23fe0fc2002c24f02c6049c03a8983080209c413b85d303da0b341948fa3052218c42d78b7d0ade00142f986430c3645dc2838f7705e6463a002c56f024e01d402c802500460e5416482cd06520b0c7d1863109f612ec1f89319274e4b441ac92f50dba19fc1d784531eee1b7c25682df000a216400680ff21ae433c3208847055903fe01b868117fa0232006d0eb21a643943469112800b03fc3278005065a003442982e5000602343f687ef237220ec210868121a1003642487f10842023401b90d0800b0014006808d0e560b92327c86b0fb21fcc42a93a3011903fe32788671fde3fe407f82ad0ca6211c344832e90cf190442382ad1fce1a3407f464fa0163fcc7f4868d0e1a0ab4424891485bf193c32b82df10b2219c8058fe90e1a4684146486781fe0cbc7f7886d12361c3242ccff120023fec3208847054d0b7e32b864f05be239c86790e511c60a3216fc2df0cae193c4298859233e219c48d93f1065e2682473c2a7108e20ec47393f10e1a435a4d0c70d21b5264e0938075004a008c01083291f4607048bd8619228e4c641f844fb8c6213ec29e8541075e03f48c749838802441a4b9c2770c62191430487ab07dd21a635591128ddb1bc48a8466988a64d4a320c68911ce0cbc329870c8adf1dfc1f843b18dda02dc366886905c10ebe1d883ae8a9f06540de4215a8662ca2017c02f042a1f1451d4215805e26840618415082e19dc33887310a0e009401589a3024e26ec320857b0a9d00be52d80c3082e19dc20a867114a600bc10a8a3b0e62268c5358507020e04842a189e1148616249ed454f877e28ca10ac02f14a6030c20b821513c2153c2a18f6b1dce041c4c985bf03924aa44dd454f842a278401786710cee294c0618417082a290c2dd8731134629ac283816702ca14fc523860f24e24d945158a3308470f842044215805e02c60618121134500be06184170cee1054338854f005e156478b402f8846158403686710cd219dc52d854f148600ac4d181070e6229ac501802f14c61b7436480b104c23cdc85a82f514660e6484840b1803a260c511402f94a625cc521896311ee20344dd88ef23a222b4476915f11d63fb429c801d005e009410a89c5132602c49698087149606f40d1856f1fb61d0c8fc49c5818618c47728f3714564934519421582a231ac03d82151325262e13084088ac300ac01285608a9f00ac012854f0ac3049c4d1454f94b625cc52985390ac2153c08389a28ac318f430889ba8a9f280c00e802f0a9e175c2e485608a9f294c2a78a4711ee203452d89731406108c29c801d005e26ec06e814b00f650348648561837a4cd4511454f8ce219dc06187310a75108e51d856114c6007401789bb0846290c4c5899304f20e348928a4b037a068c839442394b6294c4b985390ac2298ca3188f10aea153c51984230186105c20a86c90ea61c744e28506931715842a78a33138a48622b0c561138e292a2b0c5671392290c4b9801d005e00944dd8561132602c40de827913151586338867714b6294c51d89c91486258c47591950a9e28cc0618631082e158420a8ee5145644dc4f087310a0e3cbc2ac49c99e1228ec52989c7149644b44dd88ef23a216cc4c981a3142a45cc51549c788264f8a4e2ca6314b6144452989731476518c47b880d082e158401580251376268c083812722723cbc52344239476296c18b897282b7108c88f40818182056c27f808092ab3acc4aa470b807a1c2a4bcc52912f1270e2de8e408cf7011433d45518b6615420fcc5c503f1270613594d0937b16e4a6449b38d1a348a4d7c60f140d26960ad929e8adf16e42b7493b8d1e24ea4d1cf150185268678e80c2933b04847af40d181a250a24a6c61f1299023e2c6808e9337) (q (ReplayFast.packedGroup 6 0x1f0c50148678a5a149c75b42bd83be0f844338fcd23de0cd41358b2701ba14bc9ee819d041e0af41a84a43815e197a513d3890619283e0ee821093d3510c0c1481583662052400cee51001138e6e38d890296283c5098db113d22c9c3e18a270f8a138c6e24a278f8a14c406e821d04c23b442cc88ed11ee1e3c406921f033a082403d8153062a286a4f4c14b1b96283c5098db1148e14b43e189e91486289c4af85bd249d27a63d18db1297e12144f48dba948f1f146e246dd8cce1b72507cd8919721f145078dca92fb0a4c4be4a0fa4963712505c5150a2e3b324f0c1c906c927463a490be92330f847de44859b9612146dd414b8f8a052a242c7231b8d052e61a8bad090a27445098db11b8a052c6b187c311a623bc8e88d771b9207e40ce8295a66a34520a5c8d311ee20341f187ab044e0ee41db885f1272489c1a0834304ca041c0658b2701ba14bc48c814b00f6021c18a8d15005e369c174936105b20a5414b897e93a337144e889e1090927464e88dca890b1f0c6c48d63186a2eb46e28a0f142636c42428d151416291c593821d26ae1f5a523c265064a28ca505ca0b246632e251fc3c92a1d28ee08389c090cf0f844334a3387ca10221e0c3c10ba113de39184f6943701b42044a138f8a12b44e98dc494174ad465c49d381ea30d2449c5bd1125160678288eb1e7e160c2c0915a926b0484061490f8c664c74772938a8df717643cd820f058a0e0a2ccc611114903d64e98a1b1b62274c50987c31466076c13080f5164e138c5698ad11a921bec1f29029228a096ca4985990706387c0398a0a8df70e5470f829326621e9c41944e389c637246e387a311fe23ac7f692dd07ca0a140ed826104b600bc68a8dbb024a24d46b1863983660a741ab44e38c22138c4878d7689c7394451f8ed281eb09840ed900501ea138c05489931c3e1bec0d68a3b023a270407b8d4881eb09841f280f527aa059c20444e384c2076c3088a270b7a290c4af88f30c7214442718ee11d61138e80284a1024247244d182550a12398c11184e30d7a1cc433c8030948749346bb4a278f4609843088e511da60f643bb93cb144e3ae207ac26b07ca40a447190250c0a205407a947c946728cc65c4a3f8a72482251dcad315a200c2519d24b1b9505060a09094945701eca4a4a1393a6286c50989d31b622eb46e38dcb0b7e234c3d1924b1ac623ac4778cb91fda22b48e887c31b921dcc96492dd0e3a36eca5f853b164e3e946d386c92406021c97e8d1514474d5c0fb4a139426274a507ca0f1aed286e1df8d98942735dc5d68a0f8eba372a506c25f1271274e4e98d889417076c26f94de865b3b1c36d832c940f0f4c6bb49d393a636c2501cd771b9227646e5491d8f560cd44cd891d06a527c6290945693df1fdc6b149e187c248d46b140ef81de49124ebc4d30625274e42d8d1483fb3bdca6281fd2832067c1b3879f28021b324e8c9d313a233724e9c5a319712746507923291273cfc4498fc28bc3178c2f043558efe17640ef833506aa0d4c905879a939b0efc9ba46e39dee0e1c37143af81a20eba2f0c5e125d113d68fa849709e9272662e8e451c9e392c7298a051af5082e2e9826303b6082a4e3c61b06f90b9603a859d0c120b9463849c58be64bd2457c8af177526ee06186311e9926863ba8a0a932709ac99049858f560eea4c1c415082e141c0614981867647624bcc653004e005c310936d0afa17249a94973842e07248d2943492c3472c65d491d8f060d5414c82b3037a078c1c0490b8abe504a473cd271a5a308c690924b1929238e14294bf018645a2468d43b1ac50bb61768f530edf033c12a457d8c4215f2071c0e30edd003e24b800e8e5f1cbc241486d833a0d92433cfcd03be4d0242cc61b288d215639a84bb038521261fd895a908f19bc8f14837876635141dc48338c46397a40ec981211a0e64845481584d6027c104481383ba3a52407c6231d41200613081db293a49e23f8cf7f1f051f669868cb68f77068c40e920c8df7005419382990cbd138e30285f501ea14fc09084e3009605f237cc26500da543a08bc21b0432045c3e788008d4702b48f3468b87ea1f22282c5690bd208da281c3d3161514060ce909289b751fc4bc43fba3a226140ce81f886df329c1c043298d9214dc3a941598d161a8c0ac42f183b63cb479784a5025601a498742ef98960efc6fa42df8e7a1d1484f42518032153c1a9422b85e24da4177822b0c11057e78f917123890566345803f083d051e065812a8237046c09f81471f9d046e7ee813d20a101c684d8fe3028240f202bc62309c900361bd915100ae046c0ac832908060304038804f058600bc002800d04a20b7c1f883ef075645841c0864d03ad003600280570d2e046c0ac83290df61be4006864d0806030402780fd06de157c0af843686df0df439a432989b64e3208dc3290806015c00283230dda1cd4090811b1a1a324c9a28d1a8237048434b83c90db6046c21b8053264209bc6498b8f2466308208dc11b25c6014c8d7432988060ca416486b30559094e30e8f668487172c2d7415f8db61f2208dc61f24dd015e01780050e6a18c42818505048618d4129815f275e048408d840322a214043e483f10cf21bc437c879927c649dc16483fb06de251402b94f900310fee1fd85ae84a71cd428286310d66) (ReplayFast.packedGroup 6 0x217c3fb82af042a1764017938b0e22045c0ce9335140220aa08bc7f703b608e489688f7101a23b48af878f11d616cc30a856d081a20ac42d886d117e0c5c29c8585123a28946b99139243e10749ce805b022d24762d98615225a23b48af856d081a23ac7f68ef7053e17ac3eb8a44917f16cc89688ed22be15b420688eb1fda2c6c4b68b230eee3bdc2968b990f421e7c39088e090db0fd41e483d3150a2c6ca848d729057076c5848d0913fa0a7a388c1db225a23dc4068b2f062e14e468e885b1b724e7403d9317033a3d3c996841923ce36b22a7c935271508561578215142618542a743b58eee0ed22a7c9331ba217640178a4f19760d5410b83d51af207548f5882504de2a6424d9335165221b46d94215855e08546e8450390661ea4482449b9266188c8a3871522761c448e786d30f3508565098a4f005e4e2c59482150c2a3df43fb8d790eee0f4c137885b0c7236cc06e8531266a067424d880712b244e40a98ef70f7a351c083807b0bd6179c38e8dbd243e3cf44158559117e4bcc8f3449ba2be1e3c06e861525f208dc7ae84190bd636a477b895d101217940a942af855e2e7c15785031aca281c65542af8936140c1578bb5149618545bf898d1322085ca1588271de627bc3d0879f0e420cd491188e089372ebc157c503055e126c50389cc8937284c157c5030a9e0abc30a8567005e126c8968a0711da2774656915f123a26f465a841b22e632ca24dcd79066a126a2a7cdd1140e3302281c5030a9e1a8e1df8d588a9f140c5cf85031ad60abc6b283f51aae489c49c810704f20484a858d608a07140c52586a31426185489688ed22be26f420c83bf0346159c6859173266a3b746c1854f265a01349738d848d47140c3518ad1877e35b246dd27322691abe07b92e68d471abc30a82af077e2f6c46d8b948a071fdc28186a3174250f40d18d7916363424896853910b623dc7a78d73101a106420d939d1ae201ec2ea86db1f8d1a8e3fb85031742140c3514a9d86461efe149933504a24eac050865e8d47068c3fb86151af23424896885b11da35cc8af932d137a35c420c86a28a07185435782af175e140c5c7852d10b62ea2281c3d30eee26344c88baf171e16cc28187bf17310abe0d18387039a0abc5288a4d153d1abe5da81a3070e07341578dd0831b1abc0c64a9b97ba3c445c44a9587a633fc6a581d510b63b043bdd35706c90a7e89688f7101a14e42d983170c2a1ddc1e9850317321e843cf872111c206741198e5a82df0c5c30a877707a605bc2d9912d0a72140c9048b9911ee17ac3ce87a10f3e1c84406883309da16cc30a8f4f0fae103454a88e082df0d640b785d9077e2a6c54e829f106639b42988a9d15360a7c4198e6d05264cd4998819d0ac61dec2d789070f3610ec73386c5110d0a7e2ff87a90f4e4cc414f9255239e544a567c3bf1bed2b2e1df8be0958f3d646ec4999877e37c24cbc41b097d24ce3d5877b067a1d9246dd12d11d63fb45dc8999132e1ddc1e98ef70f7a1efe3d0879f0e424cd40ce88e08eb70264a5d80308dd7106c858864b22110cce29e9292831b1d6c2dc862b0c2a156ca6c876b0f4224cc3df88230dd60ccc0c688da953f18ac2ad81cd0b721ddc553881911b20f4c1c3886f28321abc46b83670eb6206c8af8fed0c2a2a7c77b4ac584a20d5a561d1cf0f352afe1e98abd954e0e1c9ae48e1a25a23b48af85b3108a23842b6436f83b617643bf890f204252c47708565032a0dba55dc3d317412abe0f48945054a514a159c2b305a104be3bb862b225607540974aa78b72495a550c1cd070e3be254fc7a129b125f62e9826d12f927fe2da9460846315a4262422f8b66185431d88f7101a23b48af8219043608c4117814f02a621142b6805b00724b044ff4a9985260c8c0548f870cbe0ad489a831301aa4d5c11b4a979a2e374a549c43d0a26221a541ca831b1d02960d980a49523186c545c53d24dd20d630a920d106a26f2543c1a317892a0e1e58d7c94ff0efc6c7476f8e6e50143b74a73877e3312276c19d046613b498b4a71a33a324a535c5f504a9298e1df8bb894b70efc5ed4a53a3ee14dc97e4a4b877e2e8a509c3bf1b15281e0e49259246527be5d09283175d27361df8cae824b4d3c092803092d312146e348a78eee353a242c4851b91225650692272a122c9a242c48502960af444a85d3114e25a44e68b271972098c94b81071b9635dc50383891f863e4c4488dbb1012512489c8db0939b174c13689cd0a8a274e30e864c939b25a49f28db11b9636ec65c8a0729823dba4b4d4e5164e0c5ca828d76914f225415e94fb1406508c6b14895857a12144538dc50296280c47f88f7101a2254475919513a635dc3ba8389226e480c65c8da71dc22c9c7e191390792041c5424079823a01e2453c2bd1406358c19a8edd1a2912166e38bad1b9225a415e8a13114e0e544e68775039a372c1e9865d03120c5c4ad8b272336152424249cd9972085c3ba81cd225e0f444e64969975a3724453896913de35da4b4c2bd1426372c65c821707aa25a46b1935729f52926838864b20f1291e1df8e789427052c3e448a794060af227ac7a30c5613d2314c6290eea0e2c364851d240a10f449f88a7118a4e0a501c3bf1b11138e17285ae857b36640a5cc351426291c0a584e31ac63cdc65c8db1057a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e43d582270c66212c46bc55f0b96102c31091af27c621b430486c30ca6014c9b68d4100423cb409582e5094e16bc8e79477228d212e1ca8b271b8a03d49e988eb11da3fb43c78ef70bd607f45e08b9726ae487a407c84b1aed132608b84c911ae203c9038ace901f37449f18413101e1c44567480fa35e067440748d7877e39ea45fc3bf16391eb69e2879a89930ebc3198117044e372c2af87ab0c4246bc9f1886d0c12067420c87b51c422cfc26486111c4a385429c93371149088e3bf82228efb1df48e7916d25590ebe3e083ae89c7477c3278952883b0f3c9bd892a87d70f4c9e743af8c66045c20e83af09c622fc1f583bf0f5a076c12f9005105637623d6c3bf09c62e8a1f5c8bf27c6104c27183f506b20efc5dc8a6d04be0fac3d648bf89c60efc9038ba2914f481c52d44e389c646bc9f18053044e1eac20581db04be12cc0d7900510be00c2271c86d173d0ebe08b84e3083a0ebc1df8a1303fa35642e590c90e2235b20fec8d311de47444758fed10de16fc3bb83d3070e07340fe875a8e234f8c31085cb0abe18cc3bf81e712a62df47bc869708fe49544cd91de875f07b408b841d0b96157c31982270f56102c31091af27c61c4442f936d26e61ed40298191076e2614a3b84d90de64d4c1d791cf232521b62058711844e157c31987ab10da1884388441d9406358c3d5822710be10743fb8a9d1a29138e271811711fa372c8cb8d6b10db1eac113885f0c661884113855f235e4f8c02985cb1266451c9a986f328ee473c33f86d10f3520ae98e8ee51279203e4078aca8b4b142406144e38b4a138a407c75b077e38c23adc3871aa5138e08b91970c4612b431982270f56138c2af8711a7c613648a344e381ea3b421b7c59b04a90636535864c822f138c08b8a7f031a0dbc14fd42329f5063608b8d7d031a0dbc388829f29f6045c1ea82170eee0ed48f581d5100a209445c913f01b6374c3cf87a10bce0f5408b86150e422974530885b1b6e0374298913906ca12fc7cd810b021206848fe418d822e063453f435183b6051c3ad42b187a60f3c717418d86de063408b880f06a100160ef83351efa0a4c05282b71d5e468c152809905624cec1678381000a16a47bd4351822e0d4465f811706de1c440c68f7d0ba604cc31781db04c652e411393f70c3a1eac326885f028f076c0a3480fa4be32fa1dec52b07791c46388811716591c46388829f06de045c30a880f0ba64f94136882b1c261874711923b0c9a383428885450836386498287231172233c119915490570dbc13693e5053e045c1778e1319aa1524506939f0d82388c70c8de5020e0f24453480f8e220a7c1b781170c2a159c1fa8019150e53ec1778bc50f56203c66a821707aa4d3465183fd105e0c8c3c7915f10662924a1a89bd096a384a407d4dd1c0a140a388c117165a0dbca7d897d031b045c53f818d06de53eca1181171af9063614f811703191bee19586128b1302a4987454f8a7a4b5a0a3c0a505264d4498781250e32026498d81470621140e133907289c7045c6b4436f822e1a2a0c6c18d17650d4608b8d1a856f0ba4173867f00621e0c15b434187aa32fa0c6c3bf03190abe0ce8922853f045c6eb428183660a741a8427b87a62c6a117c02f0061063631585b90ab6235c0e68aa7070e1ddc1e988351032206c8e888d9081a1a3c4378fed22be5064140818d06cd045e3e081168447138c913416f82424e7a08bc1171b9a359c6ea912d11da1e3c4758fed0b6618540b78cbd140e492c9388bb11b1a0d546bd416f805e295c30a8223176217649c5822f02dd08d61df8d8c845f00bc52b8dd5249a3bdc6c685eb1a32126c99a93b718dd088e52a8a591baa2a7c0b7c3bf1af61fdc6c64117822e1a8c157811702de35ac6b28223263a00bc2ec8d6b0446077c89688eb0c2a0fd45108a1d1956085ca1c88271de6162498287a10f3e1c7439081071ac223840ce819b041a083c13b809f02ee3cf2111c5b30c2a32ac9388d5682df045c0b786a2842b076c31985d904be3cac1b78223142d05be15781171aca05bc3bf926906820d0c913810703b60f9c1c18a0d263a00bc2ec85670f361bec36282c30d724e6c0e0805100a645cc10a91350625085689688f7101a185458491391e723444381880e82df0abc08b8d6b1aca355c0ed85d914422874566829f1631045e1578215022e05bc1fa83ef225a23b48af878f11d646542d98615232e08bc3bf81df0df60efc0ce8caf145a28c4422856d2806085c1ea88271de616249a5868f007e02d43d0879f0e42074c0e79286845f0efc65792711ad905be1fa8117055e0d541f88933042a44b4476915f0f1e23ac8ca85b30c2a00bc0b782350a0609dc5388f232176216c18a933505260674841856d117e09ec1478691008a103429c8841045e42cc8e9921f276a1562281c23507ea0fc4a42912d11da22d43c788eb1fda465430a8a7110b6140c6568a29144a35cc10b88271de61624982852d0bce1e843cf871d0e42041c6ba88e127f608cc4cb8d708a073bdc2f58a98846b0fd41e98235195905be66091371afd045e08b82af03b6085489688f10aea23dc40685d9005e2b348cb9251077e28bc58e83170a7205bc6b6877f25a21e6c36285030ea61d546c2871d0e461c0c89c8d87020e27147e0441d8a9e4e7a08bc7ab044e) (ReplayFast.packedGroup 6 0x4d4a1a0c36500420d048e2819d176632fc4f08db687a3008403f43afa40e0bba1d2c6310f0634f21bfc021022e37221b2c0210d150d560108d68865b44d49104223804235f2109c317165d057e8b682130cfd03f6136940e80bf44dc417878f042e0f4490e85dd046e0ed441891d1070e49ac0fa805f0d9a00d41d240bf9e3e15142a6854b02be4d4c94286630cca1cba010c7c10042045c05f80fd04460d541968cab077e0dfc6f983651a510dfe8d783bf042e172c3bf879b03be18449f180530c42157c1fa837f1bee0f54413879d11ce1ed44198ded26a64a14296847f07de3ea21bfc3651a0d0cb6655877f235e18842e593730d864f8c20980530ca625141bf83bf17720cb45c8437fa4660f241bf4355844602fc1aa43658b9618843bf879b0c9e4c749f18413235e1bbc42d914722e21b4489a43559a4e26648d793e300a61884196c85b228e0a568b99352844702fc6b140fd8042045c05f8223065a46bc9f1805306aa0ebc1df82951bb20efc14a8df70c224a0407e8df3166614b42244295842e18449f184190c421eac14a83d5104e179c1b28d7b0f56347c42d8ddf0f6a14b4381863d1de212f21b2c3d5235e06bc30893e300a6104c0ce81d51eb20ed494085bb0e3a112c53b8d291c16216c70883650a2a2cf470b91d727f5112e30892810a5a341c42d8d5e852b46bc9f18053082618842e58a7d0f6a0a5469643af94e61eac8d793e300a6104c31085cb13c61ed464a8295a8ee1c4c38c829526a50d56308819d0c42157c9cb8355042e0efc22583d5298e209c5e1879d075e2f243d594c7176e0ebea63861125020ebc296837d1779112e5e3875b1bcd0d56661875b17010cb66688e21065a35e47888df0865b1eac8d793e3082618842e587b514ea349ca3b871310b645c414ad1cf120d088e05f8e1b0c2203d46678e1d0a5a18f44759195226e378a05fc223017e0a548d781b90b96254c310864f278e43249f1861125c61b4c358832d06aa112c9b294c71729112e1df8d3e86ab172c86486b1077e3262196c3352472126a14ac223017e0a541df83551b110a5630880f522e6219c31e88eb232a0a541969365298e50b2196cbff1a9222aca118e7a852b3284a1183bf19c502fe111832d07ea481c13a844b235e06e42e590c927c618843088c8524661bcc14a8d7b153626ac94091470936144428f9353173602fc19180ad0526019214ac61126ca48cc8d781b9240e172c86493e30c420a545e489951726451c24d871328ee4b8c5614295a40e172c864861124e24a048f585bb0a5a23ac14a8ba92366267c24d46f38c22301c4d88bd3226e46541df88eb17c218f424d852d17ed112e22591af033a481c37986fb1af61d6c5c446fba35e0efc9f184190372481c2e590c90c42184437d89e51706336424d85bf11a6451c9718cdb11da1c0c3cd852d116a1dc4a1f81be8df746bc0ce92070eb62dfa379cce10eb62e32196c22301ea184465c92cf24661bcc37d8d7b1daa4a042888a0b065a219a37dc61101ea14b431e88eb232a44dc6bb46f397fe2fec5e7852d2501088e3c882231b8a46bc0dc85cb12a6188432793e30da64b8c3588c251422126a358cedd10660a2492a42238f2237146e88cbb077e395c8d7819d240e172c11186b117a22b9c4d38a5b03aa0d9424d8bf28d63085c8d7819d0b96496c417878f0d62487c3798a891c5a126c72346f38392085c1c386f328122a52358cb4516220e1c37d8edc844732ec9038baf1cae0fd4903827507e23c8c8538323044515ae2ec81b7238615ac10485ad0f59170e06186310d61132606a8f12889732b41e98cc08893287c6af8d57089244dca4d8d5c875f18445df9127176d0a5631e89630a5a521c5ea4223870e34c2010c7c1004107f629892f880430ebc08b84c904460a540108a03077e2c749f184190abe076c2ec863303fa1dfc2d7879b08761b1423f8d8d077e184429c88a511de360c45685bb08c907f69038ad101fb46bc0ce83bf27c610643088d211be614e445288eb11da3fb497c8ef7109637b2010c2950c660fd413c81fd0abe172c31091af27c6432402983bf0b864db432986c3272e00840c882550e221dfc2d7812b05ca112c3d4925505ea2534a3b869f01fa0c446904711a35e067438883bf1bb11c461df875b1771170e8d7819d077e4f8c20c85cb21921c4440788951792234c47688ef115a47446bd853925f238ac8d98e29227a170a44ac3bf0c221d6c5ca8bdd0a72229447588ed1fda4be477b8bd710971e74419480f96821d6c57141fd852a2c9c07a93d3077e2f6447b880d0a5e07f46bb8f89273a021c8b98e64852b26643c882951b8a1c441df8e2c852b0a5452383bf0de7229c0e68387235e06741e98e7d062e48b437183ff1cce17ac44691b30f1e487c7364295877e2d32111c4c9075e18cc08b82270f56212c2ec81db052a1bcc2af8621235e4f8c436819d0832088c6bc86111af6451c59884d90a72229499b8dde8447089c31982228de70a544258b271b8a03d49e988f7101a203c6f188951c390a5642581db0bb21eac1138633052a157c2058621235e4f8c0da885f228e51dc26c86f326a6473c23f879a852b2c9c6e280f527a623ac4768fed0f1e3bdc2f5921f033a0a546b1484b8f56089c31983f504f2235c42583f504f224e46bb484b87ea)) (q (ReplayFast.packedGroup 6 0x1fc90380d11955078ea35891e81a31eac03f85c70c32157c31780210816076c113826324be4974a5c8fad0c1215c417180cd01a249d417884aa81a3157c33686790cea1e142d7807508ee51e205fc07f240e359a03fc05f03fa0e3411483bf03c6034465780d100be18642e3807f238a06740fe829f04520d041df87c70abe18bc05f84291ada079c93994fb25a228bc13dd255065902fe14f807f238a06e413d82670ae202fc19194fa84f7034402f81fd053e08a41df8773071a0ce2068c1fd00be08a41c681e300fe47140dc87c70b8e18642af862f228e034413d836505de53ea1b2c0d10c32017c2e391c5033a07f414f822906820e340f18cac86831dcc2e2865d07a6536c50a895b0fd21ef44a587431f190bbe19a92d113ba112a13dc6190b8e01fc8d491470d3619648ef40d180fe18648a387030f5607f402f829f04521dcc2e391a9083247140dc819d0abe18bc06882270fee4d4c304949f092a0bbc5918b1b04f6185c32e94db12b622f43de874509790bbe02f838d062e19746b9853125f2223440d88071f864dfc89c83c925c908a68cb94fb045201fc8e281b90c32451c2e391a90cb24d4c3e3855f0c5e35fc968833514ce112a114c2ef03fa08a466042ef80fe18648a387030f5607f42e391a9083247140dc855f0c5e034411387f71b724d4c304949f092a35fc30b805f29b622f41778b2e853f07f402f838d1baa078c65e83bf1b1a0a7c02f8dd503fa01fc8e281b9033a18642e391a9228e1fdc9a98d7b293e536c414895b1dee4edc2f585dd046d0a7e1df80d11b1907f6525807f053e01fc8e281b90c32451c2e391a90cb24d4c0fe870300be2ed43b98bb1083206c43e383f506ca0e241a0899517960f5430b847f179a3d9c13880ad23ae45321b2c619228e171c8d4865903fa2ed45d8841917421c0c1e98ba90c2e2dfc10b83b50dea47ac90e8745117250fa0fec07f0c32451c02f8bb51762171c8d48419238a06e40ce87f701a24d4ca4f917d15762e841c483ff17522b740fe888c81a3089c068407f80be0d9403f87c7173e359c351805f0c32527c21485c70abe18bc11387ab1ad62c6418b865d29f6217c6ab81e707ce1bbc9398913077101fe03f805f06cb2e7c1c68d6b03c632aa03fc05f1ace2e7c1c6807f06ca35ac3b983bf0df6251c9028b33117615242e88dee86cb017c6b5877306ca1524a6e8d611aba357c1f58d5686cb357402f838d128e2c6219ccb1d128e360a08bc5d1175501fe8d9805f28960ce408b87c700be00845cf86e306ca35ac1df81e3198a45fc66989e30f5601fc21785d119990d9658181e3167d0ce608b805f09e60ce41c68ade8673017c30c811709e62b742af8b3d166e2cfc36483bf00fe2ccc2e882270f560df459d4117a36604cc2e3805f07ea045c138944906720e341b290cb0d862f0a19cc5c707ea04cc08b82712892017c36f86e30da20ce44a3877319ad1b8e66481e31c1d1b4666992bf1c2d1b0e1208bbe822f1b4402f86e3071a045c36146fb877e37aa379c3bf1be51b8e53186d1022f1f1c11387ab07ce3f6408b46df97022f0c5df8241178d1b4602f94370cb2298c361cacf0ee60efc6f589471be5196642d94fa8ca714649af465187ba49aa2d3c9831e79162612f85888a3f14645f44515806e196226cc615137913160a58c6c8937013ca7740218f0e0082047c58b011d06260e6818888cf16249a8441d8b82119a208c5e908210f4629b89888797169c32842e38c620b8a1ddc31729c50ebea82805e870b0e24629437f91f62fc409d8fc886cf0e245d04365871a2e021aac31719790d061c4838d17050bbe06e84c48563031c4a842298c32171c02f94db106244da111c78325d5078e02f85c5042e0f54a288bf8822f18642e3862f0abe4dcc36f86ef288a08a40f1811682bf1714907411782be1e0c1c2407fa8a2282202fc37f004201fc1779207044601fc02f811706ca00841df8e2f1ce23a045ef91c5056203742988317070e3c7c0ce83ff08324b54446422380fe00841d7802100be04cc1b28a97022e01fc54183bf29f638bc5ef8e850e321b8c3ce922080ff0d9c3d5805f02660d9430c855f0c5e008454b8223083a0d5490391c524423c7c0ce870308320d041138609092a01fc7618c050c2e03741c388c280ff00846db80dd0a624b54446807f07fd0d061b3805f06aa0d948e281b91e3e1eac9109353240e04cc30c802107ea0d041388f671a0a3b1476c8c092a063b2a1b3c7ab06ca53ec38c922081a31eac2af862f2442136478f405f80422cb41e880211ba600841b2805f09e618644ce949f0796088c20e862f0abe1eac113860901a20eec1958dd717661ddc1c381cd06ce21c44ad8d471b8110761e98dd68797045c010841d0936008408b82b1077e39c473a8e69279e3a12158c3cb05623a1220ecd7b1c9239347218e59083a38ba24dc3bf1d0101fe1c38bb280bf008403f802106ca32fc11191c5033a44dc41891d100422ecc6eb8f8b00bd088e08b822288ff145c24b8d47118212f2224c0ef02fd066e0d7819a885f152c30c855f0942271ca08822901de10bc15241178042045c6e4836500421124a7d83bf10b6363a224c3650b8e43242af862f0042297ca7d83bf1b1e11246b4444b8f562abc46d44498f561bbc8e281b9066a488478f8aaf11b6) (q (ReplayFast.packedGroup 6 0x94c6b8415f862e017c30e807f1f86461444588910d8a1614404914710b644e438b8daf0386368a0a3c1db0d9246141c4820d261e072c6ab41179efa098ca5c861d0af6174c326814729f501f600c82632972089c30e857b0f5601fc01089690ba619340ed94fb10be01f46d58f671efe051c3f88f7280fb1eac92e8263297218742e9864d08a601f4a2482e304323d1420d8db480fb216c2a94019822e18741df8019293e360c30e8019293e07d408b807f004225a4a6e8a41147a06246b84019803201fc010896900be07d40af83bf071a045c2db87730c3a18bc6c18a31145a2c742e78189062e35b40f394fb00fa15040e387b510661c0c6c2897b0a621b147ce407d9b0e1cd43918525215e192c8814019844e18742bd87ab00fe00844b481f502be068c08b862f00fa1fdc1f381e7244e00643218a1f1aba0b942e794fb0f6a0ee498c82fb1e6216ba03ec07d12e225b40c48b1a80fb1eac02f80d10ed21d9c1c681a30c2a16dc3b9861d00fe0c5c55f8d71144a28a48a3870329f620cc38b8d7301ba14c403e8f9d1f861b141e481c310aa0ee46ba82fb06021c8c82441f5822e18740fa949f174d07d652581f50fee2e7a0fac05f06ce45f43d5815f022e017c03f802112d216dc5d38b9f15ba1fdc5d08abb29f63e4c8c28bab0d8a216c4bd415f846a057c03f802112d207d43fb8d6682bf09f430e811717de527c5748bc300fe00844b487f729f645f442d8212822f057c2a4805f00fe00844b48117071a0efc0fe821b0d9249042e88d86843708d40fec07f004225a402f8117071a068c0af854929ba07d43648967248253ec2e8885b1b5d07d66bd8a5514b2062208bca4b02be152402f94dd17620d9c3b992051176045a0afc07f004225a402f87730c3a086c0d1838d077e057c0fa8b4f0d9248144b3924129f625045a485d122be1c644198b4b09b2180c2a741f582be086c03f802112d253ec02f838d0346216c59589671645057e03f802112d2017c10d83bf071a068c0fe8773128e021c0fa928f1036207c3f4915f1012252ca7d84d91f1a106422d845502be35ec3fb8e6f25ce03547c48152853f1b2419c421b8436292a13ec3bf17b9086e0fe805f00fe00844b485b70fee086c5748ae10d920e241e9917d2309086e0fe87f700fe00844b4865900be16dc8be8abb04261b245d083892309084e02f89ad135235ec5fa8389046107f602f8773173e0e341df81fd1666251c37941fd80fe00844b48b9f29f6017c1c6877310b6190c58c8947077a384205fc61d00fe017c01080bf12d207f42e9923b27ca09b432685110a8a36e41098d0319ea33f43648d3284334abca7a820a8427174c2c441fd99820efc05f82670a921874a4f807f004225a402f81fd04263a0c5f08e6b1cee0e34502851d1ce6152c85442138fee02fc2a4861d293e01fc01089690cb236e45da89c9154236b20fec07f00be006439290cb0a0502fe05f9196839706cc0d68350838f17fc30187a924e61cc499c407d8a620374446888f0f1e22d48e88a09243e07d436385e90432086c382807c825f094499a40d18c2a07f402f40bf817e084c6ea40bf81a202fc92f8cd729f64b4419a925f13f227ec2e987ab07ea03f60648004817f53ec06880bf0792508c3d5861d19ae2cfc712822712720ee441987b505f60c046dc864b208d02fe06880bf00fe017ca11801919ae1c9486583e720f50346a7d80fd01a20f2492e8cc081a32cbc07e80bf1afe185402f85b70f5618743ba83890fce0ffc446914710661e3c45a87031b72037406884c30a0a1302068c5d30a2214c4068864c81fb53ec07e80bf0c3a017c0978bb5228e2cbc3d588331b721c0c6bf80dd0c2a017c97b81cd0b42206c3dd8531162503f607e80bf15d62af45a340fd817e53ec30a805f025e0ffc07e888d0bd222d40e38abd1afd071e3d5861d228e20cc3818c071b72037429884c2825f0e241c68bd281fb185402f83ff111a223c3c7915f23a204bc0d180fd286a136490681f50ed2071c0e5808711422af4546412f911e22ec44688b50f1e017c2db87ab0c3a2f4ca05914710661c0c6038db901ba487c29885690981019e1da86510d5646b445d87730b6e1e4c0978769081e019c13e884d055508c606e83d30c2a017c2db87730fce46141ff8767111622347f6878f116a3bdc8cd85eb0bce2444118921e8313017c0d1838d0c2a03f41df85b70ee60f4c55f92f7039a062440c87e912ca20d44ad894b1dee466c3ca87a10e861a9422a88dc847b4d2402f422980be16dc0d1923083fb068c1c680fd907a163c90b40bf80fe00844b4407f817e01fc90386a281a3098c68140bf80fe481c2e386190abe18bc02f80d1017e0a7c37781df05e21dcc0fe80fd247610a4939897512ee2c0c33f91b3042e2ce41148b3b0a82129c99c86f1228d08a61ea8d47191e257c2c687f9047903f602f80bf00fe481c0fe83f501a20bc407e94e5163103f62e38b0319924f9407e826d0452332a1b2c2171abe358406e8531015e54048a64341a21a192c85a41fd817e0bc40fe824100fe0a7c0ef86ef240e171c30c855f143e00bc6b083a5029253ea19cc7230ea624944628fed12910bc603f82efa40e35aa14fc05f07ea01fc0fe94e5240e0a7c5988643075d0a7e0fe80bf062e0ebc03f92071aad08a69868ccc83fb) (ReplayFast.packedGroup 6 0x1fdc96881e7174608741498147226a25ac06a935711311a261f1829306421a22351cd130a76343a344c65f00ca1a22345cb1d0ca22c6a344c1e52589163e36485b30c224d2c9ec858f08ca15a438746798ab6068c26c88d908ae07da2c5c7a30b1519d65598ab12715162e2998637279623bc3b8858b115a4b7a32cc1cb1b423664a858d968ca34a9c926451b9c72001462b4383818604ac0398382840f146c103948124f5190e677800518310e0e14294af070518b680280b12429184e1f2881511c517862d98e8a8bbf00bc48245d18b96254a20ec5350a5e3a1a1e8c537010e22ec45691d107a107c639581f123f61c3a1e8c41d07a1169646a85e91e1516860028d948b0b01bc8bc457b9d36493471943c18d9214741e04553800a30aa2a7cced000a305a2a4c5c1244914168ab8e048a07174c98744f7843636820a0cfdf028240e227ac3db07ba313a279c5370d92021c3f2920489df17049be44db8e462dd2180c005060113160028c3089830e3436480870a6e538225ec005187512d61ea8c0a895725a42624143800a30ba09ec13d2062050c837413d827a04d48274485839216fc954447f874a2d9a23bc1b12361105e20b89ce88d749543b29134882f001455641e183c24ac220ac415082e16921f4c01f07d105a60b48d5088bf114c2ac4455963e001457741cb839630e2035c06b129d0d1e6cd8005186d0bc699883468487157c121425d8c66534a075cd4104b9039e1788c0a8007039c00180ea806b00d4045444b9d323a94747932d1d5111268d39198885f14bc6e643bf8d1a1c1a150c4530869049e099812684571bc417d82a10f5608aa1dac6fd07690ef601e8cc6876b0be49bb43af88f624321d2c5df16c10d9e47c8839051d0d9634d92ec86c713fc8ba4355985a3d946154339985a0c0661583cf18790a2e1458c3c85e32bbc0868c3285cb17ac6ee42e39e22316a082c6f70e02041417a42d78e02218a158c45f0d510aae1f29496854706549cd429f89b63d7213ec0d51475094e1358325084509061ee921c847b157c158423581aa106449142318ba21b24a1042298c2e145c27a421b9b3a1c8c6cb4219800a3602109c06d295908361f194ac83fb1b242e085370ee613dc2e8843d053e22b409d846a83eb1dcc39181f5087a17820fac7730c561b242e8843d2625072e0028d9c838f0f9414286331001070e0028d5a82c300146d0415f800a2e920a3c7830d1104be149812e822f1dd41c4879481fb128429f91c90891034639d8794817f15a44b4408d806e02345fe851480ff3b74168832b05460d8a033c0a900cd01f60d683371d9d019e9e6947880434d4c1894005800a0084345405f8e4627c200cc3891125001602f802100fe00643168217000a25a42ad85b70c2a01f4033838d03920efc114823d01a225cc9a688351032207c1fc876729f610648ca85750d5e4aac6dc84b9096212d445187510eaa1ba43d286c70f12248446c84ef0e59019e1df805f07ea006400294e51746019c02f8019000a53ec1fa94e528462e7a033c0bf0032017c03f802107ea0014a72896900ce2e8205fc3f50032017c00294e5176901f603f802100be0fd400c800529ca25a46ea83d5047a2ec2002c07d000a22fa03ed4fb00fa006405f87ab00fe0014593806707aa08f411c83f516364b4419a896f005e03f456e40bf9632001600c807d07aa017c10b807f00420fd40028241090a0c5c11e83bf29f602fc0a3815f02c2361c10b823907de2e8c6c285d303be037429880a52282041c08b8d8308661baa0b0c5b70c3a1c646c3853d09422a2c27080d508324d5c491415f8032008403f8485077e019c6b641478d4602fea7d80bf284602fc03e8019000a008403f848529f6019c1ea823d062e090442d8d75042e35cc5d080dd0a62450408381171ae24d5c4ff4117815e453205fc07d0032017c002802100fe1214a7d831707aa08f4120885b0ee618745cf8d5f06ca03742988d5d0d92451c3818926800b0efc6c68d6729f6006403e83d5047201fc01083f50f5625a411e80671af64b4419a802f0192295c0028bb080cf156c1ea805f042e0e241da8613243a1ba43af806680fb465c5978dd5017e53ec3d580190472017c1fa8d6b066a4b4403e838d022d00162e9800480fb35ac9688335004201fc24287ab003208e41fa807d022f299c5da802f01fb174c07e40bf8032375418b83af1afd01f600c897301ba216c6dc4019817e00644e694fb00fa045c02f83890f56051c2e980bf00320fd401789dd02bd01f60a385d300be01f405f80190c3a058491d93e504da19342a28cb30fb232d20b0c16129f5062619e8edc82c3051c08b80bf00fa1eac2e9802100fe121400c83f516020d5401789df13b627744198cb50462057e656833525a203f20a3c0bf00322734a7d807d022e02fc00c802100fe12145bf89df13b60624a118cac822f02fc00c8caa80fb02fc65e80198032174c2c4807d117e045c1df807d0032098c0ed82d7062e0efc03e80190c3a098c2e9864d0a22017c14f802f1ab228bc6c3944908cd045e11a807d8032187413185d30c9a52e40b0807d003225bc08b8b1880fb01f400c94b9020e49741e48263044e497c30e857b0f5601fc010896900be16dc2e9864d0a220c5ca7d885f028e057c1c4930f00f6054440285851aea)))) (q (q (ReplayFast.packedGroup 6 0x4bfa039c2bb00e60ae43379331029101e64c5801c80a3014403c8b1880a31f0c02f801d04c2076c05890f901520c9c990845900da096c8b4805100c901e600e80790642032a03cc079165601b400e826103b6096c0af807902060b1c1ab8b2f020e007413081db1c76052c03c812482bf01e45978b2b003a09840ed81030806096c08383211c76052c03c8209024b06b40d9950b003a09840ed896f005e04946894103803a032e1308a1a80f300743e180a91dc2205405881db04c2401410481ad064e04c403c80310966047415a89c10306494c97f84d71dc6040a03cd22b0b2e076c802820900f247c202fc01d00be0f9413084090642341a02fc01d00be09840ed83e5146606cc065405f80be098481481db07ca137c12d9145050a0e0c0178124819716b41c8820880bf09841f29145050a071c79b81db1dc2184c316854f29ee08441048051064e4a2416c86dd069500760af821911a623bc8e888bb00be0f8c11387ab077200740d380cb0f8635a497b855d03f2052c362819d0c42536c42d857d228e172434d82fb27d9032e065801d1aad069e10c805f07c6089c3d583b9003a18cc0d387c30d4a234c47791d125ee34aa0d3c01d0196347a0a4cd1f1a42194469640cb80be0f9411387ab076e0d0c1dc92270196521410c87c311a623b48af81e7003a051c0d382e90292052c0d184d90832216c13281ff1ad5099653c8e11226a19fc99682970d421b6470541ff91a623b48af84d9083200bc6b491350cfe1dcc19d82970d421b646ae4149881618840a441a78c664da40ff890b0821017e02f82190f8600746b58d671a0e099446988ed0f1e23ac7f688ef0b7e18446ac8d69043a1e8c8fa82370fae4b246b080d51abe1c7431187190a761284273896b1aba0f440d3426591a623bc0ce81a3029618846b483d11aba17248dd405f80be007458c415f803a070a02fc01d0386086400e805f02be0a6c6b5415f84ca089c1f18d55106e13e4a56815e80bf00749ea94bf020e0d246b38d6b11a623ac02f8d6086932ec49ea81070f8652fc3088bb517562ecc290805f0b7a27da14dcda51aad086600e8b9e82bf0d2441b401d8432057c00e941b0fee234c47791d111da457c47585bf0c4e21b400285c31b4108662f286df003a138c0af829b0431104e1498edd26621d844834021921a008214dc005088246bc9f185cb0372104c25f8ab705263b7414d93310ec220cc3338907086912fe002875d1add110625f821d11a623bc8e888ed22be1e3c4758fed0b7e00142208e3d034650d426c81cd03ee035420c807b25ce479c2bd932d1d21138e00e800503ce138c6c086df02be00740028da1097f00146cc87a311a623b48af878f043a184431380050ab650d426c88b301aa106425892e71b2911060028e370eba3a9a21fc611265a106c29389af087e11040d084bf0ece1da4992429b8f4e1ea4998890505362b0a2f2c01d2835170e0028d6f1b3207343bb81a309b219e40fb84190bca364a271d1730efe3de431093e30b861744271842d0da649544cd415f803a057a36fc005003a3432368c02f24510a6614c83568d87234c2df877511de22ec1c58c890ab916d62da9236882b10548b5461384ca184a282d41f0a0916260f48f968a9f0994361450384c6140a207c14b0a9d0d9626e836486a316241a842b7850e0ada047c40f011d167e2cf877c821f043408746c783be20aa10ad31d0429138e2e584e28d870f9447141598972056219dc8d311de474445688bb11da457c47585bf0c4e14cc364920525fa19e2075c29d06ae0134185401d81d60cec3e186f90d8634643fb83e503ce0a14968802f1b1a08740a382930642007489a926104f51b0e6bd88d311de47446e98b2b121207e497b86c71b550cee5d880eb81d60cea351d2b30d170c2c3d88104803b234c476878f029650d406a812f2566007489a4411800a001c929902881d7234c47788bb11da1e3c2df87c30d461be40758dd71f660c842088d7f071615743ba8c8888230c84533802f00da1fdc96881e71b22087436140eb805e01b43e186df0dc6104436882270f565214075441191a623b43c788eb1fda23bc2df8611072a08743d1875d23ea1a2c9648a29144a4f5c38e871f0e4210440a593350c420f440ce8d71243e14ec6b946e3805e01b43fb92d103ce0a141908293028e44d49598f010cca09ec1a9833728ea4cd2208c8d311da1e3c30886270ab6068c2a887690ece22cc20888de8dbf234c47791d10b7e1b7c6be81cd0eba363c344807b14451b7e52f802f00da234c476878f0fee4b440f38d8f043a0c8414986c3828e44d49598f0101aa1994a1a827b02951a8e37c86a31a391a969b4890b02951a8e03688d311de47443e186330d461a9436186d1044e1eac1dc93691216052c97b8d088da3234c47791d10b7e18443458d6d258e07e497b8d830d8f06748d8814a8d871d7468446a58f86346a351c7f71a36342c308877311a623b43c788eb1fda23bc2df821d0f4647d43db871d0d4a2c243518d1101ba1f5ca1a819d2906052a351d1d1115a188c35194b50d92021c1e891f902951a9629685390a662c8c592853b16410cee3e1806d005e2ed44c78bb3171e1a945d093431746089c3d580eb8d120edc1dc833b05ce4cd4024803100d203aa352c6f915ba14e44c7802f00da) (ReplayFast.packedGroup 6 0x1fbc474876b0cae1d6422189b51979043e00e8cac806b01cc0774007800e356400380351b2103be89688ef23a223b48af878f11d6465410b85b3034615440e492ab286a13640fc812480e71b242a8833b0f16490201ac0071b1a1f0c00380731b1e00d4077814b0b663d6458e86451ad903be0a5912d11d623bc45688ed22be2c743b98fed118a09ac6c187af053e032c40a802f1b0e3614311853f0942472499480ef035a264a01ac14b0f86001c0398d8f021e114c01a41258ece07dca6180b5024a51ea09ec72325ba1d3c3d08158806b44b447585b31eb223bc8e888ed22be1e3c8ca8217174628b451881a30aa20724955943509b21d9c0fb94c3016a00d4092c03f0fda208c3e5832f0fb9043e0a580070f86363c3b98ba30676360a039c073000f001c07a80e5a49635aa003c00701ca1f0c087924b165d043e0a5912d11d6465498488ef115a23b48af924b043a09ac0878e591af634dc1928091081239141e486c90a660a7c11f934b282e392c0838a2a821f052c9258dd5021e09ac89688ef115a23ac8ca924b043a16cc092832508120f2411f934b020e04f436485330b1e505c26483cc827b19146d64125a4963472087d24b1bad0396072801d1981039600387c302960394081c01d160103962d9801d04d603941f994670171039613587a3003a184432280b9064a10241e48cbf0ee64a8465e93cb0a4214b46798e0919e102e600e8c92800f001c9258b2f000e052c05c912d11de4744476915f0f1e23ac8ca924b043a16cc2ad86110c4e068c91981c9255650d426c839b072e127ca61803f016a103420c88a3096250943fd87d315921abc50c40b9a4962ed2003c21d029600740038b8d160e44b4476878f195250d4191829301aa25ac185812f0e2613ea003c7c3003a184431a8007160a09cc6df83c91f7a2bfa003c1030f4608740a5855b003a1844313912d11d623b4451878f22be001c5c484d9286a10642588ca50d5e33da003c21d0c221e8c313814b0ab644b447588a311da457c3c7801d000a2dfc2a884d9286a1064347803f096202e400380e50d5e1fec67c889b0ee60cec20f4103803a184465f8a3f1b7d03d600e8caa80e700746574067893e043a02fc1b305310076081805f00ce01cc00e93d30a5e03740d388ec80e701cc02f8051000a46cc6ca405f80a200146cc80510c6a1f2402880051ab6017c00e80f500a200146ce802f024a04f406e852f225a23dc40688ed116a23ac7f685b303b61fdc6b7877702924b141e487b90f7a17ac7cd87d70e7e13b20a4c01d00a2071c0af413d82c201442d040f580a200146cc8161024a04cc02f80510c2200146cb8d95043636744f5814880e701cc00e8051000a04f2039c05f003a019c0ed8051000a17840b0841d01ea489c96283c900e6184431d88ed116a00146cc8d951ade106c06e87772252179c0df40f582c2017c07a8073003a01440028a37005e36646ca81c3265a3df40ce8299271d071e11387ab10be3df431c938e82df19c433b87311305058602f805110b6057e0028d0c827b481c6ad40f580be019c0288133000a03d43d586110c7a23ac46282270c6618d42ab815f1216125409e8aa9154613dc278413d80be089c3d5863312161884308863d11da030c00e81db00a218d400287350436430c3e493e3235e10640ce8053035e080c97c90271b2a12944a684cb0062167c09e80750485057e31a80670266155c028800501ea017c00e81db0c661cd410d8fb90f9217640af877f07ce19020afc051000a178402f801d03b618440af81071ade4b143bb83c902c1019e02f801d00a20014033816f024a481c59a406780a2001451b805f0186014400e800500ce04920d3c5cd0af24f840ce841925a90496028801d000a017c0928051000a2c7c02f801d00a24e7c083815e82c30aa410d8b9882bf001432c41498b6618d4a8587230a42041c5cc83c91509019e58f822703b6097c80284b300cd04960b78b1e820701440b0405f800a014402f8d8081eb2d545a840b1887e16d2039c00500a2364a02fc051261601440028d9f00be00140288d5a80bf017c0588073072a014420994a681970a2491c40b1a2e601ca03cca27062501ce00e80510c22001474e863d11d623b47f6878f22be01cc90385e100f202c40ce93351a1902c610e8611000a08dca5380d5243e15ec07a930125cd01e65ad924d168501ce00e85d90c6a014430880051d3a18f447689530d8a4b4403e93c7263a1dfc3198ee511e215d43c7821d03b6029436b86d3120a49544cd8073033a482c11b844b294e035489a87b506220c4c2f882eb062a09740188753089a13da039d26505960d5a02fc39500a20074002805f050619f455a931d266229ba02fc051000a367c00e81db04be0144308800500be01cc6ed8e031c0e49343bb83d90f46257c9e588f31bf201e46fe8121239901e67928521092e4dbc6fd91b31bfd01ce0ed825f200a18cc3638ee50429017e2ec825f0ad6243c33a938b15563b849878a8115722a942d9807b07b2162a028c06d003a076c13090f900a2096c0838079062a0c8402f807b00e6202447886110f8618ec2cc8eba80e7054429c85351a85017e00e826103b6084410485b122863cdc03c832105da3d5c30385f504b643e402f86110f6a01cc685881d068a0d3c16a93310cde)) (q (ReplayFast.packedGroup 6 0x14457740398f86020c01c87c51b9d00e6041809b057603bc6eb8039249623ac2cc8e8081df319c64685811921026e59680838136020c3e28dcc81070aec077809b038a0d641fa87c51ba2362c5288a4d0ee63eac782927f12022ebc49f88a9039e074c08488811b5214dc3649205282e0e3c041887481df026c3e28b288137071404d8919027a03bc61c924b1b1903be2de85811e7e23ac7f68c2b0536001c07792071ab104f661e80071f7a0f2491982ef1769026e15d8b2f01362be49258b4e813716f411c82d711d64cf49c8896328c64e640c78af515e6144409e860b0e32026a16bcf051639026e04d926e857724640e2429b8ee63ebc1e48fbc838b1f140e28dd31af6373414cc9d91ba9071614c8fbd079207146be81d518760a6c9a541c585320aec6148d7904723ef41f983c9064214e42de80072466255c0e28ba121f2008215dc2391f7a0fcc1e4832103aa1dd415d8217269620bc8ca878f11d623fc6e8913f0bba35941498edd07520d5c44b830a8577074461b429ba32a23ac2cc8dce85331f1414bcb1b16522cb44ec8b2e84fb50bc99642658e86425212dc5390eea518c0e688eb11de21bc45d91d106d108fe16b82f481d70a4c1908357044e4eb4128947501d64a4495940998132283a113c357032a0d4a10dc5811855086642492b6831f2bc457e818f15f508561ed8c2a840f37441ec8d8a83ff37441ee8cba83e330a40e8c9d91879026e04d932b229d071e95d8352837f17fc92a86bd04b9035e5ed8bdf170a16f406b41a79d0a339c5ef85a31c5d063e56d8fab15d905be1718c9082c30f6c1ec8c0e82bf30ac1ec8c3c80431eac419862129da15e48a3836500a60082015c4d113ad009e015801f002e009c0804149800e30ea09ec5210a722bda087d37323b24db2080d48523a903ee2df81c923ba4b6a07ac9a302ca05ba072c32b031d021600e8c9680cf465495581c9043a187c25686110d9203941039403010a0e5c03340e58a661b246f485bd03e1035e07d8be08173492c6c740b19e0a3562045c63b11d6022c78291eb1c5d022e673865119bd00e67828d8e800f00e46b38007029616cc308863b11da1e3c01c80b901ea085c06d814900e6022c3d588ef115a22d450e8b9f1442035c6af80dd0fae02c40ce94311ab9035e4198d0681731f0c01c8d688117007403cc0e5195500e606b814b0b66184409280790116052c2d980070c2201e410b87c301ae04941ca80c3017200e49388fb31b7250bc3eb40399a1235fc003814b0b66184431d88ed0f1e085c06d88ef115a22d43e18039145228946b980dd0fae02c40ce813d1ae102e60a585b30c22035c03c80b924e2216c68e40b981ae049442d8d0880f3007465e80070a72052c30885b30c7623b405c801d02661f0c06b812511de474445a8cbf02be216c08792f716fe18e4149832100f21c0c65a861122c502e600e8cbd003a035c0a580070f8604940d18b7f0172067465f810f0eea04040af813d85260c8409e415f803a1f0c9ac41018c22007465f8539033a04cc31a8cb30ab21c3c2b4835700aa08cc8269335020102e606b885b017104f64098a4281af001c0a585b30c2218ec476915f01ae085c09e83cd0ada1f5c06a841902be03546c292e71a15057e9258db925ce347209ec13d033a074209ec0d724964d5c68e40d7817218440a585b3000e18ec3e1801d027a2114657861111da457c2d9856d0d1e1064206878f11d63fb42ad801d0c4e087411b87d701aa035c9738cf919ee33ec4f687670f4647d44518b0d259104f69ab80b881631b2405840fd998a330c3288cd681cb03946ac40fb8c22492c9388bc881df2ed49258ba280e723bc8e888ed0f1e23ac8ca8217034607249559037286900c63118ac0800f001c0188b18800f001c0a580fd006216cc0a44007800e0f8407d87c3029600c4a1d8b9f1ace03f40a5912d11de47442d981c903ee23ac8ca92ab2986479430888ed22be15b42068845079a001c47885751fda00c41ca855b0c4e057c039878b0f1a03bca3d88d90cb629ec3fa88110a4204f20afc0311ad105266b581039eb2355a07ec03101e9030e6eb80359eb235f2018c031165e00c4003814b0b66040c7ac8125163500c601887c3000e052c2d980c3225a23ac8ca803504d6085c07e4035800e1f0c0928327006a35ec6e986c3176100d600387c300620c9c09280c3029200d43618bb4806b052c1ca912d11de2f4c5468a8f006905263e180311bad030e061826b11ea543a061c0c3064e052400e815f0d862e320afc01d1a09052600e8ce08187007419a835313f634e2018c7c3000e052c2d98031042e44b44759195018609ac07ec9932a1e06741e483cd04fa08fa061c125029616cc7ac8d7b072a00e62d98f591afa28945148ba101de1dcc19d4031800e1f0c092814b003a184401c8f7d195a32f43bb803101520c9c098403184d620540548993064e543c0ce83c9018616cc07e8cb3013600c464e89e9196e14443918b9881fb16cc299932d173232d43918cb723ae03f2061c0250ce2030c0b78543232100e60a585b30c22001c092863b11de474400e8b7f021e4bdc01c4125866a0d4c0178d38811735ec9388dd48073234c476915f09b223bc8e881a30b6607340fb80390aa21a3c4758fed0ab6007431387770cf22364030808b0fda) (q (ReplayFast.packedGroup 6 0xc9401080350556001c03c8013064a102406580890c42157c07a808280cf004c1928021006a0aac036800700f2032c04486210abe23fc475887b00ce021467489fb043a448c14993351dba48a419580ed25660c2c16d83a70f3a0412042c06700da01fc084406780da004c192803505560084003807901960224310855f00ce27ec041d12305264cd491480ed0d45019e0368013064a00d4155807f004201e40418bb51baa23fc4758013064a23bc8e888ad11da1e3c04480070c42157c0339483033a500c06a92b305261a2a033ce092366370c5348a6500ce36b2041c0211b2101fe0368007002604a401a406d810630f403f8013064a00d415585bd004201b460d8c112572257c479939117c63052036c083187a01fc03680130b7a008484b8b7116f23c14475939117c62dca041cc3d00260c9401a82ab0042085405e8c1080ff01b40098325006a0aac0108c4d16da30347d58c4080db004c192803505560084135809108120f246139207029630f461c87730c1a16f40368c11027a304a036cbe3013500d60098325004200d4036807f01060214308801d0f0e18d49cc8dbf11de035c1fd923319b1020e5da86c31afd01fe03680350042004c1928213010601fc27a909701dd01fe04185bd181e30445b4838b00fd020e5bd8c1f18ba31a4075808280db004c192826b081201b4009832504d6102401083f2813718342de809b11d623b44778fed22be22b48798c5f053e318204dc637272231ca01ac5bd004200d4310809b0186007430880fd11fe02c40b088ee8187026c01a80210b7a31346208c3f18922db43d1924d07b20e2c9be895f188646cc47993911889026e01a802100260c9413580910b9a10241e4809b003a0fca058d24b158d026e6208c4d1892310c3d18533016207d43078c471c12311201ac007184d00863e180d90042508c6b4402182be026c3e1802101b2030c5d985bf006a32fa061cd05181216fc06140d981b2508c04d800700260c9406c842307c20084a4280f5021d0366081809b000e216c3108fbb033a063c0af8021072a0fd406c8b7f11a623bc8e881f9195903662de8611042e4cf47ac83cd11d623bc8ca8ba11ae628a451281c9255603ec06c80df0786016c4418edd01ca1f4a081c09b031e057c2de81031955063e010809b000e188447f88ef02c2216c7dd819d11fe23bc8e88bb503f235fa0b0d29d178e379c7128de929b61724707409b8136508c613409b987a057c010809a82bf0834009402180260c94048815f0042001a0afc013064a094c6138025852602a40af80250cbd057e00987c301220c94135840903120a4c05493e705b20b3c0e386b9226902e63e180b8828f16242d48936821f1bbc3d58621021d04f629992a0821f043c8a3859b028e44d2084d233176903be5b78b6881d7058462e83d7183d036e30f94ec816330fc7908c4881372dac60585a31851020e2de83fb106223bca20927c80730cac19b83a71f024fe2009c7c30f8a02c4041801307ca0a140f3803904c2026c96880da8163020c00987f701373594041801307ca079c01c82610162026c968828501b70c840a38293005e44d4780866504f603aa058c7f7013701446134013813603bc0098dcf1bae02e465f401381de026c01c8273010602c409e8b2912c200e41398cbb0ee618ac0f6835907ea085c5288a4d1b16373478290f324fe1e8c48092ef127e2094492895912be160c2c381cf03a6041c084887d1aca481c0a5861501b622dc00987cf0fa61f6c43b885310d6057c6d9849905c20e9c1c7833126c5057e6de84ad229e22240e28da8827b026c01c827301de3744058c007240e04f465588ff11d6481c058413d85de001a077c09b186e30f45778c0b043630e204dc039010609cc1f0856101de04f404d8d64827b101c00383e1033618840ef87810f56009c0109147085210ac389897e81df00e4139808307c21584613809b83be1e0419a91a31efa032414082b6810703bc041809b007209a4656409b8106026c6bc80511851026e04d818e80ff0a4c926895b10e21e8c1ec8e3f0d8a01fa041c7c5013600e413980831b9e014461d408381360744041813d007209cc2028dd11b9a4b1c6d4815f1b16081c3d182191ac9057e01787ab290a009c6b289810d124cd4053809d245206f209ec039013609cc028808303a20e2c2e28775080e101461e81f102be270c877813d1e7e1d0c74441f180a21eac94d832b18720e2c12d40838072026c13980831651074601c809b04e62ebc0288b6a81df026c077418f84e600e2077c0390f8a4d6a04dc09b01de00e4130818e838b1b9438f85371d5903be04d87c51af21f1404d80ef1ba23c446c540ef81de00e4130809b0f8a07fc594885b1aca07543bd8db282933ad403240ef9206026e01c82610136302c00392071955026e3e280ef052e481c04d81490b3223ac8ca8d57225635aa0a4cc2903a230ea077c00703e2052204dcdd3053235ea01cc7c301de026c01c818f8f8a32ea09ecc650f460864624409b813603be0368fbc813700e465e80ef013600e409e8cbf0a7200e42de8773181618447de83c907c24a84657413d81de026c01c8cbf0a7200e42de8773195a302c00386111f7a0c841e48b99027a0e2c655920716fd04f613289a081df00e4660409b8f8a2ca401c8b010107) (ReplayFast.packedGroup 6 0x1fc80d8463221501fe22e807e8013044c0048114835f06bc2e680988687172c3cd41b59b36007461641af836a06ba19dc0a91aa101d603a847509fa1142065c6430a5a032a0f1c51903c5033e067918c866f037430b89ff1eba106c2d24331800a22ba041d14701050cbe141828701150cb696880d883c7185c06e86530a3e067445c81e2864f00dc24341538a5e054c40488f127a50c9699882fc86471bf4378808a864301542ff81d0862714b429c8af48623136c5bd430f836e15da186c35705f90c2e1a982fc86134b4407240efa28a066c07742e988c60ba487e4307a26613e4094430581725192181c047009a082217fc3f721ed0bf6003808485f7183ca59429f8cca0a7a0e2c0b1038906fe05881be81cf04cc07342f985ee30b2173d3c901150ace36982b281871d14061400f8a26003a01ac7150069057ea2e815e831f081c0c7428b800e1f2209fc28b05350086010904520be04e4878413b85ce04ec815814520a104ee09f94a28237046c84d905502763f8a17bc005096a30f2177c1cf09d102f63bf80bc85db38e400e8c5080d301a42c2411182223d0a0e4c63303910bae8ed86a885d3118422d901085cf426c81e813720a90ab61568b570a623732156c52f0a5a2d62064c0c9000a0ab2171c00518b906be0d7822e85c300145bd42d78ef21a9c1b542bb806e1a0215bc3c5000a0f0a15ace61000a318a156c2ad1906147463b42ad8a66148463a42ab8eaa4ef431f42a9825209520e2c5930ac60712152c44f04850a7e33684a301f9090e0a58242853b03ac06c87b48537001c0e540139f6a004a013c02700250a6664d8012834f069c009402b8056004a080c10100250a5ea388012831f063c009412f825e004a140c281002505be0b7801282c30584009415f82be004a14ad42300250a4e99a8012850b0ab4009427ba5ce004a139d4a1002504260848012820b0414009426f9dba004a06cc0d9002509ae389801284d30c240094265860a004a130c29d0025097617e801284b70c0c0094259860e004a07cc0f90025094e17f801284830bdc009421b85f6004a10cc2f900250856175801281e303c400942138526004a106c3130025081e38b801283ff0c2c00941f18646004a076c0ed002503ce079801283a70b9c00941d19066004a0e7c719002507260f3927281ef03dc00941c7a97608ba0e2c5df037f052c3cd41b9818a022a0d8c61d0f69067e8dc8448811f3eac10b81c90b8a1dcc315838b07ba09048f591ad10e653cc2f187a10f3e24fc0cf85910f261e54342808e805f00bc0df41a7805e52a2018c02f0061066e017938e820300bc080418f805e11aa0c4c02f04b905be017827a82c300bc358415f805e0d420a5c02f239d04f60178466825300bc6a04125805e0f2a087c02f28e504260179318820b00bc7c04103805e251207ec02f25c103d601782a481df00bc12c40eb805e4952072c02f12fd037e017892c81b300bc89a40d7805e19fa065cceb000a3052064c2a91d1a3a7c28e8ea8818705149f440bd8bb21e6a05cc0bd0172030c28c85231d81030e23f80bd96c602f4290852516bd02f65b18b5d0a723af205ccec9074a14bc75f402d805a006c0148023130e198498e89d48163026c00289b68137001c51b4091898e004a045c30d0025022642d8012810b070c6134083a63e1d8c3da4007800e004a03fc45b203d01e6187801280db0c4400940678f564f8c14a87b4802730840028d0d0f863084033801329f651a2009cc21000a004c6864067803a09ba028ce97000a31fa01cc5210a5a36ba01ac6210c9e10b435040278c424ffa009c01304dd00961d183808043008409b813f2095008683281452059004e01080070026308464993711a39008600380511841004e0928d07000f1f0c3e280071b9e004c19280270556009401a87c5000e2584033806d00260c9415580210f8a001c4f98ce513ea08743d192b912b221f401c8edc80db01b403340398526448c01c406d804a1f14003806d00260c94013803504d610240548f8706da3b72013c02500421f140038013004e01e472a8c031cfe3b5c92683d912be1fe46518d010bde52b203cc0070f8a009c01280131ba201b41098cba80db52f45d7402780260c9413584090bde009601a8013064a1eac01292d107c2108c19a80271302468c07a80c905d225fc14e8352804b00d40128013064a01e420287ab004e188442d8fbb036206e406580f502020624149806c80f3188442d8fbb0362032c3d58013064a10240c482931dba0ea41d5830b137603b47c0806d865a4d5415a82ce804b009400983250f7e00d2012c03500260c9401240678f8a001c6e84035800e1f146b240219206001e01a8013064a001c15587c3197e008401a806701721f0c6eb40678f8600d461d4007806a00840338007003a1844036920700f21f0c04581a726ca16fc5c54079800e481c00e87c31a0a396460487cd1d0901b600e87c300da37d49258cd480db1f0c71340678f86019c01a801304263072033c067184e01b401a80210f8608e40b781a680db00d40108013064a09ac90384090f86052c1e48c670122316c646860d0f463c8463c4067806a1f0c648403580da18440098325006a0aac010806700f201fc6df8cae80ff01e4033802100da01fc9259097174501e61e4806d0026))))) (q (q (q (ReplayFast.packedGroup 6 0x1934028406b815a1ec42e4820704d606fc11180b108ee065c0e5823d00d60d3404e80510ae20a6c138816d0336048a04ec3950b9206fc05891b1013a4374882904b056e00f4441919f0801027611181970abe0e1404e86d101ea18242548735020501ae0cb85c9047a072c05891b10abe19bc3b086ad00d607ac3688225019e034c30481ff22de0334160829b02da02e41c281038722445c3c6911a8173437487390ed10a24192010d3c500960a0c34f827900aa24349f593bb0b9211cc0b7826b0322084c01080b9037e0e5c08486ad12f2040a05cc62f0bee17e42fd86310e4e0c12010c0210c5e18c405c8f9e8043072c132826900420a6c0dd90ff21e21ec43a1882d22064e5c79a41bb839614c41d34191815a24320b7c2c7121a012c34f93bb27d6015413c93c50b920a0c3da882d0bf21ea40758213037606440df9273072e2c5c14d40df848a037a01cc16f193a00e2189c3cb1fc1037e123824901bd0a7e3e0829f05350ab61418287004501460e582ad068a00140288313075105b6292853102da00141b5416f828605bc2948050878b12341e24335806a0cd419b437f833a0a4a04bc07b012d0d2e2a0814284db09b40e5432f8c963f4a0c5c5d7028505b6298852518f5032e35b86b30a1901be10680f7011603140b4816d0536062c176820d01ee3ad404580c502d20cbc03780ca85db4304861873f2135062e14d820d01ee3ad40b6808b018a05a40798133065e062c06590c1210a426c3a490bf278a42f4147883b10ba0c6408ac3fd2151032e045820d018a03dc0b4829b01e60cbc0cb80cb04460bb484f8f510e9a045486342ed832e1d1c3a58f3b213a04563cb8799044e04520c5c12905da1dba065c29b0316032a14fc6c9044501fe03f824284ab279c0a1417b8c1a4a92012c783004904fe6198005053d04ee09f8005072104162478142807300e41a540c9830204ec0e5409782f60dfc0e5406f83c203b40b68047020a04a404b806f04aa457406441c783c2071a1e5d053026a40ea1e2c46102850f0e04e8142876f484c94a43ab888a050a0d8c70303610da636286c91f42050a1b2d26d02850d8e2e78142855b0ab41b283630a720da2174c2e921fd0ea6640800506d10d1e5b98005068d0d66643800506b10e9e262832482d7022c0b5806c8417082c64581b3045d061e1319446800f001c0c34099800e0262089c0070225032e00380ca8223001c0884331800e0cc20e1c00703850e960038642855b001c15643a3800e105a028c00700a10be600382f88737001c28d4397800e14121c8c00709ed0ce60038338832f001c0cb4277800e09da1c7c00714710e0e0038a3484eb001c13a4271800e09c21c0c0071c790dae0038e9286d3001c74c4365800e3a5a1b1c00716a50d660038ea286ab001c5f3434f800e38d21a3c00717c90d0e0038bec866f001c1f74325800e3652190c0071b350c6e0038ba48603001c65842f1800e2e1a152c0071b41070629581c0853f001c6cb42798abe0c82130c007253102ae0558142801f003c467873b1525090e2468142847702bc0a14223897a0762091c4450a82173c8a4914b07be17f425387310d761acc0c492cb10a900be09184a103361594304829f005d07ee28f81fa83d34ce40a1418b800e062a0a4c1490531079610982d883b3001c6cf41d784c208320e8c0070aa63602040c7330101072e00384548287050c0038d9280cf001c13c40318f5646bc9f180530c421dfc377834300ce1b4c01841c183460cda0dac007036906f6003831a835f001c6b741ad83ba46fa0cac1d9035a083a0b7c0070ce614b4299834e8193001c0644147800e0d1a072c0071859036e119856c819303240e5402380460c3204cc3010dcd0216326828a806b001c1f84023839e01b40428023013202c40d380f9006a074204cc023039e036c0368085051602c407c9121038203c413181ae8047036c04281cf00da008c05881a701e203e40948099037a02241a982b5288a05bc11182f08133069c2e982630131008e00381d101121ea43d387c9004602c499885df0179008e00381cf03a21f243d387a901b6021403680f9037a039421680230162069a011c63300460794152816e81b702140e7806d01f203dc00380db04ee02c40d381d101120ad42ff85f90c061ea414d87c9006a051c0de80e5085a05bc269844f048607a47ad85090475051e0ee85d922864cc40eb806a806b1ea42fc81c12242173401a81dd054a03aa096c83f0d320ada072c0f9000e06f495187c881b7022400381cf010a01b407b83ef032a04b40e880db04e2080c17e87a704de0a249d88147034d036e0e887a70f52073c00383ef00da022c04280f901e2188c19284d301b60a249d881a701ca3c7c350893728ea0b345f540db839e01b43118085064a134c07c826f01b50c962b8944728e9065600380f707de03c407c853d0942513c42384bb03a21ea40728324805f12ec39886bb005d0216003819504de02121a8c73d202908ee1f689550e6a08ea040c6bf01020d8c036434f800a31ca1a5cdbd0a2e36ca1a4d015201e12e47e543458a6210ba176c1291e59036e0dd80db03810ad6337866701d60742108c5d304210456035822e8227044c4aa407580ea16ba089c355000a00741768eab07b20ad203fc07f203a4424230910c80ff) (ReplayFast.packedGroup 6 0x13483a91b506ae0c0c198804a80c700e4019831503fe4214847801f016603043ea905507320bb442890b308424222025c039210a003485e8693008a056a01dc03900660c540458115006e07fc031800d217a3d247a581cf0f661ec486280c71dfe013483a923d017d00de01c9085001a42f4266828e801b00e4019804b001a022c26e81fe801b00cc01c803b210a423c16682c31fc642a4844803710a21a0482a88392372469c0cf827f21860034859404b807200cc025803b0d2e01b402791c10ae24b8c145404b80764f147f180330072423c0258259207a0b0c84483b121861acc142404b80764f147f18697006600e484281ff0576013c21c883f0542159c34c91bd02de0adc86282ed0d221db4144875701b100ee0198039210a42fc343803b011607fc21c869b09ba013c150828d107e46f40109387021d00ee01c9085217e1a1c019908f0536012c08d806d207a1a6c05b803d0192447c42087fd035647045ce8291002a005c83a8fe3007605f482a812b0756050c1b18103051506ae019803900da40f484290bf0d0e00f488f883f0d320adc1768289237a043e08785670072421485f868704d60dcc86281090eda1d5c06b411b806600e4011825921820a6c85f873b218612ec027804b2382043c39a83ab06e5012e01c90850d0e1b24025804f019207e42b390c501c7038c3f140c9806600e4011404b806600e4842806d207a1a6c9f7883f1082205c3fe80230072421401e8033211e02dc150823d00a6012c2b390751fc608cc01d8087035501c685f8fe3078a42f2019c033053601c408d821b210a032414c8395207a04b4365411b853601c48428033207a4304871829b00e200cc10682a71fc640f40be9055218220e441f91b90d32046ca0290c30e7642fc16186cd211105f6083813502f90a9e14d8071006608348609085207a0b3416090e3217e422441c883f0e7646e434c90c303321ca482a407180660904129909b00e243041658390818b00e41064063822a0392019c063043209743f090852182031401991e1107e1a6414d87e103320b7a062c2c5054e086484d87e121820974842868d00c6031475a8eff1fc600dc08a831e858b086484d87e121820b7c0f98390854f086484d87e1218209748428063095a316441f88430d32246c1df90c30333501408dc395056d018e10c80c520aa426c08d825d0fc242148608c59107220ec8dc885d033242240318c9f054e430c854835b06ba42949ca90b283330b148548391033101c6038818487231d2c4e842eda11e0e7485242df85da0b7c850874b21990e3e39f829a870b031477f411b8236060a1c0c81d076607421b9c1f50042050a1b8c36300de19321b5c4a105a10bbe07b82ee86130d8c18443558756065c2864231887a14742e08230869f0a0c326434d852e4a120e3c1f103c9015e07b8056823304640e3434582f6106413d4343836e0d5a184c0a90c990c1e09f83a7039e49ba182c0af05d3040c1d5814285c7050c7ba81ea85c301ec08242d187561422099c13329d10ab6099845e847f04cc11f427782661552095c133025509c6099827680cf04cc03341cb826609c20c2c185039505f60be81ca830306040e541838306072a0cbc1970395028e05181ca815b02b40e540ab8156072a07bc0f703950a5e2a581ca850715140e5416582ca072a0b8c171039505e60bc81ca82af055c0e5416782ce072a0b9c173039505d60ba81ca82ef05dc0e540a18142072a133c267039507c60f881ca82ab05540e5411d823a072a08fc11f0395048609081ca823304640e540ed81da072a079c0f30395024e04981ca84bf097c0e5409f813e072a0aec15d039509e6174824281fb0ab407e42458b9606fa0bdc5b302f50446143830680e716e40394031803a00c2003c0070221015e0e78056847f114c2ab423d88a610c2112c453086d07e62298432828712440a141f58912050a0f5c48b0285072623d8142837711f40a141b1884a050a0cbc5430285028e0518142832311c40a1417f88de050a056c0ad0285029e053814282df1b540a1416d884e050a0b5c6d90285048e23c8142821f17240a14109888e050a081c5d5028503d61aa800516e903ae1a7800518a9034e1708342819f0b8c1c040cd871e00144dc409b8a3a07d2018c2fd000a0c0401881af240e0c6c2d182a48063001404d80310c6a0a2a05cc143293e072a057c6db028502a60a1854d039502763b9843d0d924ba4465879d0361025605481ca810b088c041945103f1020e002822325ee12aa037c547028501ae3c3828a80a305fc0e5403984260bf2013d20705f900860108027015e2432013c0210096009c90380af0865009e01093c5004e09ac103829129d615e42e6847d040606fc2b8828a804f00840578021255e18842bc80830615008617e80390042012c0cb8051086a4abc335802724a6157c31087ab00d605ac0f88297012a0314087806e80d7523c1f4823f00d90146010804b00a2188456240518042012c562848108fa00e401093c50abe10a491087a90f561e9c05881bf266203ac0e480ad04e2021201cc29129d6172417e8477032e11cc23e855f0096081c9dd826b00424f140588353037e088c035810906e21ab418481e706e60b4401c80ad04e2431485f878d215100e6028829b02ea460401c405184e2)) (q (ReplayFast.packedGroup 6 0x832049c02503e1021e0008267003e005c01481190b36274a042c0250002144414b80a9050600141928083827e125c14d8001000a0a9409d87c1013a088a034c0010f82009400080690152088c2e0829b0d920a0c14b85110e060014192813f0c2e125c21e88850832106c78f82bc80d3009400082670016001430e87c1030e0c24326829b0446166c1308121035e04ec18d8629027d012600082670ae2021a017c2670c9a17cc09085090b560632012c049000a0c940348001000a00bc0ce8024805f002c14d802f0a62000404184191e3e01a4043408381ba000496a881b0f820004002831b010a06ba034c049074e18542b3829b00160004002853101ba01a42dc81af039a0a9404187bb071602263e0822281071ddc00085e90bd61f0411180830716206440d87e91fda22d44a587b701a2130a043c005057901a601780050635012604480010f82088c017804900d225a4037800503a20c6c10e81cf0b8a068c4e2807d8002186c270823509c901a60d88f1e809300043e08223053600bc005800506364b1c0d7402f85360004131802f008f00042e99449027e216403780050f82088c04d82a4805f02c400082630ba6187409e8186803700a400d8eff0121002e00087c100fa001418d800b000200140ce81a3004b471415e400b8002011c325800b0002011c13387f703a2087400282a50f46088c03e829b005e0d8c012402f8ee6001418d800109e61b240fe813f005e20a490f8325039e4b640348132805f22b48e88a52804b002c000804704ce1fdc0e8821d000a0a943d1861d0162088c3178087004a0124049871d259225643c7921f064a073c96c802e8127000496880b10666024c1b940498002011c043829b0016099c3fb81d1043a088c00282a50f464b4405881e70c5e04fc09d873525ba41fc7dc8959009216bc3c78783243e084c04983c3064a07d406f802302da1c0407e40258536087400282a50f4602c421d810907563ccc196813f02761cd488a92dd1ed2127488c89590bb6056497d400b8002011c1338223000a0a943b987f703a21e8c31592d100fa0c6c2e280b103ce18bc14d8649004a021c0058093028610ec1d5813f02761cd496e8fb7220607bc4ad4093800218740b5816f0539021e14d800104ce1874058862f000a14c42928325060e04fc07c83ab252600be1b58247005d009614d80870d9214dc0088ef5204600949d393b8808f001415287f700fa088c0238099000a1fdc0e8821d00020a9430e82230536027c049806f0696025a049c00100fa001418d8223008e187414d809f0c8e1fdc0e8821d054a1dcc3d180b103ce18bc04386c91dbe3f940498b7d0f720cb41e4925304ad027e326800d0a6e0d8a04cc22303a2000414d80990ae204bc10981f101e60a640c14099843a000400282970506025e1928229027d011e0028001054a187403e831b0b8a01ec023830905360f0404b834f027d025e00280010b8e0af42cb83c10d922c5409f8325024245e2023c07b0fee07440028001054a01f418d85c503ce011c2cb85c706c60af40e08213064a008c14d876f07820ccc09f404780f608743b987a30002187405880050c9a0a6c04991f50f724b2409f83c90e3a3d8c07783250092011c69a40938a221714000800512b2256c3c788ad23a2487c0fb83250b1a1524037407d83ce00042e9826300fa0844058815f13a501ce3e08000806307740499142803b418411781b3013e0822000c005064206d41808001057a00c40e8924b0549000604c8005064206d4180821700020c940398567003a0c6c0e780b3033a02fc06081af104209c40bb81750156027c1778097041903062d980051eb20a9205fc005064206d4180821700020c9405981a1034a0674039912d11d646542d9801d06360e0c06681bd01ee20840d781d526124aa415b930710fd02ce89688ed0f1e184411b80d5068901ce00281b5064244b4475801d06360c04039827101320a948f5933b035d01ce0398099800a007418d85d900d60762039c005064206d400e831b00020c9407b8345033a01cc17e4057827e128402b40978d3e0892000c00506420004038c52d05350006002801d063601c400281b50602085c19086110c7a23b43c788f10aea457c00e831b0b66000417e821306a609f4195818b04764024039819d046e487c2b681c7032e12e4362829b02761d3a000c07b000a0c842d98611036a18f4476915f0f1e0c0410b801d06360bf4109827d031601cc0ce8237243e15b40e3800109721b143f9829b10c20c64155407384260824932820f04e207740f8865e80e30af490381c2803b051c0f6801d04ea0014180923300e20af4018809880e3085c46988ed0f1e068c039943503e20354308848501f6041c04b4063a30e46241d6404d85260bf2025c109028500ee26882a0806f02b40c2400d8536003485e8033007242148478037213607c402590c3007642241b390550046013403886c50d661d4c142892f01aa202c0a7404d80f63ad40a8806d101a1c0c49887508077003401d404b8072421400690bd00660a3c41c908f033e422401dc2c3058201c201bc0390066008c01d8115006e0c5401c9085001a42f4019828f1072469c847804b2186067c3e8886504421f7c8449055216642941ca836d0291012e01c8033062a07fc00680631dfe) (q (ReplayFast.packedGroup 6 0x9647e5803d223e024c2989011001e405c27f8062801f000c10d8ffd04b23f2c05b90191fd61a4401e82eb223d000e8018003001e405c020838f20290106020901101c20a2c00180412022000402184d7055a02ba021c0432006000c020901100023bbc7758fcb028204dc7e8805704960372021c1cf008a3f5c8018003001e405c02090110536000418b82ad0392403c0218feb0d3a09a47fe8fcb016e1aa4429889b12764062021c0430d2602fa022c04101c24042020c003001e02d480b400380720b62000c0031ffa011c022901504a60b640208fcb00063ff4022901504a63fac02390030536003c80b87452022406434880011fa205947ef4045808e400c022829a808f011c80881791fbd011e0018ffd04364054120829b0e7a1d1c80b80152025011639f8749202e003c809404180063ff43f090150432400c12e82d9002a405c39f86e11fd61a3438489170d320b3c04c83f906162274806400383e2000c007803f838e0bf2001d0170006404401f829b0e7a1d0480a901304ca010201fc0032022405c801803f01863f2a01fd00305b600fc06f81571fbd00fe80b800320221d1418e4003a02e0114072900305b63f2c0ff80b70d52215c3fe8097000600fc256900f075e011c8094045a02e0b6c0b3817305363f4406f8fcb0176215c3fe8097000600f401f84ad1fd6403c13283af202a1cec8094041808202d40598fcb016e0ac404b40419fd60114020803d201e3f5c7e5849b01ee40449238573013e405c05980b5a0061d1414d40b384b20d4414d40939082210c3fe891b018e3f2c12c89b3202900567f590150d1a003c1da8fcb007a447c41f8699002a06647e84015801e0ed47e5803d202a1a3488f88410ffa1acc08380b5016604e400a8093095a0d2494281c90d2e15bc02982ad277218642e591ba80f30dec7e88feb001e3ff416188511fe9003e06b8079001e03960b88fde801f0a6c007900281c3192c7ef40db855a02bc14540d7a006404414d874b0dda405203cc6ed03e601e204fd01101b6027c80186b30162039480a86950de21f8413480d701e603b47fe80e105fa0d5c1a9833d067e0744116822f0732047480682490305027e80181451f96027c13480e6813f400c80c8feb0d220a6c18b809e81cf4054072c74b0535036e80881f105920a6c298901901b640547f580e5076a3ff44d98915233e1f8a072d01901b61acc179806c81b70a6c7778eeb04563ff412c82651f963fac05b803d0d22100406d88410a621ff406340e19dd63bbc8b3915081bf3f447fe87d1202d03761008f06800300043ff40db80021ce2068c001062100b6000802c819b000407340c980020be2063c001077903060008338817f00040ad40b380021c2a054c001137d027e0008b0e813300041e3409780020382049c00101d1000e000800281070004614407d8002272a03ac00116d501ce0008b7680c3000461e405d800230d202cc0011815015e3cc879716fa01d202ac2ad020602bc3cd40478e860a6a00bc00106721894073833720cd003e000800e802b404409a906480230004072400f862e0392005c10902de0412002c1f10419000617e8047000a00040b5816f02c100060008047000a003c005861b06e2072c008823b03c9001614d80830002011c1b1823b002a515402f806900090056023808304760a6c000836306960016007800b000a0c04192813f0ca614044664011802a00440058005074e01f41804015801e002c02380010c360dc40e5806f000a015c14d801101261064039836301620c0415e813f0c4a043430a85250476084c197906520b6065415d80ff107e016402e806110f2069c4a18393205e213c2db80da8023024c20c80730002011c1b1800f001600141a583ab0022186c1b881cb06020af410b823b0426050c057816f044616dc00a80d5055e013200ac28506650046000829b008e0d2c049807300ae003c005800500aa0c0418d832501ba14c411d80690502005400b804f0022049c8179041021603fa049c001008e0d8c049813f0002025c1d3804700de0a6c007800b000a149410983010c4a043482d867b20d5008e10c825b0045025e005800506020004023836300fa024e1a583ab03d60b340fa407d862a003c0fd813e80e7015c00080050c3201cc187831a80e7011c02b800f0016000400281b1240e072c17883470ae2078c1a580f4808f011c02b800500e6011c8e2800080e706dc18d40478016001418080730446085c0008047012625a432585c1039e0a4c4e2819d00f9024e0028325001e085c00280930579011e0418073001e085c002829b12d2011c192809386fe27fa047c34b053614c4006408781e6075a042d14705cd003e000800f04da020e0028057063501a61b183ab05c5015e000800500160c0415283830f82088c7d5808f03a20a540d740498e460272007c001001e02a402482830a22020a024c001001e0a5c1d3400f800a003c19280010c3a0c24012c29b0a520032007c0010c360a6c1b8800d0a3a015a005c001000a00941338069010a002c30d80f706e213a4548829b0f821064152813f0462088a005c025010a021c024800104ce002c002809301e60a6c0588129012e0c6c0d18261000a0c94024800104ce048409f800f0c3a0c2204bc2670ba6063408e81550415024e03480930426) (ReplayFast.packedGroup 6 0x16bc2d380ef003e0afa016c71d05fa084c2dd80990c4e031412780eb005a03c62d3813a81d71aac2dd80990c4e0d841af835b201203ac09a83270926410410c90d481d741ac7939378818b40747d3910921be115ca678868815f02dc878800321ba0b0c14691b721cd029e009806704060132022c0fb002609c403381db0c660054145402384260294077820c8027051c04c800d01f6008c0c5801304764c3a009c1470132003407d8023031603c41d5800104764cec0828045015e004c111402381d6051c04c800d000203ec011828b018a4f8c05382c7005503ae05b814701320034000909901f6008c14580c5020601ec01881530972427c103826b037d031607d80c481b70bfc87840538d8a221c21d91c68053014c01480ea802b1764057823b018a050c12185a90b3a0052062c0f100020eac12a40bb875603a200cc01904461dd41c480b7028e187403083d30cba03140638075027e223c0c388bb01760d2a00cc01907a6018200cc0190445004e009829a8047008c06d409d813a0a6a07dc023055903e60118efc81ef0da414d40f1804609da077c0231dfd006e011801a8093012414d40eb804607e2074c02306e50086011802080d3008c034401980320a6a073c02306750346068829a81cb0bec14d40e1804605a206fc2ab05350376277829a8137026c14d40d787d60a6a06ad10f0535031e7e1829a818b3e4c14d40c392c60a6a060c89f053502fe7ce829a817b008c38d40bba40a0a6a05bc317053502d601191c0816714a414d409f8a620a6a04cc5390535025e3a8829a81271b2414d408d8ea60a6a040c29b0a6200c2021c5ff0c02010a007c605001d01e6055803680e7008c3344031874e008e0188623039e01cc0118e5c80e7073c06280f10c460bf41098272806b189406680c9006a04ec39a906880630bf410980310046135c26a80f104e5005e1ca801680df0a540e8406d82020742031c3950181016e37781d080af0e549984055a28e0742027c3952761012e3fb81d0808f1eac0e840438772074201dc395066d00c6000827a803b00c400e403784ea00da015c2510619003e226811f0a11001e82e813520850016056805080030014000834b0e6a001400080070c960d2c3e0813b0446004403a838d215d001e000800500de07240dd803905aa001c0ef81dd0572198c007864b0411003e5ce945505f9001e3258210800300140078001028e0044003827103b606ec091820f083206740bd805d005306dc17e4007828e06ec091933b000e0a6c20c8013044608245f5819d00aa05ec0d8805c8027006404140078792044c36080448003004402180050376072401c800f00ce001c1ca80011fc242d4841812d0a29000600780670002004c31893f502763d52000c043000a06ec0e48039001e00a401583150a2200ec00082fc807701d41c380828003019c00090ab210242b41ff803b0d061454445888f00e60e6c421886f039a0fec47282d70d9d001e0078067000e011c2f78013800a06ec0e4803905aa05fc091837706da0de42d785650abe0bf40b18012808f010c00281bb039200e416a800f00ce00a4015829b214e3f8485b90b521061cec85c808120a60c4c02d804f09a608640468eff07020e343f5837500aa088a021c039001e00a4008806700860bda022cc8500b1010e1e4804302264a344d2806d0222014c18640439272030201fc93903a100ee1db80748053001426880291f8a0132014c1c90d3609ac122828a801f00140e481bb007d00160268045008600e4029803b000a134c03681d3042a00a400782fd056a0a2c2ef9331017a17449d64005808a010c029803b001e00e415680ed0009011602984cf0ae607e2021c0530076451c01c80530076003c02182ad09a601b414382f50e6e199437f82250abe08fc1be8193045a08bc0cd850e805700e401580448087014c01d80390086134c0b982a1043e022a021c053007600e4002403b8d3600ea007c0390536003c0158021008e0114106808b050603cc1a681710085011e01c800f00561a6c023400f801e1a6c0e78047808e0a82007c04b062a0a6c288841903e2015c29e87c10276088c19485c10d9224bc49482dd116222ec0088465001e130408b843d00f603d407585d30c964cea02bc29b0c3a00e40fc87c1228e088c00880c1077601d41a182fc8097014c026404780a6471411e4045841a022c027838480870b4c88e8482808305bc025403d84ea003200ac79b032216ba007c4690afe11b2001c039000340647f586910006000414d800f202a005480b86e10e761cf4809901100823ff410c8fcb007a447c421891b0e1a12b41a4856f250a072402991c50559010614d800f202a005480b873d20221cec8098feb00060c540008ee91dda0b6c03680d50936403c1478839107e024c8d38699096e12bc3e882b7029a0e841cf88090bd9005680c829b1fd6000c0008041201a1f8c41f8699056e0e5400a8ffd01260e742989007202201e416a836d0bdd00560078014808340640078feb0fc620fc34c82b707323ff400ac01525e20b52007c003043640647f5869104b23f2c01e911f1072469c00780df0de200048a890131fa23f7c7fe87d10536024c2989011095a210c4728703062a06a432a864b055a1b3c9c28146801f000414d800304363ff47f590190d22)))) (q (q (ReplayFast.packedGroup 5 0xe416c808b138a07cc28540158062039c09880b30c6209a4103826b00e61ec43d982d9059e53b4092830d006a032c0ce8205038a052c2ef8053031e06b4054833f05450016018800b0472024401c820d03fe001400a8595003e02cc01e809505b20b3c03286b900b6036200fc00b047200e40028015041a02441d58079006e007c0b780d903fe08342ca8032802b0604028827504060c32002c00b005e001401c820d005e002c11c802d002a07fc048859502ba05bc06c803380b60192017c031007207fc059802f006500d606593b8805f002c13680110f82088c11c8075071a0bdc03082e501b900b60c2807906c6274a014c0e50061008e01880710019007e0c5823b02860004082401b80c6533200cc121003218141419459005d0066141812106de00ba00bc0f90019004e3d180dc8017000c00840079e460042001c2fd0016084c003920700061f0400f861d016e005c28182d9059e1ae40098019277219941038084802f001c005801b0426000c30e85d3052609bc1138203288e3c8c0af83348017001c00187c10446481c0188293033a002c03d823b01820172005c00704de000c3e08223240e007c018809f0a060bdc19a800b0cce19bc9688035003203dc9dc83408017000c003826f0a060cd417b8293033a1f041119207003e1874018809f0ba6002c10384bb00aa2714027933b0c96444400b81e90a0e035402e843b110d002e1378503066a084c11380b1240e18742e9862f016a0a74005809306820b0c35a93b300ae011c02a806d017a07740218b7c803f001c02f82fc80330d2c034401382761cd4066862520c5001e03a80030f82000c00386c50446024c00a82fd006202dc1c685c506c6020400994d700c6031c445801908761634074918300020b8200cc359118a04ec924401586c60d2c05d40138062000c11180070126004c02580190105004e0e5808f0e6a0334312813b20b1001e00187c10102001c03a822300261dcc0304013844617141c680030c3a02dc05f870300a9001e00180b70f82088ca488075071a018c1ff888f06fe2822001c0030026019c2ec828a80070114009806704e2076c3198147013202dc0358223002a029c107802905fa02940ca8007003e0fdc13c8002803f084c16a9153018623c42ba807f049e007c046809711921c0c39a89c504de01dc210401f8e3a03c2003c0a70026019c13881db05fa01ac1118195014a084c3198015041e00a40a380c311e215d42dd804503da026405b86c501be023438186e121c202bc1fb8007004606e410640078e3a088c36980c311de23ac3198099058600b47b890e91fee093c3cb80b1000e) (ReplayFast.packedGroup 4 0x56017800d01a6034407a8015013a0222018c00d00161874001864d0f8209b411180d301ea0054024402f80161874184826d00e900b614180028023045c008402b8062035c0084025a45e0042011ca15002100869978030803f4cb40184015892e00c2007c38d002100360598030800b0f3c00840038022000c01c8004801300c40a3805d11a24cb2002c02303e2001400f801504be0b6401080a127c600aa002c01100621b140118787003e005400680b3001e07c4002863109d61e643cb80091f1e43ec06d824d05fa16bc14982130876067486c88870d22038a004c01107fa441483280091006467c3f1803921b9008e00f801504ce0a2a00fc031004a003600781f105a217cc00a80b9003e0604011800c803f005400782d10be602e42fe83ab03e2007c048805101460a2c20a810306ca1e5c074401f802a003c16885f3017212a42fe83ab01e6038414582e902061e5c0588188802b001402c400f800a048402c400d800a0e9407980ed003207841d1822f001e0aa2002c005001607c2002c031000a02cc00a800b0f82003413680610022088c04983d50ee63e5403a4005802a00140058363015a010401c89d302ae0d541918730802b005400580ad060a0a2a00ac03101660034018800b000a03b411c80b3007a039c0798157002a)) (q (ReplayFast.packedGroup 3 0x1a00ac06f05f900460f6800d80ea0054005800d0c3a09b4a238283027e002c136861d288e0a0c0448309053e174c09d8010801b00bc010814703b6002c12f800d0006007c9a7800105164f8c03e801d05f90036006800b04be005a00fc01f033a002c04a8208804300bc1d280270042103a017c059001602ac0c5825f261d00b60cb8002802b00540168147005223ac11c8061019204ec781402d802a000c000806b04464f8c0a3805d0006002c0cb8021803e06740264015801600842e9802d00290086017800b00620a0c00a826d011204fc04d80608023026c2e0800d0042231c45d88ad002248fc067807b2675) (q (ReplayFast.packedGroup 2 0x22400780190172001401f8083005604fa002c0050025000e30e8001828e003400080290b7e23bc8e882fd05260674011808280030a2c008800b000e079c98a8015000600b400093e30012004400581f1042604bc159832d010d005600a8147005223ac7f6813b00360182003c0110016005413a81f10076) (ReplayFast.packedGroup 1 0x1840018059000200340128fab05fa01bc041400181120002001c0610006002c000800d04ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33503 : (runProg 6 (evenMask 217) (s33503,get4 s33503 0) p33503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h26 h30 h64 h78 h84 h87 h92 h120 h122 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33503 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,Z6814,(R u1 Z3 1)⟩,⟨Z592,(R (R (R Z4315 u22 22) u23 23) u87 87),Z592,Z592⟩,⟨Z1659,(R Z5047 u120 120),Z1659,Z1659⟩,⟨(R u109 Z2324 109),(R Z5612 u26 26),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z152,Z3599,(R (R Z7297 u16 16) u92 92),Z152⟩,⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1878,(R (R Z5168 u78 78) u120 120),Z1878,Z1878⟩,⟨Z2522,(R Z5747 u120 120),Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3773,(R Z7755 u92 92),(R Z297 u78 78)⟩,⟨Z1131,(R (R Z4770 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2035,Z5304,Z2035,Z2035⟩,⟨(R u113 Z2726 113),Z6032,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,⟨(R Z1410 u92 92),(R Z4924 u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),Z6432,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3437,Z6863,(R u65 Z25 65)⟩,⟨(R u45 Z634 45),(R (R (R Z4371 u23 23) u26 26) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1755,Z1755⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5646 u26 26) u127 127),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,(R Z7340 u16 16),(R u84 Z179 84)⟩,⟨Z934,(R Z4552 u127 127),Z934,Z934⟩,⟨(R u109 Z1918 109),(R Z5216 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2574 u122 122),(R Z5770 u120 120),(R Z2574 u122 122),(R Z2574 u122 122)⟩⟩,⟨⟨Z335,Z3822,Z335,Z335⟩,⟨(R u84 Z1238 84),(R (R Z4817 u23 23) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2057,(R (R Z5432 u22 22) u26 26),Z2057,Z2057⟩,⟨Z2792,(R Z6132 u92 92),Z2792,Z2792⟩⟩,⟨⟨Z466,Z4088,Z466,Z466⟩,⟨(R u30 Z1475 30),(R (R Z4967 u23 23) u87 87),(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2234 107),(R (R (R Z5550 u23 23) u87 87) u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3119 45),(R Z6552 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z6940,(R u1 Z43 1)⟩,⟨(R Z749 u16 16),(R (R Z4387 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1793 43),(R (R Z5116 u26 26) u78 78),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u128 Z2475 128),(R Z5676 u120 120),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R Z7384 u16 16),(R u65 Z221 65)⟩,⟨(R u84 Z1021 84),(R Z4618 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1966,(R (R (R Z5234 u23 23) u87 87) u127 127),Z1966,Z1966⟩,⟨(R u113 Z2616 113),(R Z5828 u120 120),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,Z3859,Z365,Z365⟩,⟨Z1292,Z4838,Z1292,Z1292⟩,⟨Z2080,(R (R Z5472 u22 22) u127 127),Z2080,Z2080⟩,⟨Z2846,(R (R Z6256 u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z4144 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u30 (R (R Z1540 u22 22) u26 26) 30),(R Z4985 u26 26),(R u30 (R (R Z1540 u22 22) u26 26) 30),(R u30 (R (R Z1540 u22 22) u26 26) 30)⟩,⟨(R u43 Z2250 43),(R (R Z5569 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z6680,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,Z7112,(R u1 Z92 1)⟩,⟨Z809,(R (R Z4411 u23 23) u87 87),Z809,Z809⟩,⟨Z1853,(R Z5140 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2505 49),Z5712,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3735,Z7468,(R Z268 u22 22)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4739,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1990,(R Z5257 u127 127),Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R Z5968 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,⟨Z1369,(R Z4879 u120 120),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5514 u23 23) u26 26) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2934 113),Z6328,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4200 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1599,(R Z5011 u127 127),Z1599,Z1599⟩,⟨(R u45 Z2306 45),(R Z5591 u26 26),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3331,(R Z6771 u16 16),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3395,Z6833,(R u1 Z8 1)⟩,⟨(R Z612 u92 92),(R Z4325 u22 22),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z5055 u127 127),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u109 Z2328 109),(R Z5618 u26 26),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3613,(R Z7314 u16 16),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,(R (R Z5179 u78 78) u120 120),Z1884,Z1884⟩,⟨(R u49 Z2527 49),Z5754,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z302,Z3794,Z7797,Z302⟩,⟨Z1140,(R (R (R Z4799 u22 22) u23 23) u87 87),Z1140,Z1140⟩,⟨Z2044,(R (R (R Z5419 u22 22) u23 23) u87 87),Z2044,Z2044⟩,⟨(R (R Z2756 u22 22) u62 62),Z6056,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R Z4933 u120 120),Z1420,Z1420⟩,⟨(R u43 Z2221 43),(R (R Z5536 u23 23) u87 87),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3054,Z6452,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R Z6872 u122 122),(R u65 Z29 65)⟩,⟨(R u109 Z663 109),(R (R Z4375 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1771,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5654,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3652,(R (R Z7356 u16 16) u92 92),(R u84 Z184 84)⟩,⟨(R (R Z958 u20 20) u23 23),Z4562,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5221 u22 22) u127 127),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2587 49),(R Z5779 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z348,Z3828,Z348,Z348⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z4821 u23 23) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2061,(R (R (R Z5439 u22 22) u26 26) u120 120),Z2061,Z2061⟩,⟨(R Z2810 u23 23),Z6148,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4105 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1503,(R (R Z4971 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2238 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6608,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z6979,(R u65 Z63 65)⟩,⟨Z753,(R (R Z4396 u23 23) u87 87),Z753,Z753⟩,⟨(R u107 Z1819 107),(R (R (R Z5123 u26 26) u78 78) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u128 Z2480 128),Z5684,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3684,(R Z7389 u16 16),(R u65 Z231 65)⟩,⟨(R u84 Z1028 84),(R Z4645 u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1975,(R Z5238 u26 26),Z1975,Z1975⟩,⟨Z2645,(R Z5843 u120 120),Z2645,Z2645⟩⟩,⟨⟨(R Z374 u16 16),Z3863,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,Z4851,Z1304,Z1304⟩,⟨Z2088,(R (R Z5498 u22 22) u127 127),Z2088,Z2088⟩,⟨Z2853,(R Z6270 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u43 Z519 43),(R Z4160 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z4991,Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R (R Z5574 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R (R Z3315 u120 120) u127 127) 128),(R Z6715 u16 16),(R u128 (R (R Z3315 u120 120) u127 127) 128),(R u128 (R (R Z3315 u120 120) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,Z7149,(R u65 Z115 65)⟩,⟨Z813,(R (R (R Z4419 u23 23) u87 87) u127 127),Z813,Z813⟩,⟨Z1860,(R (R Z5147 u78 78) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2509 113),Z5722,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3756,Z7540,(R Z272 u22 22)⟩,⟨Z1077,(R Z4747 u120 120),Z1077,Z1077⟩,⟨Z1995,(R Z5267 u127 127),Z1995,Z1995⟩,⟨(R u49 Z2692 49),(R Z5989 u92 92),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z390,Z3984,Z390,Z390⟩,⟨Z1384,(R Z4904 u78 78),Z1384,Z1384⟩,⟨Z2175,(R (R (R Z5518 u23 23) u26 26) u87 87),Z2175,Z2175⟩,⟨Z2960,Z6352,Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),Z4216,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1619 u87 87),Z5015,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2310 45),(R Z5598 u26 26),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z6782,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3403,(R Z6842 u92 92),(R u1 Z14 1)⟩,⟨(R Z616 u92 92),(R Z4350 u22 22),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5062 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2333 45),(R (R Z5628 u26 26) u120 120),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3617,(R Z7327 u16 16),(R Z167 u20 20)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4512 u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1888,(R (R Z5191 u78 78) u127 127),Z1888,Z1888⟩,⟨(R u49 Z2531 49),(R Z5760 u127 127),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3810,Z7805,(R Z323 u23 23)⟩,⟨(R Z1146 u94 94),(R Z4808 u22 22),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2049,(R (R (R Z5423 u22 22) u23 23) u87 87),Z2049,Z2049⟩,⟨(R u126 Z2768 126),Z6076,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4067 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R Z4953 u22 22) u26 26),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2225 43),(R (R (R Z5541 u23 23) u87 87) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),Z6472,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,Z6898,(R u65 Z34 65)⟩,⟨(R u30 Z679 30),(R (R Z4379 u23 23) u87 87),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1778,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5662 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z189,Z3658,(R Z7370 u16 16),Z189⟩,⟨(R u84 Z970 84),(R Z4574 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1950,(R (R Z5225 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2600,Z5796,Z2600,Z2600⟩⟩,⟨⟨(R Z352 u87 87),Z3832,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1278 u26 26),(R Z4826 u26 26),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2065,(R Z5449 u22 22),Z2065,Z2065⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z6186,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R Z4118 u127 127),Z495,Z495⟩,⟨Z1507,(R (R (R Z4975 u23 23) u87 87) u120 120),Z1507,Z1507⟩,⟨Z2242,(R (R Z5560 u23 23) u87 87),Z2242,Z2242⟩,⟨(R u128 (R u126 Z3186 126) 128),Z6630,(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R Z7056 u16 16),(R u65 Z69 65)⟩,⟨Z764,(R (R Z4403 u23 23) u87 87),Z764,Z764⟩,⟨Z1833,(R Z5128 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2491 49),Z5695,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,Z7400,(R u65 Z239 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z4690 u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1981,(R Z5242 u26 26),Z1981,Z1981⟩,⟨Z2662,(R Z5856 u127 127),Z2662,Z2662⟩⟩,⟨⟨(R Z378 u16 16),Z3870,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1354 u92 92) u94 94),Z4859,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2097,(R (R Z5503 u22 22) u120 120),Z2097,Z2097⟩,⟨(R Z2864 u64 64),(R Z6278 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z528 43),(R Z4172 u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1578,Z4997,Z1578,Z1578⟩,⟨(R u107 Z2274 107),(R (R (R Z5580 u23 23) u87 87) u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3320,(R Z6738 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R Z7176 u16 16),(R u65 Z125 65)⟩,⟨(R Z824 u78 78),(R Z4432 u26 26),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1866,(R (R Z5156 u78 78) u127 127),Z1866,Z1866⟩,⟨(R u113 Z2513 113),Z5729,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3761,(R Z7646 u92 92),Z283⟩,⟨(R Z1091 u87 87),(R Z4757 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z5277,Z2017,Z2017⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z394,(R (R Z3995 u23 23) u87 87),Z394,Z394⟩,⟨Z1399,(R Z4910 u78 78),Z1399,Z1399⟩,⟨Z2196,(R (R Z5523 u23 23) u87 87),Z2196,Z2196⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨(R (R Z1623 u87 87) u127 127),Z5029,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2314 109),(R Z5603 u26 26),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,Z6793,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R (R Z6846 u92 92) u122 122),(R u65 Z21 65)⟩,⟨(R u45 Z625 45),(R (R Z4365 u22 22) u127 127),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,(R Z5068 u78 78),Z1731,Z1731⟩,⟨(R u109 Z2356 109),(R Z5635 u26 26),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3633,(R Z7336 u16 16),(R u84 Z175 84)⟩,⟨(R u84 Z923 84),Z4532,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1898 45),(R Z5211 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2552 113),(R Z5764 u120 120),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3816,Z7837,Z328⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z4813 u23 23) u26 26) u87 87),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2053,(R (R (R (R Z5427 u22 22) u23 23) u87 87) u120 120),Z2053,Z2053⟩,⟨(R u126 Z2780 126),(R Z6108 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1468 30),(R Z4961 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2229 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3095 128),(R Z6488 u122 122),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z6922 u16 16) u92 92),(R u1 Z39 1)⟩,⟨Z724,(R (R Z4383 u23 23) u87 87),Z724,Z724⟩,⟨Z1782,(R (R (R (R Z5111 u23 23) u78 78) u87 87) u120 120),Z1782,Z1782⟩,⟨(R Z2457 u16 16),Z5667,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z201 1),Z3671,(R Z7374 u16 16),(R u1 Z201 1)⟩,⟨(R Z988 u87 87),(R Z4588 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1962,(R (R Z5229 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2605 113),Z5804,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3847,Z357,Z357⟩,⟨Z1284,(R Z4830 u26 26),Z1284,Z1284⟩,⟨Z2069,(R Z5459 u22 22),Z2069,Z2069⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z6244 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z505,(R (R (R Z4135 u23 23) u78 78) u87 87),Z505,Z505⟩,⟨(R Z1516 u94 94),(R Z4980 u26 26),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2246 43),(R (R (R Z5565 u23 23) u87 87) u127 127),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3234 u64 64),Z6662,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z7065 u16 16),Z88⟩,⟨Z774,(R (R (R Z4407 u23 23) u87 87) u120 120),Z774,Z774⟩,⟨Z1847,(R (R Z5134 u78 78) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2497 49),(R Z5706 u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z256,Z3716,Z7428,Z256⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R Z4720 u120 120) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1986,Z5247,Z1986,Z1986⟩,⟨(R u84 Z2670 84),(R (R Z5870 u120 120) u127 127),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z382,Z3882,Z382,Z382⟩,⟨Z1360,(R Z4864 u120 120),Z1360,Z1360⟩,⟨(R Z2101 u120 120),(R (R (R Z5510 u23 23) u26 26) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u49 Z2898 49),Z6300,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4193 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,Z5006,Z1585,Z1585⟩,⟨(R u107 Z2278 107),(R Z5587 u26 26),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3324,Z6758,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3585,Z7232,Z139⟩,⟨(R Z829 u78 78),(R (R Z4456 u26 26) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1874,(R Z5162 u78 78),Z1874,Z1874⟩,⟨(R u113 Z2517 113),Z5738,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,Z3765,Z7673,Z292⟩,⟨Z1124,(R (R Z4764 u78 78) u120 120),Z1124,Z1124⟩,⟨Z2022,Z5289,Z2022,Z2022⟩,⟨(R u113 Z2718 113),Z6008,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z399,Z4004,Z399,Z399⟩,⟨Z1404,(R (R Z4917 u78 78) u120 120),Z1404,Z1404⟩,⟨(R Z2204 u122 122),(R (R Z5527 u23 23) u87 87),(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨(R u43 Z3019 43),(R Z6412 u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4250 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1627 30),Z5042,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2320 109),(R Z5608 u26 26),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z6802,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R Z6819 u92 92),(R u1 Z4 1)⟩,⟨Z602,(R (R (R Z4316 u22 22) u23 23) u87 87),Z602,Z602⟩,⟨(R u128 Z1660 128),Z5048,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2325 109),(R (R Z5613 u26 26) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z154,Z3601,(R Z7299 u16 16),Z154⟩,⟨(R u113 (R u65 Z866 65) 113),Z4480,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,(R Z5173 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2523 49),(R (R Z5749 u120 120) u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3774,(R Z7756 u92 92),(R Z298 u78 78)⟩,⟨Z1133,(R Z4771 u26 26),Z1133,Z1133⟩,⟨Z2038,(R (R Z5309 u120 120) u127 127),Z2038,Z2038⟩,⟨Z2734,Z6044,Z2734,Z2734⟩⟩,⟨⟨Z404,(R Z4036 u120 120),Z404,Z404⟩,⟨(R Z1411 u92 92),Z4925,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z5533 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3045 107),Z6436,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3439,Z6869,(R u65 Z26 65)⟩,⟨(R u109 Z657 109),(R (R (R Z4372 u23 23) u26 26) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R (R (R Z5089 u22 22) u26 26) u78 78),Z1756,Z1756⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z5647 u26 26) u120 120),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z180,Z3642,(R Z7345 u16 16),Z180⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨(R u109 Z1924 109),(R Z5217 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,(R Z5773 u127 127),Z2575,Z2575⟩⟩,⟨⟨Z341,Z3823,Z341,Z341⟩,⟨(R u84 Z1239 84),(R (R Z4818 u23 23) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2058,(R (R Z5433 u22 22) u26 26),Z2058,Z2058⟩,⟨Z2795,Z6140,Z2795,Z2795⟩⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,⟨Z1480,(R (R Z4968 u23 23) u87 87),Z1480,Z1480⟩,⟨(R u107 Z2235 107),(R (R Z5551 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),(R Z6560 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z6953,(R u1 Z44 1)⟩,⟨Z750,(R (R Z4388 u23 23) u87 87),Z750,Z750⟩,⟨Z1807,(R (R Z5118 u26 26) u78 78),Z1807,Z1807⟩,⟨Z2476,Z5677,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z225 65),Z3679,(R Z7385 u16 16),(R u65 Z225 65)⟩,⟨(R u84 Z1022 84),(R Z4620 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1967,(R Z5235 u26 26),Z1967,Z1967⟩,⟨(R u113 Z2617 113),(R Z5832 u120 120),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨Z1293,Z4839,Z1293,Z1293⟩,⟨Z2082,(R (R Z5477 u22 22) u120 120),Z2082,Z2082⟩,⟨Z2847,(R Z6264 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R Z511 u78 78),(R Z4148 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62),(R (R Z4987 u26 26) u120 120),(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1541 u22 22) u26 26) 30) u62 62)⟩,⟨(R u43 Z2251 43),(R (R (R Z5571 u23 23) u87 87) u127 127),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u128 (R u126 Z3303 126) 128),(R Z6684 u122 122),(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,Z7115,(R u1 Z100 1)⟩,⟨Z810,(R (R Z4412 u23 23) u87 87),Z810,Z810⟩,⟨Z1856,(R Z5143 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2506 113),(R Z5713 u120 120),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z269,Z3737,Z7475,Z269⟩,⟨(R Z1067 u22 22),Z4740,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1991,Z5262,Z1991,Z1991⟩,⟨(R u49 Z2686 49),Z5972,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z387,(R Z3970 u127 127),Z387,Z387⟩,⟨Z1381,Z4884,Z1381,Z1381⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5515 u23 23) u26 26) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2937 113),Z6332,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4202 u26 26),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1601,Z5012,Z1601,Z1601⟩,⟨(R u45 Z2307 45),(R Z5592 u26 26),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,(R Z6773 u16 16),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3397,Z6835,(R u1 Z9 1)⟩,⟨Z613,(R Z4333 u22 22),Z613,Z613⟩,⟨Z1678,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1678,Z1678⟩,⟨Z2329,(R (R Z5621 u26 26) u120 120),Z2329,Z2329⟩⟩,⟨⟨(R Z164 u20 20),Z3614,(R Z7321 u16 16),(R Z164 u20 20)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4500 u120 120),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1885,(R (R Z5183 u78 78) u120 120),Z1885,Z1885⟩,⟨(R u49 Z2528 49),Z5755,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z305,Z3795,Z7798,Z305⟩,⟨(R Z1142 u94 94),(R (R Z4800 u22 22) u26 26),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2046,(R (R (R Z5420 u22 22) u23 23) u87 87),Z2046,Z2046⟩,⟨(R Z2757 u22 22),(R Z6064 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1423,Z4934,Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R (R Z5537 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3056,(R Z6456 u92 92),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R Z6885 u16 16),(R u65 Z30 65)⟩,⟨(R u109 Z664 109),(R (R Z4376 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1772,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5655,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z185,Z3653,(R (R Z7357 u16 16) u92 92),Z185⟩,⟨(R (R Z959 u20 20) u23 23),Z4568,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1939,(R (R (R Z5222 u23 23) u26 26) u87 87),Z1939,Z1939⟩,⟨(R u49 Z2588 49),(R Z5782 u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3829,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1254,(R (R (R Z4822 u23 23) u87 87) u120 120),Z1254,Z1254⟩,⟨Z2062,(R (R Z5440 u22 22) u26 26),Z2062,Z2062⟩,⟨(R Z2811 u23 23),Z6152,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4106 u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1504,(R (R Z4972 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u107 Z2239 107),(R (R (R Z5555 u23 23) u87 87) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6612,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R Z6995 u92 92),(R u65 Z65 65)⟩,⟨Z755,(R (R Z4400 u23 23) u87 87),Z755,Z755⟩,⟨(R u107 Z1827 107),(R (R Z5124 u26 26) u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2481 128),(R Z5686 u127 127),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,(R (R Z7390 u16 16) u122 122),(R u65 Z232 65)⟩,⟨(R u84 Z1031 84),(R Z4648 u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1976,(R Z5239 u26 26),Z1976,Z1976⟩,⟨(R Z2650 u20 20),(R Z5851 u127 127),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R Z375 u16 16),Z3864,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1305,Z4852,Z1305,Z1305⟩,⟨Z2090,(R (R Z5499 u22 22) u120 120),Z2090,Z2090⟩,⟨Z2856,(R Z6272 u16 16),Z2856,Z2856⟩⟩,⟨⟨(R u43 Z521 43),(R Z4166 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1573,Z4994,Z1573,Z1573⟩,⟨(R u107 Z2271 107),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3317,(R Z6721 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,Z7152,(R u65 Z116 65)⟩,⟨Z820,(R (R (R Z4420 u23 23) u87 87) u127 127),Z820,Z820⟩,⟨Z1862,(R Z5150 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z5724 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3758,Z7584,(R Z273 u22 22)⟩,⟨Z1078,(R Z4750 u127 127),Z1078,Z1078⟩,⟨Z1996,Z5269,Z1996,Z1996⟩,⟨(R u49 Z2693 49),(R Z5990 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z391,(R Z3989 u22 22),Z391,Z391⟩,⟨Z1385,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1385,Z1385⟩,⟨Z2176,(R (R (R (R Z5520 u23 23) u26 26) u87 87) u127 127),Z2176,Z2176⟩,⟨(R (R Z2968 u26 26) u62 62),Z6356,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z559,Z4220,Z559,Z559⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5017 u120 120),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2311 45),(R Z5599 u26 26),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3341,(R Z6783 u92 92),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3405,(R Z6843 u92 92),(R u1 Z18 1)⟩,⟨(R Z617 u92 92),(R (R Z4353 u22 22) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5064 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),(R Z5629 u26 26),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z172,Z3618,(R Z7332 u16 16),Z172⟩,⟨(R u84 Z920 84),Z4520,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1889,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1889,Z1889⟩,⟨(R u49 Z2532 49),Z5761,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3811,Z7819,(R Z324 u23 23)⟩,⟨(R Z1147 u94 94),(R (R Z4809 u22 22) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2050,(R (R (R Z5424 u22 22) u23 23) u87 87),Z2050,Z2050⟩,⟨(R u126 Z2769 126),Z6080,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4068 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1439 u20 20) u26 26),(R Z4954 u22 22),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z5542 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3075 u64 64),Z6476,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z6901 u16 16),Z35⟩,⟨(R u30 Z688 30),(R (R Z4380 u23 23) u87 87),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1779,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5664,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z194,Z3665,(R Z7371 u16 16),Z194⟩,⟨(R u84 Z971 84),(R Z4576 u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1953,(R (R Z5226 u23 23) u87 87),Z1953,Z1953⟩,⟨(R u113 Z2602 113),Z5797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨(R Z1279 u26 26),(R Z4827 u26 26),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2066,(R (R Z5450 u22 22) u120 120),Z2066,Z2066⟩,⟨(R (R Z2836 u87 87) u120 120),Z6188,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z499,(R Z4120 u127 127),Z499,Z499⟩,⟨(R Z1513 u94 94),(R (R Z4976 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z5561 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R u126 Z3198 126) 128),(R Z6648 u122 122),(R u128 (R u126 Z3198 126) 128),(R u128 (R u126 Z3198 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7060 u16 16),(R u65 Z70 65)⟩,⟨Z767,(R (R Z4404 u23 23) u87 87),Z767,Z767⟩,⟨Z1837,(R Z5130 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2492 49),(R Z5697 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3710,Z7412,Z244⟩,⟨(R u84 Z1038 84),(R Z4692 u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1982,(R (R Z5243 u26 26) u120 120),Z1982,Z1982⟩,⟨(R u84 Z2663 84),(R Z5857 u120 120),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z379 u16 16),Z3875,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1355 u92 92) u94 94) u122 122),Z4860,(R (R (R Z1355 u92 92) u94 94) u122 122),(R (R (R Z1355 u92 92) u94 94) u122 122)⟩,⟨(R Z2098 u120 120),(R (R (R Z5505 u22 22) u120 120) u127 127),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R Z2865 u64 64),(R Z6280 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4176 u78 78) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1579,(R Z5001 u127 127),Z1579,Z1579⟩,⟨(R u107 Z2275 107),(R (R (R Z5581 u23 23) u87 87) u120 120),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,Z6742,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R (R Z7178 u16 16) u92 92),(R u65 Z126 65)⟩,⟨(R Z825 u78 78),(R Z4436 u26 26),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1867,(R Z5157 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2514 113),(R Z5731 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z285,Z3762,(R Z7647 u92 92),Z285⟩,⟨Z1093,(R Z4759 u78 78),Z1093,Z1093⟩,⟨Z2018,Z5278,Z2018,Z2018⟩,⟨(R u113 Z2712 113),Z6005,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z395,(R (R Z3996 u23 23) u87 87),Z395,Z395⟩,⟨Z1400,(R Z4913 u78 78),Z1400,Z1400⟩,⟨Z2199,(R (R Z5524 u23 23) u87 87),Z2199,Z2199⟩,⟨(R u43 Z3005 43),Z6380,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z581,Z4234,Z581,Z581⟩,⟨(R (R Z1624 u87 87) u127 127),Z5031,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2315 109),(R (R Z5604 u26 26) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z6795,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z6856,(R u65 Z22 65)⟩,⟨(R u45 Z627 45),(R (R Z4368 u22 22) u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,(R (R Z5069 u78 78) u120 120),Z1742,Z1742⟩,⟨(R u109 Z2357 109),(R Z5638 u26 26),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z176,Z3635,(R Z7337 u16 16),Z176⟩,⟨(R u84 Z924 84),Z4534,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1899 45),(R Z5213 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2554 113),(R Z5767 u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z330,Z3817,(R Z7840 u122 122),Z330⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R Z4814 u23 23) u87 87),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2054,(R (R (R Z5428 u22 22) u23 23) u87 87),Z2054,Z2054⟩,⟨(R Z2783 u120 120),Z6112,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z455,Z4080,Z455,Z455⟩,⟨(R u30 Z1470 30),(R (R Z4962 u22 22) u120 120),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2230 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3102 u92 92) u122 122),Z6524,(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z6924 u16 16),(R u1 Z40 1)⟩,⟨(R Z746 u16 16),(R (R Z4384 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1784,Z1784⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5668 u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R (R Z7375 u16 16) u122 122),(R u1 Z206 1)⟩,⟨(R u84 Z1016 84),Z4592,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1963,(R (R Z5230 u23 23) u87 87),Z1963,Z1963⟩,⟨(R u113 Z2612 113),(R Z5811 u120 120),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3849,Z359,Z359⟩,⟨Z1286,(R Z4831 u26 26),Z1286,Z1286⟩,⟨Z2076,(R (R Z5460 u22 22) u120 120),Z2076,Z2076⟩,⟨Z2841,(R Z6246 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1517 u94 94),(R Z4981 u26 26),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z5566 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3235 u64 64),Z6664,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,Z7076,(R u1 Z89 1)⟩,⟨Z775,(R (R (R Z4408 u23 23) u87 87) u120 120),Z775,Z775⟩,⟨Z1849,(R Z5135 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2498 49),Z5709,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z258,Z3719,Z7440,Z258⟩,⟨Z1042,(R Z4733 u78 78),Z1042,Z1042⟩,⟨Z1987,Z5250,Z1987,Z1987⟩,⟨(R u84 Z2674 84),Z5960,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z383,Z3883,Z383,Z383⟩,⟨Z1362,(R Z4867 u127 127),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5511 u23 23) u26 26) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6304,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4197 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,Z5007,Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R Z5588 u26 26),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z6761,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R Z7249 u92 92),Z141⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4465 u26 26) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,(R Z5165 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2518 113),(R Z5742 u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R Z7676 u122 122),(R Z294 u78 78)⟩,⟨Z1125,(R Z4765 u78 78),Z1125,Z1125⟩,⟨Z2026,(R Z5291 u127 127),Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z6016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,⟨(R Z1407 u92 92),(R (R Z4920 u78 78) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2205 u122 122),(R (R (R Z5528 u23 23) u87 87) u120 120),(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨(R u107 Z3028 107),Z6420,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z589,(R Z4252 u127 127),Z589,Z589⟩,⟨Z1630,(R Z5043 u120 120),Z1630,Z1630⟩,⟨(R u109 Z2321 109),(R Z5609 u26 26),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z6807,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,Z6823,(R u1 Z5 1)⟩,⟨Z604,(R (R Z4317 u22 22) u26 26),Z604,Z604⟩,⟨(R u128 Z1661 128),(R Z5051 u120 120),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2326 109),(R Z5614 u26 26),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z156,Z3602,(R Z7301 u16 16),Z156⟩,⟨(R u113 (R u65 Z872 65) 113),Z4484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,(R (R Z5174 u78 78) u120 120),Z1880,Z1880⟩,⟨(R u49 Z2524 49),(R Z5751 u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3789,(R (R Z7757 u92 92) u122 122),(R Z299 u78 78)⟩,⟨Z1134,Z4781,Z1134,Z1134⟩,⟨Z2041,(R Z5311 u127 127),Z2041,Z2041⟩,⟨Z2737,Z6048,Z2737,Z2737⟩⟩,⟨⟨Z405,(R Z4048 u127 127),Z405,Z405⟩,⟨Z1412,Z4926,Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R (R Z5534 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3047 u127 127),Z6440,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3451,Z6870,(R u65 Z27 65)⟩,⟨(R u109 Z659 109),(R (R Z4373 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R (R Z5097 u22 22) u78 78),Z1768,Z1768⟩,⟨Z2382,(R (R (R Z5649 u26 26) u120 120) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R u84 Z181 84),Z3645,(R Z7347 u16 16),(R u84 Z181 84)⟩,⟨Z956,Z4556,Z956,Z956⟩,⟨(R u109 Z1925 109),(R (R Z5218 u22 22) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R Z5775 u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z344,Z3826,Z344,Z344⟩,⟨Z1241,(R (R Z4819 u23 23) u87 87),Z1241,Z1241⟩,⟨Z2059,(R (R Z5435 u22 22) u26 26),Z2059,Z2059⟩,⟨Z2804,Z6144,Z2804,Z2804⟩⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,⟨Z1481,(R (R Z4969 u23 23) u87 87),Z1481,Z1481⟩,⟨(R u107 Z2236 107),(R (R Z5552 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3127 u62 62),(R (R Z6564 u92 92) u122 122),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,(R Z6972 u92 92),(R u1 Z45 1)⟩,⟨Z751,(R (R Z4389 u23 23) u87 87),Z751,Z751⟩,⟨(R u107 Z1815 107),(R (R Z5119 u26 26) u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2477 128),(R Z5679 u127 127),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R Z7386 u16 16) u122 122),(R u65 Z226 65)⟩,⟨(R u84 Z1025 84),Z4628,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1968,(R Z5236 u26 26),Z1968,Z1968⟩,⟨Z2628,(R Z5836 u127 127),Z2628,Z2628⟩⟩,⟨⟨Z369,Z3861,Z369,Z369⟩,⟨Z1301,Z4844,Z1301,Z1301⟩,⟨Z2084,(R Z5494 u22 22),Z2084,Z2084⟩,⟨Z2850,(R Z6266 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z512,(R Z4152 u78 78),Z512,Z512⟩,⟨(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62),(R Z4988 u26 26),(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1544 u22 22) u26 26) 30) u62 62)⟩,⟨(R u43 Z2252 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z6692,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3555,(R Z7131 u92 92),(R u1 Z102 1)⟩,⟨Z811,(R (R (R Z4417 u23 23) u87 87) u127 127),Z811,Z811⟩,⟨Z1858,(R (R Z5144 u78 78) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2507 113),Z5719,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3738,Z7490,(R Z270 u22 22)⟩,⟨(R Z1068 u23 23),Z4743,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1993,Z5263,Z1993,Z1993⟩,⟨(R u49 Z2687 49),Z5980,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z388,Z3976,Z388,Z388⟩,⟨Z1382,(R Z4885 u120 120),Z1382,Z1382⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5516 u23 23) u26 26) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2942 u122 122),Z6336,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u107 Z556 107),Z4206,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,Z5013,Z1604,Z1604⟩,⟨(R u45 Z2308 45),(R Z5595 u26 26),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3335,(R Z6774 u16 16),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3399,(R Z6840 u92 92),(R u1 Z12 1)⟩,⟨(R Z614 u92 92),(R Z4337 u22 22),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5060 u26 26) u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2330 45),(R Z5622 u26 26),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3615,(R Z7324 u16 16),(R Z165 u20 20)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4509 u127 127),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1886,(R (R Z5187 u78 78) u120 120),Z1886,Z1886⟩,⟨(R u49 Z2529 49),Z5756,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z309,Z3797,Z7803,Z309⟩,⟨(R Z1143 u94 94),(R Z4801 u22 22),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2047,(R (R (R Z5421 u22 22) u23 23) u87 87),Z2047,Z2047⟩,⟨(R (R Z2759 u22 22) u62 62),Z6070,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4065 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1432,(R Z4936 u127 127),Z1432,Z1432⟩,⟨(R u43 Z2223 43),(R (R (R Z5538 u23 23) u87 87) u120 120),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,Z6464,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z6891 u92 92),(R u65 Z31 65)⟩,⟨(R Z665 u78 78),(R (R Z4377 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1774,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5658,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3654,(R (R Z7358 u16 16) u92 92),(R u84 Z186 84)⟩,⟨(R Z960 u20 20),Z4570,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1943,(R (R Z5223 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u49 Z2590 49),(R (R Z5785 u120 120) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3830,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1275 u26 26),(R (R Z4823 u23 23) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2063,(R (R (R Z5442 u22 22) u26 26) u127 127),Z2063,Z2063⟩,⟨(R Z2813 u23 23),Z6156,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z488,(R Z4107 u120 120),Z488,Z488⟩,⟨Z1505,(R (R Z4973 u23 23) u87 87),Z1505,Z1505⟩,⟨(R u107 Z2240 107),(R (R (R Z5558 u23 23) u87 87) u127 127),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),Z6620,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7016,(R u65 Z66 65)⟩,⟨Z756,(R (R Z4401 u23 23) u87 87),Z756,Z756⟩,⟨(R u107 Z1828 107),(R (R (R Z5126 u26 26) u78 78) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2483,Z5690,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z233 65),Z3688,(R Z7392 u16 16),(R u65 Z233 65)⟩,⟨(R u84 Z1034 84),Z4676,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1979,(R Z5240 u26 26),Z1979,Z1979⟩,⟨(R Z2651 u20 20),(R Z5853 u120 120),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z376,Z3866,Z376,Z376⟩,⟨Z1306,Z4854,Z1306,Z1306⟩,⟨Z2093,(R Z5500 u22 22),Z2093,Z2093⟩,⟨Z2859,(R Z6273 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1575,Z4995,Z1575,Z1575⟩,⟨(R u107 Z2272 107),(R (R (R Z5577 u23 23) u87 87) u120 120),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,Z6725,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,Z7158,(R u65 Z117 65)⟩,⟨Z821,(R Z4426 u26 26),Z821,Z821⟩,⟨Z1863,(R Z5151 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2511 113),Z5727,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3759,(R Z7591 u92 92),Z276⟩,⟨(R Z1089 u87 87),(R Z4751 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2006,Z5271,Z2006,Z2006⟩,⟨(R u49 Z2694 49),(R Z5991 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z392,(R (R Z3993 u23 23) u87 87),Z392,Z392⟩,⟨Z1397,(R (R Z4908 u26 26) u78 78),Z1397,Z1397⟩,⟨Z2177,(R (R Z5521 u23 23) u87 87),Z2177,Z2177⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6364 u92 92),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,Z4221,Z565,Z565⟩,⟨(R Z1621 u127 127),(R Z5020 u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 Z2312 45),(R Z5600 u26 26),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z6787,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R Z6844 u92 92),(R u65 Z19 65)⟩,⟨Z618,(R (R Z4355 u22 22) u120 120),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2336 45),(R (R Z5631 u26 26) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3619,(R (R Z7333 u16 16) u92 92),(R u84 Z173 84)⟩,⟨(R u84 Z921 84),Z4521,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1890,(R (R Z5209 u22 22) u26 26),Z1890,Z1890⟩,⟨(R u113 Z2549 113),Z5762,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3813,Z7820,(R Z325 u23 23)⟩,⟨Z1201,(R Z4810 u22 22),Z1201,Z1201⟩,⟨Z2051,(R (R (R Z5425 u22 22) u23 23) u87 87),Z2051,Z2051⟩,⟨(R u126 Z2777 126),Z6092,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1466,(R Z4955 u22 22),Z1466,Z1466⟩,⟨(R u107 Z2227 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3077 u64 64),Z6480,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,Z6911,(R u1 Z36 1)⟩,⟨(R u30 Z691 30),(R (R Z4381 u23 23) u87 87),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1780,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1780,Z1780⟩,⟨Z2435,Z5665,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3668,(R Z7372 u16 16),(R u1 Z195 1)⟩,⟨(R u84 Z972 84),Z4578,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1956,(R (R Z5227 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R Z5798 u120 120),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨Z1281,(R Z4828 u26 26),Z1281,Z1281⟩,⟨Z2067,(R Z5451 u22 22),Z2067,Z2067⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),Z6216,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z500,(R Z4124 u78 78),Z500,Z500⟩,⟨(R Z1514 u94 94),(R (R (R Z4978 u23 23) u87 87) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),(R (R (R Z5562 u23 23) u87 87) u120 120),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u122 122) 126),Z6660,(R u126 (R (R Z3209 u94 94) u122 122) 126),(R u126 (R (R Z3209 u94 94) u122 122) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3522,(R Z7062 u16 16),(R u65 Z71 65)⟩,⟨Z772,(R (R (R Z4405 u23 23) u87 87) u120 120),Z772,Z772⟩,⟨Z1840,(R Z5131 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2495 49),Z5699,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z247,Z3712,Z7417,Z247⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z4696 u120 120),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1984,(R Z5244 u26 26),Z1984,Z1984⟩,⟨(R u84 Z2664 84),(R (R Z5859 u120 120) u127 127),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z380,Z3880,Z380,Z380⟩,⟨(R (R (R Z1356 u92 92) u94 94) u122 122),Z4861,(R (R (R Z1356 u92 92) u94 94) u122 122),(R (R (R Z1356 u92 92) u94 94) u122 122)⟩,⟨(R Z2099 u120 120),(R (R Z5507 u22 22) u127 127),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2866 u64 64),(R Z6284 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4178 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,Z5003,Z1582,Z1582⟩,⟨(R u107 Z2276 107),(R (R (R (R Z5583 u23 23) u87 87) u120 120) u127 127),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3322,(R Z6748 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R Z7182 u16 16),(R u65 Z127 65)⟩,⟨(R Z826 u78 78),(R Z4450 u26 26),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1869,(R Z5158 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2515 113),Z5735,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z286,Z3763,(R Z7648 u92 92),Z286⟩,⟨(R Z1094 u87 87),(R Z4760 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2020,(R Z5284 u127 127),Z2020,Z2020⟩,⟨(R u113 Z2713 113),Z6006,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z396,(R Z3998 u26 26),Z396,Z396⟩,⟨Z1401,(R Z4914 u78 78),Z1401,Z1401⟩,⟨(R Z2202 u122 122),(R (R Z5525 u23 23) u87 87),(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨(R u43 Z3009 43),Z6392,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4236,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1625,(R Z5032 u120 120),Z1625,Z1625⟩,⟨(R u109 Z2317 109),(R Z5605 u26 26),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z6796 u92 92),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z6857,(R u65 Z23 65)⟩,⟨(R u45 Z628 45),(R (R (R Z4369 u23 23) u26 26) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1749,(R Z5070 u78 78),Z1749,Z1749⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5639 u26 26) u120 120),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u84 Z177 84),Z3637,(R Z7338 u16 16),(R u84 Z177 84)⟩,⟨Z926,Z4536,Z926,Z926⟩,⟨(R u45 Z1904 45),(R Z5214 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2555 113),Z5768,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R Z4815 u23 23) u87 87),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2055,(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),Z2055,Z2055⟩,⟨Z2787,Z6116,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,⟨(R u30 Z1471 30),(R (R Z4965 u22 22) u127 127),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2232 107),(R (R (R Z5547 u23 23) u87 87) u120 120),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R Z6540 u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R Z6926 u16 16),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),(R (R Z4385 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5671 u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z211 1),Z3674,(R Z7377 u16 16),(R u1 Z211 1)⟩,⟨(R u84 Z1018 84),Z4600,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1964,(R (R (R Z5231 u23 23) u87 87) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2613 113),Z5818,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1287,(R (R Z4834 u26 26) u120 120),Z1287,Z1287⟩,⟨Z2077,(R Z5461 u22 22),Z2077,Z2077⟩,⟨Z2843,(R Z6248 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4140 u26 26) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1518,(R Z4983 u26 26),Z1518,Z1518⟩,⟨(R u43 Z2248 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3236 u64 64),Z6676,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,Z7089,(R u1 Z90 1)⟩,⟨Z776,(R (R Z4409 u23 23) u87 87),Z776,Z776⟩,⟨Z1850,(R (R Z5137 u78 78) u127 127),Z1850,Z1850⟩,⟨(R u49 Z2499 49),Z5710,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z262,Z3722,(R Z7447 u92 92),Z262⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4737 u23 23) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1988,Z5252,Z1988,Z1988⟩,⟨(R Z2675 u120 120),Z5964,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z384,Z3884,Z384,Z384⟩,⟨Z1365,Z4876,Z1365,Z1365⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5512 u23 23) u26 26) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2908 49),(R Z6312 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4198 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R Z5008 u120 120),Z1591,Z1591⟩,⟨(R u45 Z2300 45),(R Z5589 u26 26),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3327,(R Z6767 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3591,Z7278,Z146⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4466 u26 26) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,(R Z5166 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2519 113),(R Z5743 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3769,(R Z7748 u92 92),(R Z295 u78 78)⟩,⟨Z1127,(R (R Z4767 u78 78) u127 127),Z1127,Z1127⟩,⟨Z2029,(R Z5297 u127 127),Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z401,Z4012,Z401,Z401⟩,⟨(R Z1408 u92 92),(R Z4922 u22 22),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2206 u122 122),(R (R Z5529 u23 23) u87 87),(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨(R u107 Z3033 107),Z6424,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R Z4313 u22 22) u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1636 30),Z5044,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2322 109),(R Z5610 u26 26),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3378,(R Z6808 u92 92),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3393,(R Z6829 u92 92),(R u1 Z6 1)⟩,⟨Z606,(R Z4321 u22 22),Z606,Z606⟩,⟨(R u128 Z1671 128),(R (R Z5053 u120 120) u127 127),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 Z2327 109),(R (R Z5616 u26 26) u127 127),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z159,Z3606,(R Z7308 u16 16),Z159⟩,⟨(R u113 (R u65 Z875 65) 113),Z4492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,(R (R Z5177 u78 78) u127 127),Z1882,Z1882⟩,⟨(R u49 Z2526 49),Z5753,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3793,(R Z7759 u92 92),Z300⟩,⟨Z1137,(R Z4783 u127 127),Z1137,Z1137⟩,⟨Z2043,(R (R (R (R Z5418 u22 22) u23 23) u26 26) u87 87),Z2043,Z2043⟩,⟨(R Z2755 u62 62),Z6052,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z406,(R Z4050 u78 78),Z406,Z406⟩,⟨Z1419,Z4927,Z1419,Z1419⟩,⟨(R u43 Z2218 43),(R (R Z5535 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3052,(R Z6444 u122 122),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,Z6871,(R u65 Z28 65)⟩,⟨(R u109 Z660 109),(R (R Z4374 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1769,(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),Z1769,Z1769⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5651 u26 26) u127 127),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3651,(R (R Z7354 u16 16) u92 92),(R u84 Z183 84)⟩,⟨(R (R Z957 u20 20) u23 23),Z4560,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R u109 Z1930 109),(R Z5219 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),(R Z5778 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3827,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u84 Z1244 84),(R (R Z4820 u23 23) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2060,(R (R Z5438 u22 22) u26 26),Z2060,Z2060⟩,⟨(R Z2809 u23 23),Z6145,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z480 u26 26),Z4102,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1492,(R (R Z4970 u23 23) u87 87),Z1492,Z1492⟩,⟨(R u107 Z2237 107),(R (R Z5553 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6605,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6976,(R u65 Z62 65)⟩,⟨Z752,(R (R Z4392 u23 23) u87 87),Z752,Z752⟩,⟨(R u107 Z1818 107),(R (R Z5120 u26 26) u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u128 Z2478 128),Z5682,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R Z7388 u16 16),(R u65 Z227 65)⟩,⟨(R u84 Z1027 84),(R Z4636 u120 120),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1969,(R Z5237 u26 26),Z1969,Z1969⟩,⟨Z2633,(R Z5839 u120 120),Z2633,Z2633⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨Z1302,(R Z4848 u127 127),Z1302,Z1302⟩,⟨Z2086,(R (R Z5495 u22 22) u120 120),Z2086,Z2086⟩,⟨Z2852,(R Z6268 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z516 43),(R Z4156 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62),(R (R Z4990 u26 26) u127 127),(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62),(R (R u30 (R (R Z1545 u22 22) u26 26) 30) u62 62)⟩,⟨(R u107 Z2269 107),(R (R (R Z5573 u23 23) u87 87) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u128 Z3309 128),(R Z6696 u122 122),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,Z7146,(R u1 Z104 1)⟩,⟨Z812,(R (R (R Z4418 u23 23) u87 87) u127 127),Z812,Z812⟩,⟨Z1859,(R Z5145 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2508 113),Z5720,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3739,(R Z7525 u92 92),(R Z271 u22 22)⟩,⟨Z1076,Z4746,Z1076,Z1076⟩,⟨Z1994,Z5265,Z1994,Z1994⟩,⟨(R u49 Z2688 49),Z5984,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z389,(R Z3980 u78 78),Z389,Z389⟩,⟨Z1383,(R Z4894 u120 120),Z1383,Z1383⟩,⟨Z2155,(R (R (R (R Z5517 u23 23) u26 26) u87 87) u120 120),Z2155,Z2155⟩,⟨Z2949,Z6340,Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),Z4208,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,Z5014,Z1610,Z1610⟩,⟨(R u45 Z2309 45),(R (R Z5597 u26 26) u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3337,Z6779,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3401,(R Z6841 u92 92),(R u1 Z13 1)⟩,⟨(R Z615 u92 92),(R Z4341 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 Z2331 45),(R (R Z5624 u26 26) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3616,(R Z7326 u16 16),(R Z166 u20 20)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4511 u127 127),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1887,(R (R (R Z5189 u78 78) u120 120) u127 127),Z1887,Z1887⟩,⟨(R u49 Z2530 49),(R Z5757 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z318,Z3800,Z7804,Z318⟩,⟨(R Z1145 u94 94),(R Z4802 u22 22),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2048,(R (R (R Z5422 u22 22) u23 23) u87 87),Z2048,Z2048⟩,⟨(R (R Z2760 u22 22) u62 62),Z6072,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z429,(R (R Z4066 u23 23) u87 87),Z429,Z429⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R (R Z4952 u22 22) u23 23) u87 87),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z5539 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3068,Z6470,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,Z6895,(R u65 Z32 65)⟩,⟨(R u30 Z677 30),(R (R Z4378 u23 23) u87 87),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1775,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5660,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3656,(R (R Z7359 u16 16) u92 92),(R u84 Z187 84)⟩,⟨(R Z962 u23 23),Z4572,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1949,(R (R Z5224 u23 23) u87 87),Z1949,Z1949⟩,⟨(R u49 Z2591 49),(R Z5792 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3831,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1276 u26 26),(R (R (R Z4825 u23 23) u87 87) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2064,(R Z5443 u22 22),Z2064,Z2064⟩,⟨(R (R Z2834 u120 120) u127 127),Z6160,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z489,(R Z4108 u120 120),Z489,Z489⟩,⟨Z1506,(R (R Z4974 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2241 107),(R (R Z5559 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),(R Z6624 u122 122),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,Z7024,(R u65 Z68 65)⟩,⟨Z758,(R (R Z4402 u23 23) u87 87),Z758,Z758⟩,⟨(R u107 Z1830 107),(R Z5127 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2490 49),(R Z5692 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3707,Z7398,(R u65 Z237 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z4680 u120 120),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1980,(R Z5241 u26 26),Z1980,Z1980⟩,⟨(R Z2652 u20 20),Z5854,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z377 u16 16),Z3868,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1341,(R Z4855 u120 120),Z1341,Z1341⟩,⟨(R Z2096 u120 120),(R (R Z5502 u22 22) u127 127),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2861 u64 64),(R Z6276 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4170 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1576,Z4996,Z1576,Z1576⟩,⟨(R u107 Z2273 107),(R (R Z5578 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3319,(R Z6732 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,Z7160,(R u65 Z118 65)⟩,⟨Z822,(R Z4430 u26 26),Z822,Z822⟩,⟨Z1864,(R (R Z5153 u78 78) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2512 113),(R Z5728 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3760,(R Z7644 u92 92),Z277⟩,⟨(R Z1090 u87 87),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2015,Z5272,Z2015,Z2015⟩,⟨(R u49 Z2700 49),(R Z5992 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z393,(R (R Z3994 u23 23) u87 87),Z393,Z393⟩,⟨Z1398,(R Z4909 u78 78),Z1398,Z1398⟩,⟨Z2178,(R (R Z5522 u23 23) u87 87),Z2178,Z2178⟩,⟨(R (R Z2972 u26 26) u62 62),Z6376,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z573,Z4224,Z573,Z573⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5025 u120 120),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2313 109),(R Z5601 u26 26),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z6789,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R Z6845 u92 92),(R u65 Z20 65)⟩,⟨(R u45 Z622 45),(R Z4357 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2338 45),(R (R Z5634 u26 26) u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z174,Z3620,(R Z7335 u16 16),Z174⟩,⟨(R u84 Z922 84),Z4524,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u45 Z1892 45),(R Z5210 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2551 113),Z5763,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z326 u23 23),Z3814,Z7834,(R Z326 u23 23)⟩,⟨Z1221,(R (R Z4812 u22 22) u127 127),Z1221,Z1221⟩,⟨Z2052,(R (R (R Z5426 u22 22) u23 23) u87 87),Z2052,Z2052⟩,⟨(R u126 Z2778 126),(R Z6096 u122 122),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1467 30),(R Z4960 u22 22),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2228 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3083 128),Z6484,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R Z6920 u16 16),(R u1 Z38 1)⟩,⟨(R Z693 u16 16),(R (R Z4382 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1781,Z1781⟩,⟨(R Z2456 u64 64),Z5666,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z200 1),Z3670,(R Z7373 u16 16),(R u1 Z200 1)⟩,⟨Z982,(R Z4586 u127 127),Z982,Z982⟩,⟨Z1960,(R (R Z5228 u23 23) u87 87),Z1960,Z1960⟩,⟨(R u113 Z2604 113),(R Z5803 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z3845,Z356,Z356⟩,⟨Z1283,(R Z4829 u26 26),Z1283,Z1283⟩,⟨Z2068,(R (R Z5453 u22 22) u127 127),Z2068,Z2068⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z6236 u16 16),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z501,(R (R (R Z4134 u23 23) u78 78) u87 87),Z501,Z501⟩,⟨(R Z1515 u94 94),(R Z4979 u26 26),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z5563 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3232 u64 64),Z6661,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3524,(R Z7063 u16 16),Z87⟩,⟨Z773,(R (R (R Z4406 u23 23) u87 87) u120 120),Z773,Z773⟩,⟨Z1841,(R Z5133 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2496 49),(R Z5701 u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z249,Z3715,Z7419,Z249⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z4708 u127 127),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1985,(R (R Z5246 u26 26) u127 127),Z1985,Z1985⟩,⟨(R u84 Z2669 84),(R Z5867 u127 127),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z381,Z3881,Z381,Z381⟩,⟨(R (R (R Z1359 u92 92) u94 94) u122 122),Z4863,(R (R (R Z1359 u92 92) u94 94) u122 122),(R (R (R Z1359 u92 92) u94 94) u122 122)⟩,⟨(R Z2100 u120 120),(R (R (R Z5509 u23 23) u26 26) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2893,Z6296,Z2893,Z2893⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4188 u78 78) u127 127),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1584,Z5004,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R (R (R Z5585 u23 23) u87 87) u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3323,(R Z6754 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3582,(R Z7185 u16 16),(R u65 Z130 65)⟩,⟨(R Z827 u78 78),(R (R Z4454 u26 26) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1870,(R Z5160 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2516 113),(R Z5737 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z289,Z3764,Z7661,Z289⟩,⟨Z1122,(R Z4761 u78 78),Z1122,Z1122⟩,⟨Z2021,(R Z5288 u120 120),Z2021,Z2021⟩,⟨(R u113 Z2714 113),Z6007,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z397,(R Z4000 u26 26),Z397,Z397⟩,⟨Z1403,(R Z4916 u78 78),Z1403,Z1403⟩,⟨Z2203,(R (R Z5526 u23 23) u87 87),Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z6404,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4240 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1626 30),(R Z5035 u127 127),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2319 109),(R (R Z5607 u26 26) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z6800,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z6858,(R u65 Z24 65)⟩,⟨(R u45 Z631 45),(R (R (R Z4370 u23 23) u26 26) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1754,(R (R Z5072 u78 78) u127 127),Z1754,Z1754⟩,⟨(R u109 Z2360 109),(R (R Z5642 u26 26) u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z178,Z3639,(R Z7339 u16 16),Z178⟩,⟨Z927,(R Z4540 u120 120),Z927,Z927⟩,⟨Z1913,(R Z5215 u22 22),Z1913,Z1913⟩,⟨(R u113 Z2558 113),Z5769,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z333,Z3820,Z333,Z333⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R Z4816 u23 23) u87 87),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2056,(R (R Z5431 u22 22) u26 26),Z2056,Z2056⟩,⟨Z2789,Z6124,Z2789,Z2789⟩⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,⟨(R u30 Z1474 30),(R (R (R Z4966 u23 23) u26 26) u87 87),(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u107 Z2233 107),(R (R Z5548 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3117 45),(R Z6548 u92 92),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z6929 u16 16),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),(R (R Z4386 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5115 u26 26) u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5673,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R Z7383 u16 16),(R u1 Z213 1)⟩,⟨(R u84 Z1019 84),(R Z4608 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1965,(R (R Z5232 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2614 113),(R Z5819 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z363,Z3858,Z363,Z363⟩,⟨Z1290,(R (R Z4837 u26 26) u127 127),Z1290,Z1290⟩,⟨Z2079,(R (R Z5463 u22 22) u127 127),Z2079,Z2079⟩,⟨Z2844,(R (R Z6253 u16 16) u92 92),Z2844,Z2844⟩⟩,⟨⟨(R Z508 u78 78),(R Z4142 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1522 30),(R Z4984 u26 26),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2249 43),(R (R (R Z5568 u23 23) u87 87) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3237,Z6677,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R Z7108 u92 92),(R u1 Z91 1)⟩,⟨Z808,(R (R Z4410 u23 23) u87 87),Z808,Z808⟩,⟨Z1851,(R Z5139 u78 78),Z1851,Z1851⟩,⟨(R u49 Z2501 49),Z5711,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z265,Z3733,Z7462,Z265⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4738 u26 26),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1989,Z5255,Z1989,Z1989⟩,⟨Z2681,(R Z5966 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z385,Z3885,Z385,Z385⟩,⟨Z1368,Z4878,Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5513 u23 23) u26 26) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2911 49),Z6320,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4199 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1597 u23 23),Z5009,(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u45 Z2301 45),(R Z5590 u26 26),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R (R Z6769 u16 16) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3598,Z7280,Z148⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4468 u26 26) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,(R Z5167 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2521 113),Z5744,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3771,(R Z7754 u92 92),Z296⟩,⟨Z1128,(R Z4769 u22 22),Z1128,Z1128⟩,⟨Z2032,(R Z5303 u120 120),Z2032,Z2032⟩,⟨(R u113 Z2725 113),(R Z6024 u122 122),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,⟨(R Z1409 u92 92),(R (R Z4923 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),(R (R (R Z5531 u23 23) u87 87) u127 127),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3035 107),Z6428,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4314 u22 22) u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5046 u127 127),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),(R Z5611 u26 26),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,Z6812,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33503 ok33503)
