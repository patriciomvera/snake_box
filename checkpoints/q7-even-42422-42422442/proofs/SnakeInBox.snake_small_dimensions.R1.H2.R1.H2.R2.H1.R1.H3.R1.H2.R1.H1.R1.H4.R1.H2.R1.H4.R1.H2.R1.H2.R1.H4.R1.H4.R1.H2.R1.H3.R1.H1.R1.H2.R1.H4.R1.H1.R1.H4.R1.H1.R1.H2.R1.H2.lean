import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s15636 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7600923351756606799930) (lf 90119) (lf 90119)) (lf 16980091053) (lf 62129856929871) (lf 138551552737404)) (node (node (lf 918828891447050372) (lf 9298276022413756923988) (lf 918828891447050372) (lf 918828891447050372)) (lf 114912455614601) (lf 141303956300021) (lf 954875284275494988)) (node (node (lf 100066766635142) (lf 17181229094) (lf 100066766635142) (lf 100066766635142)) (lf 974919) (lf 3522841) (lf 954875276826345512)) (node (node (lf 31339772796967) (lf 140749300908074) (lf 31339772796967) (lf 31339772796967)) (lf 16443580645) (lf 3457387) (lf 918834384642424878))) (node (node (node (lf 2483134469) (lf 9298276008120105762874) (lf 2483134469) (lf 2483134469)) (lf 1581121) (lf 202317723713640) (lf 878307492667850806)) (node (node (lf 1220629) (lf 13959757832) (lf 1220629) (lf 1220629)) (lf 13893214411) (lf 16980598971) (lf 1117024659922944112)) (node (node (lf 10994736881380117200906) (lf 15973351534) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 729173) (lf 3309875) (lf 112161729380398)) (node (lf 4362543159) (lf 15638257831) (lf 3375481) (lf 954868679756480558))) (node (node (node (lf 9597689991) (lf 8855392024062220468288) (lf 9597689991) (lf 9597689991)) (lf 1153027620096901296) (lf 16443662515) (lf 1080966176089964602)) (node (node (lf 10330573028832359645192) (lf 1153022668803866632) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 1504245711217672206) (lf 210014909087806) (lf 102258474074152)) (node (node (lf 6936768500368374268044) (lf 130854501072956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 8389369941) (lf 3227973) (lf 927843789363068986)) (node (lf 33539064487979) (lf 1117020816129425608) (lf 3383707) (lf 1080980466318344238))) (node (node (node (lf 13422895238) (lf 9298276015816687157320) (lf 13422895238) (lf 13422895238)) (lf 8412670172895966150788) (lf 2023543) (lf 1116999922857476160)) (node (node (lf 319523) (lf 13959806990) (lf 319523) (lf 319523)) (lf 1080978823360118984) (lf 3482023) (lf 864793387331960872)) (node (node (lf 12550856883) (lf 130857453863016) (lf 12550856883) (lf 12550856883)) (lf 1892547) (lf 3375445) (lf 1135017068803883080)) (node (lf 106115557187757) (lf 68727060930637) (lf 116561319460904) (lf 9150485880549023481910)))) (node (node (node (node (lf 1204357) (lf 9298023806540972556346) (lf 1204357) (lf 1204357)) (lf 4362592315) (lf 7449960527) (lf 109964249595950)) (node (node (lf 13892706439) (lf 14161362986) (lf 13892706439) (lf 13892706439)) (lf 128106595131529) (lf 141303956185273) (lf 1135019267223158860)) (node (node (lf 31338833174565) (lf 103365502009386) (lf 31338833174565) (lf 31338833174565)) (lf 1777875) (lf 3260709) (lf 954876376337989672)) (node (node (lf 101717107957927) (lf 1062952877964492860) (lf 101717107957927) (lf 101717107957927)) (lf 15906676933) (lf 3342701) (lf 1116992771199516718))) (node (node (node (lf 9463472261) (lf 8855337980866691924032) (lf 9463472261) (lf 9463472261)) (lf 175926223028280) (lf 132507192074449) (lf 927848737836482614)) (node (node (lf 1745045) (lf 17180983304) (lf 1745045) (lf 1745045)) (lf 12249124504285601153092) (lf 14020088513050675347548) (lf 1135043456478969976)) (node (node (lf 8633913990596238000266) (lf 104465550524466) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777877) (lf 3522871) (lf 136350985551918)) (node (lf 8120639543) (lf 9076870068535266164902) (lf 3473785) (lf 918844280247222318))) (node (node (node (lf 11208351879) (lf 9298239982621621616704) (lf 11208351879) (lf 11208351879)) (lf 1614019) (lf 66528306045013) (lf 900825489529700416)) (node (node (lf 3959644171) (lf 9002893888271801679880) (lf 3959644171) (lf 3959644171)) (lf 114912858267791) (lf 141304224751809) (lf 116553870065704)) (node (node (lf 25841409253391) (lf 129755123646526) (lf 25841409253391) (lf 25841409253391)) (lf 1769680) (lf 3408201) (lf 1135009372222488634)) (node (lf 138001528610987) (lf 7315742763) (lf 3506559) (lf 1135039055815114798))) (node (node (node (lf 9597722763) (lf 9150539935839179931724) (lf 9597722763) (lf 9597722763)) (lf 98531217785703672605851654) (lf 16712130803) (lf 927851487487967304)) (node (node (lf 1368227) (lf 11812372500) (lf 1368227) (lf 1368227)) (lf 1728659) (lf 3293453) (lf 1080966172666970152)) (node (node (lf 12416606357) (lf 17181818990) (lf 12416606357) (lf 12416606357)) (lf 1925283) (lf 3359063) (lf 1117004869317623884)) (node (lf 12685107373) (lf 139104127639725) (lf 138551552344104) (lf 9150503894947532996662)))) (node (node (node (node (lf 1335431) (lf 9150485882748046737466) (lf 1335431) (lf 1335431)) (lf 4228341815) (lf 1080995317913796814) (lf 131954482479150)) (node (node (lf 149534520999944) (lf 15973638254) (lf 149534520999944) (lf 149534520999944)) (lf 8560262142083443769540) (lf 9445854497302006923448) (lf 1117005968225271886)) (node (node (lf 57728185999399) (lf 11946819634) (lf 57728185999399) (lf 57728185999399)) (lf 2023635) (lf 3211559) (lf 1080980466318344232)) (node (node (lf 135802102669479) (lf 129756332163180) (lf 135802102669479) (lf 135802102669479)) (lf 7449944167) (lf 3441009) (lf 927843783054671918))) (node (node (node (lf 10000375941) (lf 7822338327135587500096) (lf 10000375941) (lf 10000375941)) (lf 106115691389105) (lf 141303419347153) (lf 1116992774085738550)) (node (node (lf 12282159251) (lf 9002758780282980319240) (lf 12282159251) (lf 12282159251)) (lf 114912724033677) (lf 141304224768237) (lf 102266124582952)) (node (node (lf 130304007577771) (lf 13960151096) (lf 130304007577771) (lf 130304007577771)) (lf 16711885001) (lf 3277117) (lf 918834391085056054)) (node (lf 11511308769138242404392) (lf 66528037642313) (lf 3219847) (lf 1117002666804314158))) (node (node (node (lf 1122313) (lf 9150503904843137646664) (lf 1122313) (lf 1122313)) (lf 46734412161093) (lf 139104933028083) (lf 918841539252813888)) (node (node (lf 1540236) (lf 1153051256106614792) (lf 1540236) (lf 1540236)) (lf 936862535504150670) (lf 17249018097) (lf 837769590141796392)) (node (node (lf 132504104607917) (lf 13960249412) (lf 132504104607917) (lf 132504104607917)) (lf 106994141370981130044981282) (lf 3375437) (lf 954868685662224448)) (node (lf 1126003273486450858) (lf 16846266603) (lf 100066497314856) (lf 9150422830154240180278))) (node (node (node (lf 13624500363) (lf 9298276018015710412876) (lf 13624500363) (lf 13624500363)) (lf 1646665) (lf 16577781943) (lf 1117002666804314147)) (node (node (lf 1315106069458231330) (lf 103365099356196) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 102762089264516544363790356) (lf 3457297) (lf 927847081589604392)) (node (node (lf 16443220153) (lf 140749300858916) (lf 16443220153) (lf 16443220153)) (lf 7315726437) (lf 3391835) (lf 1117005968829251662)) (node (lf 1581245) (lf 132507057627309) (lf 109964250415176) (lf 9298086854736732602422)))) (node (node (node (node (lf 1597579) (lf 9298077849736501100602) (lf 1597579) (lf 1597579)) (lf 12953575611) (lf 1974385) (lf 138551552344110)) (node (node (lf 3422724115) (lf 101164197019656) (lf 3422724115) (lf 3422724115)) (lf 8560262142083443769480) (lf 8389615675) (lf 1080980471888609364)) (node (node (lf 57727112224777) (lf 13154779204) (lf 57727112224777) (lf 57727112224777)) (lf 1108004269683425430) (lf 3162411) (lf 1135043453861691432)) (node (node (lf 9076653869361651925142) (lf 1153051259596275772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6912794663) (lf 3539313) (lf 1135009369000722478))) (node (node (node (lf 13221798021) (lf 7822347334334842257472) (lf 13221798021) (lf 13221798021)) (lf 141300197695665) (lf 132506789224625) (lf 878307492936286266)) (node (node (lf 3825377289) (lf 1044931879700856840) (lf 3825377289) (lf 3825377289)) (lf 936861435992506508) (lf 1139548161054703804) (lf 131952938975272)) (node (node (lf 97318390243469) (lf 17181376568) (lf 97318390243469) (lf 97318390243469)) (lf 1007691) (lf 3440961) (lf 1116992774689718326)) (node (lf 136352328261814) (lf 108807456308923179341512744) (lf 3441021) (lf 1135019264605519918))) (node (node (node (lf 4899282953) (lf 9298086864632337252424) (lf 4899282953) (lf 4899282953)) (lf 8412670172896167502018) (lf 16712114389) (lf 954870336271843392)) (node (node (lf 1556630) (lf 13959790604) (lf 1556630) (lf 1556630)) (lf 16174948559) (lf 3252619) (lf 954863182198259752)) (node (node (lf 131954281685164) (lf 15839395948) (lf 131954281685164) (lf 131954281685164)) (lf 1876163) (lf 3359055) (lf 918844286689706056)) (node (lf 1423205656265465914) (lf 15772246187) (lf 109964249595944) (lf 8855301946572114755638))) (node (node (node (lf 1207006482449645572) (lf 9298239990318203011150) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 12101460469257547055112) (lf 13872496543863466164312) (lf 1135017068199903304)) (node (node (lf 1026915284114751620) (lf 11812519974) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 972894631594852500) (lf 3408153) (lf 954873077803057192)) (node (node (lf 16443023509) (lf 855780697364217894) (lf 16443023509) (lf 16443023509)) (lf 7315693637) (lf 3178857) (lf 1135039059036438640)) (node (lf 16980123837) (lf 9298240007368015970476) (lf 116561320181844) (lf 9298239977124063477814))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284280641524072506) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564735) (lf 7584211023) (lf 107214597963822)) (node (node (lf 1171471) (lf 14161084424) (lf 1171471) (lf 1171471)) (lf 119311039013061) (lf 141303956300009) (lf 1080976073842098252)) (node (node (lf 126456052375714) (lf 11812552746) (lf 126456052375714) (lf 126456052375714)) (lf 581655) (lf 3178789) (lf 1080976068271767592)) (node (node (lf 34638307680295) (lf 1071954579661111346) (lf 34638307680295) (lf 34638307680295)) (lf 15638241477) (lf 3244397) (lf 927841584031383598))) (node (node (node (lf 4630618117) (lf 7527172407557188288576) (lf 4630618117) (lf 4630618117)) (lf 35738356260921) (lf 202317723697256) (lf 900819991971561526)) (node (node (lf 1243039678052057092) (lf 127552476479496) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8634004080183119200394) (lf 1135045111048913082) (lf 1117024662070427760)) (node (node (lf 837764100167843978) (lf 16376004724) (lf 837764100167843978) (lf 837764100167843978)) (lf 8120901705) (lf 3359031) (lf 113261241024558)) (node (lf 66524816023607) (lf 16040911015) (lf 3408249) (lf 1080969471201902638))) (node (node (node (lf 10134560903) (lf 9150539929242110165056) (lf 10134560903) (lf 10134560903)) (lf 1597507) (lf 2007157) (lf 1080971125435793466)) (node (node (lf 1261056277933637640) (lf 1153024867827154952) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 1504262753983479822) (lf 210014640652350) (lf 109955994992680)) (node (node (lf 8707709976289488486564) (lf 17181409340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8389369933) (lf 3342661) (lf 954865387127341114)) (node (lf 34638576115755) (lf 1117024664621465800) (lf 3408255) (lf 1117009263874179118))) (node (node (node (lf 13422895236) (lf 7822347340931912024140) (lf 13422895236) (lf 13422895236)) (lf 1630279) (lf 991351) (lf 1135012670153392192)) (node (node (lf 352291) (lf 130851414065166) (lf 352291) (lf 352291)) (lf 696403) (lf 3514795) (lf 900822184887795752)) (node (node (lf 12282388627) (lf 130857722298476) (lf 12282388627) (lf 12282388627)) (lf 1892515) (lf 3391829) (lf 927853684967718988)) (node (lf 12953559227) (lf 13429788193594314408036) (lf 136350381572136) (lf 9298059833138968330294)))) (node (node (node (node (lf 1597573) (lf 7527172404258653405242) (lf 1597573) (lf 1597573)) (lf 35738356211759) (lf 7449731119) (lf 112163272884270)) (node (node (lf 113259295359110) (lf 1728688) (lf 113259295359110) (lf 113259295359110)) (lf 128107668971721) (lf 136904835801273) (lf 1135019269370642508)) (node (node (lf 22542605918217) (lf 104465013653546) (lf 22542605918217) (lf 22542605918217)) (lf 1777863) (lf 3309861) (lf 1080977167783411752)) (node (node (lf 105015777091751) (lf 1071960077219250236) (lf 105015777091751) (lf 105015777091751)) (lf 15906676901) (lf 3285391) (lf 1135007169977434158))) (node (node (node (lf 10000343173) (lf 9150485886046581620800) (lf 10000343173) (lf 10000343173)) (lf 175926223011896) (lf 141303419363537) (lf 954870335600754742)) (node (node (lf 1237015) (lf 792723703497785352) (lf 1237015) (lf 1237015)) (lf 12249052438445024641036) (lf 14020088513050675216444) (lf 1135043458626453624)) (node (node (lf 1053944578863022218) (lf 17181327410) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 16711885013) (lf 3277113) (lf 138550008840238)) (node (lf 4362543145) (lf 1908841) (lf 3506553) (lf 927851479636181038))) (node (node (node (lf 13355835527) (lf 9298276011418640646208) (lf 13355835527) (lf 13355835527)) (lf 1630403) (lf 68727329300565) (lf 900825483422752832)) (node (node (lf 12617678988) (lf 1153029265873731592) (lf 12617678988) (lf 12617678988)) (lf 131405666967695) (lf 17249050865) (lf 131948911902760)) (node (node (lf 61026049810471) (lf 130854635290686) (lf 61026049810471) (lf 61026049810471)) (lf 2097368) (lf 3424585) (lf 900825490133680192)) (node (lf 855787295844221098) (lf 7449960491) (lf 3539327) (lf 1135043453861691438))) (node (node (node (lf 11476770955) (lf 9298113888429124780108) (lf 11476770955) (lf 11476770955)) (lf 13893181639) (lf 16712130791) (lf 954873083104755784)) (node (node (lf 1400995) (lf 104463537258516) (lf 1400995) (lf 1400995)) (lf 1744981) (lf 3375377) (lf 1116994970222805032)) (node (node (lf 16443187379) (lf 17181868148) (lf 16443187379) (lf 16443187379)) (lf 1990851) (lf 3424599) (lf 1135019267827138636)) (node (lf 139100906021037) (lf 132507057823917) (lf 11543101475) (lf 9298077847537477845046)))) (node (node (node (node (lf 1597575) (lf 9298059835337991585850) (lf 1597575) (lf 1597575)) (lf 4228341807) (lf 131957436268750) (lf 136350381572142)) (node (node (lf 18253725708) (lf 16376291444) (lf 18253725708) (lf 18253725708)) (lf 7969930299079227113608) (lf 9445854496202495295672) (lf 1117005970372755534)) (node (node (lf 57727112241161) (lf 12349472824) (lf 57727112241161) (lf 57727112241161)) (lf 1728663) (lf 3227943) (lf 1117009263874179112)) (node (node (lf 135802505322675) (lf 130855843790958) (lf 135802505322675) (lf 135802505322675)) (lf 7047274567) (lf 3457393) (lf 954865381221548078))) (node (node (node (lf 11074117765) (lf 8855355995265201438784) (lf 11074117765) (lf 11074117765)) (lf 141300197744825) (lf 141303419347121) (lf 1116999922186387510)) (node (node (lf 1237127) (lf 1153014972222357512) (lf 1237127) (lf 1237127)) (lf 130306155323533) (lf 141304224768189) (lf 105564659515432)) (node (node (lf 95119232770189) (lf 127555697705016) (lf 95119232770189) (lf 95119232770189)) (lf 1007709) (lf 3350935) (lf 927841590339813430)) (node (lf 12953526455) (lf 66528037642281) (lf 3375485) (lf 1135017065582231598))) (node (node (node (lf 335881) (lf 9298077857433082495048) (lf 335881) (lf 335881)) (lf 55531042086981) (lf 16980549875) (lf 927847087293972544)) (node (node (lf 12617678988) (lf 1153052355618258952) (lf 12617678988) (lf 12617678988)) (lf 1071970524325265550) (lf 17249018049) (lf 864791188308672552)) (node (node (lf 12886352044) (lf 130855037943876) (lf 12886352044) (lf 12886352044)) (lf 1892581) (lf 3391821) (lf 1080969475228827712)) (node (lf 1548349) (lf 15906726091) (lf 102265520603176) (lf 9297996782744185028662))) (node (node (node (lf 1155085) (lf 8855392031758801862734) (lf 1155085) (lf 1155085)) (lf 40136939708425) (lf 1117028513516142774) (lf 1117002669690388552)) (node (node (lf 10773348921001831055364) (lf 104464611000356) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 102762974726248130400632852) (lf 3522833) (lf 1080969471201902632)) (node (node (lf 12416491669) (lf 792727004045983782) (lf 12416491669) (lf 12416491669)) (lf 7852597349) (lf 3318163) (lf 1135020367338766414)) (node (lf 16980123837) (lf 139104127590573) (lf 113261241720910) (lf 8855392018564662329398)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150512904345811009594) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953575607) (lf 62129856946281) (lf 837769597188259894)) (node (node (lf 10134659219) (lf 103363220307976) (lf 10134659219) (lf 10134659219)) (lf 8560262142083443753096) (lf 1007675) (lf 1117009266760155220)) (node (node (lf 57728185999369) (lf 1704112) (lf 57728185999369) (lf 57728185999369)) (lf 1777753) (lf 3195179) (lf 100067101294638)) (node (node (lf 9076626847213796245654) (lf 140751448604740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040927463) (lf 3228021) (lf 900825483422728238))) (node (node (node (lf 2617319431) (lf 8855365002464456196160) (lf 2617319431) (lf 2617319431)) (lf 869299194305118384) (lf 141303419117745) (lf 900822190994817082)) (node (node (lf 1261038683465875464) (lf 140749300629512) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 1062962225558880396) (lf 1153060609204256956) (lf 136350985551912)) (node (node (lf 130304007577765) (lf 104466221613116) (lf 130304007577765) (lf 130304007577765)) (lf 12765696388744587329562) (lf 3473729) (lf 1135007173199233078)) (node (lf 1531963) (lf 9150666052579048063176) (lf 3506557) (lf 954876376337989678))) (node (node (node (lf 9195012228) (lf 9150539933640156676168) (lf 9195012228) (lf 9195012228)) (lf 7822338331541218279556) (lf 16980549861) (lf 1080969474624847936)) (node (node (lf 1556622) (lf 17181016076) (lf 1556622) (lf 1556622)) (lf 14027432137) (lf 3293443) (lf 1080963973643681832)) (node (node (lf 16107700401) (lf 15973613678) (lf 16107700401) (lf 16107700401)) (lf 1876131) (lf 3457359) (lf 927851485944463432)) (node (lf 173731159187514) (lf 1941613) (lf 112163272884264) (lf 7600959378354602573878))) (node (node (node (lf 11610988683) (lf 9298276019115222040654) (lf 11610988683) (lf 11610988683)) (lf 12101532535098123534344) (lf 13872496543863466033208) (lf 1135017070347386952)) (node (node (lf 30239724216359) (lf 101166210285606) (lf 30239724216359) (lf 30239724216359)) (lf 1098997070630109332) (lf 3424537) (lf 1080973869248479272)) (node (node (lf 1098981675520901284) (lf 1044931881714122790) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 7315693605) (lf 3211625) (lf 1135043457082949752)) (node (lf 1548461) (lf 9298240007367613317292) (lf 136350985904248) (lf 9298276005921082507318))))) (node (node (node (node (node (lf 1106053) (lf 8855301948771138011194) (lf 1106053) (lf 1106053)) (lf 35738356244535) (lf 7584210991) (lf 105564055535662)) (node (node (lf 5301985295) (lf 14161313828) (lf 5301985295) (lf 5301985295)) (lf 128107132035269) (lf 141303956299961) (lf 1117004868713644108)) (node (node (lf 126455045701766) (lf 97867943788586) (lf 126455045701766) (lf 126455045701766)) (lf 974871) (lf 3195173) (lf 1117004865827602472)) (node (node (lf 93696104730989123407855638) (lf 1071957878195994680) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638241445) (lf 3260781) (lf 954863182198259758))) (node (node (node (lf 2483200005) (lf 7600959383852160712768) (lf 2483200005) (lf 2483200005)) (lf 1441187619047702584) (lf 141303419363565) (lf 900827140072210486)) (node (node (lf 1220755) (lf 130851011411976) (lf 1220755) (lf 1220755)) (lf 1679437) (lf 2072701) (lf 1135039058432458864)) (node (node (lf 1053944578930204834) (lf 2097328) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 729161) (lf 3424567) (lf 116559775957038)) (node (lf 3825655849) (lf 16577781927) (lf 3424633) (lf 1116998268757737518))) (node (node (node (lf 11208302727) (lf 9298113881832055013440) (lf 11208302727) (lf 11208302727)) (lf 565315) (lf 66528306159701) (lf 1116994973108994106)) (node (node (lf 1261056277933621256) (lf 936856483759947784) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 1504262753983447054) (lf 1720442135784570942) (lf 112155286683688)) (node (node (lf 8707709974640019669132) (lf 13960200254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17248755921) (lf 3293511) (lf 1080966176693944378)) (node (lf 32439015923739) (lf 1117024664621449416) (lf 3441023) (lf 1135023662652096558))) (node (node (node (lf 2885787659) (lf 9150512914241415659596) (lf 2885787659) (lf 2885787659)) (lf 5302198343) (lf 8121147447) (lf 1135014321366990912)) (node (node (lf 417827) (lf 17181032462) (lf 417827) (lf 417827)) (lf 1745107) (lf 3547567) (lf 918836583665713192)) (node (node (lf 8929061901273685835922) (lf 17181802604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1990891) (lf 3473749) (lf 954875282731991116)) (node (lf 1548475) (lf 13429734148749317144652) (lf 136352529055784) (lf 7822338321638029361206)))) (node (node (node (node (lf 1138823) (lf 7600959380553625829434) (lf 1138823) (lf 1138823)) (lf 4362592311) (lf 1080995317913796814) (lf 113262784528430)) (node (node (lf 1006739465) (lf 14161477688) (lf 1006739465) (lf 1006739465)) (lf 119311039013001) (lf 9445854497302812360888) (lf 954876383787122766)) (node (node (lf 57727112241189) (lf 13960036394) (lf 57727112241189) (lf 57727112241189)) (lf 2023641) (lf 3326245) (lf 1117005965339246632)) (node (node (lf 135802505339063) (lf 1071961176730878014) (lf 135802505339063) (lf 135802505339063)) (lf 16443547845) (lf 3375473) (lf 900822184887795758))) (node (node (node (lf 11074084997) (lf 9298059838636526469184) (lf 11074084997) (lf 11074084997)) (lf 106115691421881) (lf 141303419363505) (lf 1080963977066709046)) (node (node (lf 450583) (lf 1153011673687425032) (lf 450583) (lf 450583)) (lf 12249124504285601153036) (lf 14020088513050138345532) (lf 11543101480)) (node (node (lf 97318390292645) (lf 103366441533496) (lf 97318390292645) (lf 97318390292645)) (lf 1777865) (lf 3178813) (lf 864791195556511798)) (node (lf 8120705081) (lf 66528037642343) (lf 3539321) (lf 954873077803057198))) (node (node (node (lf 11208417415) (lf 7822338331533634011208) (lf 11208417415) (lf 11208417415)) (lf 1663171) (lf 13724936103172250681444) (lf 900827140743299136)) (node (node (lf 1212556) (lf 140751448113160) (lf 1212556) (lf 1212556)) (lf 131405532684431) (lf 141304224686273) (lf 136347495284776)) (node (node (lf 61026049810447) (lf 134153170223166) (lf 61026049810447) (lf 61026049810447)) (lf 2097360) (lf 3457353) (lf 918839888643194944)) (node (lf 1126004373065261234) (lf 109412288176133265261412394) (lf 107215269134371) (lf 7379535399074901999670))) (node (node (node (lf 13624254603) (lf 9150666036628746534988) (lf 13624254603) (lf 13624254603)) (lf 13490512007) (lf 16712130743) (lf 954873085252239432)) (node (node (lf 1466531) (lf 17181081620) (lf 1466531) (lf 1466531)) (lf 64327135043605) (lf 3408145) (lf 1135009369000722472)) (node (node (lf 12013838485) (lf 792724804888477732) (lf 12013838485) (lf 12013838485)) (lf 1990819) (lf 3490135) (lf 954876382243618894)) (node (lf 16980091067) (lf 139104396091597) (lf 11543273518) (lf 7822347328837284118582)))) (node (node (node (node (lf 1204363) (lf 7822338323837052616762) (lf 1204363) (lf 1204363)) (lf 4228309039) (lf 131957436235982) (lf 136352529055790)) (node (node (lf 18253725704) (lf 130856045117550) (lf 18253725704) (lf 18253725704)) (lf 8560226109437932765320) (lf 2056315) (lf 1135020368882270286)) (node (node (lf 31338833158153) (lf 12617908284) (lf 31338833158153) (lf 31338833158153)) (lf 1630359) (lf 3309863) (lf 1117024657037197352)) (node (node (lf 7010591510958326464662) (lf 8781713129760258621496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 3482023) (lf 1080966172666970158))) (node (node (node (lf 13221601413) (lf 9150503900445091135552) (lf 13221601413) (lf 13221601413)) (lf 141300197744817) (lf 141303419314385) (lf 1135014320695902262)) (node (node (lf 1499287) (lf 828759097586679816) (lf 1499287) (lf 1499287)) (lf 130305886822541) (lf 1153060609606975676) (lf 109962706092072)) (node (node (lf 130303739125925) (lf 130854232637496) (lf 130303739125925) (lf 130303739125925)) (lf 680011) (lf 3375425) (lf 954863188104085558)) (node (lf 16711622839) (lf 62129453998121) (lf 3391869) (lf 954875276826345518))) (node (node (node (lf 598025) (lf 7822347338732888768584) (lf 598025) (lf 598025)) (lf 46734412128261) (lf 139104933028069) (lf 927848738507571264)) (node (node (lf 12819030159) (lf 11812306956) (lf 12819030159) (lf 12819030159)) (lf 14027448525) (lf 17248952513) (lf 900819985864507432)) (node (node (lf 131954281685164) (lf 17181474884) (lf 131954281685164) (lf 131954281685164)) (lf 1925349) (lf 3457357) (lf 1116998272247857216)) (node (lf 68723839311931) (lf 15906726059) (lf 107214866432040) (lf 7379562420672666271798))) (node (node (node (lf 5167489035) (lf 9150539936938691559502) (lf 5167489035) (lf 5167489035)) (lf 57729259970569) (lf 2039929) (lf 1117002666804314179)) (node (node (lf 1315106069256880132) (lf 13959987236) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 134704470204565) (lf 3293461) (lf 1116998268757737512)) (node (node (lf 16443187365) (lf 801737501835673638) (lf 16443187365) (lf 16443187365)) (lf 7047258149) (lf 3514795) (lf 1117009267364134996)) (node (lf 12953559213) (lf 139104127393965) (lf 113262785298510) (lf 9298113876334496874550)))) (node (node (node (node (lf 2483101701) (lf 9298086856935755857978) (lf 2483101701) (lf 2483101701)) (lf 12819325111) (lf 1657386792662171752) (lf 878304194132918326)) (node (node (lf 12013707411) (lf 104462731952136) (lf 12013707411) (lf 12013707411)) (lf 5302231115) (lf 16980599027) (lf 1117009268907638868)) (node (node (lf 10994520702000933650442) (lf 15570698344) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 5973385289) (lf 3244331) (lf 102266124582958)) (node (node (lf 1515577) (lf 1153049061109858372) (lf 1515577) (lf 1515577)) (lf 16577798375) (lf 3342709) (lf 918839882200645678))) (node (node (node (lf 2617368583) (lf 9150512907644345892928) (lf 2617368583) (lf 2617368583)) (lf 1153027620231151800) (lf 8892402629997261095088) (lf 900827140340645946)) (node (node (lf 1261056275651919880) (lf 1153019370268934152) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 1695823) (lf 210014909153390) (lf 138550008840232)) (node (node (lf 130304007577741) (lf 107764756545596) (lf 130304007577741) (lf 130304007577741)) (lf 16778936522) (lf 3522881) (lf 864793394579767354)) (node (lf 34638710399027) (lf 1117024664621465828) (lf 3539325) (lf 1117005965339246638))) (node (node (node (lf 109960357789828) (lf 9150666034429723279432) (lf 109960357789828) (lf 109960357789828)) (lf 8412634141899923931268) (lf 16980549845) (lf 1080971125838446656)) (node (node (lf 12751913102) (lf 11812323342) (lf 12751913102) (lf 12751913102)) (lf 16174948557) (lf 3318163) (lf 1116992771199516712)) (node (node (lf 131954281685164) (lf 16376266868) (lf 131954281685164) (lf 131954281685164)) (lf 1925351) (lf 3490127) (lf 1080973873275338824)) (node (lf 173731159212093) (lf 62129722712141) (lf 113262784528424) (lf 7822320307239519846454))) (node (node (node (lf 11610988677) (lf 9150666041026793046100) (lf 11610988677) (lf 11610988677)) (lf 12101532535098123517960) (lf 13872496543862660726840) (lf 927853686511222860)) (node (node (lf 88859811084653856798556166) (lf 104464745218086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 974937) (lf 3473689) (lf 1117002666804314152)) (node (node (lf 1098981675520786580) (lf 140749300875302) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 7852564517) (lf 3309929) (lf 837769590141796398)) (node (lf 16980091053) (lf 1957999) (lf 136352529481848) (lf 7379562422871689527354))))) (node (node (node (node (node (lf 1138821) (lf 9150449853951027707962) (lf 1138821) (lf 1138821)) (lf 35738356244527) (lf 62129856700463) (lf 107215269134382)) (node (node (lf 13892706443) (lf 14161330214) (lf 13892706443) (lf 13892706443)) (lf 119310502109321) (lf 141303956185305) (lf 1117004870861127756)) (node (node (lf 1035927981061849222) (lf 101166478721066) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12618104419557378146326) (lf 3227941) (lf 1135019264605519912)) (node (node (lf 93696104730989123407757334) (lf 140749837828152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443613413) (lf 3309933) (lf 1080963973643681838))) (node (node (node (lf 4630814725) (lf 7822320312737077985344) (lf 4630814725) (lf 4630814725)) (lf 175926223028284) (lf 141303419363561) (lf 918841538581725238)) (node (node (lf 1220741) (lf 134149546344456) (lf 1220741) (lf 1220741)) (lf 59928551661581) (lf 68727329366077) (lf 1135039060579942512)) (node (node (lf 1053936882281627786) (lf 103366038880306) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 991321) (lf 3506487) (lf 131952938975278)) (node (lf 66524279136297) (lf 15503777959) (lf 3449251) (lf 1135012667535654958))) (node (node (node (lf 13355786375) (lf 9150666030031676768320) (lf 13355786375) (lf 13355786375)) (lf 581699) (lf 68727597867093) (lf 900825483422728227)) (node (node (lf 3959644179) (lf 8560172030501967134728) (lf 3959644179) (lf 3959644179)) (lf 114912858300559) (lf 17249050873) (lf 113254932529192)) (node (node (lf 8707709976289488437388) (lf 127556100358206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 17181638864) (lf 3375433) (lf 1116994973712973882)) (node (lf 105015911276715) (lf 7449976939) (lf 3473791) (lf 1117024657037197358))) (node (node (node (lf 2885804043) (lf 8855392030659290234956) (lf 2885804043) (lf 2885804043)) (lf 5302181895) (lf 974903) (lf 927851485340483656)) (node (node (lf 1351843) (lf 855780695753605134) (lf 1351843) (lf 1351843)) (lf 1728707) (lf 3244301) (lf 954865381221548072)) (node (node (lf 12416606373) (lf 134156391448686) (lf 12416606373) (lf 12416606373)) (lf 1925315) (lf 3490133) (lf 1080976072298594380)) (node (lf 16980091067) (lf 13429788191944845590604) (lf 138549404860456) (lf 8855355989767643299894)))) (node (node (node (node (lf 1204359) (lf 8855337977568157040698) (lf 1204359) (lf 1204359)) (lf 4362592303) (lf 131957436268774) (lf 116561319460910)) (node (node (lf 149534520999944) (lf 1728720) (lf 149534520999944) (lf 149534520999944)) (lf 128107132035209) (lf 9445854497302812229816) (lf 1080977173353726030)) (node (node (lf 31338833174537) (lf 17181261866) (lf 31338833174537) (lf 31338833174537)) (lf 1777815) (lf 3162407) (lf 1135020364117164072)) (node (node (lf 101717107859607) (lf 127557308907624) (lf 101717107859607) (lf 101717107859607)) (lf 15369543845) (lf 3408241) (lf 918836583665713198))) (node (node (node (lf 13221568645) (lf 7600977398250670227520) (lf 13221568645) (lf 13221568645)) (lf 141300197744829) (lf 132507057856689) (lf 1080971125167358006)) (node (node (lf 1237139) (lf 792724803009429512) (lf 1237139) (lf 1237139)) (lf 114912724082829) (lf 141304224768245) (lf 100067101294632)) (node (node (lf 97318390292621) (lf 104465953177656) (lf 97318390292621) (lf 97318390292621)) (lf 2040025) (lf 3244349) (lf 900819992575541302)) (node (lf 8120639529) (lf 66528037642341) (lf 3187075) (lf 1080973869248479278))) (node (node (node (lf 13356032135) (lf 8855355999663247949896) (lf 13356032135) (lf 13356032135)) (lf 1613893) (lf 13724936103172250566740) (lf 918839888039215168)) (node (node (lf 1540244) (lf 1153049057083326472) (lf 1540244) (lf 1540244)) (lf 1071971074416656582) (lf 17249050817) (lf 138546786975784)) (node (node (lf 61026049777679) (lf 17181425726) (lf 61026049777679) (lf 61026049777679)) (lf 17181638864) (lf 3539273) (lf 927847087897952320)) (node (lf 1126004373065261226) (lf 16040960235) (lf 11544059944) (lf 8855274924974350483510))) (node (node (node (lf 11476787339) (lf 9298239989218691383372) (lf 11476787339) (lf 11476787339)) (lf 8486430125394151096454) (lf 16577880247) (lf 1080973874818842696)) (node (node (lf 1315073083908046852) (lf 11812503588) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 102762974726248130400632900) (lf 3440913) (lf 918839882200645672)) (node (node (lf 16443138197) (lf 1044931881579905060) (lf 16443138197) (lf 16443138197)) (lf 8929278100447367282850) (lf 3359067) (lf 1080977171810222158)) (node (lf 12953559213) (lf 139104396091565) (lf 109962706837576) (lf 8855364996966898057270)))) (node (node (node (node (lf 1335435) (lf 9150503897146556252218) (lf 1335435) (lf 1335435)) (lf 106115691405495) (lf 131407344877774) (lf 138549404860462)) (node (node (lf 18253709320) (lf 11812274184) (lf 18253709320) (lf 18253709320)) (lf 8560262138234951729288) (lf 1024123) (lf 1080980469741125716)) (node (node (lf 57728185999397) (lf 12752126014) (lf 57728185999397) (lf 57728185999397)) (lf 2023575) (lf 3326247) (lf 1135039055815114792)) (node (node (lf 9076653869361651925158) (lf 1062963873886076988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 3506545) (lf 1116994970222805038))) (node (node (node (lf 13221666949) (lf 9298077853035035983936) (lf 13221666949) (lf 13221666949)) (lf 106115557171377) (lf 141303419314353) (lf 864793393975787578)) (node (node (lf 3825393685) (lf 882802293115224072) (lf 3825393685) (lf 3825393685)) (lf 1062963875027697860) (lf 1153060609606910140) (lf 116559775957032)) (node (node (lf 130303739125901) (lf 134152767569976) (lf 130303739125901) (lf 130303739125901)) (lf 1007699) (lf 3408193) (lf 1080963977670688822)) (node (lf 16711688377) (lf 66527500509225) (lf 3416479) (lf 1117004865827602478))) (node (node (node (lf 4899282953) (lf 9150512912042392404040) (lf 4899282953) (lf 4899282953)) (lf 97926681079912863791333380) (lf 16980582645) (lf 954868685058244672)) (node (node (lf 1228942) (lf 104463000387596) (lf 1228942) (lf 1228942)) (lf 14027448521) (lf 1157563659344281792) (lf 918834384642424872)) (node (node (lf 16107577516) (lf 15570960488) (lf 16107577516) (lf 16107577516)) (lf 1990885) (lf 3490125) (lf 1135012670757371968)) (node (lf 173727132655674) (lf 16040943787) (lf 107215269134376) (lf 7527136373262611120182))) (node (node (node (lf 5167489029) (lf 9150666037728258162766) (lf 5167489029) (lf 5167489029)) (lf 12101532535098123534404) (lf 66528306077753) (lf 1117002671837872200)) (node (node (lf 15369347237) (lf 17181212708) (lf 15369347237) (lf 15369347237)) (lf 1098997070630109380) (lf 3375385) (lf 918844280247222312)) (node (node (lf 16443187349) (lf 846773498109460518) (lf 16443187349) (lf 16443187349)) (lf 7852630117) (lf 3195235) (lf 1117024660526923888)) (node (lf 139101174472877) (lf 9298240007368016167116) (lf 116559776604244) (lf 9150666024534118629430)))) (node (node (node (node (lf 1409392645) (lf 9298113878533520130106) (lf 1409392645) (lf 1409392645)) (lf 105565935583414) (lf 202317723713644) (lf 864791194952532022)) (node (node (lf 945853788350218387) (lf 107761266884616) (lf 945853788350218387) (lf 945853788350218387)) (lf 7181295691) (lf 16980599019) (lf 1135023667417153620)) (node (node (lf 10994736874783047434250) (lf 15839133804) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 8120901717) (lf 3195187) (lf 109962706092078)) (node (node (lf 35737953558569) (lf 140753864622196) (lf 35737953558569) (lf 35737953558569)) (lf 15638257863) (lf 3252619) (lf 927847081589604398))) (node (node (node (lf 4765048839) (lf 9298086860234290741312) (lf 4765048839) (lf 4765048839)) (lf 1153027620231151792) (lf 7852679219) (lf 927848738104918074)) (node (node (lf 1261056277933637652) (lf 7231952413996934955016) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1504262753983479878) (lf 210014909153342) (lf 100059182383144)) (node (node (lf 130303739076749) (lf 13960183868) (lf 130303739076749) (lf 130303739076749)) (lf 6241820749) (lf 3547567) (lf 900822191598796858)) (node (lf 34638710399019) (lf 1080992019110461640) (lf 3359103) (lf 1135020364117164078))) (node (node (node (lf 109960357789828) (lf 9298239987019668127816) (lf 109960357789828) (lf 109960357789828)) (lf 8412670170696942895236) (lf 9298276040563618513108) (lf 1116998271643877440)) (node (node (lf 303139) (lf 104463134605326) (lf 303139) (lf 303139)) (lf 16174948553) (lf 3350935) (lf 1135007169977434152)) (node (node (lf 11289920815357025861650) (lf 2097360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990887) (lf 3539279) (lf 1117002670294368328)) (node (lf 12953559227) (lf 62129722662989) (lf 116559171977256) (lf 8855337975369133785142))) (node (node (node (lf 13758734477) (lf 9298239993616737894484) (lf 13758734477) (lf 13758734477)) (lf 128107132035271) (lf 13872496542763149099064) (lf 954875282128011340)) (node (node (lf 88859811120682653817520134) (lf 13960003622) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 729111) (lf 3490073) (lf 1135017065582231592)) (node (node (lf 1499191) (lf 855780697632653354) (lf 1499191) (lf 1499191)) (lf 15906709733) (lf 3342697) (lf 900819985864507438)) (node (lf 2072765) (lf 7584211051) (lf 138550009159804) (lf 7527136375461634375738))))))
set_option maxRecDepth 524288 in
private def p15636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d4c0ae832f14861d3222cc32f0696048c3a9805302ba122422c874b000a28a222cc1230ea6014c0da84c70eae125c0ce832f0e5a02b423382fb0ea20c8406184f70b8216fc39e84bc865711b439642fb86560b94054845905f516d650a847a8ac700a402d43818702117c1af83bc8a83158c2da82f30142033c0e981e50a8212aa522c46308f9117617280a908b9290e16d83488e7b100c3a785bb85ae0d222a0c4990e79140628085408aaf15d42ab453f8a7e16ea4efc265134e09e44ef85528e9b1d341fc8a4187c2247a02cc327035e01641db80c3139a11f251fc2d5056d28f605080ba947714bc1144a3981420bda24ec49f093a0dba2a5c5a70a9528de265834a946b11f4519c5a1146317042df84be80c311b422b8060945f126c1088467097d069e0d38a2d88ca11f2515c4b50a8d0bc617182f094530ed445c44db896a13aa211c4230b4a169c2c8419f833e08a2001c0030ae6136a2b3c9af09f914fe2ba856689e714fc2794a2782460014511c0531175156605d846b09dd12d62e0855883cf12840f384570969270e2318a22818b03ac4e140bb818a0bfc05d4a25899628424f5c21513d5288e2028421098628864fd858c943f02fc50ec46b0a71286e1db832300ae2866132827a8b2716542c94a178a6a08a24f5c0fb030d065e0cb85b48a6f279c29b46bb864e1aea4eac6af08f5037605a80dc916706cc11e41558682055235dc0bf0d6b273423d41978b6e168a0cac195062e065a0aac49708c60b8c18f84470d69048e0aa89fd02451ace171844705e5117622e82fa8d63075411241558d66048c0aa86bb016a036410186b10b7e170429a81ad04511ac609180b50246275406c88b30d6122f629782269167055435d82030d7b118c24d84be8d6f118c23d46b585e6158c2b385b70aea168c2e185bb08f212f420d84a88d5f26a42d1412393d607c409145cf85c6094417745238b82148a2cfc5a308f5048e09186bd092e055435d86af08ca033c2e789a10b3e16822e7c1230d7a055435d844701521ada091c9eb099e1abc0aa86bb13d61ae40d4832d0d6a0c3c0fc85cf13da035c06880cf0d6201a4002812300aa22cc46088c3038205a445e4a1593f616822b4c5c10ad20c1a509c1ed0399284616f832d068d27ae35781550d761acc0d181b9015a0c9c49c89eb09961af4502c20d092e281229ec53f0a79283e0ff80ce941b171c2adc5950ab5282e02a80c285430a84167459f8b8216fc2cf46b9899e0d2a292c323076211f20aac5250d5e11b44f28a0909a20cbc05a815501ad14964f286b314121344292815d0342244a356c21703c608ea166c055112d055635686b902aa1014445892106320b342094a09865e0d2a503c2dd068d02f602a80bc8b3f119c2cf49f3862e27b610c80d893d7055448949d5843a03622cfc9f3097d14960db859e89f7169c292446b8b4e13ea234c46b08d20dba48bc4a103da12d22cfc6b3033a0cbc1a584d10b3e036405a86af041a057448b459f88aa1af424b84d10d72080c11485350b8216fc4f5459b841a27b44fb452f93aa16fa226c44d0a5e167c2cd4a0593ee16fc2e08a038a6a13dc11280bf03a627d217bc2e505f5018e17282f680c306d4247400580c200140314a01834208a24ffc405098127f610d89e893b30c8417189d88a5314fc29449db93b6158a4f2c32f13c927ee2e085be93f311b405a8161036a06624fbc467041a12fa4fac0a1019d27ce10a86ac93e308744f449ef897e27b62df85c10a6a08924f5c4c1080a1ab24f4c0b501b10a66135829893cf16dc2da49e589a60d2a4f1c27d13c3158c4efc5b70a91277624b89d3097e16d44edc5b70b85276617980bf13af158c2db84f888ab0cbc4eb445188a211541b749d7898e0d2a4eac5c10a69274e24b84aa93a3055449249cf835a0c9c06143a7892e13021d2c3a7074a0c621ebc3d7081d27362d584ff8aea13fa1bfc37f0779160e018801a82530f5403581370251141e2c1850693970cc418c43cf879e05124dac3a1136914c62c5853080cf019c0a4811e9393146428149ab8a1e140a07ac0df01e9167606f837d01e11476283859f0a5e075a26fc0371355124e26f859c891b1234186849289b3147426c803c938f0d9420745838b3e14ba280c59f0b05098612482b504c113962728500938b092413049bd87360ef22d7c101020600341ae812a8b130d4428885b10aed144e26f85888a1f16bc28744d989b2144a1e8c3f707a20f4c19e451b8a2216c428d40f981ce271407c835306aa26f24e2c005000e04141ae812693870f5409349c180ca075c08e852d8a3214b24dfc0e701f113d61248039071e097a26ec4dd09e914662d785188a3f14442d8851e937b0414006812689d315cc27449bb80ca01e24dcc583136f167c28349b5809204121fdc32906910fe61fc835507f500f6071803d029203f24d9c03b072a03f24d8c46308fa138e11485a50b4e14e2270c5a90b561384271854d09fe09ec18180c0935f16542a643c5886a0f0e1e28353078526b621d815a88230cbc268834a85a30b5415082d085370f5c208429585360c2c14a49ab84920bd41c68260935316dc2b149a7853a0aaa2aec4e30ab9269618284be882b0f5c0954413882a0d7420949a387d20fcc1b749a1864e06a423d406d80da0cf2079c0df01e5) (q (ReplayFast.packedGroup 6 0xe3412f4ad5892e27da569c32905f12b4624d82090ead0afe20182bf0981025602a8094959f0924566c0a905f11d3614e874c9597133c5484ac98992115c25d4a3f8492093451f4ac78652018a562c4a306790b4e20782d29587100c2058610824b04940a14ac1849a0b9c4bdc4a106790ade124824d056d25be1f781fd097522ae45588b912de042c4bd4abf818a074255ec13b09752aee32882510cb10bd60d68a8a84bf0bd412f43ed864e0fb43a94261806a0e241304ab98c2e18641b7415f81da03ac0e840c580d60312070c0e102bd2ade114852f09850e2e019838a937f0d544df4ab58742040a286c43f01c9124e249850c9567011402d45138a1a144c1f14ab188061efa1d1c3a302052abe0248100955b01140824aab808a0402554c3a102092a9e20284030d8d00ee01d8aa0954b0e8c08240ff807603fa551c39107712a861cb80fc8a6710ac20940d382f2034a28bc5330a2d2a7e20c8412953b00840774a9b803a03ca54cc9b907c92a5e01080f2952b102c2604a8983da03420e6c49b03990496092812b00d6051a144c02f07060a2412e496d88c62a22455c8ab0232043445748ab92da22aa549c17d013a05921c5c38b137d25b6089896c95230ca41a54a8f895a074c0684a8d83f208fa043c089010e006a0b1c08302c515f62be83b88eab15ac235875495170c9c05f49b3864e26ca3aac3270eaa1502154c34305510afe19c82be8eab1d5405f42a9892e0f84194829d1436170c2a989e7055229342544557853a100c156855709792a2623d8a1509792a1e1d2810687a70f4c1514a85806200d417c472d8816099414e872d09892a0e034808a9503244448a81c1120529fe10c80da94fb02bc06c4a7b83f2033a53cc29d058529de1f784b68b6302cc2d84a7580aa02ea471c40b11c529ce1f0849909591d3e19380550e9d27660f180ce936f0d044ec44e7936e139a538c3b1138529be01b89c4873f0cfc179427f851609fc18c439d873e0e7418c45c1867e0ab42e082f28a0f037c28381dc94db0944178453f8a7e274a2dac4970b6a12fa2e5c2d90699031609b80c48a5314a42e54a6b863e111c1a089d494d30b741a64a5f865a0d2a1f6ca15145d0a4652f8290856f0fb415b4a67888e11ea532c4050985298e202842094c3148c27b4563808a158a52fc02f13892976126833c9343111c4d049b380aa0ec44d941cd842627fa0b5c16b039903e60ca817b01f2072a2a1c0f50a86143252dc08701ad172619f89a70b820bba2abc5570b911abe357847894b3119c18385c494af0ce4156433b853a0cea52ac03504b5294e132856e8e7b128439e4a5188ce169a1c7c38f1389293e4ab88ff021a23d2526c24f0886018a525c081149301a406b4a478ab6171c26149e384a20cfc4f182f093ab27541794a458142283a2a2c0ad08ce15142e484bc939b27342e34a43857e283425e4a398112035a516c20301b105c60bb8171019d01460288296891b115c2464a1b892e118c50d4a29892e12f2513c30508f5286e20184bc93af275c05d4a13867212f24f5c06d01011176194845c93c30ca41a349cd8ab60b0a4e0c497136b118c25e49b38e9e27343a940b18056017204fc0b1013d26863a789cd0a81261e18182788eaf118c25f4755888628e23a9c1a9145912e60ff84b88ea3125c254474f815a06a4061474d84ca0b023a5c32f09a20d1a39ec1ed09711cb650682be8b8315542b245bf858a283426045978aba165a2dbc0a908bd16c6057801a8b5f118c2d3c497097d16961f0841e8b3f0c3c06b41638156035a04fc163013d16561c6825c8b230c84223834105e627644d483050b3d162e197834884e7119419082e3088e0d042a085a10b4615a44d4827305dd160614e82c08aff0dd4079457793c209e22b9c57308f109f61d8827c8aeb111c2a04573860209da2b8c4a1142515be14e82be8adb101410a84c2808f011c18c44e1864a1382071c0e31381095e23389ea848b03ac2d7406781c2019a0afc11313650396072815e81fb038407e411f81c6047a08ec0e302390486071812081e3091412b40df81be03c2179c2e305e50bbe17182ee81df037c07745458aea15121a8c5b106a114162d88504879b16541e645558b2a1552278c59509e10c1e2d383068ad7169c2d2454d8b6e15322a9c5b70aa50cee2e0833a8a6714cc2bf45438a66150a134c57304d114ae2c5852a879b16041e643518aee0d4219dc56f067515362b8833a860f15ac18345458ada0c1a134c54504d103fe07080fe8a8311944d0441581d6105212cc24904b1097e124825e813f0ba404f410781d2041a082c0e90209040e0748102820303a408042f985ca0be2151c24d0545096e124825a84bb092412e426f849609ba095c0eb025504960758124824f03ac093416581da0592248c32d1485037610e80dc825303ac094432b81d226d207cc12d01f10576091832b0eaa05740298459000a22a40d784590e960edc19384cb0eae118c23e85a30b5216dc2ca854d14361d3c16c83fb0ea20b8c1a084470a81116619682df06910576195875502461d4c1d981af02ba014c22c8005078622e222cc327065a29142d285a70b221cf4210432b882211640ae85bf0246014c1978a27068e22ec4c3828f034a0cac24845bf8246014c0ae85bf000a225a2dfc4c70eae) (ReplayFast.packedGroup 6 0x6f40e18908891706f40e0890a82430f24090414f937203d2006c92111ba053c47c4007801a001c02d428b89160a2c1e1400181fa000408f420583420812459c32514151c8e02a8b0c8e3b07d458b46b589aa172a2f6c041150517ae15282eb04a22bb444f45ad8996172a2d0c9d714d91626085897c8ad3003c00a808a86ff1c1c381870502aa1c021aec35d06fd0b0e20182c28a8f151c47743ff941a0b1217fc04100ba001c045427b85fe0c0c13d439991661c9c26a86b4833f02a457c4199833e0664392419f82ba06b423185ed0bd615a438f852507fe16842d6871b13f614f41068ad5033e0e643954569883216ec39143ff835a118c29285a113f627c4568871c873302b410682e3035a0c9c2318a0f1406028429189fb0ad21aec28f84c3007e0e64224844515420ffc2c448b383321c9418f827702aa1cac267834b14be0c3c38f83b113da1c7424d89fd01b21c6c10181a9103109de0508af8833309dc0cc872a84ef0fec5488419099e09dc38f82d70e47056458f42779522133c0ae8329035a09dc2e28ad10e3a27c44d9871a83332a4420c8475094a135c0cc87230e3d06661fd849105ae0662391c9b313fa1c6a35aca69016d1ac60fc8abf1511163e1828b1a858712d44fd82c288f70c9c0d6847a8aef086c459454f949603422a4ca770979151e48e81171225147e2338186896f12840f684b689cb083c53242f9841608a2161c2c505860c0450942798816163a0e3c1c70829081610286b0816f118c193872105f228dc51284cb06521c7c2e5872504a2015439182e3067e0e1c13285470a9215a44d48a6d016e09e217cc463064e1cac1a1851f0e4a0fec548832905be0b6426a871f0e46057402a81ad04f2093c17c8ac70142110c35a80ba84f3099402a89df04f201cc2a784e5147a033228fc72b064e111c28f815d09aa28442e5871f0e460944177805504ca15da28fc72b088e0c7c4ee871d13e2147c38d4b2384421294390872707f229060ac8a4096430d240ac82d5163f1c8c2098b1d8806248228fc51f142a2b520ccc72105521c8a0cac19506be11bc0cc4a6d863a29b23aac1a90ea909ce056827293430c7c4d04b1b946214d215dc24d04920aea256c49709590afe2618301057d095e0d2825694cf014c0d280c284fb094413e4a5d85ce2972523c005078622aa35bc19d0d6d027e052809e946b111c23c41af835e06a436b46af8d5e0bca2b7c403148e15ba0d3c3b3034d254e128840512a526fe1c489c484bf0dec06f4037806e097a2c2c1db0a62161240fc435124920662318a348b2f03b407581ca84030804575438784ca09e2031c389070e018a203c4070b2d159e06085671431114e2d789db0d6504ce18f8a66824f111c229406b9026207c40c4033806601ac09989bf024d213e16e834885470794067406d80da0a8a359c3410d6507a60f48b168def1bdc42783b70e051bde1d983b10ded11f60ea849908fa12aa56bc2d515ae0a8258cc2d506912c5e03f80d08b2f10842cb82c4944f0bfc513427787620c8c2b5827706021492177c25105dd15ce278809288a70cfc12883b108a50bbe18f833f05dd0aae2b0856513f6155415584be88a70c8c2b9436f88b6114c1b74b1589960b644f04347865a0b5c1a3457385de15944d489af0b4615ca271c4e308f50f661ec82a29627111c3a84a85876209a253bc3010add09ae196826b05ae0a4a526c46b0406273a23fc4cb14ed0bde1948a8505ed0a660ac891e85230b5c135832d05220a6213bc56b0a9611fc5268276903f094440f4b1181ca273e29c82288a3f11940d1847a81cb06b42b5846b09f609a42a082f5139e06140c3843f0132039428f80e0958b0d641b083bc86bb0d4c1ae49d586d60d9c1268ac485a70d841258367049a0b4a02bc057076e1d4a1c7c35b06c60ef219cc31f13a90aae19c82aa807300e41c74b0f80aa22a2586c00511512c2e0fc84cf04812a4e4ed839e8b2b2a4c0bd41038202040c02683a485ef0ca417b859515a50666082804d03312c2605480ca960f285429246b3863e1aca163c2c706790d761ae83f687ab0f5409546f980aa014c37c46ad89aa085e0a8824081f3085c356816101f12c16020805a960704fc1fc4aff86ae2bfa3a8caf50b661d42580c13d07f10d5e1ab836507ed2bfe1c3845e811f13c40474afd942a16ba2bec2470af92bee02a87e295f307c4067409b81b2036c034809a95ef0e24537499b84a2266a57ac9fb0b5d2bce02a86fa95db2954576825a956f083c51d85ae94af118c202858f841e2ada29bc40714f111f629b822685330cb416b82988847108c23e43df8b1a163c4fd8553097e0cce1998a5687bb0f7c1ee835095e3082451d8ad0959b0ca4566492d925e24b40df8906832f065c2544a43853a09945214aef80fa07ec576c0a701952bae03d80d095d3092c173831895cf03b4074819a896712cc067454d85c60cfc2a64ae587621d4a571c46315c3100c56fc4c315bb283453c49dd841207544ee458383fe283c052858301a12b6e0f28ad98152033a521c4630936100c52149dd88c60cfc22389dc8b770cb42dd4ad786160d22539c32901520bda19bc9fb0ad20cdc3ab4a6d867e29b204dc0b30136006a4f1c34314e51d4e18e89e28adb119c2b64269864e1d4a123c24704d12b260f98ac884bf))) (q (q (ReplayFast.packedGroup 6 0x1eb21b7c783150a1eaa19bc1b704810abe2e3855b14a509de35c830f13d9016602c8277055e0204267815d0617083419b42af80b209dc22a84e302ba1ae418782af14d20c2a157c6b9061e0abc185c1f90a2d0abe233834d05aa1ae418d830f061a0c2c184808103f229ec06b80d901a2080c01882b3150602dc2098011055e12ec0098049092a127c221836f07520eac51984790eee1dc4132840689c7020405b820b066f02b42714299841a02b4459833709ed09de13b80590aee057422a87390102148c265873705321c6a2bbc059099e148e52f8723010113fe1148a1d1165138e02a83250342030e4e780c287f308340728a16872706a40568465041a061c5788b1084f701541d885250b5216ac4d784ff04f50abe19e82af13d509de02c827713fa057217fc1f30aed09de13b80b513e2035c22a82ff0e8a1fe43bb42ff810209c426585ad05fe2c3a13bc277057f02d406b42bd88c606b458387288533083c5384277816e101420c8277010605645164277899e0d3410ec9cb12d1061e0d68a5680b3016410e815c80b3016439d818713e21d220c3c1870ff21dea10ec05913fa1cea02cc1870ef61194056808100b2048a0c3c9e502ba10443bc832f06920204138834b04421cac1cc8405145a020c06b80b301620b32072c9fb096a100c15f408184ee0574040821d030e03943af4257815a28120c3c081043a10443ae40e5835a0c9c2318af10e7e27c439780ad041a08a44d884e30a6a14e41b9852313f60cdc07281870e520e4c01f8257081615f210ec27702ba020410e8759083217bc3af832f06960d2416a82bd0eb50876040821d0ec20f8420c82a507f209dc14c421d810209dc0ae84550bde1d7a040c21d065a09dc52f85bb0692020422a815d0bfe17bc3b842bd816e14cc0ac82bd1241020620c849107f20cb42dd8a5f010229041a487730bff10642998159163917ce10780b681031d8c3b5815d0832135c24b84030be6074c06880cf05f600c4050876501020c841a080690bfe13042e185c71352164c17984a7083d17fe10180da8be717c4101820d01b202d439845f1917a13022f7c1ad0e49087613b84590b761dbc05b8159043a0214516427784ee17c419686b9092227944fe85ef0b761da4398876b0ece1d8c19381a9092e100c4b68443088e29cc3b245f189aa28422f7c32d0d72279422c85bb0bde17fc300877b0ee6118c484829d0e92126c2f845ef93ca17bc3b7877708c6125c14e85f1939a02da2f7c9e50bde15243b845ef93fa077c2f985f512ee1ccc48483270e8208442da819f0ed9077e231849707c20d0c50d85570b8601cc4f38a8e81f306cc0ef80f884ef27943af85ef0be227f4484872f0e7e28bc0d480ad0b8a11ac13b8a8a857b0af410e49df88ce085439640bd864a02f24bbc1a90e6525d6056825692e709444ef45a192e625dc0e089748af302b4533454f955e036a28bc0d10a9e00c406743b980aa16821c8c31903222a1a01ec395007903861c883b90af2143c0a580e0807b0ee428b803c945b237449089cb1235289e021805a8a1b02642864a1384e20172505c055035a0ec411485390a9611ac13dc27b116527fe196845909ae0d2a4fcc0ad0ea91fe60d68af0816302c402e80cd805203323fbc05501211fce2d883188fdf099416245bf881616fa3f3c49b09811f7e06b87d98026006404547cf863e16d622384630b69023e04785c68f0f101449046db835a289c17a462f943a02ea15cc2d5057118b6267834c84570cbc269834e83ff09c412888d914aa254204bc055012d026e3c3822b0ff207fc3f387d90c5a18bc22a87f708c606b406880cf0062026c10f827913f21fbc02a85bb0fbd08ae36d87e70fb208ac0e981ab00a61fcc3e787e70fb218b431789f9854602842cd8a4d0175273e23589ce84571f9c3ec87f30f9e06ac029822b0a7211ac05d80a105451fce3f387d9041207540dd873703f6087c49d47e78fe61f9c38e87368fe718bc31689090f9e126c4f287f708c61e1c3f985bb0fde274614e89cc9213078c10c89088fe72be43ef89e50fee02844e8819f0fe5274602b86da898b084c205849b0989272e165841292fb1b2c10986e880030e5c1e5814b00011ca623184c28e4f0cbc1a7472594ae02da00bc1d50e8d004600880170115101e04284068e432354046889680db01b419e471f86fa2a6a1ccc43b02b10876202840b0edd066610e89f8816f1c7c05b834b065e1ca41cc89d0816f1c7c39380b703321ca419784d31641066638f8727033211d41cc84d68e3f02dc4278a6912fa104418783290996057439487250e5606b42318133145a2bf205bc71f016e104439440b7816e1c7e390872713961ca44ff872b03322a4452f87250e3e0ec402a8a450ea50666267819893ff272c3948b23073205724e5c7270e42115439583f907c2272c0ae84d312c9272e22a8b230e5526ae1df83bd08da272a2a1c2190436059207fc0270a8603c2079c01d01fe26ac07949dd86f62a5a4e6c40b010a273425e49d788060ffc50d45498806125c2d2858d096a27ec2a449b9835214924bec4d514d12426067859b81a21366053809a832b11040ca44c7892e27fa0f3c4c703cd018619784c700c102fe05681a9017d10e60d0859a80cf13640334259850a09620e1c43904fe0f0a0dec48b1276) (ReplayFast.packedGroup 6 0x2322006c2050fbe0c3c560836706d60d841ac8013035a091c1a58acf06920c9c21d842b0fb2041c06d800d04062ae42da860e848f08145608221038a11d41b38361081a135c56189688347068c33642058526081422a832f03c607141b38361048e106420682a9053218d2154c00b00261524154849100ba100c452805505321892154c627053306841fc424788aa091c20886a6848f088424b84110136091c10681a1015a27ec50182fb06421a62149c20513ca104401f81c506ce0d841ac86390cba1154332840d080605740f4865107ee0f844b1425789e60242105c20b1401091e04d89f70cb908be2018467097908b6201895a840b07141b3801906c2004c30a808b082e021447140dd811603720fcc699088e1a9a0d1c4470cf500fe01f81bb01830b9c00989d503f208bc35c405180a2030201fc1a30ff200fa0f9c2490016092c009832d05be0a4a0d1c03f0576068c0f98a25038a1a8c10480e50a6a08a412b81a10c6507ce01f82bb03461aac0f985bd0a7a095c102863283e71aac0ea845909221a8c4f18686834707cc01f81a3045a0aec0e2867704ca091c20185c50b8e11ac2ad82c50106035c12b80ab0c660684459422d8346071412b8209080606b415e83f90c49068e15d866f0d46118c19181c504ca095c04d81a3053107ce01f838703760d9c1b581f309960aa20f9c1bb05ce07cc11689d483e70c9415d81c504ae0d2c548830f01ae020c183868703e61a72183c32504ca0ea41608335053a0c1a1d4c55b0b8e2b421c3c03f057619dc12b8625034606ec17389d5099624e4040817112dd0a4e02d8292807f175c15d866103760924173836106b200fc22c89d5146e19341e0822d09960ca41db8abb1339090e2238658807f19740e282bb0cc2100c24d89b50b8e164c121864d14ba27fc12b84910c4200fc32842438762108201fc21108c6126c2e6824904860a7452189cd0c9a297c2578ac7007e19621b7c05500a617621a8c36706d60aa219bc93b091624a20e0c98b0382260a183c2690c4d091e104824686070bec34c42bb83760d9c1b584550553128c52e4269815a296451742478936100c26041f380aa0e1a0e2c2470d2a071422a8692838b07cc32a82470d2a2b0431f820904ae18a40d080ad038a0c9c50142578032004c05a808b01ad0716123869503e619544fd8ac10c7e126c1048ad1145e12fc349862908c20712123c1f30caa09f434682470b6616e44fd856b15aa09a4314869308da071619781c4848f09f4346849706820aec15484a9088e1a4c0f9865503aa18fc19082470332095c31442a983e6195413e868d0642091c15486930b6a080c10689e90c510aee13e868d0682274c25684470d260aa619782490016004c154868f09a22844503866900ba19f402a825111950aa61ed83e10bea19f414fc07f057509f61248acc848f07cc123865484d306b42318132848f06ac2ee422d85ba0ada0f9c19f03e61a544f286930d1a111c1b5835908be27f4314800b06c2004c2ee810700b6014c11688b083e7133c0f98013069608be18780d11506035a116c0fb0c19078e23681c5816a2ba20c2c1e3039503f626481f3066d035606a821b040608b4117827d065a1ae41b787c90f161af42e2856b05521f1418f81a70d9d00fe35e85c50ad60c7c0d382e309f6171c2e1849b015a06a42a082690a3e06141838449088a0eb401f80fd0a2214541a883dd048e0a7c20083cd038a1532154c203045a08bc06a827d065a1ae41b787c90d7a171410d878b05521ee423183fb05ae1efc2b783030ea90dbe0cf822f01aa086c101836f01361f0418f81a90b690dbe117822d093209f415482030b5e170c4d489e706de1acc1a08447014212ac0e980ce86df1ed40ef85bb0f7509f6154822f04fa035410187af0f520dbc3d983e106861d4422383a886df080c116827d045e03543d786bd0b8a15ac10d877f0d720c6c0d386c285531c7405b422f84fa08bc24889e50f6108be11789e5033e1f0a117c27d045e27943d887cb065a1ae2117c0d50682101c11789e50f6d08be116849b04fa086c1f089e50f621e2452f85bb08ce08bc3de80d100e6155a13ec2a9045a035410d82030a46026c13e878b06de27943c4436f8b5e118c50a851684fb0c741388455099e1e241a686bd076201542e2856b0a9609f450c878105aa0dba291c22d01aa28bc2e2846b0a46159c3e484550e9e1f1a2b3c0d50a4608b451785c50ad60aa44f285750f8d148e1168a2f0b8a15ac23389b913ca170c15480b7135207bc067871d014229b43db4517863a0ec451a42a9833e08b406a821b0f821e142338a2f0b8a15ac4dc89e50f8508b606a82190436080c3be879508ce08b426784d30f321e5c2d385c50ad60aa4542878c855312443c783e106861d44223879307f60aa416b8790845b086410d877d01aa1e541a5832f065a1e5c4d9878c81ab1ad426a80d501ae0c3c1a540d58a46035404184d5045a06745488a691422086c10189e50696145c067831b02e202844b7857d093e15dc2d487850f5a1eec36480ad076e159a2d4c5a908a61eca2d4c3870ea60edc363457d8f6e1ed422987b88aef1ec43e187bd063a0e1a291c4d514d20d2c18784e303e2145a271c1f50d590e1e1328251053a0e1c51582c0893f014c02a86c2880f27943e343a9833e)) (q (ReplayFast.packedGroup 6 0x94405082b712aa110c078400f8136003c39381a90e2900560128007127200240f7823d02a210144b4895f001f080c19b81bf0746272c48088e503020524495890f0a8600540e3400983de009400380d50479001e0a8800703de009400484d301f21b3410989f10dd5002607c8009042a134c366400989a61b72003c23503de0544110893b000e06ec0048131025a04bc4a488f30796235a004c1bb1276242c0e581610012235c007889d155623f401d8b0511be0524071403b8056032a007c065011a237c4a28aaf139623f401d894a801304e409e88f312920dec28e80de800f08d401281ef02a202744a4800711ae04e409788f306f6037c28485310a5608d4497893b0442141c0eb84a7037a03e44a6816f088206c4475817f0172059444e800f0012016a003c235013a25240f7893b044201cc003814512160194069894d094e04840654007844205440f78235013a2524012892f025a23cc4ee85090a56001c20a812b12960d9407c81b102fe06bc53e8164800f001c03788df011a2272090c94912760514485816d037a07642968120813b08d401281ef02a204ec09e813111e6235c54e80210a12142c295853109d2032c11a890b00ca24bc49d822103ae077403c81bd094a0a9404e835702ca05fc0d880f988ea03e20d7c17f1252060447e8ab5048a251c0de841b0dd106561d28aac81f30ca41c3819509220cb435c83cd01f20aec4de823681f308144b4893512820d741c0823512c6259c4a581af094e03e436782130dd90f362dd8aa6846f104c15d8290840b25a449a8961046a06a423b894b12ce2bfc4b1895b035e08dc3678213040908de1f083cd0d8906be0d481af07c21b7a102c23713e20f843724195865200141e18205080a0f3c45488991146229411a84cf035211dc1d882bb0daa229c0ca845e879f101419386f900aa0f3c26786ff092e055422380b912d90f3e11e89390352086c36a438786521c441c3823514be1c8c37d438788c61b2c11e84cf0e2e125c1e7832d070e0d221e7c00515e622744d083ce86532a441fd8acb046a0ca4365871708c6125c1c3800515e6226444e81a9079f25f44f8809a870f124416b870313a21c2a194cacb07f60ca43678387154e0b5c00283c3040b1b0c24f8204870f27042e38593084216941d886c509221b0a194cacb080a0ca44e0856d039a08dc36f4329880a0fec56583290b8a171c4fc855b0b26298c1d88387079a169437f82d70e1e021429b43cd880a1b5c37b82d70826252c10989f10dc90e1e202849105aa1b54209894b042627c43714183880a060a19bc09b14be279436a8a710db906fe1af89c6837b0cdc0de8387037e241211bc9f10dd906ce0d986bf04221b020d9c213042a1b420c1ca210b4900960d98231047208dc1108943129e060c35f854f042200920c1c239046205440d983cd080a25a406d89cb12bd00964808183125605a40b388ed11ee009428e80ee879b026c3658215129d0f2e28e89dc878b02142df43c186920d3419784d6875b28a4510841c86f3083c45e85ae80470de4011850107cd0e560d58394875306b40d08738872f16c451c858281e313d40be402386f2008c0784395872a1b4c0d486f4872b06840d686dc87170194085803a8183030446c4067872a019a1c3c1bd124d0e0e0248a86829f0dec0a783e484b30e0c12c4353851e0f1219cc2cb0a650cd61be80f486471064581430788620fda177c02f137d0b4e1388004858b03dc0bd42bd880a169215dc35306aa103a15bc31d0b9d09ce114852f0981054e0fd8152823f103c1eb83ce81e70e5c079403b8796052c01d851b023d07260e4833c812b025413982a9801a0a4e16c874a84e7003404a82d9049209cc15b8b1509962894305860f13361822139c00d012a1854231824b049a0b6416783fd06b2186424b89c10b8617144d489e70ad609cc3078447068212a41ed81c5063e11e430583ab048e0a443044273801a025430a824b049a0b6416783fd0c3227042e2846b0ad609244f08ac715a6135422180a10db6181a123c44705dd08be02a88c6812b025430389e5001a092c126836706c2103c16782d70c120154009800b00ba18441ac8615077608161d888a2812b0034125824d06ce0d8420782cf05ae182416a860b00260924005836b06b2025427589fb00ba015452e889f11521254128834513ee183c3018ac715a6078c25785b6812b0034125824d06ce0d8420782cf05ae18240f58083012902fe19380be83d70b4c006413f827e0e2a038c07107b1071651f800c820f0c7c35740dd941a1fba060c959054e2542055c37b15350146490891f0836247201fc20f098d006625081eb08fd0036102803f001a006431c81ad14ba125419381c504920b9c12589d50fbe0c3c05580b5069628dc30e84b30c8608344fb80a1080620642e282bd075611ac028863c80330304006c01900260374560820508ea07143ef830f001a0d2c52e8acf092a135c53f89d90106028408386350d4e1a7c1938403045e0b8c2e385450ab6099453c867b09221a2a083c107048e05543154247864e11940d48a6b0806275c0ef896d04ca1a0424881a2820f118c04d81f90d3206a41a08338801b003410287df061e2b04427847504920dac1ac8013069607cc56784d50c9a117c32c86650c422aec058844704e6) (ReplayFast.packedGroup 6 0x1ae08189fd008e07d409b81510e3a2bbc0cf80f7138a01ac07d87fb0f9625d429386b508b2157443d81af10c103ee4fe846301f61fac3c5849b04261ad422c87f10e5a1f8a07dc9fd00a613541a582f3047e0c3c06a80d701f60532035c9fd0266014c119845905e601ac45b410393fa011c0fa813702a21c740cf819d020605ac0c086dd0db206cc3e74181893227f40d981810d9a1c1435a84590e1a277c37e41818f9e037c36486b5010a1c220b5c13702a213541798a22829b2abc457410393fa067c26a834b05e6033c11f830f014205cc10180d7155e040c37584530dcd04de0db81f5008e27f438e813701a22bac0678351033e2bbc03980a502e6053438987050e321c542f186dd06820f8424b82ff0b62074423385570e1905364fe814c826f1c744fe81f5008e05ac0688aeb019e118c1a8807d014a04dc36f86ed0bce1c1c2d882ff03a20844367820f0e1d04de09b834d0696297c18782e101b2035c0e8820301aa0604352416b8e3a07d4023819d02d6034457580cf06a201f4050819f014a118c1bf8a6b0e22177c00d82ff03be0224384416b93fa07d402380d1019e0d4403e8173029b04dc1a58a5f061e036406b8231155e291a09bc173046608e406d84d9160a03a41c788aa82671f4c3cc821501f625e412283a3155e25fc4c6814d11cd011e0238133026e08cc53d84b702de09da09bc133008e12840f0816a8267011c25081e10e7a245c11981cf026e2a22023c1e1033a27c410c859713e627b4187831313ca242456d81850e3a033c1a5835906c2002c04a817309aa0ef402385e90bca176c2f083430f9e04cc10a81f0830b078406880cf046204bc0b48184820722ec2c48970808f040c4558a27008e016a0becaef13da0c54189830f13e6078410c8597037e1fcc03d80ca8267118c24b8447032e04ca0abc975042a14a452840fd88ae2b240db817d02ae03f2176c36106ce103c01d42cf8406114a0bdc0ed01ce05ea0b0c4cd02c105e605b817915790a9e20d8992824b03b41ad80e706da117c0bd40f7816e0d5407b83eb02490a8605b859484f30dc41674025899200920ffc0b708fd05f605b817c82f702dc0bd41e5854a07fa0dfc1e504f1021604281be80470a9c01140f3821603ca0d3c215034d07ee176891883e30f8404d40b7870a07c405b833682a70a842778096816f07ec05b815306f2001445480550ebd0e160a98a0881bb118c06e41dd868207721c0c4c10986125c24d84670fa5054e0a9800506f309c40fd808086cb1f5c0d286ee86bb225c48e811911dd054e0f88153066d0d5e1d8805509c21492112c1ab0449054e0a981fb02b30204110805502b10d3e05a8ae703a2035a0acc159112d0b36212803a856f0b643d38203056d054e0a981fb059a02020eec34301bd074e18f84470682077205bc1fb069e074c1bc80b6869f07ec02c433783f605720a9c4d502a50cc606c830f06910ca62cf834882af04ec0ab4191831e064200ac3bf0662114400a40af815e035a026c385156a0e84554804f00990a6e214829a860b015444d429b87360a6a021c043008d013602689aa85ff16c406b402d805a2aca17cc321067e01544b942f394be0012000c5190001017e022802900bd0a3613882e081570dec54c80aa84bb09c412e42818502139c54b4281804226ea0c8c1910631017e513805f05020a341c842cf88362a8a14dc2cb05350b160148b04856f083c41f42a180aa0c942a5846b05410abe20284030f3d0a864c380bc841f102c0428ade834f118c5328a15034d07f60fe820e852708841ca41ff85d607fa13cc5970b35044e13885ea81c3044c070427789421ac211dc72111b908de0c3879884571d3426d87f6835f102c0d7422580a62262069c20d01a508762b6852f05f1086e4f78225060a0bf450f421788160abc54a406385ca018c1e8420f88b60b12102c2d5054107be4ed8a6c83bb14fc17941d9880a083c24b85f083af23e448e8113112d074652d808900350066252801900b1071e29d8228837f102c56e89c08363156404841af810a1fba0c0c3b3138505964b2813d11b505860fb821682930f7c2d2412d880a0eb2095c12b10e610143dd412b8816100c3e040f98af229844ba40dd898a102c04280dc81e3001446040e389920bfa06fc0df0d0219fc07c883109a61354434886713fa24243f2881507da0ecc38040df81c621ac07880df106103c60788867025608ac1a78869061e0cb44f6884d13fa20541d883ed0fc904ae3da80f110ce04ac53f80db102a086c0e687e50b8a13ec4ba8700825703c44338405043903c650887231099038e07880e3025a04ac4338a25109a118c13b86b5102a218c13287b5098a102c04283fe825b06b40d488310fca133c17f412b88c609ec426832d0d72038e07188308243102c13940f981c6037c43540e381c603c622a886881c7038c43381870f69038e23181ad0f6a16b413c886281bf1ed406f81ab0e01037e107849704e62adc202840b10d2219c149886281a727dc0d08a3a817301c40e4409d880a2ac2037c4a103a100ee125824d059e0032012c1b709190056234848e801f124c22740098476001e0f78025000e08f410d8025000e24e4548800903de08f40a8801501361c4410c86e9145e170c4d4800f12d2102c385834715ae1bec3818a6d067e)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc00b400d83da003201dc36906b60d241a582b3060d004e0a18016801b12840af400b80fe005a003c27d001a00ec0058013068e01741ac8361019e00fc1dd800701e2025408880550206233c06886aa822300ec0068347000e00fc0d1867682070154078800d0076002c009834700ba033c05b800706ce0d6446688c305aa129c1fb88d081e300ec1ac803f06d6001c22f896a819f003416c834d0077003401d80cf05b20b32067c03b002e0d64003836707ee01fc081403b81e20884003803f09ae005c00682d9007610b4213800d05b203c41ac81c5052202dc003803f049a0b9c1988005019e0d444f881c9028605cc149836f116903c600380f101fa1992078c0fd01e200fc121866081e303c40888123038a0fc400b411181e20444091c0fd0ca10446006836704960d84207820481e30d6415280f1007e003407e8111158a0a42088c03f0cc2196432681270cb903c601f800d05b200ec1fe81f301e2135433086590c9a27044ed824681e3003416c836b007e0d64003845f133d034600383b103450256003803f03f21a8a003c01701a2005c0038a5d092a2b0401f800d06ce0d840838073024616b40888095081e04ac35186430cde081c23180f1012d04ae01f8249030e1a7434389530ced04461ac8361007e0eec32881110cb9048e0068a2505ae0bb2088c00b0026017401f82490cc2196432683b104a208ba01fc2a9007d03461fa829e807f044419780b701fa003422a81e316320344039809503d6020c091809309d613c44fd853b041600fc31a41238cca1884094865082230924006811104d619bc02a80b705da0b54341811306050446005801300b5041e05b80d082070034124824d057103f6003801681e328c427540e3828a005a040c24f13ea0bc202cc0b715b1011e05b8b08804b02dc4a1401780b2020400b80f1088e0d0407d80a108c60094083401781c6011c171801702ba27942fe85fb01fa020405b80d113fa242406787390e8e02840188269145e098c13285c3014a1dc44d4808714da0b443b440fd864a020200bc0fd010209c408180050222005c2088158802f03f4091834b00b2020411084a5016e005c26b8adb00aa0b7402381130ed1048e0408345161d0446040805906620d24101832f002e27c41d48739015a13fa081c0b7010209c4002830481fb06b402c80f10be61f3a065c0b7019503ee05b80ce81ef125c06940f1808e038e0408271009f0fec05b80a9159a032c15882f6808f011c02787750822088402c84a507820cbc1a5808104e2001402a8399112d013e02380b7019e17e42fb80d109b2080c050808100b2125c3ab85c508d606b453a40478bf217dc0ae89e501021dd448489fd0e861cd41f68025876e048a00ac04f032100264c782a71321001e003800903ee011c264823d0432038c120816108ae2b2407e802502f605e41f983e905420d7c1b58014800f011c00481f716161ae431684cf14be001c184830d061e070c00280531182233c08b80d1027222b2004c9fd0011023e0c181cc801307d402389e509c6002404d871d01a2033c04787fb0c6618c43c487e909b2242420283e10406107c5108380811f011c27181f500121c74067808f0142026c0cf80f10fc62bec3f58ae50fe903c623181550fba037c3c283b107c204b2047c04709c607d4004871d019e028404d85bb0206023c3c587eb08c61fc43e980d58426083a047c155033e037c2a487ec80131c740fa80d100fa00240678aeb13ca023c35486ab0f9621c417f821508ce083c095887a811f011c271871d03ea034403e8009019e0284575846503520c9c078808f000a067c57680d500aa0d5c45f886f04a221fa06ac4650cf6214c33c87b305fe03dc0958858811f11940fa80cf01a21c7402384e3065a16ec1a4800d0a66023c06a80f710f2027407d40d581aa185c26c40fb808e069c0038984811f1a2443787b909b21014099400983ea033c05080d100fa01cc38e8aeb008e138c4f2811101f6067c047800906a204dc10a812914a221740f7887c826f035430984d8811f2144342886d0d0e1edc02a82ff0ada020c04740fb822207d40688073008e138c4f285bb0206125c233813701f61f1c07b887681f70d0c23383e10aae206c3de821101f504de4f2871d0f6e055c382411183ea033c05080d100fa1c74575804709c611940d48a6b0222067c06f814b0d3204dc34b81488297028453581df06ae19b442a866b02930bfc095c0a5010d04460fa80cf014211940d48a6b0e3a011c2718a5f065a16ec1a48533022204ac0cf81378f820214439412b83ea034402384e307c2067c0958995027a2612099c235130904a61f08215080a119c0a44111833e037a081c5bb001a297c38e804709c607d4081890881ef085410740f183ea011c52f80f101ed040e1ad80e701d60da42cb83f7046a050a004c1f5043205f40048157012903ee1ef82bc8013011c00440f1834a014c07840f7808e001c120406b822223e2023c06b03ea011c26683ef02e212ea023c06b14f607d4068807d15d61c744fe804702ee05a40b980f7097604f40948a8d01aa1ae43168a5f05e60c3c14582e101ae0b2c55788ab01f626042d0814b038103ee2e985d5072d03de267806b836e04dc38e89fd008e040c03586ed0dbe1c1c24d86cf0d6a116438789df0dfd) (ReplayFast.packedGroup 6 0x126c06987e1016a035c3d88083010b051c0e6404f829603f40018829009e1154416810700e6208c047879a809f03f400188290c92041c042820301f60284018882b009e02940b0814b104606cc00b81268367020c0038ae30345023e07e808f02521ff44f887d48363061c3c640db80fa036a0d7c0fd0781069e0a582e0834b000c26b41a3834a068c42b41a58006041c2c5800b05c1068e07e8825035a199c08380fb010a028410182290a7211ac05f87db13e22bc4406419f924607ec474419781fa065c36f86d308aa1b74001809b030e1afa0cbc14b0006026c36b8197080a1afa0cbc003013617442d2858d13f60e9c0acc203022502de05b815881cf02dc0734071816e01c2002c0b70009020605b8080832302dc540406f816e01ba08fc0b7023d061605b81bc828302dc0a04183816e24b209bc0b7026d060605b893c81c702dc071417d816e23c2009c0b7002505e605b891482e302dc0e5416b834208720b2c0b7131202dc0b5816482b703f40ad416b81fa26b44cc403784e200da0b2c0b7132d057e034815c81d31fd40d08844805300a403480e882b30d6c1b483f701cd030e061858f0451051e2b985c68097012c18c4125816e24fa091c7b30f160c2c3d34121800e049a025c04b04fe0b2413740e781ce03ac0094113810a041a074c041003503760d5870681b701ec00d40b194fa001c06d4085820603ea038c07107a6004a02bc62f045100460748158800b057c09b400388b2104407e8057000a004400181ab0df9000e08380fb000a104422c80110ce6040c1018003092e03f402b8031014a032409380070f62048442b40118006001402c80fd00ae116400881ad156e1eb2008c0fb0142114c0e982230b21000e00280590006132c07e80fb020e00c420884590296218433c88530206118c10180a5010a001c06e40058022016400184cb01fa015c2088459029602dc002811310e202c4440411381f6041c03980a1010a020c01f4085899603ec0838031082201ec089401180b2000c26580fb020e02842088085063a004422386b31352168c09186b70249048e05082cf020500460428059000603f422c810701f600140a381230406036c0088102828f03ec0528107006201cc208814b05b20ca400381e50d09048e06480fb0996041c0188411029602dc08980830162219413284970b7e1eda089c0d7024e02d40dc8124819301ec0834085820e01ec06480fb020e00c4039841108b2052c02c869b0222049c052808302460212064c0fd00ae041c03980fb014206b402a80bb09fa13c404b403f80aa06b40d840039522000c22c80050df222a2001c00301fa015c064834b061e036407d80a108b2052c167803f10a600640d68af1101500fe1a5830f01b2080c18d85cb01f6028422c8463007e037642c820f0f6500fe05b803f028e12ec24a844315261d5a064c4590e45000e22c8005161e052c22c84110b960324083807315220d2c18780d70106021417180fb0636028420c80b710a219c433a885710c20cfc14e803f0032051c25d800310210326083807315220d2c18780d701060214002831b01f6028405b81dd161e214442b829d019213b404940c98aa626a4156839f094e250a058c0550225021642d80df045621d202bc10700e6104422c8057105602c4042884a8163052c41a84cb0b5a2a4441e82f91085021608380fb0822015c32f810304061164415814b106a125c042884307f60b6441e82170f490216208814b00ae20d41a184591056197c07d8107006201cc05082eb14da094412d85650aaa269c03d883d024e0b6404480b100aa231202bc0fb014210440838057094a021417584530b22080c0ce81250205021607d8107006211640a5805901be195c08182030b5e171c2ad808510720b6419480c780d202240ae4085810a01ec09380830e9a1e6a02bc10701f6052c02b8463018e20dc331884502060adc1fd40c7820e01cc22c814b099628dc2d68a91061e037c41c882701ae0154132829d01060b0412b855e80af0c7c17180fb020e01cc05084590296106405b8057104620b43258647067e132c51b85ad061e209406b829d010600fc00c814709761ff4001c49508860e7c2e485c10ac2095412984b50676160453c80c70192099c20480030b0e0f8a02bc46300ae041c03980fb0142052c26588370cc60cfc53682510206080c155405781f602840a585cb01ba20bc02b86f081bb0d2c18780d90406041c07d80730142052c0b2883700321ffc06e879c82cb118c19f8a6d04a20aaa0b0c82d1056114c413415f8866038a0aec0a7014a006a0acc0690092006a0abc49b01a504ae093804b0255017618b805d01b105561748569059204aa0a5c0b70295005e100801682a307f400b414d82ca005a0a5cb17002d047e08f8016829307a400b414783fe005a0a2caef002d033e067801682870fa400b413b8276005a09cc139002d04f609e801680fb01f400b4135826a005a098c131002d04be097801680f701ec00b4141828e005a09bc141002d04ce205895a810f083c18083c48003143c0004007800e021a096c007069d04ae00387f2824f001c17f4123800e074208ec007072d044600385b08207001c26c40f1800e160a068c0070939033e00389a28037001c00d409586822c4a03fc9c902390176236821e807f)) (q (ReplayFast.packedGroup 6 0x22e203bc007029601dc17d825880ef01fc0af8007029606c4047825100ed023e0db805300fe057c169889e80ff001c0a581b1039601ec10280110a921154047407b8296000c146407785f6072203ac00300ee001c03a801108aa162c14c830b02be207203bc0f700eb05fc0d381b30225001e0038075011e069c00181070226052c00b807d0406049c04180cd02d101d60038003002201d403b8645020e044c00b807300fa080c0938083012613ac07280cd103501de0d680030022118c13d81fb0726061c0a5878f0692057c3be82bf13d2020c100879080eb000c00882371041001e003806f80060042003c0070372052c0d8854907c2072c0d3814500b202c40e482030129001e2528419034a001c0d68327030e118c037814b0f1d01be49283e112ca0534211813b026201d403b83af11ee243c03f80f4800f191424b80d3029605143e88817013e02d42a480d7000e206a036c1fb01a20d22027c43702b50126005825c807f030c11482fd16350046027801101f6041c1a58a0915220284039830f03f6035c02a8083012200fc276887d135229b40a5886c802302b407d80a100b2013c00880ed01d61a8434b81ad0b221a9403780ce802303ec052809b00da041c018804902e602e4008807b024d00461a480fb020e00c4034801100520ce400d8883110a2244443889300a61c7c2818001111204bc44540b981f6029405c8106809303ec0528107009202e6187834503f6035c02a80291141012605680fb014a01b40838031009227c40d481a5111a005c00d40498226026c03681b3069203ec0528107006205fc05a82bf0092292401483390336006c441816d110a2244443889306fa03ca056c107007601b407d832f014a041c018815b0192222c00d403b865e115401d815b01cd026e221806d01f6041c01880a100b202940bb816f0172115419780ad013602d40fe8049033502b602780ad0342223403d801b0d2e26dc352401b8256006a05cc0fb02de05dc052806d034a02e41018571022627a407586410352060a05cc0fb020e00c400b804f01720444350800d019f1fe432040b980e6013c06b80830022024c0cd84f10352071a036c10700e603ec027830d062e0c44230834901b2035c1018083029601b42218481034a12bc163809309de15ac23d886d10ee083c3e3406d80620c5c06b80a500220ce4188804f029601b42368483090a026c0bd81a1000e00a4499893711f624d40d9828d11320dcc07080b9120d01b605281a500da064c067406d862e035c0d4806d06c60db4239406d829600c400381b300da1cf2067c18d08de11c40bd8151019d013e0a5812303c203e402781f308aa033409981d108c603540aa4123829607840f981c1022603ec10181450192049c052800702aa074407c804f0932021a07cc9f1013607cc233821b015a03e409981a50352044c07d8107040602840398149017e1aec0f084f709f2110c4fd85530e7a1d5c1ed833281f3026c17d81230642055407c81bc843728240a581e1069603ec54881a903f602841dc812281e3005c07841af800606ba0fec46d03f90866138825a842f09c41e14019850a006210ac28f0031084e141801884230a1c00c420b84da0062103c925086a0d72102c2df003108061018ae281a30b6c00c40cf81a2033c25c41a9813606840d48132823b0a5408e415f85ae0062024c0d701f601240af41ff852e0062038c07107a1050e20c815a80e3004c038814282d3072c0dc804f15c606c20a1c4b1067901b62508143018a01b403781691119047613a8018819b0514064811c814f029c06641fd836a2b9a0fdc32d003103f61bb84a70b0a0f8a074c0fd01d1017607e805c83f303f41b241f781fa0aba0fac0fd0cc507ce07e865a83e303f432941ef81fa18120f6c0fd0cbd07ae07e861e83d303f437741e581fa20d20f1c0fd0fad078607e883283bf03f432741d981fa20f20e9c0fd1071074607e883a839f03f43cf41cb81fa20020e4c0fd1005071607e8842838703f432b41c181fa21220dfc0fd106d06f607e86f2837303f440341b781fa1b820d8c0fd0ffd069e07e8636834b03f426b41a381fa1e720b2c0fd0f41055607e87a2826703f4423412381fa2102047c0fd1011013e07e8804804b03f40d24019804a023c0128019009e06c43fc804e804b013c01287f90032000c4074025804a1154001885c811f023c0124019804a283c5448031001a005c00c8123023a068c209822d02661eba091c0250032005c0a48a0f151200c4006811d05c1009607e802501f60294083803100060f040918497009e27c40698623019204840d341238006217c07e804f004a27c43f1816b024500960278155004a21843fc8812804b03f4001815509ae0d2c18780d90406035c083808300e6024c01284eb15ea06da0aac107001603f40de80030782013c07d81070062125c19782e102ca18ec06987cd08da02d406480d702aa001a0b2c0fd009e0f0407d80a1020e125c10481d50872086c0ce81b9037e05e409e8164837303ec08380310136027c0dc41bf809e07641f087a8837b204c00181bf037a1f8a0dfc49b01a6013a0dec0fd036a027c1e08145037311b409681a6836f013c43081d5102106ce07e821e82c3041c09e8924811f013c22a808f102227c43f0816b0f61023e027810700e6) (ReplayFast.packedGroup 6 0x8600a80fb014a0cfc2318007040601f400b812702ba020c01480a7011e130c0e785c3014601dc4d481fb075602040204015804600840278051020e1154089801700fa01741018127009a028c0fd80150016057c03b808b0bda0eac02040218042008e002804300160164031802303aa02c408380fb000e01cc101847d030205e4113844b027214ec0be84f1012e03fa011c045004600bc00382030086125c069803f032d0116021805900c60114019805f0172011a022c04501f5010e024805b015a010a024c10700e600cc15f804d0106051c03c404381f602840288113040629442e2846b0176014c032403f8356014c01f401f820e005c07d80730062007c0494021809200841068467034208a429a853913f611ac04a80fb014202fc02340218092055c01080b900850126024804b08aa01aa025c03300c2012a01dc03b00dd02e60b5806e807b01bc0a5803c816f04a403740b182960772056c14b03f102ae161806e8153050c03740a783ee01ba051ca7100dd027604e806e807300e4037403780de052c01b409b81ca01ba04cca0b00dd00d601a806e812b1394037409180de052c191401982960064037408f95c601ba046cae100dd0216572806e80ff298c0374079839a01ba03bc9c300dd01d654f806e80e31014037406d880601ba035c14b0fd5019e1f0806e80cb052c0f440638296037a02fc14b0fd101760a581e480b7052c0f140518296077a027c14b037d01360a581a2809701bc0a5820909361ee420280dd04e501260a580490fd2052c037810700660afc0398083010a1eda024c1ad01f6041c050800700e6080c11485390a7611ac27882f502c6024a023c14b0f6d011605082cf000d010e0a587b88083082c0ff403b883200ea01ec419016d00360dd805c80070034001403988320aea01bc41907a100d620c89ca805f0664001402d8e7a000a00cc4191601004e2508002802306ec0d9400b8016084c1a580c902be0814068802f00220f4c00c8013027a00b200cc10704c20b944bd806280270e241ea801305ca01c2008c00b040a00440af8019006a104c0284035801608140ad403393e2000a016c02d0195004e0098261026d002e0058037071a032c01a8048801729cc083803500160862017c14b00b200e2016c0a915ed001e083802d020603b4003402d81d6044a015c48709060e74025402183ce000a00ec15f0009003e0158a12800b246c0ad891b00b6257c0028043009a10642198021085a256c2b18957009a23d40028951004e00b448688ff149e0004281857e800b01340168005001e007400982b5026d003e002802d009a003c009801d809e257a007c005001e10bc48d400f800a0a24450802d009a23d4486891b027a236404688e1065623fc1c5895b0736047a002c91b009a00b400e80e3071200140238a6f019500164ab80050022003c036401d92ae0014008800f00da001409e89590022255c20d895b057600d41fd89c4801f013447a8375024a0ed41d8801d006a04f44ac800b04ba08641c682eb12ba129c007859c803b00b402688f5121a038c46c8389003a0a94140401d84ba00bc02a88a0800b00b4026801d000a257a00ec02d009a10644ab890d006a04f44ac83c9003a00cc5098041008a238447f8a4f00cd00ce20c804d027a256400e895711ea223c1088033007a293c08b8101032a063c498403d809a23d44af842d12b609e42bd850504bd00ce02688f512ae0dd4016890d0082011447088ff149e00f200ec02d121a0f2402688f512ae0494450801d023202ac01982a512ba137c07d405b886e257a026c91b0272041a021c957114204744a8402d805a041a010c9590022236447a8021024a10b44ad83c7006625740a782a50182137c065403386f6129c2898334805b04bc48d401f8106049a00ac1fb06910026004802d002a05cc00f80238546000a00fc01f002a0024016816703210056004801511f2043c4894009912e0b4c00482151235007e00f8897002a23e40878913003e002402180330476246c14d892111aa05e409a891f078e24942448435042e006448c8023094e05d44914043912e00b6016810b11dd00b600a88f8803f01ac0048925003e12241a9891a803f244c00a88f9021223ba00ac009002a246c445881f0099005600483a111de00544898115155a225a00ac88b00120e8455a8aad020a246c00a820705150026016891d0012075c47c810d11de05d4491806b1206010c09f88d502e6059c03288e91222064404c801f0a1a148427484dd00f2028c15282eb05de067a021c10d11de01ac481817512460dcc0bc891f0792129c0b38911032210fc07e81db07661132004c88b005a010c02d818b000e01ac1ae8045154a002406281068013050402f800880d700cc083405b808605e40168aab07462abc1ae823b124204fc0198175123e01440c88923078e03f2021c02d0312059c555835c805b010c48e8913023600b444b4043923a01ac489402d805a151a004c009087a0042003c18502e2000e0218053000e000c0088075032e282422a82bf035e056c19c87870d81010e03a8043032e000c08382bf02b60b1444b4043800e0cbc03b81ab00ea03ec02180a10c36056402b4043835611b40da8225111a010c053805a80ef001c2c581b700a601fc001815f00220b4c1da807702b6))) (q (q (ReplayFast.packedGroup 4 0x3200ac0870029000600080e88047015c00640218002027200dc251002900660d6800c802308a4006400f8062049a004c001001a026444040018002005403380a9123d0006006800f094a041c064800500fa024400c80c502f2222c005834511de00f4004890303aa00dc48c802701de049c08880330072140c1c18921000223e2007c01500ce05844b2400d804206bc07d8107006201cc0068033001e0d2c012801b0022007405380750192002c09381110bda022c02080a9112a00aa008c021020e01cc00680330036003c00880d7015e02cc06d401b802a07d40f780b703d500460d7834b004a03ec083803b018e01ea007c021035e0c3c1a2800f01ad003608380fb0062001c01081af002202d415f803500d2003c0128345001a07f404f81210036029c448400f802a00840d7800b006a03ec1a58a9103f601ec02a8089001e234c465807104a20592010c107002a115422e80fb0142001c1018021003a015401180a3010a0592011c1ed0199008600a80fb000e080c050807d00e6115422e8017004207b40e281d9024e0cfc190829d00da026c0418a790aa215842ad82ad073e171c1ed84430fce00b2010c01501f6001c101807d08ba005c23180210386074c09380830119008619380fb000e080c0108015000607c424d808703dd) (ReplayFast.packedGroup 2 0x3c4041802909d613c42798041015614ec2cc83ab002201fc00c87bc8013000400b80fb020e000c007801300fa001409082e9058d000602c801b0042001403d80fb000e080c08380310142002402a8023033a0004052846d0259006e01080fb020e01cc050801b02a5008600e8075004202a4490400d8ff2)) (q (ReplayFast.packedGroup 1 0x2f424d89a48003000400e80fb000e080c22a800b0006003424d8691002a184a005c00101f6007405281fb000e080c002800b020e005c22a800f003e) (ReplayFast.packedGroup 0 0x7d8107000a028400380730406000403d8097001213ac27789fb08d6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15636 : (runProg 6 (evenMask 217) (s15636,get4 s15636 0) p15636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h24 h40 h63 h64 h78 h79 h84 h87 h90 h110 h112 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s15636 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5710,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u78 Z1565 78),Z2790,(R Z4364 u22 22)⟩,⟨⟨(R Z296 u72 72),Z5860,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1870,Z3079,Z4628⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,(R u43 Z2222 43),Z3439,(R Z5391 u84 84)⟩,⟨⟨Z1362,(R (R Z7577 u24 24) u64 64),Z1362,Z1362⟩,(R u113 Z2550 113),Z3806,(R Z5524 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5750,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1625,(R (R (R Z2865 u24 24) u40 40) u64 64),Z4476⟩,⟨⟨Z459,(R (R (R Z6773 u16 16) u40 40) u80 80),Z459,Z459⟩,(R u109 Z1918 109),(R u109 Z3141 109),Z4710⟩,⟨⟨(R Z1067 u22 22),(R (R (R Z7340 u16 16) u24 24) u80 80),(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 (R u12 Z2246 12) 43),Z3560,(R (R Z5423 u22 22) u87 87)⟩,⟨(R u12 Z1419 12),(R u113 Z2605 113),Z3858,(R Z5545 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5775,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1677 u80 80),(R u113 Z2928 113),Z4538⟩,⟨⟨(R u12 Z589 12),(R Z6847 u64 64),(R u12 Z589 12),(R u12 Z589 12)⟩,(R (R Z2018 u40 40) u47 47),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z5329 u84 84) u87 87)⟩,⟨⟨Z1142,(R (R Z7367 u16 16) u80 80),Z1142,Z1142⟩,(R u45 Z2335 45),Z3635,(R Z5457 u22 22)⟩,⟨Z1471,(R Z2678 u84 84),Z3881,(R Z5573 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5814,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z1782,Z2999,Z4580⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z7062 u16 16) u40 40) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2098 u72 72),Z3335,(R Z5363 u84 84)⟩,⟨⟨(R u90 Z1281 90),(R (R Z7389 u16 16) u80 80),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u113 Z2513 113),Z3707,(R Z5479 u22 22)⟩,⟨Z1547,Z2748,(R Z4292 u84 84),Z5677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5715,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u63 Z1576 63),(R u63 Z2801 63),(R Z4388 u87 87)⟩,⟨⟨(R u79 Z344 79),(R (R Z6242 u16 16) u80 80),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1879,Z3096,Z4642⟩,⟨⟨Z991,(R (R Z7323 u16 16) u80 80),Z991,Z991⟩,(R u107 Z2226 107),Z3493,(R Z5397 u84 84)⟩,⟨⟨Z1388,(R Z7656 u24 24),Z1388,Z1388⟩,(R u113 Z2554 113),Z3817,(R Z5529 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5757,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),Z2872,Z4488⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,(R Z1964 u40 40),(R Z3179 u64 64),Z4722⟩,⟨⟨Z1093,(R (R Z7345 u16 16) u80 80),Z1093,Z1093⟩,(R u112 (R u107 Z2269 107) 112),Z3579,(R (R Z5428 u22 22) u87 87)⟩,⟨(R u12 Z1423 12),Z2626,Z3862,(R Z5551 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5784,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u113 (R u65 Z1714 65) 113),Z2960,Z4554⟩,⟨⟨(R u45 Z638 45),Z6867,(R u45 Z638 45),(R u45 Z638 45)⟩,Z2029,Z3303,(R (R Z5334 u84 84) u87 87)⟩,⟨⟨Z1160,(R (R Z7373 u16 16) u80 80),Z1160,Z1160⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3653,(R Z5462 u22 22)⟩,⟨Z1507,(R u49 Z2688 49),Z3885,(R Z5582 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5825,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1807,(R u107 Z3028 107),Z4596⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7176 u16 16) u24 24) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 (R u107 Z2141 107) 109),Z3378,(R Z5369 u84 84)⟩,⟨⟨(R u90 Z1336 90),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2517 113),Z3716,(R Z5485 u22 22)⟩,⟨(R u78 Z1553 78),Z2769,(R Z4308 u84 84),Z5684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5722,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u63 Z1585 63),(R Z2836 u87 87),(R Z4408 u87 87)⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R (R Z6282 u16 16) u80 80),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,Z1884,Z3103,Z4662⟩,⟨⟨Z998,(R (R (R Z7332 u16 16) u24 24) u80 80),Z998,Z998⟩,(R u107 Z2233 107),Z3500,(R Z5404 u84 84)⟩,⟨⟨Z1395,(R (R Z7674 u24 24) u40 40),Z1395,Z1395⟩,(R u49 Z2576 49),Z3828,(R Z5535 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5762,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1656,Z2880,Z4502⟩,⟨⟨(R u107 Z554 107),Z6804,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1982,Z3186,(R (R Z5316 u22 22) u84 84)⟩,⟨⟨Z1125,(R (R (R Z7356 u16 16) u40 40) u80 80),Z1125,Z1125⟩,(R u107 Z2276 107),Z3602,(R Z5446 u22 22)⟩,⟨(R Z1435 u26 26),Z2645,Z3868,(R Z5556 u87 87)⟩⟩,⟨⟨⟨Z141,Z5793,Z141,Z141⟩,Z1742,Z2973,Z4560⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R Z6880 u64 64),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,(R Z2044 u111 111),(R u112 Z3307 112),(R Z5352 u84 84)⟩,⟨⟨Z1242,(R (R (R Z7377 u16 16) u40 40) u80 80),Z1242,Z1242⟩,(R u49 Z2505 49),Z3671,(R Z5467 u22 22)⟩,⟨(R Z1517 u77 77),(R u113 Z2712 113),(R Z4266 u84 84),Z5660⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5835,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1837,(R u107 Z3045 107),Z4609⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z7298 u16 16) u80 80),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2177,Z3395,(R Z5375 u84 84)⟩,⟨⟨(R u90 Z1346 90),(R (R Z7433 u24 24) u64 64),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u49 Z2523 49),Z3735,(R Z5491 u22 22)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z2776,(R Z4336 u22 22),Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5730,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u79 Z1601 79),Z2840,(R Z4416 u87 87)⟩,⟨⟨(R u1 Z414 1),(R (R Z6769 u16 16) u80 80),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1888,(R u45 Z3115 45),Z4680⟩,⟨⟨Z1005,(R (R (R Z7336 u16 16) u24 24) u80 80),Z1005,Z1005⟩,(R (R u107 Z2241 107) u111 111),Z3517,(R Z5415 u84 84)⟩,⟨⟨Z1409,(R Z7793 u64 64),Z1409,Z1409⟩,(R u49 Z2591 49),Z3832,(R Z5540 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5768,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1669,Z2885,Z4516⟩,⟨⟨(R u12 Z579 12),(R Z6824 u24 24),(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1991 u110 110),(R Z3209 u110 110),(R (R Z5323 u22 22) u84 84)⟩,⟨⟨Z1133,(R (R (R Z7361 u16 16) u64 64) u80 80),Z1133,Z1133⟩,(R u45 Z2309 45),Z3616,(R Z5451 u22 22)⟩,⟨(R (R Z1464 u76 76) u84 84),Z2651,Z3876,(R Z5564 u87 87)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5800,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1778,(R u90 Z2988 90),Z4568⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R Z6926 u16 16) u40 40) u80 80),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,(R u112 Z2083 112),Z3322,(R Z5357 u84 84)⟩,⟨⟨(R (R Z1251 u72 72) u87 87),(R (R (R Z7384 u16 16) u40 40) u80 80),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,(R u113 Z2509 113),Z3680,(R Z5473 u22 22)⟩,⟨(R (R Z1541 u22 22) u26 26),(R u113 Z2726 113),(R Z4280 u84 84),Z5668⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z5848,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R Z1859 u40 40),(R Z3073 u64 64),Z4614⟩,⟨⟨(R Z932 u84 84),(R (R (R Z7308 u16 16) u24 24) u80 80),(R Z932 u84 84),(R Z932 u84 84)⟩,(R Z2203 u110 110),Z3433,(R Z5384 u84 84)⟩,⟨⟨(R u90 Z1353 90),(R Z7504 u24 24),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u49 Z2528 49),Z3793,(R Z5504 u22 22)⟩,⟨(R u78 Z1561 78),Z2784,(R Z4348 u22 22),Z5703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5711,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1572,(R u63 Z2795 63),(R Z4376 u87 87)⟩,⟨⟨Z300,(R (R Z5966 u16 16) u80 80),Z300,Z300⟩,Z1874,Z3083,Z4636⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z7320 u16 16) u24 24) u80 80),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,(R u43 Z2223 43),Z3488,(R Z5393 u84 84)⟩,⟨⟨Z1371,(R Z7640 u24 24),Z1371,Z1371⟩,(R u113 Z2551 113),Z3813,(R Z5525 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5753,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1626,(R (R (R Z2866 u24 24) u40 40) u64 64),Z4478⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z6774 u16 16) u80 80),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,Z1939,(R Z3153 u127 127),Z4712⟩,⟨⟨(R Z1089 u87 87),(R (R (R Z7341 u16 16) u24 24) u80 80),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u43 Z2250 43),Z3572,(R (R Z5424 u22 22) u87 87)⟩,⟨Z1420,(R u113 Z2614 113),Z3859,(R Z5547 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5776,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1678,Z2946,Z4540⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z6855 u64 64),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,(R (R Z2020 u40 40) u47 47),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z5331 u84 84) u87 87)⟩,⟨⟨Z1143,(R (R (R Z7369 u16 16) u64 64) u80 80),Z1143,Z1143⟩,(R u45 Z2337 45),Z3641,(R Z5458 u22 22)⟩,⟨Z1477,(R Z2679 u84 84),Z3882,(R Z5574 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5817,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1784,(R u63 (R u43 Z3005 43) 63),Z4582⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7065 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u45 (R u43 Z2103 43) 45),Z3337,(R Z5364 u84 84)⟩,⟨⟨(R u90 Z1283 90),(R (R Z7392 u16 16) u80 80),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u113 Z2514 113),Z3708,(R Z5481 u22 22)⟩,⟨(R u78 Z1548 78),(R Z2756 u22 22),(R Z4302 u84 84),Z5678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5717,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1577,(R u63 Z2807 63),(R Z4392 u87 87)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R Z6246 u16 16) u24 24) u80 80),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,Z1880,Z3098,Z4644⟩,⟨⟨Z992,(R (R Z7324 u16 16) u80 80),Z992,Z992⟩,(R u107 Z2228 107),Z3495,(R Z5399 u84 84)⟩,⟨⟨Z1391,(R Z7657 u24 24),Z1391,Z1391⟩,(R u113 Z2555 113),Z3823,(R Z5530 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5758,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1651 u16 16) u24 24) u64 64),Z2874,Z4492⟩,⟨⟨Z512,(R Z6781 u24 24),Z512,Z512⟩,(R Z1965 u40 40),(R Z3181 u64 64),Z4724⟩,⟨⟨(R Z1094 u87 87),(R (R (R Z7352 u16 16) u64 64) u80 80),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u107 Z2271 107),Z3585,(R (R Z5429 u22 22) u87 87)⟩,⟨(R u12 Z1430 12),Z2628,Z3863,(R Z5552 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5786,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1720 65) 113),Z2963,Z4555⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z6868 u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,Z2032,(R u112 Z3304 112),(R (R Z5336 u84 84) u87 87)⟩,⟨⟨Z1161,(R (R Z7374 u16 16) u80 80),Z1161,Z1161⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3654,(R Z5464 u22 22)⟩,⟨(R Z1513 u77 77),(R u49 Z2694 49),Z3886,(R Z5584 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5826,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u107 Z1815 107),(R u107 Z3033 107),Z4598⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7180 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2155,Z3392,(R Z5370 u84 84)⟩,⟨⟨(R u90 Z1337 90),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2518 113),Z3719,(R Z5486 u22 22)⟩,⟨Z1554,Z2773,(R (R Z4313 u22 22) u87 87),Z5685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5723,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u63 Z1587 63),(R (R Z2837 u87 87) u127 127),(R Z4410 u87 87)⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z6286 u16 16) u80 80),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,Z1885,Z3104,Z4664⟩,⟨⟨Z999,(R (R (R Z7333 u16 16) u24 24) u80 80),Z999,Z999⟩,(R u107 Z2234 107),Z3501,(R Z5405 u84 84)⟩,⟨⟨Z1399,(R (R Z7675 u24 24) u40 40),Z1399,Z1399⟩,(R u49 Z2578 49),Z3829,(R Z5536 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5764,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1658,Z2881,Z4504⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z6817 u64 64),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,Z1985,Z3188,(R (R Z5317 u22 22) u84 84)⟩,⟨⟨Z1127,(R (R Z7357 u16 16) u80 80),Z1127,Z1127⟩,(R u45 Z2300 45),Z3613,(R Z5447 u22 22)⟩,⟨(R u90 Z1440 90),Z2646,Z3873,(R Z5557 u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z5794,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,Z1748,(R u90 Z2979 90),Z4562⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R Z6882 u64 64),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,(R Z2048 u111 111),(R u112 Z3309 112),(R Z5353 u84 84)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z7380 u16 16) u80 80),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,(R u113 Z2506 113),Z3672,(R Z5469 u22 22)⟩,⟨Z1519,(R u113 Z2713 113),(R Z4270 u84 84),Z5661⟩⟩,⟨⟨⟨Z247,Z5839,Z247,Z247⟩,Z1841,(R Z3047 u127 127),Z4610⟩,⟨⟨(R Z906 u22 22),(R (R Z7299 u16 16) u80 80),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2178,Z3399,(R Z5378 u84 84)⟩,⟨⟨(R u90 Z1347 90),(R Z7489 u24 24),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u49 Z2524 49),Z3756,(R Z5492 u22 22)⟩,⟨(R u90 Z1558 90),Z2778,(R Z4342 u22 22),Z5694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5735,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u79 Z1604 79),Z2841,Z4470⟩,⟨⟨(R u65 Z434 65),(R (R Z6770 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1889,(R u63 (R u45 Z3121 45) 63),Z4682⟩,⟨⟨Z1009,(R (R (R (R Z7337 u16 16) u24 24) u40 40) u80 80),Z1009,Z1009⟩,Z2242,Z3519,(R (R Z5419 u22 22) u87 87)⟩,⟨⟨Z1410,(R (R Z7822 u40 40) u64 64),Z1410,Z1410⟩,(R u113 Z2602 113),Z3845,(R Z5542 u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5770,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1672 u80 80),Z2886,Z4518⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z6828 u24 24) u64 64),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R Z1994 u110 110),(R Z3210 u110 110),(R (R Z5324 u22 22) u84 84)⟩,⟨⟨Z1134,(R (R Z7362 u16 16) u80 80),Z1134,Z1134⟩,(R (R u45 Z2312 45) u47 47),Z3617,(R Z5452 u22 22)⟩,⟨Z1466,Z2675,Z3878,(R Z5566 u87 87)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5804,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1779,(R u90 Z2990 90),Z4574⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R Z6931 u16 16) u64 64) u80 80),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,(R u112 Z2086 112),Z3325,(R Z5359 u84 84)⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z7385 u16 16) u40 40) u80 80),(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,(R u113 Z2510 113),Z3684,(R Z5474 u22 22)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z2734,(R Z4284 u84 84),Z5673⟩⟩,⟨⟨⟨(R u78 Z281 78),Z5850,(R u78 Z281 78),(R u78 Z281 78)⟩,(R Z1862 u40 40),(R Z3075 u64 64),Z4616⟩,⟨⟨Z941,(R (R Z7310 u16 16) u80 80),Z941,Z941⟩,(R Z2204 u110 110),Z3434,(R Z5386 u84 84)⟩,⟨⟨(R u90 Z1355 90),(R Z7507 u24 24),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u49 Z2529 49),Z3794,(R Z5506 u22 22)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z2786,(R Z4358 u22 22),Z5705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5713,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1573,(R u63 Z2796 63),(R Z4382 u87 87)⟩,⟨⟨(R u8 Z310 8),(R (R Z6234 u16 16) u80 80),(R u8 Z310 8),(R u8 Z310 8)⟩,Z1875,Z3085,Z4638⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z7321 u16 16) u80 80),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u43 Z2224 43),Z3489,(R Z5394 u84 84)⟩,⟨⟨Z1383,(R Z7649 u24 24),Z1383,Z1383⟩,(R u113 Z2552 113),Z3814,(R Z5526 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5754,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1648 u16 16) u64 64),Z2868,Z4480⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z6776 u16 16) u80 80),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1943,Z3158,Z4714⟩,⟨⟨(R Z1090 u87 87),(R (R (R (R Z7342 u16 16) u24 24) u64 64) u80 80),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 (R u12 Z2251 12) 43),Z3575,(R (R Z5425 u22 22) u87 87)⟩,⟨(R u12 Z1421 12),(R u113 Z2616 113),Z3860,(R Z5548 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5777,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u49 (R u1 Z1688 1) 49),Z2949,Z4542⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z6863 u40 40),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,(R (R Z2021 u40 40) u47 47),(R u63 (R Z3237 u47 47) 63),(R (R Z5332 u84 84) u87 87)⟩,⟨⟨Z1146,(R (R (R Z7371 u16 16) u40 40) u80 80),Z1146,Z1146⟩,(R u112 Z2478 112),Z3649,(R Z5460 u22 22)⟩,⟨Z1483,(R Z2680 u84 84),Z3883,(R Z5575 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5820,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u43 Z1789 43),(R u43 Z3009 43),Z4584⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 (R u107 Z2129 107) 109),Z3339,(R Z5365 u84 84)⟩,⟨⟨Z1306,(R (R (R Z7394 u16 16) u64 64) u80 80),Z1306,Z1306⟩,(R u113 Z2515 113),Z3712,(R Z5482 u22 22)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z2757 u22 22),(R Z4304 u84 84),Z5681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5718,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u63 Z1579 63),(R Z2834 u127 127),(R Z4396 u87 87)⟩,⟨⟨(R u8 Z354 8),(R (R Z6254 u16 16) u80 80),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1881,Z3100,Z4652⟩,⟨⟨Z993,(R (R (R Z7326 u16 16) u40 40) u80 80),Z993,Z993⟩,(R u107 Z2229 107),Z3496,(R Z5400 u84 84)⟩,⟨⟨Z1393,(R Z7664 u24 24),Z1393,Z1393⟩,(R u113 Z2556 113),Z3826,(R Z5533 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5759,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1652,Z2875,Z4498⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z6792 u64 64),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,(R Z1967 u40 40),(R Z3182 u64 64),(R (R (R Z5313 u22 22) u84 84) u87 87)⟩,⟨⟨Z1122,(R (R Z7353 u16 16) u80 80),Z1122,Z1122⟩,(R u112 (R u107 Z2273 107) 112),Z3598,(R Z5444 u22 22)⟩,⟨(R u12 Z1432 12),Z2633,Z3864,(R Z5553 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5790,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u113 (R u65 Z1723 65) 113),(R Z2968 u26 26),Z4556⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R Z6873 u40 40) u64 64),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,Z2041,Z3305,(R (R Z5337 u84 84) u87 87)⟩,⟨⟨Z1164,(R (R Z7375 u16 16) u80 80),Z1164,Z1164⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3656,(R Z5465 u22 22)⟩,⟨(R Z1515 u77 77),Z2705,Z3934,Z5654⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5832,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u107 Z1819 107),(R u107 Z3035 107),Z4600⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2175,Z3393,(R Z5371 u84 84)⟩,⟨⟨(R u90 Z1341 90),(R Z7399 u24 24),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2519 113),Z3722,(R Z5488 u22 22)⟩,⟨(R u78 Z1555 78),Z2774,(R (R Z4315 u22 22) u87 87),Z5687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5726,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u63 Z1590 63),(R (R Z2838 u87 87) u127 127),(R Z4412 u87 87)⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z6482 u24 24),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,Z1886,Z3105,Z4668⟩,⟨⟨Z1003,(R (R (R Z7334 u16 16) u24 24) u80 80),Z1003,Z1003⟩,(R u107 Z2239 107),Z3505,(R Z5412 u84 84)⟩,⟨⟨Z1407,Z7763,Z1407,Z1407⟩,(R u49 Z2579 49),Z3830,(R Z5538 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5765,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1660,Z2883,Z4508⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z6819 u24 24),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,Z1988,(R Z3207 u110 110),(R (R Z5318 u22 22) u84 84)⟩,⟨⟨Z1128,(R (R Z7359 u16 16) u80 80),Z1128,Z1128⟩,(R u45 Z2306 45),Z3614,(R Z5448 u22 22)⟩,⟨(R u90 Z1443 90),Z2647,Z3874,(R Z5560 u87 87)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5796,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,Z1749,Z2983,Z4564⟩,⟨⟨(R u79 Z767 79),(R (R (R Z6920 u16 16) u24 24) u80 80),(R u79 Z767 79),(R u79 Z767 79)⟩,(R u112 Z2077 112),(R u112 Z3310 112),(R Z5354 u84 84)⟩,⟨⟨(R (R Z1249 u84 84) u87 87),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,(R u113 Z2507 113),Z3675,(R Z5470 u22 22)⟩,⟨Z1523,(R u113 Z2714 113),(R Z4272 u84 84),Z5663⟩⟩,⟨⟨⟨(R u8 Z251 8),Z5840,(R u8 Z251 8),(R u8 Z251 8)⟩,Z1853,Z3052,Z4611⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (R Z7301 u16 16) u40 40) u80 80),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2201,Z3418,(R Z5379 u84 84)⟩,⟨⟨(R u90 Z1348 90),(R Z7501 u24 24),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u49 Z2526 49),Z3763,(R Z5496 u22 22)⟩,⟨(R u78 Z1559 78),Z2780,(R Z4344 u22 22),Z5696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5736,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u79 Z1610 79),(R (R Z2861 u40 40) u64 64),Z4472⟩,⟨⟨(R u65 Z440 65),(R (R Z6771 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u45 Z1892 45),(R u109 Z3137 109),Z4684⟩,⟨⟨(R Z1063 u22 22),(R (R (R Z7338 u16 16) u24 24) u80 80),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u43 Z2244 43),Z3521,(R (R Z5420 u22 22) u87 87)⟩,⟨⟨Z1413,(R Z7826 u64 64),Z1413,Z1413⟩,(R u113 Z2603 113),Z3849,(R Z5543 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5771,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1674 u80 80),Z2889,Z4520⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z6838 u64 64),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1996,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z5325 u22 22) u84 84)⟩,⟨⟨Z1137,(R (R Z7363 u16 16) u80 80),Z1137,Z1137⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3619,(R Z5454 u22 22)⟩,⟨Z1467,(R Z2676 u84 84),Z3879,(R Z5569 u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5811,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1780,(R u90 Z2991 90),Z4576⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R (R Z7056 u16 16) u24 24) u80 80),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,(R u112 Z2089 112),Z3326,(R Z5360 u84 84)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z7386 u16 16) u40 40) u80 80),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,(R u113 Z2511 113),Z3686,(R Z5477 u22 22)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z2737,(R Z4288 u84 84),Z5674⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5857,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1863 u40 40),(R Z3077 u64 64),Z4624⟩,⟨⟨Z959,(R (R Z7312 u16 16) u80 80),Z959,Z959⟩,(R u43 Z2213 43),Z3436,(R Z5387 u84 84)⟩,⟨⟨(R u90 Z1359 90),(R (R Z7511 u24 24) u64 64),(R u90 Z1359 90),(R u90 Z1359 90)⟩,(R u49 Z2531 49),Z3799,(R Z5521 u87 87)⟩,⟨(R u90 Z1563 90),Z2787,(R Z4360 u22 22),Z5708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5714,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1574,Z2797,(R Z4384 u87 87)⟩,⟨⟨(R u79 Z341 79),(R (R Z6238 u16 16) u80 80),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1878,Z3095,Z4640⟩,⟨⟨(R Z988 u87 87),(R (R Z7322 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R (R u43 Z2225 43) u47 47),Z3491,(R Z5395 u84 84)⟩,⟨⟨Z1385,(R (R Z7651 u24 24) u64 64),Z1385,Z1385⟩,(R u113 Z2553 113),Z3816,(R Z5528 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5755,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2871,Z4484⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z6777 u16 16) u80 80),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1962,Z3176,Z4716⟩,⟨⟨(R Z1091 u87 87),(R (R Z7344 u16 16) u80 80),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 (R u12 Z2252 12) 43),Z3578,(R (R Z5427 u22 22) u87 87)⟩,⟨Z1422,(R u113 Z2617 113),Z3861,(R Z5549 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5783,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u49 (R u1 Z1694 1) 49),Z2958,Z4553⟩,⟨⟨(R u45 Z637 45),Z6864,(R u45 Z637 45),(R u45 Z637 45)⟩,Z2026,(R u112 Z3302 112),(R (R Z5333 u84 84) u87 87)⟩,⟨⟨Z1147,(R (R Z7372 u16 16) u80 80),Z1147,Z1147⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3652,(R Z5461 u22 22)⟩,⟨Z1503,(R u49 Z2682 49),Z3884,(R Z5581 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5824,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u43 Z1802 43),(R u63 (R u43 Z3018 43) 63),Z4594⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7110 u24 24),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u107 Z2139 107) 109),Z3375,(R Z5367 u84 84)⟩,⟨⟨(R u90 Z1335 90),(R (R Z7395 u16 16) u80 80),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2516 113),Z3713,(R Z5484 u22 22)⟩,⟨(R u90 Z1552 90),(R Z2759 u22 22),(R Z4306 u84 84),Z5683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5721,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u63 Z1581 63),(R (R Z2835 u87 87) u127 127),(R Z4400 u87 87)⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R Z6270 u16 16) u40 40) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,Z1882,Z3101,Z4660⟩,⟨⟨Z997,(R (R (R Z7331 u16 16) u64 64) u80 80),Z997,Z997⟩,(R u107 Z2230 107),Z3498,(R Z5401 u84 84)⟩,⟨⟨Z1394,(R (R Z7673 u24 24) u40 40),Z1394,Z1394⟩,(R u113 Z2558 113),Z3827,(R Z5534 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5761,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1655,Z2879,Z4500⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z6794 u24 24),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,Z1973,Z3185,(R (R Z5315 u22 22) u84 84)⟩,⟨⟨Z1124,(R (R Z7354 u16 16) u80 80),Z1124,Z1124⟩,(R u112 (R u107 Z2274 107) 112),Z3601,(R Z5445 u22 22)⟩,⟨(R u12 Z1433 12),Z2639,Z3866,(R Z5555 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5792,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1731,(R Z2972 u26 26),Z4558⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R Z6877 u64 64),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,(R Z2043 u111 111),(R u112 Z3306 112),(R (R Z5338 u84 84) u87 87)⟩,⟨⟨Z1167,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1167,Z1167⟩,(R u112 (R (R Z2486 u80 80) u111 111) 112),Z3660,(R Z5466 u22 22)⟩,⟨(R Z1516 u77 77),(R u113 Z2708 113),(R (R Z4254 u22 22) u84 84),Z5659⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5833,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1833,(R u107 Z3041 107),Z4608⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R (R Z7295 u16 16) u24 24) u80 80),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2176,Z3394,(R Z5374 u84 84)⟩,⟨⟨(R u90 Z1343 90),(R Z7429 u24 24),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u113 Z2521 113),Z3733,(R Z5490 u22 22)⟩,⟨(R u90 Z1556 90),Z2775,(R Z4334 u22 22),Z5689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5729,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1599,(R (R Z2839 u87 87) u127 127),(R Z4414 u87 87)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R Z6767 u16 16) u24 24) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,Z1887,(R u63 (R u45 Z3108 45) 63),Z4678⟩,⟨⟨Z1004,(R (R (R Z7335 u16 16) u24 24) u80 80),Z1004,Z1004⟩,(R u107 Z2240 107),Z3506,(R Z5413 u84 84)⟩,⟨⟨Z1408,(R Z7783 u40 40),Z1408,Z1408⟩,(R u49 Z2588 49),Z3831,(R Z5539 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5766,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1662,Z2884,Z4514⟩,⟨⟨(R u12 Z568 12),(R Z6822 u24 24),(R u12 Z568 12),(R u12 Z568 12)⟩,(R Z1990 u110 110),(R Z3208 u110 110),(R (R Z5321 u22 22) u84 84)⟩,⟨⟨Z1131,(R (R Z7360 u16 16) u80 80),Z1131,Z1131⟩,(R u45 Z2307 45),Z3615,(R Z5450 u22 22)⟩,⟨(R u90 Z1452 90),Z2648,Z3875,(R Z5563 u87 87)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5799,(R u8 Z160 8),(R u8 Z160 8)⟩,Z1754,(R u90 Z2985 90),Z4566⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z6924 u16 16) u80 80),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,(R u112 Z2080 112),(R Z3312 u127 127),(R Z5355 u84 84)⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z7383 u16 16) u40 40) u80 80),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,(R u113 Z2508 113),Z3677,(R Z5471 u22 22)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R u113 Z2720 113),(R Z4276 u84 84),Z5664⟩⟩,⟨⟨⟨(R u8 Z260 8),Z5847,(R u8 Z260 8),(R u8 Z260 8)⟩,(R Z1858 u40 40),Z3067,Z4612⟩,⟨⟨(R u90 Z927 90),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u90 Z927 90),(R u90 Z927 90)⟩,(R Z2202 u110 110),Z3432,(R Z5382 u84 84)⟩,⟨⟨(R u90 Z1349 90),(R Z7503 u24 24),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u49 Z2527 49),Z3767,(R Z5503 u22 22)⟩,⟨Z1560,Z2781,(R Z4346 u22 22),Z5702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5741,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1620 u87 87) u127 127),(R (R (R Z2864 u24 24) u40 40) u64 64),Z4474⟩,⟨⟨(R Z455 u77 77),(R (R Z6772 u16 16) u80 80),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u45 Z1904 45),(R u109 Z3139 109),Z4688⟩,⟨⟨(R Z1065 u22 22),(R (R (R Z7339 u16 16) u24 24) u80 80),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u43 Z2245 43),Z3555,(R (R Z5422 u22 22) u87 87)⟩,⟨⟨Z1418,(R (R Z7842 u40 40) u64 64),Z1418,Z1418⟩,(R u113 Z2604 113),Z3854,(R Z5544 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5772,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1675 u80 80),(R u49 Z2902 49),Z4528⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6841,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,(R (R Z2017 u40 40) u47 47),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z5328 u84 84) u87 87)⟩,⟨⟨Z1140,(R (R (R Z7364 u16 16) u40 40) u80 80),Z1140,Z1140⟩,(R u45 Z2334 45),Z3620,(R Z5455 u22 22)⟩,⟨Z1468,(R Z2677 u84 84),Z3880,(R Z5570 u87 87)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5812,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1781,Z2993,Z4578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7060 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u112 Z2092 112),Z3328,(R Z5361 u84 84)⟩,⟨⟨(R Z1279 u26 26),(R (R (R (R Z7387 u16 16) u40 40) u64 64) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u113 Z2512 113),Z3688,(R Z5478 u22 22)⟩,⟨(R u90 Z1546 90),Z2746,(R Z4290 u84 84),Z5676⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5858,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1869,(R Z3078 u64 64),Z4626⟩,⟨⟨Z960,(R (R (R Z7314 u16 16) u40 40) u80 80),Z960,Z960⟩,(R u43 Z2214 43),Z3437,(R Z5388 u84 84)⟩,⟨⟨Z1360,(R Z7570 u24 24),Z1360,Z1360⟩,(R u113 Z2549 113),Z3800,(R Z5523 u87 87)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R u63 Z2789 63),(R Z4362 u22 22),Z5709⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15636 ok15636)
