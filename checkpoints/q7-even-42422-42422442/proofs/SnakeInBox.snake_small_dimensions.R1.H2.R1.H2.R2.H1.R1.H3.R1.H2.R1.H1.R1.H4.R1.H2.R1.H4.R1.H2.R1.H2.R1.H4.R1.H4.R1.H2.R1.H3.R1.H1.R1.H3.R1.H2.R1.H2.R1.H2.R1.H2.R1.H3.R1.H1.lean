import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s29416 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 1279038238836817932) (lf 7527172385566955733016) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 950367284923760682) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 1153049058962374692) (lf 942187) (lf 942187))) (node (node (lf 79791760605869320014209028) (lf 3473791) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1324114368157466630) (lf 864777994169024542) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 8781587002582412951560) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1044949475108126800) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 13826023502) (lf 10671480971) (lf 10671480971)) (node (lf 16040419471) (lf 7600869300864496861228) (lf 16040419471) (lf 16040419471)) (node (lf 123709085556881) (lf 1153011674090078222) (lf 123709085556881) (lf 123709085556881)) (lf 1103514964915290292)) (node (node (lf 83418980840614172431630340) (lf 105562780467216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577454265) (lf 7822320312737077985344) (lf 16577454265) (lf 16577454265)) (node (lf 15101272265) (lf 882798996190953514) (lf 15101272265) (lf 15101272265)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 105014032031887) (lf 1144001175226662940) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 17181696184) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 9002803834970951778346) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885804043) (lf 878307490654584856) (lf 2885804043) (lf 2885804043)) (node (lf 1342130966025822242) (lf 105563719991326) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 8707854109071898132620) (lf 747685508469276684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 1153051262549065832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44533509398537) (lf 1144019866924613667) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477609) (lf 8265060173910305767468) (lf 4362477609) (lf 4362477609)) (node (lf 102762974726248130400632900) (lf 6272631656766815633428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523833459)) (node (node (lf 1237015) (lf 7600977371862391160848) (lf 1237015) (lf 1237015)) (node (lf 1482925) (lf 8265069196502723313736) (lf 1482925) (lf 1482925)) (node (lf 1827019) (lf 140749435043890) (lf 1827019) (lf 1827019)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 864779649745617040) (lf 12080021532) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128106595147973) (lf 8707529810309797806088) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1044936280431722544) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 13087522846) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 9371846796239801221150) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297806) (lf 8707610877302113878028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 114908697043081) (lf 711647907975233552) (lf 114908697043081) (lf 114908697043081)) (node (lf 1089970077883973778) (lf 7600923348458071916596) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974919) (lf 1062950677062189076) (lf 974919) (lf 974919)) (lf 1941725)) (node (node (lf 1261021641035644936) (lf 86871619387416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 21475369022) (lf 140751649538068) (lf 21475369022) (lf 21475369022)) (node (lf 15101305037) (lf 1099005863165591656) (lf 15101305037) (lf 15101305037)) (lf 3178789))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 918844280247222300) (lf 55528894308389) (lf 55528894308389)) (node (lf 8560262142083443769480) (lf 8560036922513145774088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 1153051258790969392) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401546) (lf 12080144436) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15906218125) (lf 13825065000) (lf 15906218125) (lf 15906218125)) (node (lf 44535388905489) (lf 8707800028486463782924) (lf 44535388905489) (lf 44535388905489)) (lf 7852679219)) (node (node (lf 10134659219) (lf 9371657637358869921808) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573461) (lf 112163608428616) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 792723705108496420) (lf 2023575) (lf 2023575)) (lf 141304358772929)) (node (node (lf 119309428007061) (lf 9371720692151699734552) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197695665) (lf 950352990869733412) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348696) (lf 9002776810074652622884) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244337)))) (node (node (node (node (lf 155655) (lf 3342661) (lf 155655) (lf 155655)) (node (lf 10478164980977407000588) (lf 9371846792941266337816) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 1071972721200316458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 828759099599880230) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432581) (lf 734173610343907344) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786663461) (lf 94568603549726) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114897932) (lf 1153051256106614792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 1099008063799459948) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 17046683683) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731369638) (lf 109962706092076) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1008921229322190992) (lf 1153035863346249742) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114783987)) (node (node (lf 117108257235091) (lf 116557896908816) (lf 117108257235091) (lf 117108257235091)) (node (lf 855785096216887446) (lf 7822338327135587500096) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 761931) (lf 1071950180540858410) (lf 761931) (lf 761931)) (lf 3293453))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 8191210140627843072142) (lf 109955994943516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120453701) (lf 140753059438696) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 140749837778986) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 1597468) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644900102929465414) (lf 882793497290637324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906676909)) (node (node (lf 10035389090457605734408) (lf 1144024267454660680) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460909) (lf 8265096202707324796972) (lf 12953460909) (lf 12953460909)) (node (lf 134704738771093) (lf 1153011674492731412) (lf 134704738771093) (lf 134704738771093)) (lf 2056427)) (node (node (lf 2080563219) (lf 83565568294936) (lf 2080563219) (lf 2080563219)) (node (lf 1581247) (lf 950352988990685192) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 129754721419372) (lf 1728667) (lf 1728667)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 8265006124671624741008) (lf 13422362652) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128106595147913) (lf 792721504474628104) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 8707746005082144538672) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098442) (lf 1008913529518686238) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739125925) (lf 8265096195010743402526) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 1153014972490792972) (lf 44535523156041) (lf 44535523156041)) (lf 7449976881)) (node (node (lf 97317584773257) (lf 900799095143366672) (lf 97317584773257) (lf 97317584773257)) (node (lf 64324987412501) (lf 7527172400960118521908) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777875) (lf 8707745989688981749780) (lf 1777875) (lf 1777875)) (lf 14093884496544902398014)) (node (node (lf 1261056275853262856) (lf 9371657641756916432920) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12953575609) (lf 122606687879206) (lf 12953575609) (lf 12953575609)) (node (lf 1810637) (lf 140753327358060) (lf 1810637) (lf 1810637)) (lf 3326245))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88255274414891845003001860) (lf 1144024264971190300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7181279307) (lf 8560081958509419560968) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 1098979476094484530) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 1008905279020367907) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669903) (lf 900825483422728232) (lf 11879669903) (lf 11879669903)) (node (lf 6510223433) (lf 9003074034455920082956) (lf 6510223433) (lf 6510223433)) (lf 16846315699)) (node (node (lf 12013756563) (lf 954842291477217296) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 139651399532616) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973385289) (lf 1044925284241702948) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 6789122479188201341064) (lf 109961363914776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1630403) (lf 116010826104868) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 8707655926492527198244) (lf 141302345441489) (lf 141302345441489)) (lf 3277107)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 810734797835190300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 116010826203184) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 140749837746214) (lf 1990887) (lf 1990887))) (node (node (lf 684626317392527492) (lf 878307490117713936) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128487) (lf 8264916051025648255006) (lf 57727649128487) (lf 57727649128487)) (node (lf 130306155323589) (lf 720657313635139596) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1153035866970128452) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 900827140743299136) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176328683662) (lf 123156845821996) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 679955) (lf 738678309751390228) (lf 679955) (lf 679955)) (lf 2023655)) (node (node (lf 117110136316053) (lf 7527136352371890192400) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974287171734) (lf 8265069192104676802624) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1007691) (lf 101166882226224) (lf 1007691) (lf 1007691)) (lf 3408145))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 123705863954585) (lf 123151745089564) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729259970569) (lf 720652915320127496) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1153051258388316202) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 112161125400604) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 7527136360068471586846) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 1071944681640542220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735147)) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1153014973027663892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056437)) (node (node (lf 10268893319) (lf 900803493189877784) (lf 10268893319) (lf 10268893319)) (node (lf 17114341567) (lf 140752454746120) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 1044942876427747396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 15033171996) (lf 352291) (lf 352291)) (node (lf 128106595131529) (lf 140748226887688) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 8781587024572645507120) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 105564055535656) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686309) (lf 864790088797028392) (lf 11879686309) (lf 11879686309)) (node (lf 53331750412361) (lf 8707664920497642422284) (lf 53331750412361) (lf 53331750412361)) (lf 7315726417)) (node (node (lf 6493974569610265067656) (lf 1143993478645252112) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1387172460461588500) (lf 9371864822732938641460) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777815) (lf 9003056024455457079316) (lf 1777815) (lf 1777815)) (lf 141304358985967)) (node (node (lf 88520954929289) (lf 900803493189976088) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691323553) (lf 116012436684880) (lf 106115691323553) (lf 106115691323553)) (node (lf 778271) (lf 6494001601647080685604) (lf 778271) (lf 778271)) (lf 3260711))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 22541666230281) (lf 22541666230281)) (node (lf 1026919682631049378) (lf 954876376337989660) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758980235) (lf 1153019370268934152) (lf 13758980235) (lf 13758980235)) (node (lf 7047028777) (lf 1153035865762168882) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956875) (lf 13087801408) (lf 9731956875) (lf 9731956875)) (node (lf 16040468647) (lf 1008911876090232872) (lf 16040468647) (lf 16040468647)) (node (lf 114912858317001) (lf 1153002877996924942) (lf 114912858317001) (lf 114912858317001)) (lf 7852564565)) (node (node (lf 29139004465171) (lf 94567664025616) (lf 29139004465171) (lf 29139004465171)) (node (lf 16443154581) (lf 139651667968076) (lf 16443154581) (lf 16443154581)) (node (lf 794713) (lf 140748495519780) (lf 794713) (lf 794713)) (lf 3318163)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 140751649669156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005191888) (lf 1153019372147982372) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 88521357615247) (lf 918821190502694940) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 140751649783858) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 1153051258119880742) (lf 1925315) (lf 1925315))) (node (node (lf 900803498022609030) (lf 107212584484888) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112224777) (lf 7379508364282998194206) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629901) (lf 8707529812508821061644) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 1153051260938453072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 954868685058244672) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 7822320301741961707564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 1062937482922655764) (lf 1728659) (lf 1728659)) (lf 1693418338862825560)) (node (node (lf 954862087250813074) (lf 7527172381168909221904) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 9371954901322555981888) (lf 12953526425) (lf 12953526425)) (node (lf 1810643) (lf 1098975076840013872) (lf 1810643) (lf 1810643)) (lf 3277077))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 864785690750451740) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527523827993837576) (lf 720654014831771656) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906709733) (lf 8707664940288851722288) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 123158389325852) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964965) (lf 9371810767442782191646) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 6493992581253686394892) (lf 131405532717199) (lf 131405532717199)) (lf 16040943823)) (node (node (lf 114909770817679) (lf 7600743184681767469072) (lf 114909770817679) (lf 114909770817679)) (node (lf 11289920812058490978322) (lf 123157382692916) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002017000365523092) (lf 1153018271562596372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105581)) (node (node (lf 10671546503) (lf 1008889885857382424) (lf 10671546503) (lf 10671546503)) (node (lf 17114325151) (lf 950352989393338382) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1062963872007028816) (lf 6241820749) (lf 6241820749)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 927847081589604380) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769540) (lf 8560027915313891016712) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 9003056039848619868208) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 1008900885470511148) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 1008905279020367912) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412305) (lf 1098979473544347660) (lf 53331750412305) (lf 53331750412305)) (lf 1657385143260479568)) (node (node (lf 7674638256168252833928) (lf 7379409277394614468624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170917) (lf 113262583201856) (lf 12148170917) (lf 12148170917)) (node (lf 1827015) (lf 1153052356423565332) (lf 1827015) (lf 1827015)) (lf 9445881518900173848766)) (node (node (lf 101715631349909) (lf 6641602569237720039448) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953460897) (lf 129757338665068) (lf 12953460897) (lf 12953460897)) (node (lf 1826975) (lf 1153012775078117412) (lf 1826975) (lf 1826975)) (lf 3260715))) (node (node (node (lf 79790579942186610048679940) (lf 3416479) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1324080283297005574) (lf 1144030862041055260) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1679437) (lf 140749837500424) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1044942878038360132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431687) (lf 13423370312) (lf 113809185431687) (lf 113809185431687)) (node (lf 11476983951) (lf 1144024264971190312) (lf 11476983951) (lf 11476983951)) (node (lf 114912858284177) (lf 101165808336910) (lf 114912858284177) (lf 114912858284177)) (lf 16443662517)) (node (node (lf 46731190542357) (lf 7084360451406527102992) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416606359) (lf 139652204838996) (lf 12416606359) (lf 12416606359)) (node (lf 729113) (lf 140748629737510) (lf 729113) (lf 729113)) (lf 3514795)) (node (node (lf 1946378251) (lf 7600923333064909127704) (lf 1946378251) (lf 1946378251)) (node (lf 125907840344261) (lf 140752454991910) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 140749837729828) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3506497))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 10478164980977407000588) (lf 7600959361861928157208) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 950373881993625642) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (node (lf 1368199) (lf 1008893184392364062) (lf 1368199) (lf 1368199)) (node (lf 100344237589254090412032012) (lf 9002947931467330224136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742763) (lf 1062963873617641552) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 14228676692) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040386703) (lf 8264952087519248678956) (lf 16040386703) (lf 16040386703)) (node (lf 123709085524113) (lf 1153018271159943182) (lf 123709085524113) (lf 123709085524113)) (lf 2023543)) (node (node (lf 83418980840616371454885892) (lf 109960827043856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416508055) (lf 8265042170506912530496) (lf 12416508055) (lf 12416508055)) (node (lf 15101272217) (lf 936842191719497770) (lf 15101272217) (lf 15101272217)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 8191075032088930599054) (lf 98959536488476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503777927) (lf 140752455188542) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 1153018273038991402) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 107212987154460) (lf 9597722763) (lf 9597722763)) (node (lf 10994736873683535806474) (lf 109961766567966) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 765699906978791436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 1153052362060709992) (lf 15906726093) (lf 15906726093))) (node (node (lf 10035244958226898321416) (lf 1144019869408149568) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288670225) (lf 9371864818334892130348) (lf 3288670225) (lf 3288670225)) (node (lf 102762089264516544363790356) (lf 6493992585651732906004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523833451)) (node (node (lf 1677910035) (lf 8265060158517142978576) (lf 1677910035) (lf 1677910035)) (node (lf 12886376620) (lf 8265069198701746569292) (lf 12886376620) (lf 12886376620)) (node (lf 2056415) (lf 107764488863812) (lf 2056415) (lf 2056415)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1008894837821472912) (lf 864790088797028380) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 110514274869385) (lf 1153002877594271752) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1062950678941237296) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 8265060166213724373022) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125265038) (lf 6494019602851450667020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758)) (node (node (lf 97317584773261) (lf 79167521783824) (lf 97317584773261) (lf 97317584773261)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 1098979474081218580) (lf 581655) (lf 581655)) (lf 1153058959936815324)) (node (node (lf 10330573011789929414664) (lf 7084261376612771282968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 140752454844436) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843421) (lf 140753058922600) (lf 1843421) (lf 1843421)) (lf 3227941))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 927851479636181020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 1153012773199069192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 1153052358302613552) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 13087703092) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510223437) (lf 1153035863212032012) (lf 6510223437) (lf 6510223437)) (lf 16577896691)) (node (node (lf 10403094675) (lf 810727101253877776) (lf 10403094675) (lf 10403094675)) (node (lf 12416622757) (lf 113263120072776) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002143725928598) (lf 101166076919844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17248821441)) (node (node (lf 101715631349897) (lf 98966247473176) (lf 101715631349897) (lf 101715631349897)) (node (lf 9445602264933327044768) (lf 950356289404665892) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457348688) (lf 1153014974101405732) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162419)))) (node (node (node (node (lf 155659) (lf 3375433) (lf 155659) (lf 155659)) (node (lf 1279072873654419468) (lf 8265060162915189489688) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412634141899923931268) (lf 1098994318964588586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 8560081975002093977638) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499205) (lf 10939924496) (lf 110510650499205) (lf 110510650499205)) (node (lf 22542605918217) (lf 7379472335485979164702) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 1153055654153191432) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 140753327554668) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892837519) (lf 17046986878) (lf 13892837519) (lf 13892837519)) (node (lf 1071953479747289230) (lf 112161729380396) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1008921229322158224) (lf 1153049057485979662) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023667)) (node (node (lf 117110136283283) (lf 123154966773776) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974287270054) (lf 8265060184905422045248) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1007709) (lf 1098971778305130538) (lf 1007709) (lf 1007709)) (lf 3326221))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 112155286634524) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 140753327874156) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 1153035865225297962) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 105564055535644) (lf 10403045515) (lf 10403045515)) (node (lf 129204227498123) (lf 123155906297886) (lf 129204227498123) (lf 129204227498123)) (node (lf 100948774286038799349235726) (lf 936836692819181580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906480301)) (node (node (lf 79724190736521) (lf 1008922871206674467) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 9371900847131911159852) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 1153012774004375572) (lf 121510330671253) (lf 121510330671253)) (lf 17114816755)) (node (node (lf 2080563207) (lf 810731499300290584) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 950373879711924232) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 134152767930484) (lf 2056395) (lf 2056395)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453030032) (lf 13690830876) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 128107132035269) (lf 101165808287752) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1153029268558086192) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 1144021518340046878) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234445) (lf 9371954882630858309662) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 828759097855049740) (lf 53331750412365) (lf 53331750412365)) (lf 7449944145)) (node (node (lf 114909770817673) (lf 918813493921284112) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987297813) (lf 7822320306140008218676) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 1153029266679037972) (lf 1827033) (lf 1827033)) (lf 14093884496544365527102)) (node (node (lf 1261056275853246472) (lf 810731499300388888) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953575601) (lf 116009886548010) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 1099009161700474990) (lf 794719) (lf 794719)) (lf 3162407))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 927853678659469340) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5167996939) (lf 1153018270757289992) (lf 5167996939) (lf 5167996939)) (node (lf 860263) (lf 140749837844530) (lf 860263) (lf 860263))) (node (node (lf 43432789794827) (lf 1008905279020490804) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040468651) (lf 918839882200645672) (lf 16040468651) (lf 16040468651)) (node (lf 53331750363153) (lf 1153051256375050252) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138)) (node (node (lf 7748434236364146507923) (lf 1008885487810969616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 113263388508236) (lf 134702591025301) (lf 134702591025301)) (node (lf 729173) (lf 1062939682751217700) (lf 729173) (lf 729173)) (lf 3219847)) (node (node (lf 7969714099905612644488) (lf 112160387203096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1663171) (lf 950373881590972452) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 9002803831672416895012) (lf 123709622460577) (lf 123709622460577)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 10603446300) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 140752455073840) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 8560226090190170095654) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 1008895936393117712) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 9371720695450234617886) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 6051198665889813790732) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 9003074065242245660740) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 918839888039215168) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450033) (lf 139649520484396) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 765699907515662356) (lf 1745107) (lf 1745107)) (lf 1693418338862825560)) (node (node (lf 117110136283269) (lf 7600923328666862616592) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989973884518550) (lf 9371873836529263165504) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 614427) (lf 1044931881311469616) (lf 614427) (lf 614427)) (lf 3457297))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 106113677910161) (lf 139646432772124) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 7674476113383164837896) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1153052357899960362) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 116559171977244) (lf 13624500363) (lf 13624500363)) (node (lf 26941055131661) (lf 7600923336363444011038) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967751) (lf 1098966279404814348) (lf 131405666967751) (lf 131405666967751)) (lf 8523735119)) (node (node (lf 88520417992841) (lf 7084234350616960499728) (lf 88520417992841) (lf 88520417992841)) (node (lf 1378130076700524562) (lf 112162266251316) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 8117540287063797563540) (lf 828759098391920660) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056429)) (node (node (lf 1253527) (lf 918817891967795224) (lf 1253527) (lf 1253527)) (node (lf 140200686117023) (lf 950352989259120652) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 1062957274937262148) (lf 6510321749) (lf 6510321749)) (lf 3522845))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 17046683676) (lf 417827) (lf 417827)) (node (lf 128107668971721) (lf 6125057697579801018376) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274535) (lf 1153035865627951152) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 107215269134376) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 900818886352863272) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 1153019370537369612) (lf 5436465225) (lf 5436465225)) (lf 7315726385)) (node (node (lf 7674566190327676371080) (lf 6346391609265000529936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622771) (lf 9371954894725486215220) (lf 12416622771) (lf 12416622771)) (node (lf 1728711) (lf 1153049057888632852) (lf 1728711) (lf 1728711)) (lf 9445881521099734106334)) (node (node (lf 101715631349911) (lf 954846689523728408) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953526449) (lf 127557510103144) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 828753601907441700) (lf 1843423) (lf 1843423)) (lf 3162411))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 1008919572671741980) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772278987) (lf 936849886690279432) (lf 15772278987) (lf 15772278987)) (node (lf 7047028777) (lf 1153049059901898802) (lf 7047028777) (lf 7047028777))) (node (node (lf 113809185431691) (lf 13422362659) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819243151) (lf 1144019866924613672) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573325) (lf 738678309348737038) (lf 123709085573325) (lf 123709085573325)) (lf 7852433461)) (node (node (lf 46731190509587) (lf 7379472327789397770256) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 116562057658446) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 765703206855852070) (lf 6510288921) (lf 6510288921)) (lf 3326211)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 140752454975524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 1044936279626416164) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 105014166282395) (lf 927828389891653660) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 140752455090226) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 1153055656166457382) (lf 1925283) (lf 1925283))) (node (node (lf 900803498022609028) (lf 10939990040) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 57727649128457) (lf 7600869293167915466782) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132676) (lf 9002677717688710758412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 1153052360450097232) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 954870336271843392) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 8265042159511796252716) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1071944682177413140) (lf 1744981) (lf 1744981)) (lf 206716105719896)) (node (node (lf 7822230218758660702340) (lf 7822320286348798918672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565532881048) (lf 7600977402648716738632) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810635) (lf 140749300826160) (lf 1810635) (lf 1810635)) (lf 3293461))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 123705863905425) (lf 918828887084204060) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527527676485877768) (lf 7674485120582419595272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1153019372953288752) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 139648916504604) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 7527172388865490616350) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 828752500785184780) (lf 131405532684431) (lf 131405532684431)) (lf 140203773452495)) (node (node (lf 114910844559503) (lf 7822104113566684741648) (lf 114910844559503) (lf 114910844559503)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (node (lf 729159) (lf 828760197903564820) (lf 729159) (lf 729159)) (lf 2105565)) (node (node (lf 1302679) (lf 1143997876691763224) (lf 1302679) (lf 1302679)) (node (lf 17114325151) (lf 950349691261059092) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 140751448309840) (lf 6241820701) (lf 6241820701)) (lf 3473695))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 954868679756480540) (lf 1466531) (lf 1466531)) (node (lf 7969930299079227113608) (lf 1153011673687425032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 1153049059767681072) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 1008913530458210348) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185293) (lf 12885426216) (lf 11611185293) (lf 11611185293)) (node (lf 5436465169) (lf 140749837533196) (lf 5436465169) (lf 5436465169)) (lf 1657385143260282928)) (node (node (lf 1204243) (lf 7526983229984559317008) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 116561118134336) (lf 12148170901) (lf 12148170901)) (node (lf 1826967) (lf 1153055654958497812) (lf 1826967) (lf 1826967)) (lf 9408965512754617893054)) (node (node (lf 119307817394325) (lf 94568200896536) (lf 119307817394325) (lf 119307817394325)) (node (lf 17248559281) (lf 134155385176180) (lf 17248559281) (lf 17248559281)) (node (lf 1843297) (lf 6494019616045590200356) (lf 1843297) (lf 1843297)) (lf 3309867))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1324114368224616482) (lf 1144037459110920220) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 1062957276547874884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671497359) (lf 13691543628) (lf 10671497359) (lf 10671497359)) (node (lf 16040419495) (lf 954875276826345512) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573265) (lf 936836692953399310) (lf 123709085573265) (lf 123709085573265)) (lf 16443547861)) (node (node (lf 46732801155093) (lf 7600869285471334072336) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405107) (lf 139653010145376) (lf 16577405107) (lf 16577405107)) (node (lf 15101272277) (lf 792727003643379754) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 10671579283) (lf 7822284261949826400280) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 950356289807319082) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 1153025969217847332) (lf 843877) (lf 843877)) (lf 3522881))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 1279072873654468628) (lf 7822320290746845429784) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377182341) (lf 1044951123436044330) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 1153051257985663012) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 1892519) (lf 1144001175226744862) (lf 1892519) (lf 1892519)) (node (lf 100344827885064449117683724) (lf 1153035862943596552) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960491) (lf 1062977067757174888) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 16040583311) (lf 9371756731943835041836) (lf 16040583311) (lf 16040583311)) (node (lf 1008921229322191048) (lf 1153019370671587342) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 974963)) (node (node (lf 83418980840616371656237060) (lf 112159850332176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577405095) (lf 9371846814931498893376) (lf 16577405095) (lf 16577405095)) (node (lf 14564270233) (lf 1044928582776586282) (lf 14564270233) (lf 14564270233)) (lf 3195149))) (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 8191210140627843104918) (lf 327708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 140752455237700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1153019372550635562) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 13086556188) (lf 10403029131) (lf 10403029131)) (node (lf 1342130965958639626) (lf 112160789856286) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8707854109071898083468) (lf 792721504743063564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 1153052362329145452) (lf 15906726061) (lf 15906726061))) (node (node (lf 10035389090457605750796) (lf 1144019866924638272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 8265069181109560524844) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 828752501322055700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089211)) (node (node (lf 2080579607) (lf 8265069165716397735952) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 9371954912317672259668) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 114361558630480) (lf 1728715) (lf 1728715)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1008911880453079192) (lf 1144013269854748700) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035271) (lf 738678308946083848) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1098979475960266800) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 878307491057238046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686315) (lf 8265069173412979130398) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092016033906830) (lf 828755799320117260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449976937)) (node (node (lf 114909770817677) (lf 9663905808) (lf 114909770817677) (lf 114909770817677)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 140749837598740) (lf 974871) (lf 974871)) (lf 2089087)) (node (node (lf 1261056275853262868) (lf 7379409281792660979736) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 116009483894820) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 1071986464424575084) (lf 14832804045) (lf 14832804045)) (lf 3260709))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414894044227608610) (lf 954873077803057180) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 7674611221371986198536) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1153055656837546032) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401540) (lf 864790095440904244) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879669927) (lf 15033172008) (lf 11879669927) (lf 11879669927)) (node (lf 53331750395921) (lf 8707908114877520871436) (lf 53331750395921) (lf 53331750395921)) (lf 16443662515)) (node (node (lf 12013707411) (lf 9664004112) (lf 12013707411) (lf 12013707411)) (node (lf 12416622741) (lf 116561655005256) (lf 12416622741) (lf 12416622741)) (node (lf 1777753) (lf 882795697656070180) (lf 1777753) (lf 1777753)) (lf 141304291655872)) (node (node (lf 119309428072601) (lf 9371756720948718764056) (lf 119309428072601) (lf 119309428072601)) (node (lf 565315) (lf 1004399484933111844) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 828759099465662500) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195187)))) (node (node (node (node (lf 548883) (lf 3408201) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 86864103194652) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 140751649718314) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 1153018272770555942) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370117) (lf 13087408144) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241189) (lf 7527046288075924013086) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713566560397) (lf 720654015100207116) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 140753461772398) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600770206283894702214) (lf 17047249022) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176731369614) (lf 113261241024556) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1008921229187940496) (lf 1153051256509267982) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783975)) (node (node (lf 99516071190661) (lf 139647641436176) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974287270038) (lf 9371864829330008408128) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 761883) (lf 140748898172970) (lf 761883) (lf 761883)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 88521357598865) (lf 113254932480028) (lf 88521357598865) (lf 88521357598865)) (node (lf 57729796874309) (lf 140753461993582) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 1153049059365027882) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 107215269134364) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 139648580960286) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 1044923083876270092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1067481769849749676)) (node (node (lf 88520417992845) (lf 1008922871206674499) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460881) (lf 9371954890327439704108) (lf 12953460881) (lf 12953460881)) (node (lf 134705007206549) (lf 6494019607249497178132) (lf 134705007206549) (lf 134705007206549)) (lf 17114816747)) (node (node (lf 10268893331) (lf 10200776728) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 1004417075240370184) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 17181376672) (lf 1663131) (lf 1663131)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 13825064988) (lf 303139) (lf 303139)) (node (lf 114912455598217) (lf 936836692550746120) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 8560226095687728234544) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098436) (lf 1335336) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15906218155) (lf 11543085096) (lf 15906218155) (lf 15906218155)) (node (lf 5436465229) (lf 8707655913298387664908) (lf 5436465229) (lf 5436465229)) (lf 7449944113)) (node (node (lf 114910844559497) (lf 927820693310242832) (lf 114910844559497) (lf 114910844559497)) (node (lf 1387172460461703204) (lf 9371846808334429126708) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777863) (lf 8781587009179482718228) (lf 1777863) (lf 1777863)) (lf 14093884494345342271550)) (node (node (lf 88520954929301) (lf 10200875032) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575585) (lf 122606956314666) (lf 12953575585) (lf 12953575585)) (node (lf 778319) (lf 140753461575790) (lf 778319) (lf 778319)) (lf 3211559))) (node (node (node (lf 40134925950983) (lf 3449251) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229436549) (lf 1008918473160097820) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893214411) (lf 7674647250169005228040) (lf 13893214411) (lf 13893214411)) (node (lf 860233) (lf 1153025970157371442) (lf 860233) (lf 860233))) (node (node (lf 9961376916589078724614) (lf 1144013269854748707) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819243175) (lf 927847081589604392) (lf 12819243175) (lf 12819243175)) (node (lf 5436416017) (lf 1153052355886694412) (lf 5436416017) (lf 5436416017)) (lf 2007157)) (node (node (lf 1220629) (lf 1143993478645350416) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 116561923440716) (lf 12148056213) (lf 12148056213)) (node (lf 5973385241) (lf 1071946882005975076) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 7969822190145161576596) (lf 113259898847256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1613893) (lf 1004417077119418404) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 1153018272636338212) (lf 141302345441441) (lf 141302345441441)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777367054) (lf 864777994168942620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 116010826219570) (lf 6912811079) (lf 6912811079)) (node (lf 1892515) (lf 1153035864956862502) (lf 1892515) (lf 1892515))) (node (node (lf 900799099506311300) (lf 1144003925214478352) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786647049) (lf 98966650126366) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 6493920523659648335884) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 1153051260133146692) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 927847087293972544) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605737) (lf 7527172396562072010796) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 101165808386068) (lf 1728707) (lf 1728707)) (lf 206716105818216)) (node (node (lf 810731505810817156) (lf 8265006115321614434320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953526453) (lf 8265096213702441074752) (lf 12953526453) (lf 12953526453)) (node (lf 1007643) (lf 1062946279820984368) (lf 1007643) (lf 1007643)) (lf 3522833))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 123705863954577) (lf 810742494416699420) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 8707493781512778776584) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564517) (lf 1153055656434892842) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 116561319460892) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 7822284265248361283614) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967695) (lf 140748226920460) (lf 131405666967695) (lf 131405666967695)) (lf 140203773485263)) (node (node (lf 97316511015049) (lf 7379382255796850196496) (lf 97316511015049) (lf 97316511015049)) (node (lf 1378164161628233762) (lf 113261777895476) (lf 1378164161628233762) (lf 1378164161628233762)) (node (lf 9003002018649834406036) (lf 8707655917696434176020) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248985325)) (node (node (lf 10671546515) (lf 927825091356753944) (lf 10671546515) (lf 10671546515)) (node (lf 1564831) (lf 140751649472524) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 140750643003460) (lf 6510321741) (lf 6510321741)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 900825483422728220) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 6493992579054663139336) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 8707908134668730171440) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 11543085091) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686285) (lf 918833285130780712) (lf 11879686285) (lf 11879686285)) (node (lf 44535523123217) (lf 1044936278015803404) (lf 44535523123217) (lf 44535523123217)) (lf 7315529777)) (node (node (lf 7674638247921714299016) (lf 86871082516496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101716973740197) (lf 109964048269376) (lf 101716973740197) (lf 101716973740197)) (node (lf 2023635) (lf 9003074038853966594068) (lf 2023635) (lf 2023635)) (lf 9445881521099733975230)) (node (node (lf 101715094462601) (lf 1008889885857480728) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526433) (lf 127558315409512) (lf 12953526433) (lf 12953526433)) (node (lf 1827023) (lf 7674593222366639472676) (lf 1827023) (lf 1827023)) (lf 3195179))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 1026919682161262724) (lf 1144027563506122780) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893197963) (lf 1044936277747367944) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 1153051258925187122) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 13423108168) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583345) (lf 918844280247222312) (lf 16040583345) (lf 16040583345)) (node (lf 114912858316945) (lf 765699907113009166) (lf 114912858316945) (lf 114912858316945)) (lf 13724904574675183108148)) (node (node (lf 15944596496389) (lf 9371720687753653223440) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819308723) (lf 123159127523406) (lf 12819308723) (lf 12819308723)) (node (lf 729161) (lf 101166211137574) (lf 729161) (lf 729161)) (lf 3350935)) (node (node (lf 1269787) (lf 7379562404179991855128) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 950352991003951142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191840) (lf 1062950678135930916) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 105014166282383) (lf 954849988058529820) (lf 105014166282383) (lf 105014166282383)) (node (lf 13490512007) (lf 134154580066420) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 828759099868315690) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 13087473688) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 8264952079822667284510) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1153002877862707212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742797) (lf 1153055658985029712) (lf 7315742797) (lf 7315742797))) (node (node (lf 44531361882121) (lf 1008911880586788928) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 7600977387255553949740) (lf 3288702993) (lf 3288702993)) (node (lf 51132995510293) (lf 1098966279941685268) (lf 51132995510293) (lf 51132995510293)) (lf 206715971502168)) (node (node (lf 954862087049461892) (lf 8265042144118633463824) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581237) (lf 7822338331533634011208) (lf 1581237) (lf 1581237)) (node (lf 2056413) (lf 101167016443954) (lf 2056413) (lf 2056413)) (lf 3375385))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454617) (lf 1008900880973791260) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485861384) (lf 1152999579059339272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 882806693846089776) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957921293) (lf 139651063988252) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 7600959365160463040542) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8707601870102859120652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718439)) (node (node (lf 88520417976457) (lf 8264825971336519286800) (lf 88520417976457) (lf 88520417976457)) (node (lf 16308936883) (lf 7379562419573154644020) (lf 16308936883) (lf 16308936883)) (node (lf 974937) (lf 1153019371074240532) (lf 974937) (lf 974937)) (lf 2007277)) (node (node (lf 1237127) (lf 711652306692849688) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 1004392886789505044) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1062977066146562152) (lf 6241755165) (lf 6241755165)) (lf 3490079))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 1351717) (lf 1008911876090232860) (lf 1351717) (lf 1351717)) (node (lf 8560226109437932765320) (lf 6494001586253917896712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 8781713125362212110384) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 12080021539) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218149) (lf 13422362664) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395977) (lf 8707745985290935238668) (lf 53331750395977) (lf 53331750395977)) (lf 1657385142991847472)) (node (node (lf 3422724115) (lf 7600770206279531741200) (lf 3422724115) (lf 3422724115)) (node (lf 16443154611) (lf 123158187999296) (lf 16443154611) (lf 16443154611)) (node (lf 2023623) (lf 747687708834709540) (lf 2023623) (lf 2023623)) (lf 17249067233)) (node (node (lf 101715094446217) (lf 7822194189957278826520) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559265) (lf 17181597856) (lf 17248559265) (lf 17248559265)) (node (lf 12986944728738600517712) (lf 828755800930730020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801))) (node (node (node (lf 79791760605869319544422404) (lf 3383707) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 810734797835272222) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 8560226073697495678984) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638249672) (lf 1098986073566904388) (lf 15638249672) (lf 15638249672))) (node (node (lf 113810124972175) (lf 13691805772) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819193999) (lf 98967589650476) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556937) (lf 1044923084010487822) (lf 123709085556937) (lf 123709085556937)) (lf 16443547829)) (node (node (lf 46731190509573) (lf 8264952072126085890064) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819308711) (lf 7527172407557188288576) (lf 12819308711) (lf 12819308711)) (node (lf 14564368585) (lf 801734202898137130) (lf 14564368585) (lf 14564368585)) (lf 3178761)) (node (node (lf 10671579275) (lf 8265006119719660945432) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 950357389318963242) (lf 125908377215173) (lf 125908377215173)) (node (lf 942181) (lf 8560226089090658467876) (lf 942181) (lf 942181)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 1279072873654468620) (lf 8265042148516679974936) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172896167502018) (lf 1062965521945559082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 1153055656032239652) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 107212047613968) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515783) (lf 6641602572536254922782) (lf 15503515783) (lf 15503515783)) (node (lf 100344827939109294114947084) (lf 9003074032256896827400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 140753059119208) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 15033983072) (lf 113810124955783) (lf 113810124955783)) (node (lf 855780697633505422) (lf 105564659515436) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 941365585509941392) (lf 140749837549582) (lf 941365585509941392) (lf 941365585509941392)) (lf 1040503)) (node (node (lf 99516071190675) (lf 113259361976336) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819259559) (lf 7600977398250670227520) (lf 12819259559) (lf 12819259559)) (node (lf 1008925627771322520) (lf 1062942981286101034) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3244301))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104910) (lf 105557411561500) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 1098994321514725456) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 1062950678538584106) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 1335324) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 113260301500446) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 101165808320524) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1153055660864077932) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035389090457605750792) (lf 1144021520621748288) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 9371873825534146887724) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307415701) (lf 8707601874500905631764) (lf 119311307415701) (lf 119311307415701)) (lf 2056435)) (node (node (lf 1677910023) (lf 711652306021744664) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956063) (lf 122606285029384) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 127555698163816) (lf 2056403) (lf 2056403)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 1008911880453079184) (lf 12885426204) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614601) (lf 765699906710355976) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 140749837828144) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 1008895937332641822) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234469) (lf 9371873817837565493278) (lf 11611234469) (lf 11611234469)) (node (lf 1712209) (lf 8707628891700623392780) (lf 1712209) (lf 1712209)) (lf 7449976913)) (node (node (lf 114910844559501) (lf 864770297587531792) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412517) (lf 9371810779537410097204) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038938879508502) (lf 1153025968144105492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14093884496544902529118)) (node (node (lf 10330573011789929414664) (lf 7600770210677578252312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 21475369008) (lf 122606553661476) (lf 21475369008) (lf 21475369008)) (node (lf 1810645) (lf 1099008062188847212) (lf 1810645) (lf 1810645)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 1008916274136809500) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 7674638242969750470664) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 1062950679075455026) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 878307492533633076) (lf 1171471) (lf 1171471)) (node (lf 12819243179) (lf 17046683688) (lf 12819243179) (lf 12819243179)) (node (lf 5436448785) (lf 1153049057351761932) (lf 5436448785) (lf 5436448785)) (lf 16577880243)) (node (node (lf 12013723795) (lf 927820693310341136) (lf 12013723795) (lf 12013723795)) (node (lf 16443187381) (lf 123158724870216) (lf 16443187381) (lf 16443187381)) (node (lf 6510288981) (lf 936838893184614436) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 1614019) (lf 950357388916310052) (lf 1614019) (lf 1614019)) (node (lf 141302345474209) (lf 8560081973902582349860) (lf 141302345474209) (lf 141302345474209)) (lf 3227955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 774706000279355420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 140752455024682) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 1044936279760633894) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 864780748316999696) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 7600833264370896437278) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1152999579327774732) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 140753864425588) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 900825489529700416) (lf 1187857) (lf 1187857)) (node (lf 1071961176731336846) (lf 116559775957036) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 696403) (lf 1153052356020912142) (lf 696403) (lf 696403)) (lf 2089207)) (node (node (lf 117108257235077) (lf 7379562399781945344016) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986675349635222) (lf 7822347334334842257472) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1007699) (lf 801737501433020464) (lf 1007699) (lf 1007699)) (lf 3375377))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 106113677910169) (lf 116553870016540) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 140753462091886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 9003074050948594499626) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 109964249595932) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7379562407478526738462) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 1062937482385784844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 97316511015053) (lf 684626310076760080) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995944592) (lf 105565196386356) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704470204565) (lf 8707628896098669903892) (lf 134704470204565) (lf 134704470204565)) (lf 2105595)) (node (node (lf 10671562903) (lf 864774695634042904) (lf 10671562903) (lf 10671562903)) (node (lf 12953575583) (lf 140751649439752) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 936856485370658884) (lf 2056347) (lf 2056347)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 14227767324) (lf 319523) (lf 319523)) (node (lf 128107668906181) (lf 1044923083607834632) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892455) (lf 8707800048277673082928) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 1597480) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 12080021544) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 1153018271025725452) (lf 44535523155985) (lf 44535523155985)) (lf 7449747505)) (node (node (lf 114910844690577) (lf 1008885487810871312) (lf 114910844690577) (lf 114910844690577)) (node (lf 1387172460461703188) (lf 7822338320538517733428) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023641) (lf 1153035863748902932) (lf 2023641) (lf 2023641)) (lf 115457101795695841518534718)) (node (node (lf 101715094462613) (lf 864774695634141208) (lf 101715094462613) (lf 101715094462613)) (node (lf 17248559295) (lf 122607358967856) (lf 17248559295) (lf 17248559295)) (node (lf 1040479) (lf 140753864228980) (lf 1040479) (lf 1040479)) (lf 3227943))) (node (node (node (lf 40134925950981) (lf 3473785) (lf 40134925950981) (lf 40134925950981)) (node (lf 810742502000967812) (lf 1144026463994478620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15772262603) (lf 8707664918298619166728) (lf 15772262603) (lf 15772262603)) (node (lf 860201) (lf 8707746006181656166450) (lf 860201) (lf 860201))) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879637135) (lf 954868679756480552) (lf 11879637135) (lf 11879637135)) (node (lf 6510223377) (lf 1153055654421626892) (lf 6510223377) (lf 6510223377)) (lf 7852679253)) (node (node (lf 15944596496403) (lf 6641602564839673528336) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443154597) (lf 123158993305676) (lf 16443154597) (lf 16443154597)) (node (lf 6510288969) (lf 1098968479770247204) (lf 6510288969) (lf 6510288969)) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412161093) (lf 1098994318561935396) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345375905) (lf 828760198977306660) (lf 141302345375905) (lf 141302345375905)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 88521357615255) (lf 900806791724777500) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528711) (lf 950373882530496562) (lf 4899528711) (lf 4899528711)) (node (lf 1990891) (lf 1153049059096592422) (lf 1990891) (lf 1990891))) (node (node (lf 900803497552822404) (lf 1144021517400522768) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727649128485) (lf 7084360459103108497438) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886822541) (lf 828743704692031500) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 1153049061915164752) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 954868679756480547) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 7600959372857044434988) (lf 3288703017) (lf 3288703017)) (node (lf 1990867) (lf 1044923084413141012) (lf 1990867) (lf 1990867)) (lf 206716105818200)) (node (node (lf 954846693886673028) (lf 9371810759746200797200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622745) (lf 9371900858127027437632) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 1071953479075741744) (lf 1827037) (lf 1827037)) (lf 3391763))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454623) (lf 11543085084) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 1152998479547695112) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6778560549) (lf 828760199782613040) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 123156241842204) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 8265006123018195828766) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717255) (lf 6272631652368769122316) (lf 131405532717255) (lf 131405532717255)) (lf 17114718443)) (node (node (lf 114908697059465) (lf 7526956208386795044880) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 116560312827956) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 9002803822876323872788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2105589)) (node (node (lf 1237139) (lf 954846689523630104) (lf 1237139) (lf 1237139)) (node (lf 2089151) (lf 140752454778892) (lf 2089151) (lf 2089151)) (node (lf 6510321693) (lf 1044949473497514064) (lf 6510321693) (lf 6510321693)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 918839882200645660) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 7674584199774221926408) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 8781695110963702595632) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906250925) (lf 954862082686615592) (lf 15906250925) (lf 15906250925)) (node (lf 6510223439) (lf 1062950676525318156) (lf 6510223439) (lf 6510223439)) (lf 7047094321)) (node (node (lf 7674638256168252850312) (lf 7084261372214724771856) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728663) (lf 1153051256911921172) (lf 1728663) (lf 1728663)) (lf 9445881521099197104318)) (node (node (lf 88520954912905) (lf 1143997876691861528) (lf 88520954912905) (lf 88520954912905)) (node (lf 17248559289) (lf 129756533358700) (lf 17248559289) (lf 17248559289)) (node (lf 2089183) (lf 8560036937906308562980) (lf 2089183) (lf 2089183)) (lf 3244331))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526040113556504708) (lf 1008922871206674460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 1062950676256882696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638249700) (lf 1153055656971763762) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731956871) (lf 13422362691) (lf 9731956871) (lf 9731956871)) (node (lf 16040468623) (lf 954873077803057192) (lf 16040468623) (lf 16040468623)) (node (lf 123709085573321) (lf 792721504877281294) (lf 123709085573321) (lf 123709085573321)) (lf 16443662549)) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416606375) (lf 123159530176596) (lf 12416606375) (lf 12416606375)) (node (lf 5973286937) (lf 1044926383753330726) (lf 5973286937) (lf 5973286937)) (lf 3482023)) (node (node (lf 2080612379) (lf 7527136356769936703512) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 140751649685542) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005126304) (lf 1098979475154960420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3473729)))) (node (node (node (node (lf 1597575) (lf 3408207) (lf 1597575) (lf 1597575)) (node (lf 87421577519247) (lf 1008893184392282140) (lf 87421577519247) (lf 87421577519247)) (node (lf 15503843527) (lf 17181597880) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 8707655929791062081578) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 864780748853870616) (lf 2885787659) (lf 2885787659)) (node (lf 1342096881098178570) (lf 9371756724247253647390) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8707800064226900869260) (lf 738678309214519308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 9003074085033454960744) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398541) (lf 1008913531800387648) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 7822338316140471222316) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 140748226986004) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 954862087250813060) (lf 9371846788543219826704) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581229) (lf 8265060189303468556360) (lf 1581229) (lf 1581229)) (node (lf 1810587) (lf 1044932980823097394) (lf 1810587) (lf 1810587)) (lf 3408153))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454609) (lf 1144008871808172060) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455614661) (lf 7674512142180183867400) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 936849889374634032) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 10940039198) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 8265042151815214858270) (lf 59926672416805) (lf 59926672416805)) (node (lf 8191291231262545068174) (lf 1153011673955860492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055)) (node (node (lf 97316510998665) (lf 9371630615761105649680) (lf 97316510998665) (lf 97316510998665)) (node (lf 16308920467) (lf 7527136372163099492404) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 1044936278552674324) (lf 729111) (lf 729111)) (lf 2007261)) (node (node (lf 1253401) (lf 6346391613663047041048) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 950352989795991572) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 1071984265401319528) (lf 15101305045) (lf 15101305045)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (node (lf 29140078370853) (lf 1144019866924613660) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 7674593206973476683784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 9003074054247129382960) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 12080930868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130303739076749) (lf 13690830888) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 1153029266142167052) (lf 5436448841) (lf 5436448841)) (lf 1657384043480219696)) (node (node (lf 82814444134824463330082835) (lf 8264852992934283558928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 139650862661696) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 765702107344224292) (lf 1630359) (lf 1630359)) (lf 17249067201)) (node (node (lf 119307280490633) (lf 8264916047727113371672) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288670369) (lf 17181696160) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 8707628904894762926116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211569))) (node (node (node (lf 79791760605869320014209030) (lf 3441023) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10847144904496058220550) (lf 10603528222) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928820162573) (lf 8707800026287440527368) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638233288) (lf 140750643200068) (lf 15638233288) (lf 15638233288))) (node (node (lf 13892722831) (lf 13825761358) (lf 13892722831) (lf 13892722831)) (node (lf 16040583339) (lf 7527082324569524437036) (lf 16040583339) (lf 16040583339)) (node (lf 114912724066449) (lf 140748226936846) (lf 114912724066449) (lf 114912724066449)) (lf 16443416757)) (node (node (lf 46732801187861) (lf 9371756716550672252944) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308695) (lf 7600959383852160712768) (lf 12819308695) (lf 12819308695)) (node (lf 14564368537) (lf 101166479573034) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 86871821664394) (lf 9371810764144247308312) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 116010826154026) (lf 117111478853765) (lf 117111478853765)) (node (lf 876647) (lf 1153035864822644772) (lf 876647) (lf 876647)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p29416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9276ec24d0f861f3c133800104f109963458c57049a098c132802d008200f401c86310c6a31ec61f8c3318fe320c24b8edc859f1a3405382cf0559039605885b081c3038400980e49ea318e47a7c65d0ced3d3639b8c8286c3096c1b04f4b8d0a3d220e7c1cf18e50d860b283611e113d2605082a29e871e6442987c49e7f16fc29a4f0f8bfe0a02403c7e50f811da641b8806853b3c943e041cf9e1e0d4c0e7868b18ae09341ba83d307460b5416282d71866319463f8683013e1da414e4f3983b20e6a79ac16500960652787c1cf06a60abc3b6c3d307451dae34186a08dcf10740154441813e032a0e7c68b18ae319c0e78289088118b61f2851f07e5073e1bb81ce8a57028414f41cf98ce096c3458c57049a2eac5d6862d10ea1f041a9876d0ed6099c0168041007a00e463d8c3f18660f9c0b28195033a07840e781d90a56212c30486e90dce02a42b1802b083a019c205848d0b6207fc1ba8228909705941a0c25b06811dae3458c570c6a1dac641476d84b61a2c62b82af057a0ac415f8c3318ca31fc0538f0e8ed71a2c62b86310e7a31fa316cc5f18ce1f4c3e5868b18ae093431682790bfe1954003805d190230ec3b682a30ed51db63458c5705621dae1808c64853f0934158829e8c5b1a2c62b824d06ee317c144827a853b027c3458c57049a0a7414f444186ee317a14ec7c10d16315c01c824d0fae1db43f38f3518be0a7413582630c620a2479c8c7e853b1f5c3b687e71e6a317c3ea876b0f9a212c3e0829d0d16315c01c80b717562eb41a18f4318fe0b8c34186311d560a346398c7d07a63cfc6418347069618b46368c3f18f618f41cd837906f6078422085630cb619ea79fcc5f0d16315c3e080390c623aac1468c7d18e60d0c5d58bad0c760e6c0d98f4918da0e4c1a287110e1630fc79f87010a5e31ea7a4c1b30c761b941bd87010afe158c7a3c65b0ced3d0e3458c57049a3d0c75585fb04f53d0e3458f4318ad3d162be85629e870a2479cc2d718cd3cd679a8f3918d93d0631c86769e7f0f943458c570072212c3ff8683090218b41f88c83084e3af279ec0530a5e067279dc4410cf13ce61bb8c729e6b1f043458c570072093479a826b0bfa0cd279acf3518fa19743458c57068e320c79bc63b0ced3cd63e0868b18ae00e43158eab052e319c16b8c7f0d8a0bc46404f3380a63b723c2c8770f093cc635c86209e5f1a1464047678ece003a796c113064d3cae432884c881f0f9c24b840e9e530f94319851f07e93c1612a805106da09da77ec57d0a691a2e7828c6704aa1a2c1578efd04e6004c0268c3305660b046328f0f18fd3c9e43a87e28f4f07243bdc77b0f4d060e37a818310c71dc44314f1787ce103a402c3e507ea1bd4402886190a62182345c68b06c631ca345cf0518ce1a2c78b4f2184aa013416d826e9e2f3c5c6418f2318f618cc1f2825504e209d416382db05ba00b40288c65186631fc61f8251013e1a0c240851f05460fd478fc7d310ea1ffa78bc64904aa3c5c16e8f209dfb191478f485184aa3bf23b4c7690fa60a8a3bac77510a13c9643a87ca9e3f31fc7828f1f18cd3c8e12a80550c9609d2316c62d09021a8278fc63f1e3d3c86782864918fe319c3698eb118fa3bee32b867689770fa403384bb0cbe1092345c63f0c8a3bec63e46898d121a2c2d84f1f8da631f278ec7cb10ea1f72143c62100560a1c310802b0e2206f41c84f1b8f9a21dc3ea485f8fc621d442f4f1982ba0cca78bc36f04e13c563f287829e270f9c02a864b08153c461f380550c961032787c68d05593c161688f0518e51e6e127827a8ee31dc43cd47e590ea1f4a252c7cd10ee1f9224fc4a50b36127a427c6a10196213c3c4c8370f113c363c38f0b90ca200a784c6e506813c1612a8f0318f63c14784836304e13c260288c3f009a30cc01683e50c4618fc322864918fa31fc64184810a3e0fd43ff88030ed21db43e5884d1e12319434182bb0d413c2617582e905ca320461d8c5f0ca20174783c24f05013c1612a836304dd3c0e12a80550c9609ca780c8650f853bfe34b80b305593bf632486e50682005413b4efb8da631fa77cc6cd19013bde2df857b0be509f6128805d04f93bd643e87b49de718f433a4ef18c861d0a231c05b08c53bbe05985b09ddb1c1c38d8eeb878a1de6435886d0fe91dde43788710eee1de440887a50876150c0e34ee990de3b9e42d88108cff174c2c085030be519f633f86050cf93b962e985130af6158a62cc29105123162763c5d309e611b425f444f8baa3b1a220c44f0882158a771c68f0d853b8675f822b1dbf07f401544638ca609fa22ec4630a9a117276ec3e70a5e191c207468f8d221a3c2d84edb8b0a07ba76cc58503e13b5e41d8ed590f220a2769c2031da320ac43687ac9d9f16dc10185df1d9b1eac43c883a9d97119c2414ec98baa106423684f1097d3b1e20c84c29d8b10642e984f7097d3b0e2e984fd0b8217c23dec7b510fa1e720f9c7490f7a210c44141e983e615440f44ec181620ab275fc1b503f608aa75ec63b0ce91a8e35186a70c413aee19284e7017e049275cc6a50d52188275bc5cb0ace16cc2f04eb5844a07ec0ca4eb38b6a13942414eb1990231fc3648c669d5f172c27785730bc93ab62da85cb09ca15cc2ee40a9814a02a42d84eab849a099a754c04b01bd) (ReplayFast.packedGroup 6 0x10ea7f1c321078d3f862e58c3f1f193f7e36e8fdd90b621627edc5c90e853f662e58f8d06423f3261dc5cb18753f5e1fe85309fab1fd41e34efd8a26171c37f8efc9fa707d41024fd18ada3e3a7c2c5130b8e3e127e7c66f0e353f3642088430ff20f1a7e5c87d0fe2219c3ce83c50e360a6c0e44c3b98763e327e4c17904090ce62e8833883e7173c0f94f958af23e527e3cfa50e2d20ae2e7882a9f8b064c0c5802a9f8719b421d4fc18abe15741c64fbf817e080a7dec46d0b6118062b88eb70de618027ddc7b510f608442ca87489f2b07142fd8716871705fc2dd86f30f9d0e261c4856107153df67be871283e707cc10843ad8e1e0eb47ca4fb9836615fc0f64f958bae1d7c7ca4fb78cda1b727dacedd04213ece0d281f71e3b15e42dd81791e393ec61b2839a9f5f172c7c68fad9082210c3fc8f909f5705b41024c5f8b3e165c62f4fa98b9619947c64fa7811e3b627d2ced510d13e8e044808300553e8637987169f3f16140f64f9d8d6e1c223f1c50f0b663adc37987e29f3730cc433483190fa20c42a347098e121c343104c3b98760f1229ac57f0a693e6633e866d1b4d1fee3fe87fa9f2f2204411c85b10453e5639287549f2701cc0e44f91864a0f1a7c7c17903893e362b885b70bc13e2e3b18f869f131d747c3c5c30be93e160c885349f0715d47c0c66d0e3517762b784e90bb93dfe07e8ec89efb150421d4f7b82ee08127bcc07303853dde31f82709eeb17641d58f7300be08a27b9c5d90756319414f81fb00553dc62db88469edf03ec1254f3f8a263cfa7b6c847034a211410887bf8ffa1efa7b5c5c10a0217ca7b4c5b70ae6211c0e28f67907a3d9643687a086730ce41084f638bae0ecc11285af0ea9319e63387b49ec31cb439586209ebf012c0ca802101c53d7607e84be9eb3144c7ac4f5b8822158a7acc5c50a693d5e28985349ea70fdc298446588ca128a7a6c0b7040d3cee10380b702a13ce628985309e5f210c42044a58d0e129278ec1c51e1f081477cc6630f3d0b3e0fb81a5059e084204dc7bd0389026604c801101353bde2eb83bb0ea93b763da887d1d631fc41e14c858cae320e31c867899031abc36e4c7f876e0c9a63dc6b70d7a1882636c3b70ea91f3e28787ce98cf21f441c4c658bb20eac62fc1bb0449315e0fe80ef04451f4e2b6850f0fa530fe1e08c3b9082210c3fc4c3390fa21ea5d6c11104052eae41c8eb690cb0a141c948478ae61782415c74910f621f4414c7f107811fa61da838c8fcf106423047e39dae14923f0c43d0fbf20a443c880c8fb321b441547d58a1e159c2928ed71d6d1f4e29281c50fa320a443c879e8f9f1494415886d0f971eb4102468b8cae1d4a340c1b303d9199676682048cc721e43d546018e2e17f6420884310e10ce61e087b510fa1fc2193c1b30e1e0e32167c2050f6a21f43d442a18ba63bda14fc1fd0449099e020826684f717141fb853284cb15e40e4426188ea3b12006c6650cc6158a005c70f0ea900163458c5704f6319c00282b1057e0af46328c7f1866096416740098096038a002c27b18ce073c636868b18ae0934002810f04c2002462f832718fa0a5c31582650f8221d43e987e3108e0a8419c800d0016057414f8c3f18ca0bec17c8c8118761944089860318661a04053804b18fe0b3406e42a184c209ec633868b18ae0c9c63e829704ca1f0443a87d30012317c12686010542319417d8ef88bf721c4199c8430f490c9e63981cf18da0c9c64186e10d16315c31a82610012317c32e81cf18da1a2c62b824d17562eb41c18385066a17ec3f48c7b10a601042fe432784c200243e18c5e84c331cc62683d5064d0016642800518be0984004c27b18ce1a2c62b8289039e31b412682650f8221d43e587e304f200241994261839e31b434587cf18ad001613083bd04f6319c6398c4d0faa1f4463e81cf18da1a2c62b824d064e14ac0028265187e21943e0815d0fae21d43f186cd0672320430082fb054231923e8c1cf18da1a2c3e88c568fab09ec6338c4d18e60ef40e78c6d0d16315c14b8c7d0fa30c9c2958c3f007a057432e81cf18da1a2c62b824d17562eb41c18385066617ec3f48c7b10a618dc2fec7c504d514ae1b28f38864f073c636868b18ae0d0c1a2839b03b230fa130c27b18ce073c636868b18ae09342958c3b04c2317c18182f91902319434282a10faa21dc3ef8327052e17f2130c289064e1f8443282611db914ae13d8c670d16315c126852b18be0a2402e83271e3a09e2295c1cf18da1a2c62b8c850a56219400287cf868e3d323e1c2851e6d14ae13d8c670d16315c3eb87e10a560c9c632829705f617f663e8f511d61001613d8c67039e31b43458c57049a1f0c3f38265052e31f432e8f37190618d4370826b000a0ce22fdc63d1e75129631c86ac8503096405382cb055909ee0e78c6d1eae320c370868b18ae0d1c126827b18ca0a0462f82ef1e5e30ec05082a50fae21943f38334850309ec63281cf18da3d5c64186e10d16315c1a3824d066a1fa442987d10fb20a0461d82f719021a1432a8f528503028402e8f0f054909ee0e78c6d1eae320c370868b18ae0d1c12682e905ca0bac61d8c5f1902017432a8335094a0a02130c5fd0bf609343e787e704f6098419a4f2f85ca0bc47978c649eaf1cdc6424f55825e03727a9c281000e)) (q (ReplayFast.packedGroup 6 0x4172435c57f1e550ff628983fc8f9f16ec3e7485b83763dca429c1bb1ee9172e2e58f68859f174416748058c6620123bbc5770eed21262ec8ee09087172c76748378bb23ad241ac32120391f562d987d484cf18dc13348338b963e3240cc24f1e9114ae1ea852a8ffb0a3c62c425384a63c62231c29308c5084e2e8821284f3093c13c45e58b96179219bc253066d0cd612983348547094415142a584a20a921f8c3e507e10fce1f283f287eb0f941fa426b849a09aa255c5cd0955149628785248a43143c29045e38b96178a3a4c5cf0e91083e2e8820e842b174410a474b8b9e1d2a3a3c5cf0e8d1d3e2e7874e8963173425844af8b9a12ba254c5cd095112b62e684ac84d309341344263849a098a3f6c7fd0fd91dce42187728f63210c3d8480190ee200240ac85b10311e4e42d87928a8f21b42a3480990da21aa0afc87902bd1fbe43c88148fd721e43f547998fde20223c6c8370f191dfe41b877e8f2f214c3cc476790ea1d9a301c8490c05151e41985468ee720d42a3415f8f2e057a007c773001d41ae329827f849e09fa2eec5cb0bb908462e882108bbf172c2ef506980420d027a9c57d0b8a3d4a7c5c1af04491d362e7874c8e1b171c386468b8bae1a2a7b5c5d31ed50a7e2ec829e9f13175c7c44f4b8ba63e2a794c03f1e513c261288f4a90a3096c784435f86be214213bc25504ed09d612a8274880f0f9c203440d87ce1032375c5170dd53b0612c8ec082d714640b5427184aa09c2139c25504e509be12a826e8bef174c2fb45f58ba617d22f9c5d30be517c62e985f08a73144c29c45338a2614ca29bc5130a6d11de1f5847688130f9c2045067814a3aa2205c3e7081512fe2ea84be8bf3174c2fc442587d21092156c259055913062ea84c0897b175425e44c38baa130a262c5d509891d6e2eb875a8ea7175c3a947578bae1d5a114c5d90451088e2ec8222844b176411242278bb2089a3aac5d70ea91d662eb8758908f16044234eff84b23bfa761c5811d853afe2ec8ebea0cb06b40f5506381fe3b1a830c1bb076a08ae2ec822aa0bf106c2b1505d841e164c255505b803a066a82cc46d0941415e1428666a0ab010c048504f8e6a127a7ebc6110ced1c3628986fb1fad1a2e386868a8fa705ec3e945318ce614c27b8c5d50832158a795c1ed03e206247d14c578bb2315a423c5d30b8213f42f9484186461b72401cf2b1005206e421881a902307dc10247df8fbe10d23d0c5cb108e210441e884310da21c43d090468f4b172c7b845318a2601dc2bc904f0a8a15040e487a30f4a216c421881110e210e438e83ed0dda14c207ac85b0a82204421d40ef81de03d401550478af201dc33990469e8f117422d863b1e8d17862e585e0a0a73c3c0e0504f8a2615e4339904d0e36150c437887110b6210c40887a5087207041f6816d0a6541362bc80770ce63fd60e48f858bf61c6a583c5c109e6126a42cd04f1fea3e14583885915993e3e2e881a50421216639285d713b62c4433783210af2170c3ae83c70fea216443684c710d61e842f8871b0af615147c78b0e90b3175c3fa87f710da216c43588590e361b7438186af0ea53fd65838ff50aca160c5888acd0b9616dc1908fcd0bc1407e35784e90db93dde12a8f769feb2c1c7c2904d0bae2b3458883211f121d7411d832f12e2407c7618ff516153e165838acd1f0a276c19085791ffa412a7c2d04f1f0a160c58850518ce61c6a7c2d04f160e2b345898b11064219bc2e19051202e0cbc1d18f85161e15ac77683a7151208c41cb8d90a0a3174c566866f06422c2433e85751dda0e941d38a89035e08c42f98d93045204ec19747298e521c9c310504f960e41367ec8acca0973f3c589480f90da203a824cf6703811ece3fe87b292e701dc4b95047a0460722822c4c91641410e1b283a290fb1c6c433887b90fa173c43d87489f0f174c7c350418bfa1c6a81fcf6503811b6638785d70d5e0edc3ad44658db212a434d8464a07b19bc81dc4350a821c6a81cc72518db175c3878c6ca05b06bc116902c9ebb176420c84f91eb940b62ec83b9205940ce2ec9032a06f1c9400550358afe3e12005c5d90772002a819c3bb044940c606b802a8a47143c291502f8bb2170c2c182310be940b607d822887fb14c47a983fd0d5940ae0bb90299fda0f1a7fdc1c91ff61e82813c1770b761f4e37987d2a04b16ec0bc87d29f6b17447da47b58ba20f143f887f510fa21b43da886b0422408e2a2871aa043198c3f9501f959a0c8433e901d8cde396a80dc5bb1f914066209843a9f7f16f47df5017847619fa7e5c3ef08691f3e0bf87ce9f770e9c38385d1034a15e47e58fba8edf003c41b876ea02b16dc0fb8f6d8ba23db27c2c6ff1f09404e0d281c48a6b144c2e38534a02319bc38e500f80e207223d5c83b10f21eac103500d9f5607aa805c1b30ac540260478585200f06cc0f55005816e080a801c6630f21400621d8fff9dce1e8a7fec86b1ff721b47ea4ff98e361acc7efcfdf10dd3fde33e8dc29feb038405f8cce8f2b1ff43ca4ff38f26216c3fb83c6903b21f440e41cb8d1e195c36141c1839614fc0e04fcf8e0e3f3a7f8c5950b1608127f7c34904093fb60e28feb9eca1fd27f4c50f0ad605fc37985bb0a493d4e2898f529fcf02fc267812484f7144c13d4fe58ce615d403a841309aa) (ReplayFast.packedGroup 6 0x89a8bdc5c122f543a627d85f68ec315ac2ba8a0487671d841d94f63875e03ec11443b3876617d42a785511ec51dce3b9871a8767167c2ce83b321d20ecc3aa518582ee347a8c1c3af045117e62c085030bf146060bc8d1ea2ff19b46e1517d83ee3e3a8bdc5010bed45e605f85bd040d3f1e7e38520a2ef185c356517588ee16c21d8c3b10eb1425e2dc83ef212d43ae0bd8d1c9d3b104c8754e719d3a39c41a38dfea2e73c043c3505b8022416a8b8c05122df192413b409b834a026c7c750eb80e643aa8b6c58b0bc1196e2dc8524888b114c22285628cb3196c32c85628fc3137c3f0516b8b72459e7d28524a2c3191416f8276a1b31bcc2dc90f0a0970fbc2914ed78e2e33de2fe85de991b15e44048f650e3615140e24c398b0217d25d6cc8d1872046c67b4b2989de178a589c5b7151f15c489648118b6e20424eec5b722c220ca4ecced71fd1067e03881c08333067c00a8198869f20bc3f6834e92e701c44b948d5a1761882421c4e5017e210a413c1790b9519ae0858ec881732c3c51c80b9146e276c335823f046e1c1c2b587630b8616ec0bc882712a623542928ed510d21c4c3368a8b0b023b0c2f88a8d09ee02fc54786b321b123563799166904f15ac1d681a512e22b3480785fb209519ae1d68237047e27844ba8a930cd61bcc3e8c39d160919ae0d281f70ada05e42dd87d10a4a209c4178ef50f662eb410740b9946e28e44ee80b916520eb459587070b6e178441e8809228a1c6a301c1770b9502e651c8a370172277c75b883b1daa3fa41ce89d8817302e458841f9838201c456640b9947228dc4ee83ad02f216ec75b883b1daa149429186330dde3adc41d883d1eca198c41c81790b96070483985450346069c01a866b07ca30cc2dd8b1311aa08142ca81f90e8e1dbc301400f817e02e41f88799001d45a602680dca2cf0e745435165815a00aa358c4b50a15180e3588602a2c705e42dd8664a2c320ec33188108ccb19943d2515fa1a612ba82ac06120a945761f585b0a2b701d409351598b66177a8abc283005545560268276a2a71c1c38b51518d0e18828a7cf0d07e14536360875aa20703a488184aca29703a410751498d663dca8a3c2951c8d27768a389dd0ae62ca28a3c56d0ace277a8a2c66f15991aee3cc87c88d6b1aec35a8620a2873d5c79c8743031e44d6321840a83fb1d4c3aa86af074a44d4257410383fa040c11151418cda15d4383846708261acc2549137104144fe2128562a12f148484b8488a27b148489dcfa50e2544e6410887f217144de404871aa26b20943df82128ee71dcc43851338f523bd440e9109a212083a084c42102123b1a898cfe70d92121a897c811225b3b342f0512b90e23cbc2f0512983620252893c0a301b944960d981f0a247106425e5121809e10222b0c56103d9447e2d684a0a23b104c7b950958b66159c26e83ef2129426684c8524a237103432184a0a23308ac88bc101020a00aa234c46b08d241e288ac15109460c4c34d86dea2271a6c3a14fd382163f4c11551118a9a157c0f74c8181ce045c64084c49e2f192c78b510f8ac207c2886c823107d442e0d781f0a213150c255510789963dca882c6b3095e12b42a191038b26083a880c4190a1143fe1d286af0eb543f634386aca1f70fb487cc6ed1e7143de3ae9036a1eb02fc86250f3904622043a647e187de16e43f08522a1e33f1c29250ef809e102a876c4a91f2e1d1a875c1a501d2070c7b2886ca1d3158411250e78376438a3e8c7d10a494396407843aa1c70ed411250e183761c3c1dc838ca1bf0fb40b68532a15f15dc376853907da10de8578436a1bb16ac25150db8e1e0ee43ad50d9904e20bc61987b30e8e16541014ef78e4a3bda863c707218d435e04990d5803a0652869c8230f75434639485b0a19f15cc0bd9082a19b12d43ad50cb838a43262a28716a18f1acc3a350c58b7a198c3f782032187164c24150c18096037285fc46f0c4142f67f486f31f8d42ee385833d0dd542e625490b78b221d1a85ac5950e9140e63ae903890ef15ec43b50b38e0e1d1a858c021032905ae0db816a90db1ee4410886ca15f150c0e450ad8d361b6a855c7070e9142a61f6849e89731a3c25c8476a14f106425f50a5882612aa851c04908113df63368f7c90eb06f443a504f9ea60fdc82750a1834a07dc107509f9dae148284ec7330b61426e3de820ea1333b5441d85e0a12f205441650838b661bcc84150958a463b5441d85de8fbf16e41f787df0a453f0e2098fc2a12706d401550918b5a1312847c0b5005505ae19d816aa11b191c205508b816e039c0a950899f4a1482843c46d097942162c984aaa107177c76b8524a10306d40b5507f9e023aaa800d001039141f61d2822aa0f71c943ab4f198b7a05e47e883ef1e3141e63b78602a0df1d7483750778c7a102a83ac57d1ead41ce7b288090af2408c7e847d18fa2070a80ec809203a40ec1f686ed0a7141c602a864b04ed41be387906d8e4a1d5282ec5fd0bc940ee336871ca03b203c404866d20753e3639287529eeb119c36c84a89ee7119c2544f69903a12a27a4cf391eae064c2054f2b80a6102a78cc7d10a453b86254859304093b3e35984a89473216451c4eb5808a01242994c59837a018c2b1487981e600aa43bc5bf0be121d60db802a88cb1734232486d8b9a))) (q (q (ReplayFast.packedGroup 6 0x336a172c2e705ca0e4232dcde10cb60afc1588e2e8cb7397c15c8e2086a30d4432d45618a9e158264cc1b100d132568e282710c921d0a649cc9919260afc64a525184b6095c1c74ff98aaa145c1a0838e9f4310740344f69811e494c92849a58ad63e8245ac4e709c613344d248b3916622d40154c558cda3152040c6b300fe1b7429d8f6910a901fe3838ff8800301fc0008080a41306cc90447158e2a14f438e50898b7215ac8444fdf8de615ac190866f1fbe4042844c66d07de422438e4fc78aea16e41f786f31f8d429e07f84f9214d498e2c084f70be549862bc817b21b1497e0dd83b50451130e07f86c10985497635984cd0db5496e27d85f30a9a154425f85ad0445474e2dc904a9617474c585500f8af2403a3f0c5690fc147f62bc9010815f166c05750838ae2420a3efc5690fbd40ee2b7903aa3f30acc8fc51f389ae47ca8f1c04523c547be14a91fc8a2315348f7415f8a22057a920c647248147662e091d8a3bb06bc8ee5033808e09ba3b0c5790ec1099e0dd9032849b093413352438af6490a8ebc58323ad0ece11b83b2a2e30dcc8b8470d8afa1c3292cc6b3235e1d2a76ecedd04253d162898f4489731344254c4130951110e2d880af815e12e2031c063088610928fbc46723ed495e3b191c0a4ab03fc28252538c26182c33b4b0787ce0fac5834e0b8af616fc79c4dd787d60fa427d8c6981fe12fa630c3e707d2184c30585810a0619dc22c45f58b8217d2629c4ff1c151ff66298c690ffa375c14a8c60a4a30f9c1f4858508bd493e2a28210a49b492c71382bf1c39492e15882b91c8549262eb851507d2402e387900a9c170f9c1f4808f0b0a116a6f3cccb19ae0ad46624c6998a631a46f3828b1c151eae2d987ab22b1491e0dd8390a48b1c1c30040f381e611d425f52438b7e14ca920c52f08193db62c18f8888c7162c2ca8f6c881f013c321840e849f093c231523f827e0cba82ac13f20a948f60308090a47709641568619005548e600b80e2a46f09245ef51e1809a47825e7cbc7179e0ac45e652358c7e455e02682728ab7174c2ad85d90a96455c0f652339f9a3ada918c3a713e52f665e38bd9057e2f3a917c2c3185548b631f804704e548ae2408b14a427484c183522983b209128abc247027a07ba153c2a722ad489e370815d066d489634182a29feb06947fa5223808a0252910c11100b201e290fd20f184548768b980c4a41f175c2ec920e8cab016c32a521b8ba617640a48246a4330284151521780b609fa90ac5d70ba61d92909c6610d85484634282a2a41f2b6c53f920d874e2b9a905c05d04fd09e63e08f2504f148261cb81f08cab195413f506b80ba41aa903c1f70b6e080a902c5710bc945662b39158a407174c2ec8246a4032bc457684cb15d5201e40382a2a3ff160c2fa51fd856247ee0198eaa8f3300e4755478180f61e643c051f9813e0a8a8c3c3af230d3dae2c1823b1ed547de20984d10955461e1199186a3eb37d41a28e669737138c5cd51f3899a134c5cf4b9b89ae13a45cd50d18b9243428f8c4510c7a012420651ef8abe11240f550978ad2425a055c163015600aa8f6c56f0bc9319e4fa8f5313ed220e29d85430bbe319c108488189ae1acc44087470a7a15042ef910d09512206440888310463cbc254853b0bbd37162bf8089031e07aa164c68d0c8a0b243564d979b8a365c3698dbe9f371c1c7cd4dd19fba20fa62ec017004617240714c558cde28a2569c66d15a5314e62a829705220a6c6294c5598aa0a641468c5c98ab374462a51eb802a037a6bbcc4f1aee0a2c6b451e9808a025a8f3c32d01c14796008801d032d2c2e4b88a37017e2c2a8f1c1d7012147863228272a3bf1e5442251dd845e08928edc0bf0251476627985f0a3af08f47a551d58c9209c28e9d1d3018602f44c247ed8de61fb28e9c9450182292a778c04d04dd380e05490c09bd7171c37d8ef11e711fb67f4817f06a320bc3f683509bc3378470182b51bd5356e1a38d5aa3a337b465f82c11c09473e76085b0a39b378c1a382bf1c6a1cf47184cf799ee1c6a68cc2b91a3137461498dd0a39715c433790410bc1472671d8df1057e39d28e3c0210339414e2db817720a539a6054919f01b934ee7348d3b069637ba8e2c64504e1470e025819c841316f40618208a38316fc2bd85f484172c4405e898a840308042c6820a926f13bc2718936a37f15c42f051bd895a16242ef51bb8b6a177a8dcc5b509c6177a8dbc04f0146037a8dac0510a7146ce02880550a65417607587669f0315c4274905d1f0146c62bc81c4a1731acc20990b8a35f164425451ad90123e0a8d4cf3923523d5a8d5cf571e7205948d4c05303293e6e38b8f9b0e8d469e75f91a7045621242d68421097d469e2af81b9097e11d401551a5898613042af91a38b5a08aa13dc57d04f54686334871aa33f012c027853281df06d40778edf836a08a411381b91dbd1c263848758a33b03c48cdc0f70055458602691609ec33d847cec7551f3a1d5a8ccc5730bc13d8e1198f62a32f13fc22e40f9884203e425f5195853a09fa8c9c6170e0106d60fd81b5044942662d99098a3231aec1f8508183f642028c7c1a50c05003e05d800e896b12d4284518d8086037a85ec56b2179462e2b5838aa3131acc3a650938372424a767c4df08ce104c767518781f6) (ReplayFast.packedGroup 6 0x44f637b8f56a0eb2ccc7648b34a01b4bec5b94f3b8dee4bfa47bc463034a15c479d883d1eca404c0b68efd11ee294c4138b789e7746644198eb71496293c503c6ff1ea523de2b8883d108a20fc7b287fb1fba404c0b683a11dfa1c940d288f7104e4c4458748f7946e4b4418d86af0d82293426b86dd11e719bc51248d58b8e41d23b7c3131e75188e35b86bd0dfe1c3446a40eb96ce03ac4d88833108a1fec1e3832113a103ae07581a51492180c59840eb940e27a40d280eb104e2922075c463034a0d0c5b28a4911f223dc47988f516d21bfc2e381f71066172c3928839107a05b40b781751dea3d9429c820f039242ec96880590d8231ec9a08b630c46100431e864b01d614146db8d670ede19bc3e38268940f15c42bc8a06906316dc0fb808f2019143e047858524122bc49a88b44885315ac2878713227a219c43888311e5e10a42ef53478cfa4d1a99cc47126714d5e9a78538a6ab20ec331881082af03c40ab53538cde289a9a8cfe91f4a4b7222dc45b0c7a19da9a7c16d10213ffe8838a58838f071c7ff9018a69b41cc3e5534b8096065a412c8250f7e083a9a4cef920254d1e6e1866f15d131a627a846d082231a29a2c6ed0a6d4d0e56d87a113cd4d0627484d716c54cfe3468ec0a67b3c8c251533b8d36379c15d82c11c394ce627f83f70939412e26f904aa66f017c01553358cda26c2999c3c32042081a8b6d16d21554cc60788150a237446c24e532f8b12081a890c49322414cb632c8ebca657408499353298a020a82993c5bd0186081a96cd2d907814c962008538a64711b427a84a0a64313a480e531f8c5609aa98ec16d19194c6e1908a2ea63305b4340c3970d014c5e18c83c29fef19b47fb53158cc64c4e05e8206a6230c6c1e3530f98aa369a986d19f01bd015e1ff8eb5233e46cc02b511d89924472985c66f13994bfe63d92d084a73c9c12944638ae20e9c38381a524e6118c41c92ff03e54c263398714a32f0fdc0479196a60f0e6c6d647738aea19b4209850f0ee53bae7758714a60b3d4c1fb808f09fe3d1a57ac66f0cda2bd2981c4f30be54c062008e0aa4470a0c91152ff8b1a178276bc5711dad280e379871492731fec4174935926a136c2768a02926b24d42698938a19314fc86452d9a5b20ce27ead2f3064a3f5297ec4b30ac54bee36092d0a5f34bcc3fa52f78a8a44da97acd9b18a20a546b8513381d2119c8998206a5b31fd429f92d8a5e719b42ba88090e3a15047c14dc18cfa31546e047cf8ad61bcc3e752f1811e0cac93381588f9f07dc3e752ef863e0f12976c70723954bae8a08b8e81030c8433780808a430fbc29052e98cde2b72290c56b0b721482973c8730ff60f02972c1b10839340e6678c6b0222340a82fc71120bd4b8e2ea84190a2e1c2c2b14e6d9d6a07ba6fdc643080d351e7368d47068a37ea89ec56b227943ce35990f31d9d3f2e26f8fcaa5c3030434f8caea5bf160427b85f0a5bb19bc38a52db899e3b2a96cc80921913cfe2bd8f3e8dcf0fa4373442b8856151a825c5b90cda412c3ef8ed50a8221a47c152d78e0e2e5a96ac8671f0543ee23986b905521a6238ec809101e1c7487d8434a5a716ac968c70f076e1d6a967c66d0dbd42d62bc8707074e42d2966c4e701821a7c24340f59fea03d43d147538e1e1d4a965c4fb05414b263878f8ca58f1dfc03d51fd8dda47f237ec6fd0df231ea6aac6fb1ead35465ae83a716f534de69b8d550da63542962c60b0c2619d2961c6590ce933567428cd5090239e2960c60d0c2a19da878c56b21e1274e1c883890e160d0249dcbf317860d1460d407593a601d449d4db18cfa36c278bc0551e2d4afe3839260a57b0fbc4f7516ba2d6404295dc3692573014413a52b78d3e1b7a85ac71710ce3bd461990b51f1d4ad60388ff4a567115433e52b180a24a62957c7110e163ae2956c67d1b4d4aae2bd8f3f211a490a954c69f063a0304666441d883a3d128bbc60922ed4a9e77f85b089131a341564485890a16242444ad38cde2b4a83bc44b20ed4a961bb8306a547191413a52a18e0e0694826529f8a9e15441c64f95834a3e5294ec0e90955455e02f809085a719241699156a5370e241c881b706813a367238e8d0d9a3a1a2a5c54b0b61190632086430a714a663228276a52f192413a52958baa10647a252939d1e0f546e752918ae216d4379909e861f0ac46b842a7861e0a9c18651018ae2178441e88091eca432a22ec45f220211720fec0e903f903ce20c80f2a13f13741f7909f0bbd4a3e360875b0b564a3626084c508321432347c5b10d1e1b0423b51938c0e464a945c6f30a494a26334845c87fb15f41fe51998b6a46627b3cf6723314a1e75a81eaa50b3f743fb52838cda44da940c6f321111f4e93085450fa549fe2c084f70fcd49f61d3887b0a7e3bb293dc32106322b3293cc32106362b32414c3a7105249ce77a8c3324e549de1d383390b2a20aa3e9c5b90fa549d6388841f1dc921ee38383a7078a3ed43f8859510f549ce1d390ab0b2a3e3a938cef51866084c2ca90aaa4df15e438d4ff58af23fd242ec81b10b941b63ae906ca4db0ab43038276a4d70fa428a85628db71a7c36d52698bae144c2e387250151499e06780d5005541962bf818920c9499626484dd14e538be17882ed0eb5388607b82831f41378673f8e8b0902)) (q (ReplayFast.packedGroup 6 0x40e49989367034a174478c85790cfa4d9426f866d09f636da78cc579209a3c6496b5367834a2e145c0870715d23e162bc866f1f0a3f42998c0eb26622d5a2fdc57902ee17ec8095331a662188c07581a5207217442bc82a109f615ec2e1853126cb2bcc57687070a8d4cc631185c30cfe4c8e0758b548c47188c990c0eb13cd47f61d08a38a00313a421e46238c464af43118fff01d64002883c6ed22a540062bc91fd16aa2cbc800816d02f23bf45ad5001834a07dc2e58d510135188e07586230e4a15e40d2866d220e2bc45c5904d00ee137c2a09000a20f109c33e92fb1b81188e0758fff23fa1c940fb8623220e2bc45c58b950cde16f40bc934ca20f1e9441c881d0b6e06944138b8915de472c2a092d10d5e1b048838b8ea3fb06943018b5c8c4747f448f891d1706188c5a251fd8e1e1c940d287a5202a20f41d288090eb63b3c8fe927382da172a8fec57d0b8e3bf47ab91fd15a13b3e33e8ae90cde49ca2c7c1a503ee3e3c80a87b9172a3d947e8454789be3b3c359846708262084876858f0a8d3c4e7ab85390afa3c4a880c5b302f61bcc88050ff8e0643fa950c4e909c62df27ffc0eb148d2bae40e92d10d5e1b047ff49f7971a2df457592a113ed4ade18b92b69f2b1bb47ca530f9ae20a246bc52f79056465e8cb83c09d7b195c184468b8d16320c75e8742a483014c920527d991a1fd27fdc4e90aea171c80e4f67858636523b7c4e90bc917ee2fd8f828987026c809858d1ecd03ae075927d1ff6130c3b78ae51eda48340fb85750cda48c296ac5db257b109c33e876522fd1dbe93e8833108a1fec41e880f1076198c41c8ef50b6e03ac213867d03ee15d43368f8109d24c442a2854110b2083c21d832b01ce01ac3b78d92a11b14cc8468f56a4fb3fec51252738d823702932c839107a3bd44049023042148c61e0833925ee1fd243ec70710fa1c6c2c5912a90fb1c1c43e501f874e294a7fdc4c301d619cc213867d1b4e0e5c1908d9306560e8a7fbc5c901b21aac9914fbb874a45323dacf4304d5130e7dd89cd1f7603ac26185750ce63fdc0fb923106421ed27fbc0eb0ce63eec261927d13753eee07584c31f763fdc0fb842b15cd3fde7dd84c301d628cc383927325a93eee0d280eb084e19f426185750ce63eec03b81c91eca1fd4529832126224cc46c9442b834a15d42e8870724e60e9c0f988670f3a3e3c2c7871b04ca10ac3dc4f998db20f02261c0eb084e130c3ae8ff68c030e6c7cc44c3898603ac3008ae501d615d44f881a500ee4d447fd46018e4a15d4419883d0c02273433681a520e6172c571816d0b8e4c82300c833107e3f7433992d10642407a261c0eb09861c9452892650b9228944d685310c01403695e89ea9b8314145cd8db68c031e842d9900c898703ac261839b084e19f498744c381d6109c2c386ff0686146c2a6867d18aa3704528860124ca13d42615265944a26b43d085b51495180630084790aea13a48f6883d1012203c38d85410e0a10d421d80351009180621385051b6e49945cd8a6c81d703ac3008f6d0b8619fc5b48add25d249f6190927ca67331446b8828b1af14a169428e20a6630cac42c46d98ae21b628b6c585011e48227d5c585031e015a6e8cfab1ead1b663f887f918663cbc8b644ab84b6095c1c9415982a2056407384c7095518060758dd10c0216140478a5103661b640f58d5116f605b48d0c3c10e0e20ac8cbc7f30fc7198c7f846d98bae07dc4828585011e06cc387920903d62ce40b687cf16ee171c8328dc51e8a1b9c93486d90fe6198c10285bd26722dba36cc3c706264cc2300c0eb1ba21b642b88585011e06cc9b281eb02da27745298a250e0e0e9c3008a4f25da162c2da90ab149621fc8cb880923411b6607585710b0a023c0d981eb02da4d944ee86d90fc6293a36cc8a70b0a492438781b30e4a175c04785130b8e41946e28f45083a3dc4208802b24d21b6499c8a4a8db329342da85e11072207436c9106a6cb023c2c281b303d605b490489dd14814d8e17b92d0a6b30c84337927ca01b15c4571900d09ae4b442f286af26b220fa6e8cdd126c62d9c7f08a489ba31c945b3857115ba4b4433783210d5e1b049a085e51ba21b729b1c3a716d14d667ee8e2081d703ac2e1867f26b227a29b0c1f706714d7e37f8f3ea6b73e242a7906ca6b315e407585c30cfe4d649ad8a4903ee026c5b4816d02f242d45b2935d8dda3cfa9add03901d54d661d3903916d13c760fb81770135118e147865481d7118c0758f1d13e215e40d28b3914a24d448154eeb864219bc7754f1d93e23c740d293511f6a07dc528535186422b9278ec1a51aa2241c4828a510c4607dc78e8b76a33349e41e3446388c603ac9a889e3113a26b444d8fe10f9e27741d2923113de1c3c0b687250e1a171c2be91990eb54d469ac88450ff64d4491883c0a6a34d449acc57110663adc2f089b70b6a1bfc7a989b2a6a320fc7ee872525a21abc36089ed09ae2734710c66f06421b72311c7250c464b420dec085037a3882231c46301d544f6522817b14f123de3b2930688c723dc23181a5227a2cec3018a52a27b23dc39281a50ae24d4430188a711524b443608a4d09ae1794867883d149e3d9438685c70afa404c63d816d22794d4639281a51482237c47185cb104e05b459b92d10e1a171c2be919998f6) (ReplayFast.packedGroup 6 0x5b43ef44098556082410880eb08122d149408b94855703ac20e85c30e3908260758175042215fc2e3883104122e2c7b682a1171a131c27d870725e62e1c410887f217108262e381750afe06cc6e28831084e42340b680eb04220aac5ae82a1098e13ec210840b10ce21a4437881d0cc63b9c104914116b108260fb8209147216f42ba8af3172619cc2098467203201ac195900502b1102e075821110622d7415084fb098e15d4205870720a24504576440b82ea15fc41885c70366109c15580eb04223714846816d16ba0a8426384fb084216f40fb857515e62e4c984905125e6104c23386ed0e061eb441088171c163b9410483ed081628e47658605065602dc0318158884303ac52f914114b1107e20f85628557171c0ba81b30afe20c42ba8dc501d6084481a85130bae1c947b6870f2492247457885630cda104426f92f31042215c31192b7172228e4210841f121e21bc773843b086a01ac1f690651e7200ac37b86fb08ea3ae431086b505561a62487c4df15e215fc9798857256e28e448e84270a264c243768f391eae3c8c20581890c8600ac93384750b6202c419582e2906303ac2e3841d0e3b19fc5aa42118e3a176c20e840901d620c41088b8914ae220e4ec8eb6842303ac2ed8409083a1c74418857109ba16d494885df107a202452d8211172e1c1c8288aee842307dc2b885b509ba177c41e88091072207477a92910e4a1c3c336871b0a8a08441d2875b0d5e44743608b8e906315c459f8b4309ba16d41f785df107a2024407903d15a11c7607581750bb6107496a85c70afe06cc28985710bae1c3c2b184110cda1c7452b85b70bc220f4274858e8e3b15c426e85b50bbe20f42c7c57f0e3910a61958e46883b03ac5ae841d081210a40ba85850ae203ac0d9858f14ae16dc2f0883b0cc620c22c7c175011e16140d981eb02da15c407585b5225e16d42b88a5f26a61c1c2718cf6885303ac5c2870701d62df459e857102ea10a43838b7d0b6a15c42e3857f14aa178441d883d0cc6202438b86ed269e3d5a20ec0eb0b1e2e0c0ba80eb14ba10245a28b8b083a2e54379850e883b03ac0ba8af1011e16140d981eb02da1c3c0fb87250bae144c2e390651e8a10747b884111722188c40f88210cc620241048a3911064b7421f90f89107247448f92f08c4713347ba458f81d605d4311808f16fa16d4392858e8c4703ac3118b7d01d605d42c28571200e05b444148d38ae216cc379916725b9220e52b88058b6e44ba311c4090b6a03ac311880502ea10242c2900702da16d42b884e30bbe20ec331881109c605d42c2900702da03ac44190831485220e0758a5a900b15c459e8ae917024a8437985df0e0b17f496e462382ea06cc2bf900702da175c38785130ac610442da85710e4a03ac89785b50ae2138c2ef8aeb1071163e2b88ae914aa19bc95081f70bbe163c9324429970243640bf8a548813102495e8600881318040ba80eb085210222e8c54f221d10265c59035172a0fbc21383970ba207a457880890ce610246d845d1971640d45ca83ef084e0634204866d1b6110a631185b70c0215d42f0883d101e07dc39285d7084e05d481a80eb0ba206cc387870500d619f44028b8915ea4a8421d843d17a610442a185410ac610a40ef851f1a2d2016213867d0aea1374336843b1b823eec441470582ea0e5c2db85750bc220ec331934f03d1188e300817501d60e5c81a862303d201ac2ba8427254219b452b91bb107a203c21e83ef14b5188e0b68a57212a296a300c17522da4c8a2fdc1ad030e07aa2c7c70f17060e94767875a82eb05d49904587862e47f20bac0eb1ffe05d431185c90cfe45ec3ae850105424d9c5ad81790cda19f468b91e523d2313c03b8ada82eb03ac2c385fb02ea3ffc0d280eb0b1e2e545cc87071f0a2bc22c7cfff0f4a20f47b285fb1ffe15e40d2862301d62d6c5aa817909fe070c035858e8bf705d47ff862301d618043828805168a2e6438385fa904f02dc1004805834a16dc30187a115a11c160d2870517062d145cc8f5302ee1c1c7ca47058c062cf4939827a8c03188c07586ff1ea62d542c3cb5d01d63ffc2db9342839306948134175839205d47ff80eb0e1e109c2c385d703ee19f43368bd30c022bc45ca807702f2313c68b8c5923d118062db87a50f4220ec57786631f91072607586231ffe05d421386010cda1c942bc81a503ee1c3c3828af1209a01dc2a081c90f3a1e8c77a8ee71f1e10ec1d284d30eb61b045c847058e4a1bfc85d870f0b9216dc3d290150f4220ec1d288d111a6198c3ad89f718f5163e0bc85bb034a07dc41c883b1dea198c107908b040505d64878fff01d605d40cc839b1a2a05dc0bc8b4282eb0d0c0758fff121e163c1d2862322c613fc39281a50e1e1d6c38286ed0df240940ba470581d63ffc487858f074a1c94387875b0686188c8b184ff217605d40d287050cde209c578470582f216ec0fb934c82eb069423c8b951236246457785b70f4a19bc41e85cb2396202463d86c102ea1c1438a83f9171e201426b8daea2c707dc5c191631701243e7ff862301d6243c7a986ff0e6e4c1a78cc017004e0652487c1a517061e94301883b167a198c37f890f12221c942e492d10d7a1adc85d862113ef10049ab462381d6279c31185c30cfe03ac81c89f701d63ffc31185c30cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x202e1418306900b1aac46b47fd8a2a45723f0c4ef0bc91c7627484ef131d1b7e251849f08da142a36dcde31c0a0aec65f46b7a0222b6a300c0871db513d607f84f5098311b426045d18b664a2a2c7c1a52361161e2ea8fbc8a4b100c29944f181d24412235c46b20f112e62b8866d0ede13a441e931d20391196183830d050a3cc2172c2e509b2440a21cc0e9064d108618e86da881701cc7be43b188da13c410884a10d5e42b2193d10305cb150c257421188da13c489142098e1e0ec20efc46701f303a488440f78f763bd44118839237903ae1fc849a810719bc95b406d81d605d41048f6b0422109c041806d00d603dc5a28af10ce603e40ee92ac81f33dac578867314ba03e45ca81718de63fa47d2871481f33dac5788673123a247c2e4857f1eb214cc37686f70df60fb407c841108262e4427a90870d6a4af207bc1df02e201b40358083042215d4213820901d619f433684e905ca0c9c2db88830bba03dc41c883d107e13d440e880f1fba1802193c40b144d0b965a18eb701ee20f427a880f20322d020efc06d0282077a0b8c17500da05c40ee82110cda109c956417182ea0824108806d0afe01ac2ba85c91eb214cc37683ed0cda1c544378ee7200103e62ba87151dd210e2036c0eb02ea08247b5808300da2d1407c8b950de62bc40b892dc81f305d42bf8083200e063c075806d04123dac48e891f20ca0aac1728b9109ea11b40a980f910f10b96075820902ea3dac041806d123e2474108866d0afe4194803818f055615d42e4841309a6163c42b919d02a20c4c03f86dd17321abc28742ab81b20e8a0b8c8691daa3fa452e406f8b6e4d542ef406d81d6084433684270cfa020c2ba82090b9205d47b584790366077c26384f5055607dc2db85df257a2f546278bd3107220f441f870f1dea2074404880f1fba1084193806d00de119467e817102da11d405b860111060b920b8c5751a2e1c5438d8541086a0f9428f8f29122e2d0c5c787ff02e24172232c0e72046083a210c5750afe3d6c2c742ab8412077c27a84c7010608442e4817501d60aac1938a430817296c19ec6f322b217f4984432795de2b443799159107a202481d42e582a20c4c5a08b430b66456441d883f1daa3f7429186dd07da1abc359911525a62d1a155c57f14b24bcc410883d0bba162429284b883bf084433684270cfa03da0b5cc7d1bfa0a2c70940f789d236da041c175041240d41088575084e17247b580eb01ee01ac155891f123a2e5452e8af10b7619cc33e808303be131c27a814d17224064405880d101e207476a885702d605b40c385231f460fb423884a30d361aac36f8317147105ae2098673072e158495e83970366172439283b725a20c9c1c886af0cc20bec35b833d0dba119431086a3062e192c1718a3881073dac578891d123e109c06c80d1028204fc0958a391f46020c18b818702d6153472685ad09a612fc5c842ab82ea03dc0358397036640d41088575084e08242e48f6b01d60aac2db85e1107a203c33e92bd0e1e494417281df098e13d40a6866d2032364c2c38aec83bf022488d83eb0b5a11c40418fa303be05aa172c5b70bc220ec33181f71e990aae0ba80f7011201ac1049035042215d421385c901d6296c51385b30ce613a42ee883d101e406421d8a59082213d415540f782ea0e5c0d98211041203ac90485d103d215349288187031a102c07b8421042205d41048f6b01d6247c0d985d124a246740a882e5083a00ac23880b50b5e4af434cc3b71c5e0e42210cf6b123e108207bcf6b123e0e5c0f4818d030e06cc2e89251206a109c2e480f702a6446c238919a81ef3dac48f839703d206340c381b30ba24944904854d01ed102e2058175072e07a40b682110c4715d440246018aea17245c7866d082610d41f684650d5e1acc2878b9681ef034401580f7083911d62db912d240d102e0ba839703d206340c3816d0366174492892090a9a082481a82110aea17247b580eb14ba296c2d9866d09d2177441c883b107e207476a8fdd0a460fb420584f514b2104c23a84650a4b1abc3598a5f0a1f1c949684475915a10860688131005610761418c988817297427484270cfa3a02204d13b0a4908463009323042205d41048f6b01d610245a28b950de6143c52e440982ea4c8c0478585036607ac0b68601041213fc10880eb0ae210240fb85b70bc220e441d8ef50cc6481c05b815301ce083c2a291cb15de220c56844099486296c4698a26855711b488d812b097d020e90486810112020c0c3802b08e2034488d421182ea15fc104930502ea08247b582110eca03ac9a3421182ea15fc0d990350a2608242e48f6b01d6175c392870f0ac6084426384ff09ea2e0c59e8ae90cfa15c43378a5503ee16dc2ef8da7107620f441f92650cc620247ee83a520221d6c3768fef0d5e197c79c8d9f0dba3c8c031837706261ff2108c1750afe0824108808f1ea60fdc7a3421182ea1c3c39282091ed603ac5c18ae90cfa15c43378a5503ee16dc2f08db724ca135c1d2914d16fd08260ba80eb04220aac2ba82091716170c2c18f6d0be62e3426384fb0e0e2e1c20986b3250644e2104c2ab041205d407584090b86160c7b685f3098e13ec205928125d62e5a205c40b0cda45045a08b8f24121a04035816d0fc1102e5a38b9715e62e4c34086730826) (ReplayFast.packedGroup 6 0x4536157914380a20db41375141a282328c1588c9ea2830af41598d5e9f270abc07047918a3e00fc0c1c15d0dc20d240c1478f8f1e0b0415d8d7a8f1f361c1598d9481eb06942bc866d09da01cc07a8f9281f303a40fb80bd063204943c7879101f2198c997513b847601b25a1c283168544e611a8fb4a26701cc276866d078a1fd44078f65087710ec7c94885a22e2122411c31f20451efe1168fb48f771fec7c8474b874e1d2a256c7bf110a1eec41180e90d6612b21f9c63707e61aee35d824c904f05b4413405580aa46d2898c2670b5e436a7dac0fb24bd1d260fb8fb5078615143f887f31866198c7f88748a1771c9c85d512f8b6e02f418c8dd48a4705e42914175848a05d2896c059034e070a0f9c1a503ee0e9c0f9422781ce089a7f5c1771fd608043d686631eca1fcc0e08121078d3fae08f811d078e3fac0e04a8790d221c4439866306661fec0bb8201150e0702049c043012644a600d80dea2470fb487a511b8b7605e410151158ec617da887c2371e9544262de80bf25b542be857816d038144162e385b0a1f30b046d45049808e07a2811cfcd106504de0d7822d18ae04dc7d14dd598fa178a546c1f7017e133c8994a8b83be1ea2543c11b078d21ee0d2887a87f71a4423b40d78b5a167c27f83fb01ae127240cc1af20450dce32483728bff096c12b838884fb3c943f2827d0bfe20620b5ca871baa0a4c0b54a8784ba0a640b545ab8ce61c1c67b455f8776042c3ad85ab0b5e13142af822a941f076479f49bfa09217824a9c6f321e107e64df8a0f03f22a441ce90f883f326fc507876310ee0e748e084c7150e0eb411f81771526254c2bc870703f21e7c3bd88730e2e3e0c3768a8b1c163d4c1f690f51519440e77f868d239d21063378840a1f31e9441e8a8702ee451464650ef8222070a86cc5091ea6142a869c4db00fd432e0b68f3e900f1a0c841809f100d42e628b8340989332940888c48a017175c80550b7a16e35826edc2bb1bb542de6bd82b719491d4612b825906151a3e2eb87510d1d42b638389a4a13b19bc95a508b81c21724054508789b610e20e9c1e503a6158a14ec033242e0a74755508585a240ca841c63105861e6282ecf651f25177638385dca09b1704981503d874a42aa81dc099188519960bb8664898313cc26050238462160c8118bd2a04f1acc98887f10fe630cc3318ff12165408e74082249edf1c1c4154eb1874e1d2c7584a059d6a42324cdc0d301b600aa46bc1bb0c8308947b7822a80eb190429c8f57092e15f4877407180ea235c03b8071133501d603a8a04a03b18f420650158d064862808c47b085e0fc2802c2d106c609c2779c4511de5029606e80a50445400600d801301293ffe00d80130121352e01e80411a953fbe0ae81809f7b1b8419b4fbb8c6a0d2c01e82689f4f06ec25785af04553e9628185810be13e5e11d91fe9f2715dc7c94137826e07ec1114f95847a47fa0efc81d1dea07dc0ef40fd89f603f27c7c1ed225207a27c2c2b90ed5218e0ae851f0dc2060443186f49efb35141a28e6a9c1b0a2c14a8e0c9eeb347c1a28da09eb71a7c1f84f598d9a1b4c7524f4d82c607fa798c8390d6635ba258c1b3047212c2774c66f15c533de2b88cf69db3198c41d85e280df15c40374ecf846a19fa63ed1df024917f663e8d628bbb15c433685dd0bfa1c4a765cf2f22b13a060f881ed00be01140554275808e18fc13a4e698a32144c0ce4e538e824272709ce131cb61b2c7294e138d9e1b3474b4dfd85de0f8a2b0c61d00320d040ce8561071937160d7822f230537062bf818f250d36de0d78f6286e70dcc95c4db180b200bc088807a9b5f18a412783f110021f326cfc1e301211ece7f4817f105e1ecc100443b8a7e150c21d40578afa015a34ac695055935be40e8c33095934962bc87169a2f05b49ae4c999bca37cc1488dd2990334941a48df698fb364414b8da697ab35bc688851f1ac92d0e006913e81f3207477a80f8922f16d427285e2904b171c39287428e9f058c0ca4589877a01b2257c70f0eb512b625784ad0a8242da07ec0fd168608d42cd859f097e157c11144b187323e9a10ac4d9087220e448b85888427085410985430a8a164c2ca84b11f2e1d3a3dbc467099e03a42de80bf03ee083c41287b70f761fbc3c9913097a706bc1188228971f005400982c7055a185c1a04b89805e1894240843107e12e066d683db1b212dfe087871d09da2e0a5bec22f03660e6476c808d10a52d162db85e0859f05e41674969874e49c23acc6b316bd10e640e8ef5087114ee18f915a81ef1eec07b88230a7612ba2c4c5e30bca16244b4432781d23bd440e880d074a1d6435783268b1b203441c858c968708d492d40af8b5a02ba59fc56923a52cf6266914095eb04646404aed8a2639a2575c579219527de2e3914293b30264002474d874e1acc3a5458d81d213643a685e50b1a162429d821321a64a724b4c53f1049245e2c685e2904b03a441284ac85cb03a426c874d0bc60e9441c875b1dea207435782e4921f13ac8f6474d89b2178c40688388e973bd4619874b0e9a165492748d792d201cc57b4277a2de4c9413b487987d60f9c25144f58d8213d2418c74d0a82496240bcec905ee0842406c81d1dea03a410a82130a8642122e8c5710ba113e638783b709564bfa079c4f901e5)) (q (ReplayFast.packedGroup 6 0x7e44b98ff495ff344c51b496f8826134c35991af21651ee6039866d09da3e0c43788711dce0ccc21d44a9946e109c58484a9047e2162254c4a9084e2c242c08cad0f72443c42c47b9873a0902254c427161216046598579195a170c6898a3901721d8c254823f1d8617c40d284c709ee1ee44b7817720261e7440e897109e22c324b7c96f15fe1edc58047b98e0e1ee44048f651945344e1de88589a2305dc2dd895299f305dc8d04cf5a5e62082679c17f0de61c1c2dd90f0996732b44ed46f98df242ea656ca3723ae2162654c66d1b7d2f360bc8bcc994715e48098d170e2d32860bb881096472c8c48b4c91817e245c7668200989f0c7c1e34c4d873244925d5c74b17551a6638786989897136c62548319866207435984db1061312e1d38212895b0e9440c42138d6612b4074821296132c2442c8a3696132c242c08f4a988f066468f4c458aa23d8a5ebc4130d6603a48af914a95172a2c7df4bcd8aee3de25c4c3b920f52d2e2e08f94969346cc8b74b27874a41ba1a7c6f3069d2c8e7669178962b0dbc8ea4ad79df2070a56ac6110e220d041c64a8d808a435a431c0a31d510d3e7f4817f069d209637f882490c3383c14b8e088fff083c41c853f0bbd1ff625d822a833701140cd45d1804a00a40ff87fc899705ec2e843ff8afa3ce47ab83ff106d12a62e18c3903f30ef405c823703f10e0e1c183851685125611f90e886e3475402a826e859f16ec16742a58b7a2a32129d0130f3a1e7c77a866322963efc59391d91645094626984a8825f04bc2689044825f2c6c2658b14807f112c33c4035806a00fc8cd40798b621c947714035807e00d45a48da2807f00d41b882bb056a01e4157803f025e3c0c654412f86c63c8201fc03f1ac2327c6b2812f0da2359c24980e0825f051c3688d66807f04bc6b08c9f1ad235941e9863d092a359c3638efb1ad900d61b882bb056a01e4157803f04a2094c01a812f86c63ddc7908cac806b00d431786831ac2327c1e984951ace40443ff87e5065e04bc67980a10549094e8cd803f04a6369a3c0c5c70a710b4e317886284a70dc415d8ca7055e48d2128c03f06e20aec15a8079055e094412982d3186248d462742d3855e48b46d3425380f2311403c82af06e20ad46b082bb193e04fc5c4832e84a30b4c6b08c9f188a0f4c91f403f86e20aec15a8079055e00fc2138431085a094c12882d386c63c841378047186109466b08c9f188a0944169476d8afe3ce2129c03f085a10c4213837105760ad403c82531ac2327c12882af188a0b4e021876c84a700fc218842706e20aec15a82af1896364465380470f01094609f8147189900fe1b882bb056a01e401f8d61194a3c841b18d90807f0dc412882af16962f340268f2105a60db41ac836304a62b5467c80a110c235d4329805d17ae347401f8ad71e0d2f5e31783e51a2a00fc31687ff0ece05746ce4861827e018482a809503663e7a129cb4b179a3c841b18c4b16962f34790836304a621846ba425396962f34790836d06c634545a58bcd05a60bc412986c51b95094e5a58bcd1e420d8c1ac83430c5e18b46ce82530ffd2f361b88b4b0c5e0aec1578bcd22da09bc8428cb300a230c4648862d0ffe3c941278ca105e21b146584bcd86c6329a5a5c0791696357417886c51ad92e261ed8d70969701e45a5886118892d2e5a5865300f20dc415d8c9f0c5e0abc09f8ad519e6038423c805d07e21ffc7928f06969701e41b882bb193e0abc0168035007e3114688813f01ba3ffc0ee919a95af18bc7ad87cc95ab010c09f912690c310c401a869f1b5d0dc66bf8b891b02218403c8d5f055e0d8c8b68d8b06c618bc213826f1e4209c40288047194618fc6898c470902361428f862d0ffe3c947938b4b1b162b541498d7306ee0dc256acad51ea62b5a316c03f0c592e2603c8d5f16930abc781486180f2357c1578b491b0a21847bb4b4980f2357c157914317ae311c03c8d5f055e3c0c6c084311a2633d4651848117121ffc7928bcd10c247546c5851f1afe2d245a5c3491afa0ddc1278d7296932d2c5a485c500a933d60268bcc97af01e46af82af008e2f36137886186c635fa3c0c13f0edb400406e4079855e0afc15c82c31af6328c03c8c47027e460c1e9832e80f309748cd82bf057235ec34d83d304ba01e48b182c319460abc197876d028e10bc6c1476d806618c419781470eda360c1458d7305e21b1c6c4476d821e04bc0a38cf51b0601643c09010892b051c19740798d360afc15c8f4f1af601e468c8d7f07a646d48b3834b1f761f04793815b06a60dc69138d7c82b70abc1d140798d362f5c15f82b90586328c7a78079009e00cc6bd8bcd0c621db413487c10f8a21840ad8d8b06e212520adcf27037e3d541ad8d7d2376146c0cb815b1f7946ee37086f49eab06fc0ca815b02ca3ef46be4f4f85320a2c6c28d730c7a3d3a3b6c2af06861db46bf4495809e3ccc2978495091a06740b187310b6101e615c82c319460afc6bd8631055e01e41a1876d230501e60278033055e09a43e3877f1eaa01e4087804f01c2449c2498cf50232360a7aac05919ea028c7aa51b58e6e36328b1d1631ac9466e6b19183857235fa8b6c2af23a93d6e4008f5aa2cf362c15c8dc697af2f2c15c8bd6a2c736cc15c8d809a333464689515d8a3e36d28adc1dd0735) (ReplayFast.packedGroup 6 0x214233dc2bf0582327a2fac3450692381a292c5c50a49179e28385f50a1516ae6fa82c1197516362d5858d193116ae4308dd28b1b0a241468e40887309640da84392476007c0828ede8abf31e41458df889b3356c69444cf926e24f42738a0a887309640098025015a3b7a138c27104de181c00982ac876718c48fd42439b2e090c36486cd1b79090e6ca86c51b2508f60dd89d2841337346dd86c71b91080e3048fd683e71b042af41df8d8206bc1dd810b0abe08ac2ae9090817716ec05d817d0405049618a9022821b3a5c74c86c51d3503de2e185f715fe160c1204079817a0492037c0f7121a1c1c03c806f12021d8c483857109ae179441c8c33218e162c8e588ce81ef01bc3af807980de1ffc10688f101ee01b408685d32276179c44e88a90ba21c7c03c870703e50436036820d120e357c3b288a9106620f440483e70a2a0fa4309860b0bae1c3c8058d6d03a616140ed890311f2233c33d86731cf234fc28f871481ef23c403787ff1202223407b890709b2163410a83a70d5e143c48640f7911a23c462580798eba2432037c8a900f2241c03787ff01ee1ffc03c8907041a2404012801f021a223407481df1d8623e4962866d1a15077e4468019004a037c6d18c8e81ef23c489d889d03ee318447c842b2072243203cc06f11e21ffc10689010a2a0fa403c806d1abe22a42db88331072135c3a6890d2016161447c851507d2184c30588cf0cf616ac339890d1d0e0794805407980de1ffc2ed820d048e10e2037c7ff041a2404012801f00f205b407b88f9258a15d4269866d00de077c086888d01d23a7411e8cfc83bf08fc1d9406f81ee23e448084d300f205b43ff890700de22a207bc8a900f205b43ff890103ee03dc7618c6111fa22342678a8a81ef1ffc03c816d1202241c26b806e80f31ffc106890100f2241c2b884d711522d1441c8ef5103a1a2c0ef88050486314c44680f709e21abc104890c848709ec48188a9113a090c0bc84ff1a9d20163458079120e22a42db890109ae23e4962866d1d2e142c11c8c911139077e2b888a9168a20ec331883909ae23f40ef888d047222746508d588d1718644808613075a2434361868a88731ffc1068901004a007c086888d01d233fa03cc07911510ece47c92c522fd08f611e889c80f3009401487ff041a07fc1f392431206174c48083eb0a2a184c2e191d7076601e444e843912191ffe402889d11521ffc4838d7d120605e400c8029032e240446090f7121a186430986c30d66346c11a8cad09b62232402c8c1035e1ffc2ec89070b0649ac38785c31202243435986190c261b0c2c1823107ce32a440288a924861a044818cf311c532a60d7823121c5201640288f9258a32a243cc82110fe25ba402cecf108e22348338da319611ffe46089010ae234ec3ff81af045e201447c88a90b6e0eb448683ab1ed208a444680e709b23cc42ef48058ffe15c44808db71b8a0ebc44680e723ba22a42cf81f50b6e178441c883b103a198c8fb88fd040e02dc05e880510f11ffe3ff88f9113a22a42db8c918f42233a3ffcc910ffd369e0bc90988fff22743ff8d8512051ffe2b887ff2131324664889030de635661ce88e299231bb41f3857d1ea614dc79c88a911fa05b42cf8c65046632444464d3b918215c448083e707d234ec44e8d591b4e01ac6d785e1107a36fc3768dcb120615f422f85370cd24c726e5c89d0ae236bc2f0883d1eca20ec33188a91fa20684454889d0bb60ed432081f51b1136fe2b88daf0bc220f440485d907d23494864870303763d144819025115136be2db88a89b4f22a42b883e70b6e20cc4df883d02da05e44048f65120609942be93452191356644e88f909a247b441e8f651012411c4674d3b918224044548833107a203c40481af0ae2176c2ec8d590e361c0c2a0926b0afe161448188f909a210d41f788fd0f7e34ea6acc66f119d15462a886408427136c1094ce181823382656ccad1ab1368e45480bf11f9362e0478eda9aff15bc6bf47ff82f222a2338c671203110e60bc86b31ab103de2db81f709b203a407b84390ffd36262db8fc89b0316141f383e91b0135368eb8d7c995b17bc6a643b38b86174c1d98cac9b0b15f46bdc5c707ce00640148d7b0a65360692984589af735ec79c4d7fa372443488e4d3b8b920f9c00c83eb004a142c69d4d7d87ce006401492431c1635ee37f81949aeb381467582b71c6135ce11a917a9adb14541f4857f201535a62a291ca9acb08d49944d5f8bb609126aec3b91f4d34ee24e849b0d560372640c567213d31f663e8d3b068e320268cc5af0e85331678a9224996707dc7879012995b1c942e84ca38afe14ca63ecd3b1a860d146fb4c4584663ed2618c5a70b46158a595ccbb198a0ae466b4b0d98fa177a584d34904012c162e38f38960317042f84aff8b8617c2549c70f0ec9278631384310c59172e2db91cb0a8a172a4bac68323f125ce0898c308fa3332c65d82b119891a2e3598dcc895347d46a04253988a443a0fcc1f904a50e2e392868a84a740e451f8d13207228e43b191d713c215e41c58a93034a07dc25480b9047e15ec1ce8975160a05dc12944a9a3ae27843b191c1165607243e8438ba3ae27842bc910f046e31941ce857b03ea2c141c58b2a83f32bfc51c876309521c1c6598cad159a19f48a28dc3047e))) (q (q (ReplayFast.packedGroup 6 0x1c019826312ce25ac3e384d1258d01ee042808b06562fea02dcba901162fec1778bf5051600cc03d403f81162fec5d48033007e0bbc5fa828b00f500fe0458bfb17fe364c5d48bb900b2016c0458bfb000e00cc04282af0b5216942a98557026204845e582630f8e1dfc01f8c0100fa109c286850b098a0bd41158c6080fb00cc2d485a50aa6155c03e824d037e11e4124850904560bd4262403f8b4a154c225863d007e142c32b84c48263022c6a78bfa82432ea41458bf501162fec00385a70aaa38bc3b28c0c80b7022c5fd8007175200cc5ff8c050532098c3e3877f00b6043c0908427086609a40398c0317662e3c1798bb907a6169c2aa8c0d0eca43342854121980a016c5d4808b17f6001c0428bff0b4e15540908c090d8a303460383e105b21d945d982f30eb50486602805b021e2ea4019829904c61f1c3bf808b17f6001c5ff85a90aae04845dc805900fa2f2c0df83df04920bd4115412181162fec6028ba900660a6403dc2630f823c9422d405b975200cc14c82630f8e1dfc3c4808b17f6001c04282af0242300c03d8c0900b62ea42138269176604c423c80c7013a2ee409d86b08263109c6a7850c80f72ea4019808b17f60a6413187c70efe048460187c11e4a01ec32a8d3e80f701ec02c845b17710486219805b80f6016402d8bb905de2fd2045c08b180604843678c088243022c60181210dae3012090cba90116300c0908033052a098c3e3877f0a26195c0988d5904ae005c5fa805b00f6109c217901d180104c60458c030daa301a045cba9062604c4213808b0cfa3012098cba900660a5413187c70efe0c4c042825d19fa2ee40988bb305c6046c03d805b17ea101c7a88c0482632ea414a803304c61f1c3bf8cfd17721f0479280070262093c602827f096a302423186c917ea3d44603427f810a0abc13f424f852a00cc13187c70efe33f45dc87c11e4a1b346048303049e2fd2203ccf317f5022e042825d04d2195417140078116001c5d4427f88f2124c1268c00832f17bc606400797f6065c019829504c61f1c3c487c11e4a021415785a50a26166460181210dae301458f8427085e300431e901d080e013c23c84a11766320c063864f0cba001c13f8bf4963f0484019829504c61f1c3bf8cfd00f62ee402d8bf50cba0c0c7a08c090d8e301a0cbc197181919562898427086230042488dfa8117051c60681970115098e04282af04c5022e5d48033010a0abc045865504c73aac13186350c560d0c6058d5f1809195660185a50aa61f043e38f250efe116c5dc84bf00b204644b384d300f5116e17b82ef181219545fa41978bde2f2a0a3c32b0109022e5d485530a920a641458c0517ea19f432e845a810b02146068d97032e07e40458bb3065e16642a48147028617ca134c5131a3502166068085159a022c5d98b1f175200cc6cb8cb10c6a065c6ad82690f821f1c792877f1b462fd42d385551c5e1d926d1c05b049e301433e832f084e043c03d4b1f810a30346cb8197159a022c91f8bb281170b0c39c8c06810b2c7c6068d97032e16a42d385a50a2a14642aa867d25821d941978e2f17ea0a2c5d48085026a04fc045908e963f303439c8c0719622ffc2d285130b323014146829917ea2ea40cd8bbf1b46010c0248bb31802128c161851f09022c7a6d1cbff00c2367c0cb40b58a2a146412b8061005616a42d29055012204d405a419b8a2614641b281dd0335367e5838bca9b2f065c5ff8d9387be2f2a6afc5170a26320265ec1e31795065e6588bfb032e0afc65e8c069ab70d0c1a58cb7177d065e5fd8acd17fe30341eb8513052e0a2414a8859180a2fd45d491f118020ddc5fe86331796065c5df4d598a2e145431c91509a9f053c5e54d3f8d8a301a04bc0430aa6152404b80910282116269dc6d71805346e2138431086630048908c0299fb016408b807a99e71b341818c08998f1b4c6034cbd8e723032658ccb1181532de0258e6899631cdc6064cad827a2f2a0cbc5130a3201140cb42f38222046c5dc82f317f532866508bca9953010c28a851901464cda650c5130a32065e0eb81968a9715242a54c9fa676379c1598e2699334cec7214c9199220af416082b31bbd32466488cbd0562331a648c2b5057e32da5cfcb9f09ce138c4ce4b9f933213bc5cf447b88f6337c748847f1d2911ee23d8e9908fa33aa23dc47b0902338a644c0f7048d320631d870098c313cc12346858d0a195478d82a28fa31f446308de505663772630c2bd056e3872629d141216d01e618e807890fb15c443e424d808209325c7c02f24411e462b38da68c6718cc3c843f380820fca291c56d0a452c1e0a48d9e951718c47c24a0b8b6a32023b7c5190edd0fd631b83f493ef0ad480a462d8c6618b249bc359171d1d466eb806e815f169405745cf859a4cfa16fc2df23c1151e583806e881715d420542a78ea20a9a143c5ff050d0f962e78546838f15dc0e3400f87ca003a278c4db09e110262b58408920715ac82549018afe27da13bc5c504ed23062ba90508843139c21044c38ae6130a3b7c5571ff115be2b7876e913b15cc809486186da01440ca43f580820fd2402ceb9255e1ffe14283908e9b010c893424d8c6e4644126471f9d42381414c8c8886d301441b4826e84f3001c00182791d55045601c847f022a031a345c35d02d2) (ReplayFast.packedGroup 6 0x1f163b883d507ba0e7c3e28289052a097c51b89db02ee384463c8d4500c2478a3e2c3d507ba37e23b8c3d507ba0e7c11c87711bf2097c19189708f630afc66b458d801a19642c647979bca34cc1a28e368f13008400a80dc8ee30f641ea83dd1c8d1da671182b7199d1cb61618cce8e5716dc384ca8f040d1ac600991c68013029c0044685997e37b41598de28c6f0f641ea83dd073e307c6fc8e4718420ac431b8e290e821ccc881465583ae192e02281948b33016c2cc4649858237d2322ce8f1a8a0d2c6fc46438c0e182483482ac8b470f641ea83dd073e0e742d1873d146e475472386379d160afc6fc462d8c9245522d1c39d14820f541ee839f1cd60f541ee929306920d1c6a291431bf1165e2cb85a30e85180615c8d348b4f492c70e45998d1616c22aacd2f1a5a0afc690455382ee15e458445178626474415f82bd19d514563618242893b04c43a791748927124c1ee83db1b29124e6e483d91cc1118e0c881e888bf32ac0888cfa88b700848f54089847202240f4444b8362180221bc833107e3f742db83212396388487f8c3a8867162c7cd442f8b6e4c4c98b912f03ea039c83e440d992237a470f82b71999101e3e891c519310fce05f87b11036430c8bc43f18c5e0b4c40186a087c33b0495343df96560aec1618ddc86df110c11543699c8a37941a38e3686ab171c6aa432983760ed488c42f39c163cac79f42ed9da22cfa16fc3d707aa366a16cc577101e3d9421b42d38c5e00ec1f8427f8c560a647554273813e0a2c15b868484d717242504269806a32bc6c382b71ad5098e2e29058849f01bc7b086c2849b191416e8f04849346a40cc419b8e561cb463d8708832f10c41f941858af646a20a3c01121a9050e0bf817713f504c600990b0824306cc5a183928233202496e8a26818f05ec52d40b58c7a18ec79c4097802a0252045c23123fd02167d181ea80fb06bc118822480f73e94120405d837603ec115405b8a3242e2026c3b51031012610e8139048d01062c68acc806325d478a80c6800f001c5f080410062016c13a4031800e2f84020804700622fec2d285130b3230140268c0100ba2ecc03d8c0b17fe066c1b18bbf2546147c60384a309022bec5a78291009101ee28b85130c920dbc380405d80ba001c7908be080bb001c5f0805b86c62ffa026c00717c20104023864b009a0b6c139404d8a26001c5f08f11008211343258f17008e16942cc84a105ba09ca020c03117f6001c5f08041000e2f845ff8363175200c45fd85a50a26166431f808b18163c847bb8f2325762ecc16e8c0109462efc60384810a3e2bec5a7828f00930d245fa837717f901066028041180a01240038be117fe0d8c5d485530a9241c4600845f0862016c39e92b1181601345df405b98022ecc0188bfb0b4a166460384a3058248aa026cba9000e2f845ff836320e23004218803117f60a6c289851f15ed01260188bfb000e2f845ff836322c2331a020c2dd198d00c60038be105a2001c5f08b15181600c40038be106d22ffa018c00717c22ffc0188c050c7e4012018cbbf000e2f845ff8f031802147c0208ba90062154c2ab85490cd210c422f8049037e07ac1ef805b1766013416f826f180e0d0c1aa82d317f9016e2898b190b4a166405b805b173a12740a7832e80b7030c53240498aa61524020866908be2ea460084310b4a144c2cc80711796050c0a78bb31806127423e8b9c80832ffc0038be100820d8c8194041800e0b445f04007800e01f45df40079796025c5dc803d0082301402d800717ea0a34329805d232a098a003c00702922ffc0f1809907be01042a98549016a012422c85a90aae0bb411581970491016e5ff800703c6025c5dc805b181600f40208c05010a09745fd807b052e010c09e82630f823c94835923d17e9025e02d8c0b0082001c0428bff04ba017c0908bcb03c6046404b807a82332ffc00381e318020974042811900be010460282af0a2e14542a98555160e026404b8017084e2ecc17b82ef0cce2fd4146824d09023ae4603412197fe001c02f803d0092367c0208c0517f60a5c131812119e62fd208cc135025601ee39e82e280b7001c02d807b02662f2a03dc05b010a0abc01e8041180a18ac1a5826b0f8e1da4003807b02323004316842d1806052c5e54119800e02142d485a50a2a1464024812117ea095c0309267211d01ee0a3805b810a0abc01e8041180a18ac1a5826b0f823c9402d8c01023201ec5fa412180823014329828d000e01243e08f25010a09742898bfb24162ee4090840d089a34ea090c60d0c8632a4171407b80823014329828d00f6482c5dc407b800e012403d8bfe8233001c0248bff00c232f4048405b810a0abc01e8041180a18ac1a5826b0f8e1da43e28797000e147c794862d084e11e42898119131101060038085055e2ffc28991f11802010431b805b00fa2efc0458c0b0a3e26241a5826b0f8e1da43b88f290c5a11e42138119813240040df8185017e46345d9408b86ce357a03ec007008a328203dccbd22ad016e003805b0a2647c46008bcb04ba2ffc042800703362efc5d9810f00820abc0a581490266300c1718bb908fa1cf404e8c0b018e3c34794405b995a001a01fc14d02820b8a003c00701162fec04283290241001e03d803f18062ea402d8bb9023201642a985a5097e)) (q (ReplayFast.packedGroup 6 0x7dc5544bbf977e2aa259fd28d0a1127665bb83ad16f21c1c40d8b6d0b6a2cfa40dc5e323ae27bc2f185c113b2211c5b285790cda1d8c40d8b1f1312131c279807316e6370c80c838b101e21e45bc49d993de293c2f1823f046e262455481f7034a1d8c7618b6500e613b41d68b7917ae2dcc27989d8977f1c1c84e8ae28bc7178c5bb4bbb84022ee6801812896571c1c5954bb389de3eb49024ba9836a445c1144b298b6e2ca25d2c0bd06324cca320c0e71091178e52786410bc62d6c7ec8ae28bc7178c587c3ad16f1178e2db8407131213bc2f1883d101215c47e78ae2880f0ea41cc8239065a0f8c1cf8407161d2e766278ae2971f02e41f14b498572398259bc833108a1fec98844c5898a01ba57ac66d15e919065278b490c822cdc41988450ff62d6c98883a1161d19065a48b5b106620ec33189ef0b6e176c0bb8fe10c06277410283a5034219045544b53874a19041024b4f9ad2403a2d1c0b90b4608125a4c3ad0b6e2de43838b3fa3962b8a068c0d1206119060fa864090db02f410044d581d2069426a841320ba21b2595d1ad10f12c7e2e191148d7715d41f246718aee01dc33843f58b0608c40d781ea82871aec1fa40c78286031c4d749bf8ae626fa1efc3df1c4e2cac15b8df4963b038c8e14b199cca381c14a8c8a962f15fc0ee8a0495f72bec7354b1397762f9c1a48bee9613373c1a58d1e95f737e41a38e8e95ef33a41a48cd095a737e48a38c78897b0fa41f584bd00dd2a3e1f69288946b0e740448a3494f740344f4412f825e2c9458e84dd162d01d67af807492eb1bcc53c4971804648e2071c021002a038a3e2c7c51a4521ae28991048fa3187c385802b067e1baa3c7d30f1b351d7e71182bf1c61169e6f188191bd90cf63e885a684e30e641f1419d803a00440ce423381720e7c1ce87630ebe1ce41ed840712e208cc522827116a508ce20383db07ae1ce43af876301720e7c1ce89750f1e29ec1198951063a3642119c1b3117a22ec2588a6909d208cc19e8a78846715fc119886b14cb121c053843c8f1f25c41ed873901720e7c1ce8a6504e32c4c2db81f7040e02dc3c78271087929964ba8971080e0f6c1eb87390ebe0f3c3b180b9073e0e740fb918b174a15fc7dc81b3046631340c4818f13a6121c21e8061014e48ea4bac971080e0f6c1eb87390ebe02e4532897513e529965c08317146525c620383d70e721d7c1e7876301720224556897114a50cf619e8a3292e325c45bd49fb82fe16ec7698fe892e327ec4f986030a8a25c24fdc1af04524774485890d1d0215fc2c28b7916d219b40b8485b9c6e37bc15f8e66880f022439c876301720e7c1ce885b07ae0f6c3838971080e2b924bac55321f236424b8c5b7170236a436986d519ed259e274866d19ed238e88b8ede8b4f169c6f248df8de628ba42dc3db07ae0e7c1ce840714491d362bf8232880f097c18b84071bc9121626f83ef090919ee5ec85b0890f00d433d84871b2919ee01a8d86890f0ac46b5443d887a19ec6b582bd195d10f66b08f6719490296021874d01491036648840c86bf042c0374089873a02e41af8a95087a2ce4520848713c616dc8df883b0cc60222408c1f50b2a40f48ee4089835e238c46f83ab18ca0e640da822903ea274c102820700ca05b405e885b011225da243c39d148202e41af8a95087a2ce42db8487166646fc41d866310222cdc2d18967040920466c485a383ea3192243c39d01720d7c54a843d1672290424389770b6e46fc41d8663264e07d48c34487873a2904061839f01720d7c54a843d167216dc75684e51076198c3f79327040207d42c9816d02f23acc2438b3707da00d42e385390a663bfc398854a887b29043b191d7221e15ec0cc89e323022cda1afc39d017229042d1897706be030c599881b167210f42db91bf1076198c408896782da09ec598816d237e1c4e7fd883c887b0e7405c8a410b4625dc1af80c31666206c59c839f0b9202dc1d68b3b03ee2cdc2dd8567237e1c4c41d883d0e720f5c1ed8663101e1e3c4088d891dfe05b44f184a304d607a425883ed098e2b4c035843d16611c4e59b85670b7607dc38391bf107620f43318809102236240b689e3073212c456781e9166219cc6e1871323e2457240dc76322f50d7e1d68b3b03ee206c59b85bb040e1ea440e8c3306be2ce42e18763092a3e9459a896f16610d7e0fb835e8b4707dc05e85a3166e206e92b872b1671168e0fb85bb040e1eb47b2835f1672170c3b191d71872278c59881a517990d7e2dd87088467171c838897081730e7c1ce823320e20f541e6835f22e225d405c929f160902e61ce839f04660d7c4ba85a312ce206c0fc83bd01710d7e1cf881b146e0e7c40d81f912ce0e74119907107aa0f341de835f017302e411c8b0f02fe1bcc3d987d504150d7e2e387810a660d7c94f49759e0a1824425497196923ce24b3c39f073a2bf440dc39f073a08cc1ec83d5080f47147908271193e101a40cc2b1056a3812401c2b1057a33223b4c7691bd9103620688030586376a401ccb90572330a3e8d24d1bba0ad46fa47c58aaa0ad469344a9857e12a231bcf7d1bf108ce1cf82330c6e2b323b8c1f7017a1c22119c233073a0e7c31b8afc84670f641ea83dd1c8e0e7c1ee83d50f8a08fc11987711bf20a5412f8a3713b62c4454481f720a5) (ReplayFast.packedGroup 6 0x13f4386827b1ea60fdc120904f02623c6437b87350936467c237909301eb188420d865908b100362bd83bd150e315c5e6800d036e03d43dc8707153d06de54c8cc3169900362bd83bd021e2a1c12082a11afa16fc28985d319f63ce47ab9301030a122c78c81b702c64344388800d073630c25e6c3bd021e090415084c719ea283c4e98a08950f2a1c4e98b30950f15ec2df8cfd189205dc0dd90f71afa144c2e983bd150e1bb47ab9301179a46ac78c87290e2200341c983a519f20f043fa8f65038201cc5b44a87950e15e45fe4cfd989205dc0dd90f7021e35f42bd85bf0a26174c7f58cfb1e723d5c980818507da100c5468f1903f6345c67e8f910fe21fcc61986631fe22da48638b629a2f11b420f90d099fb01cc16c87f507820e9441b85ef000933ee54385790dda2ff68648bfc989327a44e9c4ed13a52ff6192902a853b0f043bc8d2485170a2c14e42df87a60b7a403c2b9100d04561618114827704ec25a40098596002251ac39f146909fe019827e85a71204169405d876a0172291c5bb0a45296e0388a5a8a4b15fc29240af8b4202ba2b0c0290ac111965fe8464881713b42054115813a04525d6c325226505ae035816a92a705ec4a94973975a312408b89728a632a8c2988a7e99eb274c4e24cf381524c32668c3c70fe61fd4331880910da345c6924ccd80d60702663d3150fe5330e2bc81f7216a0e9c37690cb013530f60898c3c941f0e9c8d083c126c205b43fa853f1e7e202488349d38b7e15ec7ea47558a2615ec805870f076e4b443aa865f0d8217bc4e9827b07ee3d4c0eb8f4693a706cc2bd85d30a262d0c09081ad13a621445074ca9931a260c6548986997b19bc7f18cb10fe932e61cd8b72996320246468d170e2932be1f98b70995b4bcc43c4ca990f216fc2bd84d325e52096337927d1fc51d5e26685bf0af633d488e4689a38216fc2bd85130ba61c944128deb07421ab487e868904361d5a650c3bb0335327e3ae88770dfe20942488e0a99330d6c1ae8f3e99070d946414c91816a19d2413cec309fa09ec413904e99070d9c79f43298216497c1da81bb13b24d7c19481930bde469a63dc70f03e50ca62df857b0dfe4d7c7a48193031618346f585af06510fce05f84e70b7a3e443f987f90cc60fcc86f820093df27bc9884c6182da4d7a62bcf890eba041c1204a058dfe382c9af81930b861d74412807b226924062bd90170476281480344c9831e06cc1da8ba9035e063c0c481d9110a0a0c4e94085a102021220fc5d50e22107a262d19f23660b8a1f5c467099102160d7822d18ae02121f4c3e907d6131235ac7250ea61c3c0d9857f1bd640d42898f710d6a1bdc48043558e4a171c1aa8f3b1ead066e0cd8f9c989f10043c04c3f89c63b649934c3b9802497a4ebcfe313ad14f61d2853c986316fc79f8185235605841c74c0d8fe21fcc40e86631dc1145611d92ca8a07382c27d85030a020bcc89a90770c0a181c28a4c0b9b1e36641a38d60826704cc8ce818f03dd132626490a48a4b063c2924c09876e4b442ff8b0e980f0ed40da4c0585de3afa601cc3f122d30060c4818f222d24065e6890097ff167c0fa8dd08a7b465c41583c10a8a14f47f64bfd84ae09641834bfb8b0606bc1188397076a439c92f85ff021601bc740404d872e01325fac1370be52fbe93d83c697cf02fc176c2ed0401235e0fb83a711ad2f867f18ae697af06bc5d2c3b5071a0e4419d828311091d261d38748894308c482643f9893e12841fc90be91af2e940fc486d90da07e23c6c3b511ad03b63c680ec844706bc1168c570446167c0fd87431f460b5c0a84bcd8d720e8a5e5c3a110b10d6617d835908192efe1d081f881f3136c07c4b9d89e641625c4c39b0d312de61a9839296e71c3c1dc924696cb06e47d041ad803a06b489f4b0f8d8201bc63d4aa9864a0c844b5481ba6822d9c9a084d316e91ae63558fda820f140458041038206041c01545e38bc61e9c40d80710d7226241928b0f15522b8c11883b517a62e74073810b0fea1fdc5b9880f0f263f9c7f28b6d108e2d92587cae326b240e45bc46b9a2761a8e3df8aa881d711b410886b90d7e4b8c31086a301d527be810820080f701ec61c481b903627ba42ed32b2621206e3d385e3103644e44c481bb21ee0c942bc83b516f21c1c3dc8b6510ba276608591a31d8921765b98ee921a5206e3d385e320722aa44148b7890230e8493c40d78376017407d81bd01ae2122210c42110ba4b323fec79d0f3e30cc33187b79fe2431a3d3c07116b519c60858ec68bf313b443c880f097517ae181839b072117a6337900f0a8a49ba25dc57900e63f0a203c3b903761c3c2eb84fd080e099c89882290b5216bc25d800b0bd2158a203c3b903761c3c27e85ef0bd6002c5c485af0ffa30c21f2c67100ee1e9c409407180e2293a129c54121c901c6129881b00e2475c1d683e516ee2de44c48b291076198c41c8c3316da02fc2de8811040d0f966db807084a7206c5b6825313122f2c03891d716462dda129c071080e2c3a038c071149d024e008912880e30f944ec87630b8608dc61c881b16da094c4c480bf196a024c0388c5087cb27bc55481a513b2170c3b1881b16da0f945b9849513120eb45df8b7887cb170c3b187b7131208fc2fc8f4b16ca15943368dc307162de438383e49797))))) (q (q (q (q (ReplayFast.packedGroup 6 0x209c55288fd11f606bc1188ba924c60e948c48b6a81df020c006857b0b7e3e441f989d30fe223e455188f516c206bc1188525209a2ea45b183a51061020e81c83bd001a020c89d898d020615ec2df8f9107e61fcc0778b7082070ef40068083227626344e98b68810700342df81bd0106405c4aa85bf202e3eac04581af04621d7444a889702c1020e0de800d0af616fc2e983bd0212040c041875d0e4a17c47cb85d111121ad428340838af616fc465896116e22b0428a823b09be4bcc56387f51042215c3ab83eb0d5e039c0d989011b822a140c4832101060efc0fc83a506560a9a081c00d0af616fc04581af04621d741508dc1098e4aac0c4829d01fa22544cf889725e6040c3fa8bd3074a0efc190896c853b003411882a12272141a084c1bd001a3dac084903912c10426084800d0a4a3dac2df808b035e08c43ae889502c109863ae808a837b15ec2df8f910fe6198c0de8827207232ba0dec57b0b7e0fcc4e981bd001a40d455d8ac10e4a1d547c441bd801a16fc04581af04621d741508dc116e2042427e892902c30ed45d441098af60f9c0378547160a1cd48ec40f58d661b7442a881d186625ba077c663104d00366be800d0dfe4d7c0b6819303160a740778cc301ea22fc0b08f53154a04248ce81bd1f8a09843db8aa682130a740778cc301ea003437f81611ea62a942df857b26be05b479c83ed12aa042453f4161853a03bc2df857b198614c407ac5bf001a4d7c0b686ff01ea3d4c76783a103f22c2c4f7410989ce43d4434879f0bd103d614e80ef001a4d7c0c9816d0dfe35f407a82f30c1a0ccc00686ff01ea0bcc306829d01de1c1c3a28d7d0652058207ac00d26be0a7407787070e8a062c0c98d7d1aca06ec1da80f5110a04240b0cca9064a0e8466840f591ea1ee444540ef81de0ef4006816101ea2dc455681f710ba2efa07ac3bd001a03bc0b0829d26be05b437f8f530d9e1fd49888bbe81df00349af81930dfe35f42bd85bf01ea0fdc22c8ecf046a3d24150860d098e140c0778313074a0f143fa92f316d1116600680f507ee2dc414e85bf0af61bfc79c83ed26be05b422c8cbd12d9116605f84e7218a21a43cf85e915cd0fde00680f5053a15e49af816d0dfe3d4c6b2845903f20c6c98890290fea15144048cd11f06267a199c2350a7a03ba14ec333053a27049ac89cc853b0fdc1998707001a4d7c0c986ff1afa15ec2df829d01fa3b3c11a8f490c1a03bc1d289eb13da43cc4f4429d87ee16fc14e4459874200321fbc333001a4d7c0b683f7074207e418d874913810fde00686ff1ea60ccc9af818b032635f46b289e91262226c2ba866d064a3bb48699117074a27b427991a686670ef4006833302c227ca199c00d01ea27ca0b0cc9f140903d63ae8c9f0d1100360b0800d07ee0ccc1de85bf01ea003403d875d02c22cea1fbc3bd0b7e03d424d800d82c203d4006857b0b7e3b3c22c857921ee0fdc5998977064a139c0dd83b513b22cd403f87cb8cde2b3a0b0c0f5001a16fc1de816100f61d743e58cbd0fc620a453f47b78e0e1eda3f1c1770af22dc42de8cb3197a2a123e5c3bd0b7e03d40b0849b80f61d7454c89f282c303d400685bf1d9e11640bb81610e0e33e41d2849b130a06ec4ec89870f6f119c35984cd0ffa46c42a18f7321da1f8c40f449b99f20e940bb85790af616fc19283f31f2240ac3f887f30342276461986630f6e2daa0b0c5bf01ea3b3c24d90f70af616fc0b0449b801a43dc5b844598b7e03d4767800d053b15ec49883f313d503d607a829d08b20ccc14e90391675116614e80f508b21c1c59887b91f0625dc40480fd10f22cd222cd139001a0a742bd85bf21ee0fde5a883f312fd0a7607a857b0b7e116414e88290a610a7622c80f502ee00342bd85bf09361f2c3ae87250be237ac1fb84c709f60bcc3768b610b7a1c943ae81770af21d4c83786af074a3c7414e83c1157a150460647cb88b203d40bb800d16e216f436787ad040a07dc55646cf8af23d9465890130cda2b0224dc57b0b7e0ef412082a11f12131c5b885bd07e625844cf81f725e61f2a22cd139001a15ec2df845913060fcc5b0445981ea003487b845919f20e940bb866d13a632c44c28ca90f5a06ec2de8fd288b315ec2df8b7102c30fcc4c640f581ea05843838a0f138a3e0c43987fb1fc626f20b0c16113d20fde2bd85bf0eba17c426392f30fea2c9c1e04161801a15ec2df8b711412137c97987f513ad03d689c800d126215ec2df89d307e62802006cd7d0af616fc28985d3001a3b0c27e870d04f63d4c1fb904f0262051c78c86f70e6a126c8cf802b08de058407a400d877a15ec22c8c57150e003459d833399862a52006ca8708b20034280895910522a8c38381770af219b47c18cb110de21c43fa87ad10fe3b9c1999311078e08047f891b103f202dc3a385430d561b3c854843492b315ec54383bd08b2315c5b48cbd0af60ef462b866d19621fd41e0920d1509003654383bd0af6116400685bf04820a8482684c7169a20a44ac8cad12b92d360068459077a15ec62b898c950f11645438a99941e2702543c3bd0af6315c4f94459a1ee00346b28977001a35944c185bf001a359449881770cda32343fa87ad262208040fc80b70d562e7465441b7a1ee24fa006cd7d0af616fc28985d3077a043c00688471d86) (ReplayFast.packedGroup 6 0x10fc582432989a64bcc42b8e20862b1a64720426d89be4bca130ce3b068a37b20c3cb6720a22b92040c1bd0e4a4b4435786c104c1013e007804f0102061c2db87070f7e082e8e58964830f061c4118833108a1fec3ca883b0cc606bc46788cd076a0e5c22583a124f62b3405e842f086213ac56e4187904620cc41e88090ae21c1c56788cf119a42f48a98ae30dda15fc26485c71ead0206027800f0102003448340818102061c1cb9035076a17fc3df844b001a0abc3838ae51316082c5bb831517de15ac3fa87f710121e4c38d84310ce62d9a0c3c3f701031efc1da8707035e00344838905167242f45bb84c915ca003485e8b7713160c7c1e387f30fea1fdc33188090f2623045b3827b16de45e40fa822b01ce042c04040dd830e0cec840404f86522cdc194800f035e00340de902d03be01bc0278893069e1c941cb870f25a2002c37c8b730d322e9458782fb04da1ce419e404f801e0ca40de902d055e0ef405e831908b20e5c81a85e3065e1c9481681af0bb2332c60880e12116172406e8e030086013c69981ef1c7a153c28f8ef70e6e391222cc00f069e06f2225c397076a06bc0c6818717ae03bc88b88850aba075c20e4431835e112c76d806b011a190409143f3877a0e8a194c00f077a0fcc419883b1daa1efc21881df0e4a2f2c19485e31fd23ebc4b1897b09ae10da218c7bf1f5e26321fbc3bd17950fce00783bd037a2f2c1a7c1df205a003439292d10d5e0ca42f1826112fa25ac337817086530eec0d7870f0956077c03784c90afe0d52130c00d064a2dd457283c709b64a120dec00d16f506de07085c515d9020e05a86768103262c5ba8fe716dd015e2be91a8801f003c41988450ff64c4402b89da80ff1c9497d4057801e015c2db87072396273202bc9f3001a0ef4392800f00ae091496886c100fe16244e384d7086e26f203fc00f106620e402b89f30e4a4b4436086af138224c484389ec80af003c4f983a1077a00343c681f5106620ec33185b7040a05b463d806f03f6167c1dc870f037612ac42287fb107a0e6c1e38b73071a0c841418331139622141a785e31ff6015c4e8407b87721c3c0dd85eb0451003e4f8800d80fe00341de800f00f644ec2f185bb03ee02041d3808303f20c6c7588edd26661abc35980e7018627b426089ea81070e8400783bd00f644ec0db4081a07201ec1de800f227627ca03fc00d001e3ecc2f1407b80fe003c9ac8965001e01fc00685e30b76235c1d0807f001e4d6403d8ace80ff40e44c69039010200342f185bb001e0e8403f408180f62cea03fc1f903ee331c988400f8106003c03f85830b86020480b8f6b047617cc27d8aa3037a2a92040c083001e29fc041800f001a178c2b5807b152a1c1c337871b10e625543fd83a117dd01fe041800f001a178c4e08179104a29fa007c5c3001a003c2c182310be6178c03f8ecf01fa1d447b58261098e2d8c5b0846701022b72130cf6b01fa1c1c7c1880910f223fc5b58137120605b41fa407f80f6003c03f888d12ee222c026407f801e170c11885830be6131c00685e304c20fcc03f866f065101fe00785c30462160c2f984c7001a178c19282610ad61c1c03f8eed0e360e944378bd30f26039c0858ebb16c6211c5b543f3864a003400785e30ad608c42e1807b1662498c59a87cb21a509862b582608653233c466804c84c30c9407a866d0e0e3e0c776886f074a1e4c5e980e7021614ec570400fa2720fcc00685e302f20ca40dd83b5001e260c4ec898704c2409c0fc426180f60e844bb400f87e600342f18179001e07e4130886c801f0e84192800d0bc601ec00743f3a27224c41da81bb065200342f1856b064a27a44ec89ed2616434a1f5c4d301e90ca689c83288667202443c432986520a9c5df40f58cda03d2153c707054d0ca6383807b036e1ee44bb42a79f061de4988429d8e0e1ee20dbc07b13c5020e2e1807b001a020c2f181b70b06405c7b5823b0be63db426384fb16e21efc54f8ac1158e19b420993190fbd06de0db829d0b86020c3ae8fa5071600342f189c102f20a9c6a98e8706ca0662153c66d15450a760db800d0bc627240bc8825150907065478522836f44e4041d0390105003e4f188dd001d020e0db85c300f6020c485890d009a2ab20dbc00d0bc606dc49f8179104a25b20dbc00d0bc606dc0fc83190381098633187f326210706484800f13e506de00685e300f60e8419289e511da003c4bf41a789a64b3a0d1cb7916e505867fe8716801f05e42dd856b20520f1c2a281a3034e1fcc3fa90f10cc63b547b290730de2080429181c10862003a03dc00d00f604263e785e280f700341de81610212178c0bf8fe902e242f4417866d0cde15143bd91b100f606dc118823b12a906de2e18f6d12da405c57c407b8b8606dc4e489c50eba01ea0dbc5c3036e08d433f90f714110426006810882c300342f18f9112723fa2084c707217a178a081cdc101dd020e54a8261167500360418a0f001903be0d78160801b16fc0068103202e3eac077888d12aa222c0d7823102c1040e081808301de00340848955154a2a8c28a81bd967a2a9a084c083001a16fc0d782311b824aac0b691a1074a44e4446888b1751040e04180ef0e8a00347b5857b12aa128465440ef81061c1c006857b0b7e03bc7d58f9107e61fc43f98c330cc6)) (q (ReplayFast.packedGroup 6 0xffc58d8f83101221e40858b24854f0e7c0fc40218042083e0068b2e8043015c08181bf0736003455081ab004201ec2f140218b86174c0df8513004203f411a8ecf1aca470439b872f037b382c79f82f300a6181c24e4021835605dc0068021037a26042e181bf1a8a04c42bd930d19b6003405f8b56837b21dc26381771a8a15ec0df85c3001a3b0c8ec8a8d18f206f44c78cad132506f6006807316a900860df8d7d0376170c2e9800d0e6e1cbc70581851e7e014c00e8021004e07ec3e8886b130206fc6be857b0ba605dc289800d0e0e1ee45aa870d20be3d4c3108b5708e61edc5ac41ab801a2d7a0d1c5c3001a1e743cf8c330cc63fc41008747016e02fc5ab86ab173a04963ac8b5881af011497a407b8e0e344202bc05701ae049403d816f873e2a4203dc1af045e05bc03885bb07560e642ff856116fa0e7c5968b0316361c1c03d416f845e06bc2bf85c71b820eac1cc8c4d045217fc1af8852824b015c081c00d16b903e625b856281af015c4ef800d073e27f202bc1f9001a015c8eb8aa101ae178c3df823123ae00342b580f90e0e497c08590bd15a225e45a0866f0646434a07cc00d168e3fa43798ed510d24b7457940d7846206bc2e18dc123ae003406b80f9046206bc6e085830be6131c00684a700de1acc118913924be03bc073888f1ade215442088d081f30ed492f81b50216041403789151109035e118800d1246249c007407b82fe1bcc336840880af0e7c027c00d13cd003e1da81af18be040a006c04f001a20cc42287fb2331003603d8725001a003c0df83bd00ae083412281a503ee013c0368339074a12bc588898b01f21b045ba407b801a003c1de8057034a07dc6a8833880af01ec06b812500ae29fa06bc04f1a2501ee03d80578346015c41988450ff6013c8cc4057877a003400781bf0f1a16bc0fa83b50376015c3878c7b21b612ac03786f90dfa13e402783bd10b200340078ae5104a21740b6817916de313c2f14057877a003400781bf00ae1e340fa83b516f624144838765054e21745b38b6f01ae092c0b741a3809e0fca03dc00d1555015e027800d1621013e1d0800d001e06fc1de804f048a015c392870f25a21b040d185b700f606ac0368b3505ca25da0d5c1a300f6015c39292d10d82013c54d84d7086e29f20d1c00d1672003400781bf077a013c122857902ee068c0fb806d034a154c2c7902b0f3a3bd410781131315068e0078177009e00344128a8282b321d494a407b906621143fd883b0cc620e440e85b7001a003c0df83bd009e0914301918f02ee068c1e38543137e08042c9831300d602dc08d895502b2054407f8aa680af003400781bf077a013c12288f6809f0e8402b804f00f60c84567407b8742408c02b40698df63cea02bc00d077a003c0df81ab00f6092c3c681fb03ea167c59c805702ee462c3d682050bc616f45b782190e1e07cc03781bb076a12ac0fd85ad0b3e1aac06c84a304d6100c0a588850e9e0a0c034854d06a9015e7b28809001e06fc0068b3902ee462c5758c8d0bc61bb4336805680f70ef4287800f037e01ea0d5c3bd001a003c0df876526a24c1c125832b0736391a0d4c5d906dd068e419883b0cc616dc7bd800e82df0d0c0078dad06c60d9c1b283531ae2373c68f8da10c6a1b840bc816f0dea217c19b41878cd249ba040c1bb07721c3c0d1405780ae2d9a027c8331076198c2db800f037e00341de86031fc205dc0d08b52801f013c0d581a9010220cc41f8fdd1076198c007818703ee06f40d98397062a049499389dd15be05b427a8d8b15c22b74268872525a21abc93c8fb6862b06f4689404f837a0ef4040804f024a2162027c04f03ee06f404088331076198c2db896526262b320dec3a10351013e027895514fe208c04041ab830e020441988450ff60ef40d58859024a48341e041ab8102061c4198839035221143fd804f001e00341de876503560e9c3a5887d0d9a0f120d5c3bd15ce0e5c1908dad0852091a0d4c1a9010220cc42287fb1fc62b3a0d4c00f0366020441988450ff620f4404883b1daa15c47f08fe9074a061c4ee83a702da178c2bf85350b8e1bb4299871707ce1c0c255835517c1061e0408833108a1fec0278fe314fd04ce0aa82468103003c040813303520e9c383804f001a0ef41e0927725ee1fd40d0853f02da20241cb81ab048e362c0c341ab8d0216140c341a98266020400783a703ee1c1c006882b078249dc97b92d90b161c8c39087f10fe614fc0d481ab02da1bb43a592710cc648c432882070c4e00dc04e8535037a1f3c47588e920f106f6495892d20f104ce006804f155502060408315037a0ca4392800f001a0ef403681330bc616ec3e7833b0642204456c433b83ee00341e387f30fee198c7ee820502da4b4436086af15ca06cc59c8e21072e362c40d41338e4a4b44360806f0e1e06cc1db84ab0bae144c2bf8355201606240c781d903ae04cc34c839105062d0c015870d24d230240aa86f706750ca6006898a862b003c0d98081009e0034565895f0e4a1c3c96883b715060c843378329159205c454e83970df20e8434c8391062a30245488f5105f618fc19e432995061c94337832125a21b0456286bd0d5e232446381b30a2615fc2e383552016020c0c4818f233a0c540ee81d906522afc38686e725fe49a437b81530677) (ReplayFast.packedGroup 6 0x1eb43ec81c120e5056e38381f7040e1ea43d68ef5103a2024278871b1f062d64334927f16a903962f1839d001e1ce4397873b0742260451c80e513ce05e40ad40e58ba6160c2fd81e903e206341b685570362380c1ef8eff01ca48ea1adc35b21c1056e0df80bd194e056c68a43f5836a238a173cc610bc5061e276807318e501f61738438801f061c39c873b0eba140c1fb84ab07ea163c0068a45117a22ec0b68231035e0e9403e81b51752003c2d691c300a629e451984a30ad61bcc8b58a6e8b1f003452288bd117608c41fa8a331dd61bcc61d8a7887ef1cec0c385030eba12ac1fa83f7202e03f4217c00d03790fde2c182310be6131c006842f0a7e0c841fb442f801a0e945e988a711522904600810b144a293c2178fde8a7f1c1c00683bf0fe21fd4619880923123e0c52692631491130618d800d1d620f0c4a286af0d661fc43f98a4d186625a43f790ab01ce162c2c884c1259a292a298c8090cda13b497989750e29141e26d880c8a071d740068a1305570034529800d26b228920d3c00d1481061e155853f09ea1cdc39c872f0e761d740c381a6837b294c5248b2b1499069e2b0800d0a0e03f476781bd074207e418d869f0a820f1c5348a750fee3f740d341bd9d9e03f42e985030a2606f2283c56109fa141c1d081f901c24b82283c43b180e06120c3c2ab0a7e13d439b87390eba17bc2f6823509fa15842738187074207e40708506830f13f42b084e7064a0f1c3fa88090fe22074006843b1e7e05b42988c8d030e19a493f8a53229229322b0c00d149514fe3ae853e8aab139c283c69f19c10aae00683bd0e6e1d7428382ab074207e4230806d1f6a284a2a0c31b001a29241f58a4c88c3003411a84f50636294c006887b14250aae00683bd0a82211c994806d033215542b08501077a0aac2304503877a01b42aa8199001a140c5228a79227a1bcc68e450381fa1d840068a490a060ccc52645619422287437990ea8aab00344dd89ab134e26c44db870701fa269419989b48a8308d429fc4f50a7b0034529800d1052284a283c507074214f40fc4411801a13f418c83c70fea203c7b284108a7b13d427e83190a7910462088a488a7b0f1c3fa88091eca13f42f4853b801a2892283c75d09ea1cdc283843b1e7e05b4298c579001a13f419290290a8a1ee4524443b8af213f4192843a8a0f141c28ac32509f9141e7a9857908770f1c3fa88090a063d94404800d148a10ec53c4503801a454c52086f3149d13f6006894489eb00344d644d1801a0ef450984b788061022230c0fb02a510ee37984b6882319b403984ed0875061e2088541030e118225bc17b15d512ae118858307ea0d9488544a789c6264224dc49b116d128639486eb1d7110ae5cd842a8937003448e4441808a110223ecf1f05a5051e4a5800d132102460ee8147012111662ce90dc8897167c88f40cd835e08aa064c4ed173d000e06480030199110682d8090878b0f148b98798878b00e422040cb813e0f14065427f83c6092a019c033243a09fa21bc4ef086d047e01d811f08fa453c066443789c613a44cc443188620c941918af088632aa44ca442f8d662932215d1f31742137c5d1442989be268a204ca5314923dbc2ca842a8807407c52343f7864a250a1f9c94701d22962193c3270fe10f965b883a716ad0f1678a9210876301b4550436f8f8a1554158860086bf2d545ac8195863a03d20adc7892695034e157832e8043008415780d301120e8a069c0d3037e00840bb815b046602e4623815b0172008411980d3238236b41e48177037e0abc16f81951a3e06d48a18d7104be0af42a98a82851f0a3c6ec41959a3e0b7c43081951ae2012c15e8cb4869f0af432440d381a600840ad8399068702e419dc2331b590cde38887fe81a727c4010815b01121d8c8eb80d300e206640bf80b91a3d01ee18e807a862b170c8ec873917390b960b291c282b7056c01042a7801a02f406189908347264c595898e81af2acc5958aae81a702e492b407b865e3292010c02101a6035c0d1807b03f22c0a03dc1f902ee003451c81a503ee15e403d85530e0e46c403880b70f3a1e7c3d1877b0b8e30cc3318fdd10e608147f8871b0b7a1d1c33686b30d961b345908b1b07622c920d1c1f91659035e1cf802101a6035c081800d165e068c0bb81a503ee00348d8879f0ffa198c5ac82051fee16f45ab41a382ee069400687072362068c4c040d781a600840068b99168e05dc0d281f7001a15e40e4855323622e5c05b879f0b86198c10285bd171a1aac5ce882717262e1426983e515e5034e0698b11073e040c069c02103f20e7c0fc81ab009e034c006913b1301034e00680d302122cba069c0d301ae0c5419440d783660a9c1729275001a1c3427b92951b021c2c477872901ad0ca60068b54862b1c1c0fb800d16ae45e43d6880911822b6a069c6ab0b06170c106831505ca2e748ec80d30a261cbc39b85871e9a14d218ac707001a1acc84388670f52209c7c18b5485cb00345ac42a7801a0a945ab416f8a2633ca06bd2af21f6188202bc5c105ae0b545ce402180420a9c02b839f1605015e01082a702de015c01082a7073e2cb41d581bb11b2236c0df80b918ca317c2d7807b00e20b9418a83d3159a32545d480d723090c561d581b5037608a46fe823c85cb1c1c05c82290e6e))) (q (q (ReplayFast.packedGroup 6 0xe94167917f155d035e006832901ae04dc4c940f58132003c76185db01ea43dc0acc00d004206548fe40f5813200340078ec301ea07c44c990f7026f19b42bb800d132e1c1c89b887881eb43dc04c800f1d860ca406bc00d16b200342fc8b5e8133003c761809914b229544d7894701ae17e487b8a5e813317040078ec301ea090404c892f136a269c99a8c4b0316370a04cc00f01ea09048e085c11d86026410d81f1129a26240d2866d030e370c383838b12a1026600780f7098e09040078f870a9e02649ad83a5175a285c53183271f210266192809910f603aa07ac00f1d8603d449789b1136a0c941f59039137503d607a800f1d8604dc0f8894d080e2cac4a84137801e3b0c0ac90f7026d05660078ec3024503d62e0800f1d86056449789b1136a24d499a83251d2e03d40c5c38b1375056600784fd1602153c76181231dee04de09b84ed0bf2026209bc29d14e9048e0068a4881af29544d7894714b2135450a409b89da3e443dc866d04a61fd204cc00d14d226ec4a88a7509761eec409407d95662ad42dc806188ce1acc2104057a4260c32026c5790e0e254c3798432801f1d7402b913900fa1cdc030800f00d6013427e843b1f223cfc3fa816d207d01f602b9139074207e402b8061001a003c035804d00fa25447c887f510123d942f48a3280fb06ec00689451f220ed420887f10fea276440e8c331eca293413286b309b6431c2a191ae809b018402684f480af01840068057009a14f44d340618136176c0ac80612272035a030c09926be062c1b2816d0ba60e842bd872f036e1cec0078eb5009a35ec64c876314721ce406b807d0bde06ec091888f222e0ed442480610711048e007876300d60c7405e85551776080427684db0f5e1e4c09180e716ae2d547648b5881331d8c4c080990742178c0bc87631472003c03580bd040240fc3d640d780ae1d8c5504099809a035a02bc75d00ae083429e804d09ea015e3ae804d0ec6015c4d7800f00d6297c38393531fe9015e3ae81f70ec60134007806b0bb6008439c83a1147202640368149029604f406b8579034a015c2f1935f02da0db40e1840d0f3a1e7c77f8ef50cc609ac8be932707c9035e3b189e681331d8c39b81f7041a0134007806b0482279c0d280570bc615ec58282a1089a026202bc56d203605e456b404d801e013406b87370e761d7402b81a3001a160c0d385f3037a291445e88bb144204dc4a881d1011a11345198b0514f21bcc77583a507e90746192800d11762dc445e858314d24a042988a790fea2c5c25683be837b160c0d385f3001a074427e808f09f606f20e8c1a7001a0c9429f83a5114e22a45098bd301de042c04681bc83471d7415580d680af1d7406b80570b06069c826800d0346069e11881408347211c0de40579ed6035c27e80d7009a1d740d3800d0ec6100c1d187370b06003c19283c30fe2141c0a6904d062a015c0f181d705b634cc722834b1bc905360068a4c81af1d743b1804d014b176c03dc021148d01362c18763001e01ec006804d011e3dac11d913b0cfa315439c873b0eba0e842f9875124f207e4263814d09f63954075869f066604da026c07b001a1d8c00787390eba0e840fc80d7046206bc052804d128a003419792a9149501362a381a3001a22ec02641a38462211c2c1904d0a81035e3ae876301ae05060068a1281d7288450d80f5142d035e00684030982294a03dc5830ec6003c03d823b2276035c45588ad142a1cec5fa40d7801e023c11d85830ec61ce439d875d074221642f98751029a050427d80d7026e095412c840c81af035c55c407b8ec6291c3ae8763001e1ce4397873b07422fec51c85d30ba203ac070807b0bde0b9c2aa8b5680f70b9c0708a39054e01ea075ca3900d6068c2f781d116be28e42c182e7017a0d7c55088ef03ee064c3d48ef5103a13c40758b5886bf02f418e8aa116aa07dc2768bb90325068e2c185f3209a211c2638b5f06be068a199c913001a22c2179cab5001a2872173c4fd1301086e4ab800d1281085e557800d142d07c64c7800d1291065649989ff13ea27e449a8194838b01b454041938326081a0e0c06d1385064e10085bb05cd01f61d085d30af64d7c576836d032609a403e843c836307dc550415b813e331204dc763148d003e0078763148e026c2ed81598eba008204dc00f073a026c52340fd89da19b403980e58eee3e0a04dc39d001e026c1b383651e7e178c07280fd047608d44f38fb315410396007839d074228e43ae809b06ce0d9479f85e30b7615ac4c08b5f017a039425589e702f208043d68f65033e2b6a072c98102b62a8204dc39d001e039407e823b046a1d745af8aa113ce07dc0d285791f66178c64c935f02da071404d8cb30f3a0e942c585bd18663f041f290b320c6049207ec00f0e761d7433f8b5f07622d5438380fd1f060ccc5ac40f381e605620c3c5cd0ee5039607285bf0af6144c1ce800f0ba6061c2f787370e721cbc1d090351af64d7c5768a3904820db40c983df04b23bfc1f0886b04d6181c10c821b042e0bcc424828316c9061e07285bf0af60e7400785d308c61ce439783a11afa4d7c5768a3906da062c0c983df04b23bfc43580b103fe0ed41fa40e5873a003c2f1856b0b7603942f7875d07422d7c4c08a39017a056c55084ab13ce05e40c3820116aa) (ReplayFast.packedGroup 6 0x2b6a040c39d074202042f18efd20860d6a040c725073a23c447783a1147205e410080b701861be4040850f00162d5c33087390e7613fc1fc418d8b6e0e7438391cb15b5062e26b84e316b23dfc5ab418783ea089a0c2c8b9001a247a0c1ca21001a2ae20bec0eb142905d612283b081cb1bb44f38981001e092c62f81bb044a2ffc2be80e516a905861578c53091210f20acd1d10a2e1cb4249414d8ed2200c342414599920b0c6f14123956e003450f41079a6a392428f8e5e81ef2f442b1406181ee018403740f587da44245ab40eb841a05d2072c07309d642ba060c0351b91029627680731012203c7b290af0815026e6788d05068a3402045c6f314b501e639e8e6080c31b04964404d872e06cc0c6808d03dd003e81c800e807b30f461b400f8bb6013401083a103f20e7401e8079001e022c04c80c30136178c43b91c1028a018204dc5c31f4a3e5c02780c302f20bb41944099801a2d5a045c39d05cd0186007808a809b018401e8079001e02e451a91c100e21bcc2e18c3923ae026424a804d14de4224534404d8de61c1c0269261211226c2026c9b3009a29aa04cc94b12a24afc4974061813600f403c800f013201842e18f971f4a029443b84fb0182297c26889ba818301e4383842f14ae285452a89af14b2069435d40a5814a2dc45228a790fa626ea052c707014a295c5218a5b24c226ba052c707014a03041d3882b24ee16540d292d913561bcc4db40c19422285c7e38a1c814b286441489b281370e7401e800f0136170c7cb82e68137026c05283a103f2291c23085891425029604d803d001e25044a88947048224bc1d38f870b02102204dc39d013300f489c806189fa251a01ec03d001e03d4030407d9a3e45746e74061807a475c01e810f00f2003c030839d073e170c05c8f4b163e066407081f900e230e42b284c7011203042dc86f300fa02647f489fb105a164c40a8a7b0905026604c89b080fb0224379817b192e0d4464d83d304ba1cf46494061807a176c072807916da00f4087800f073a170c51a80b9033230e44d98a6102f601cc81d403d807a160c00780790bb6018403e8b8d14be2484492902f15fe2ae426382a503ee2e4c8bc84f70f5a1ebc5c2880f0fb2205404d8b97206a008204dc66d0aea02fc2de83ef17ce3f2c2908485090605f40b98415082e1bc4377869d08d501f6030803d00fa40d4052407d80c2029401e800f00c2043c03c83a1147203842c18aff205e043c04d82a716ae01f45ad8b5507de0bb40d9839719be05b485181ee80fb13dc03e82a516b1026e52b80c1072e336a03dcf431fdd01860068a53007a003c03d91c110ee131c2df800d0b0601840d383a7064a0f0c97c8a4880c3003c43b84f700c101ee006807b14a5026634f909680f70034527803d001e40bc006810f14260e9c08384c1177e2902030c00f205e05041d38213029900f601e89e7007a176c03083a100f5018603c810f01c200f451c83a3001e01845c680c10132297c51c8079171a030408780e1001e03aa030c079021e038401e8a390746003c04d80c10116003c03c810f01c228e406087a700c2048c0758a54824701cc1f78c372146337a030c5b9001e01e408780e1147203042e192df01d6018452c40eb82f232748218cda813700f403c8b56807b00344d6800f00f200f41d1810f01d6470412081590136048a0acc56101d615ec6bd88770a26170c2bc800d0ba61c3496f83251f221fd43fb88091eca3f740dd905f02b222ec39481830dda0584575870302da3b9421f92428307144c2e185d3030a3cfc3a180150d4a12720acc00d22a6293445386ed24ba1ca488940eb821e10ea01ec0790ac20e840fc80c10632043c070800d001e0f1c66d87f30fea0d9c1b2835306c61fbc6778c9d19a632fc31a8633007a060c2dc92db01d6048c03984e105b103ae2e1800d25be293204cc7a70117320c66d4079a07203ac2ed802101d6003c76185c101323e5c5a5858323b2003403c81f113262cac4cb407981d6176c0078ec30b8202647cb8b4b0116160c8ec815903ee00342f884c7074228e405e81930f5e1e4c03c80e916b105660068957042e2acc55c802107d60c748fe40eb801e02645a58a472072170400780990b0617c426391d901162d2c7cb8ec301d6100c0a683c109fa141c3f840eb84360c940754107874e4b9c8564099801e02640ac810722f608fc0274159935a041e00780990a0221dc08385e3001e45ec11f82351f6604de0068aa0820f0264007810722f608fc5234107820e153c2a4917b047e17047618137096e3e3483686af074a1c940d283c106721fc40fa8593149220742c38251149904de8bd8235142503de1db819a813701cc2bb809a81af0a1475e409981ae02642e0800f09e602e42fb40f58172470206bc099075a035c04c85db01cb0e7401040d7935a02642e0800f1d8628d405c85f72382131c03880d7075a05ec07a894d14ea01cc336870701c903d607a804d12a103d60bd86f30af201cc33681c70eee151438c40d7946a003c05c91c100e2298c02683ad14d10136359804c81331704007809909e647642fb8c890a9a19c204cc00f1d86176c04c800d01ea03dc12084c71f0e153c06b893313ea27e44e18159082607dc39281fc81af0264006800f01ea09048e087a70b823b0c06b838b26b6)) (q (ReplayFast.packedGroup 6 0xf6681803d022e046c647416b82d6073a07ec1770af203f20c9c1a5213622720c5cacf231e29fa0bcc399139905ce1d68020814b029438385b72395029659d8b7b014a27ca0afc04d004104a62b8866f20821f82092c2031901040e25c8a2881eb01c4081804f15062b640e489d4817f03d405f8e0d051d040e5198a23248a28c207ed0130f7a428207ac0bf18b60a2463140bf98d638346f640bd8cde35da05dc4d709de2532052c1770b9502761b08851003a07ba04bc0a51079013e05e804f00e2159c2db85e101fa07dc04e839d009e01c42b385b70bc220ec33180bb1daa3fa44228795107a203c3f788e111ba278c5998399036602fc421809702da2cc476d80f5159d02f61cf8479009e13bc03885670b6e178407e809d10763b547f4883f1fba21143ca839d15fa02f418e810308ea278c09480e701d205b41cc806b166a41d4888846d15ea2cc207ec39d00e2159c2db85e110763b547f4804d152903d603580fc812f19b40b9401d803a025a06ec48f1ca5027641e8f651076198c41c8ef503ee05e40d290a121de446a032c31705bd013e1d68071009e0204032888316750196441870711ba23844bb832d075201944f1839904720f8c119839f15f9019644181931d6e20f47b2883b1daa198c41c8ef503ee159c0bc8791034a428488d85230b961bbc0e1912d013a36c401d877d1e4e1d9c19a815e809f01c402685b7155a25543838081152a1bcc68885dd138212c4551404d809a013c0ef804f035a15fc032800d009a03744c08b29107a20ec3f788ef16b204945aa818b1ea603d4582418b8e4a23c40344125901e067a06ed02d009d01360268065035501360278065001a01345ad85b701ba46fc41e8809107615c4277812503162d5c05f81e90dda1ada092c4ef237e20fc7ee8745024a210456d418b8cd6062a026c065001a16dc8df883b1daa3fa4597818b11de23c4026804e8317019400685b7031507a62bf8535160a05b41f690c4835b019400685b7237e20ec76a8b5b1fd20204597419f9fca2b6a0c5c70712ce2d5206ec065009e1efc173404d809a03740d783b5035a062c442855d010e10720b9c173047503f6191824081cb13bc25340c38d8a3942032c065009e08bc1d58c5f035e030c6e0825280cb013c11781af075608a462f81b5073217fc0328dc1031501962db804f010201c475b883b0cc601940b685a280cb08bc0d783ab04520e640da823d00ca2b5463285af053e07b40f48585253e0d044288609033619d402382ef0bfa2b3a061c22f035e0eac11481b5073217fc0c5404f83ea067c061800d01fa16dc1dc804f02ee1e9441d883d0cc620244078f6522022bac07285e283eb07d42ed80fd0f4a20f47b288090102030c006824b033e05dc3b28d1f033206ec0d5898109de2bac3838dbb0f7236b437690d90b8e2d541ff8381252907d600680fd13cd067e040820f01fb0eb406181f5040a16dc10587a5107a3d940bb819f101220ec2db85db15ce13bc922870715d6323407e8071137e1bb433492e900d63d4c2be845d22462b7a105c98d0e0e082a128cebf0681081610281f50f4a20f47b280810b6e2d3c5674205818602042db897f25da258a0fac3ad04a227cc06181bb075624c42db820503ea164c2ca822b1102042c4f64205906620ec33185b7164608144f5816d04ca09ec4f4429d8ae2454a132c7071f0109461288253910601c2128c08113c5030e129872521b61abc38781bb04ca3114006825102ee1e9441c883b107a207476a88091eca180c2658aeb0a862d6c37685130b8e030c25c8b551ea615f47b88b571ee62d62132c081188a083a129cc45035631142ed878d03ea09443d2883b0cc616dc7bd80810b6e00349768ad084a3003462289e682e716dc84a83ef09ba282c20a841702e6120c37786f108d1090627291da847f0bec17c8d5c81970acc065423b8ad23f2a064c10f019108d60408020831b1bec0c6422780e20bca109d0350e9907f6040834083f302041d141f1810232da0e8c0812109071e0408f20837b17fc40241b7832213220d6c39717ad069e28c81ac83470d742cc419b8c3a1f420cac48107e1064e3d291ad1079062e085806f222d040e2db80bd09de2c32040c103001e02045284103801e0e740408102830f0b6441e4081830e40d4040800d074228dc527831b246501362c2804c830f020400683a1135a28dc2b9831b030e0f1c2e387f90972062a0c6c4050f01062e5248f2f140e46e45254187801a48cc5274081873a0204523417589722952040c0810b6e0e741d08a3902ea2a843b882e682eb02042db839d074228e455081f702ea30fc5ab417581020e7455081f70b6e05d481a8b5b1d6e20ec3318207016e062c0c38b5e83170e740408aa103ee16dc0ba903516b63adc41d8663040a05b441e880f107230cc40e856703660e5c6c58b5509d219b42ee896f0a3e2d64634843482eb02041ce800f02e9061e1ce83a114721c9437c81b3072e1c3c60492d1076e1a641c683910d4e0d62040c081206a0e745ad8567035e16dc1d08a390f7e0b9c05e84ef063a1eac2ef8b0d03ea165441c80e7186608ac1d290ab07762d7a061c18b09d22d52040c5b7073a0e8451c800f031a279c5af87a51076198c1dd80c316aa020412582e7017a0c742778dd5030e081a061c39d0f42) (ReplayFast.packedGroup 6 0xe9c089406f818604340378121009a08d2090c065117101be086839f00ce01bc00c861900520094305801f0b861d8c11b85f7247613cc35680c082274bbc452410d821a003c0c2410d809a22a2061c72525f601ba05ec32b00cd02761cf8067013a10f205ac8a1001a2262059c887001a2242055c3d904d102761ee8158812f3eb4757407f9eea35c203dc097121d01ce74580698da63a1a033ca37001a28e41d68a37046a28dc00680651471018e039890f09d6061a00ac08102e500166b681b30e4a00541db800480372e2c0068a6c8017003453540058e4a12bc38785d700364b940d992950e1a01ec2bf8d6d0026003c1d6800b0b8e144c805835500d22c3c0db876d1ea61bac0cd8063087e49a4033886b088602cc002406780161c3c2eb801b25ca1c946b6801303664a54034870d095e2c3c0cd92690a2615fc80585c70eda10fc03186eb1ea60d540db807b001e0eb405580b1000b001434c8133224900162bf85c70026020c81a81a506ee076439c800500ce02f4900406782d6359c6558d83100e36e2002c153001a0b9c033845f0009019e27384ef14d9006e03f8013206a144c2bf900b0e1e175c0d981a7084a2d0c033801b07722dcc114812103b2214429a401b8a2615fc8058013084a019c38785d718b2006c0d98b43034e01ec6b685c71922003c39283ad206a0d5403483b725a206940b6876d07221abc0ec81ff10d61a3c246848b02a602f404e800d05ce28345188215145902765748a271502188c578407b8e4a15fc6f580608073171c37d80b50802193200ec04d1155005630f860d09f1004e00a81b3206a004c1cc801d03120ea456a401d873206cc7dc83d1066d004e00980150c1e171c00e803905ae0ff201cc73d003b144c2bf81b30026417c90a80150c9e165c6158427037e146c0fc82af05aa0b141688bb7181e2fcc34180390c620654612852f02ba00741bb837517f2308c145920f17620a342288c28803b06cc2bf81ef24363ee2009c0c300f60054197800f021a030c81a85c7034a01ec00a857f0a2606cc20f861100160b54162884b068214d4299908d003a05a4832809d0e6e1cc4123837706ea1764115886b05ee122c40d8013000904360d9871110ca030c03d8015065e030c03d80150afe144c0d9841f001e0b5c28582f5076a0edc1238765041103460108a30818701ec00a87110c22002c0d9857f206a0e6406883d1018631340e78f8e81a30e640d9833681870f444258f8e80f70054196807a814b1c44308884b071d01ee00a8041865607e2016ca81001a283200ac57f0a2606cc20f87110c2a184c302800b206a171c0168399034a005482f86590ac6197c21180410a6a1db4295818903ba3cac0158471018601ec068815702a2124405680a48187171c289872f0e7202a42d880b1014b0b8c0fc407b8bce384c7318ea30dae3a6a020c1b30a2615fc38880150ac6197c32c87370e7a01047318e5b0d8a3982020c1b30a2615fc38880150ac6197c39b86590e7a3d6475086c91d45005681a85c7005a069432780410e6e1cf400a807b0cae30ac60986c9185d01ee6158c1317e62fe46148625057e0a2c5d881e317bd0056330865d0029010681a85c7005a069429a852b03ba010439c8bde8083193c1428bc717922e9c5ed8bd90c6a0a2a016c285001e15fc0d987110c22002c81a8391071e212c29a81ef1f721cf41e6802d0bb216842ad82470afe171c047814b03e900b638881b30722184481a838f109614d439e87310e6e15fc2e385330a26183c005905f0cb2158c0d1908d0cbe123424584790082069415786590c9e163417182fd005a01ea020c5c70a26084c1f0814d008102162e381a480f701ec7268e550d8e395a03dc07b0da21b2c72e407b8186393a016c02d0f363d6470b402d8f9a3c943c287dd005a01ec7968113001a000a03dcceb19ce1b14676402d9a1a342c3628d0e802b15643889056802738ac6ff8e151d3609cc671400b8b8e06cc0e4839903f2063c29a873d0e621cdc007818d0b8e3eac28981b30afe072405292c30dee3ad48d983991b8214940168019002a005c0099035037e2144005808503fe21ac0bc86210d2211cc34b84c5029e10ac086400b801e144c9618247001601ec0af8a2480f70abc28d871f00f638046a9812f1ce501ee15785130a3606046218c7118b60d1403d931e83030a64149829b1bb237b41be838305de0bc428691a4814b063c29a86ed0b8e06cc0e483990afe46cc8cf8fab0a4a00b400a9035037e146c39b873d014a0abc428815d97e62f0c6158c1b025f057431883450f6a0602052c0a50baa175c2e98859025e28ec51f8a3d0b6a1c1c76b41798c1e107c23b40a597e648bc5db4065814a0e641ca839f00ca05e40268afd13b6463c544417980ca0e7c51b4065814a0e540bc8065144905e6119804f0b8e0e7c1b883d5009a02246b8825f031605e2052c0a5073e0d0c51b4205868e358a052c3ad040a0e7c04085db068602945664205875202e4027857f1f7206240d980810b8e2b54041839f0102013c2e3837101720d0c56685fd06262e020fac26b211907262bf81c883db0aec71141e99ae237241618cb4839f488c1c741c9831e39b20e1c235137106b62e2876c8357138c52540c9819210dc214899c834b15fc79191b3252e1db20cfc16d1999)))) (q (q (q (ReplayFast.packedGroup 6 0x3c3b242378c1e11bc097416b99a632741a48cee816b0abc0b54067855e02d200ac01500cd08ce1cf806682c305840334231855e1292117c4c500cd05660ac806684471ae40334215855e18b2109c2af22d1082e7fb8066807f00fc033415782ae019a104c2af162907fe157907083fb0abc13b41f9855e4a620a2c14500cd07d61579032821b043403341e98d4a019a0e7c2dd00cd072616b806683870b4403341bf85c2019a0dec2db00cd06de1658066834f0b5403340db81b6019a0cdc2cd00cd06461638066831b0aa4033418b858a019a0c3c2af04dd0616171806683031aa40334179855e07e2067c0cf00cd035606a806682e71aac03340d981b2019a0b5d0c103e21ac42e280a8816b3c0c8e28ef1016902ce1e980b282d325ac0268942802b00544cd40f3802a03ca0b0c0150941057600a8ca081df00540774159802a088a0abc0150379054e00a9092829f00542324145802a4aba099c01510e904be00a90d0824300543944113802a2122086c0151d7103d600a86208057005401540e39aea1b6c15c814481c33a1c6fc829918f102d622c8c94815b2ac40068a18815709146d640a79a2a36ac1a58d6280fb1c745bf899480df2fa460e8347182900d62af8e10801301bc1cf806701720204004807d014e0144936803480fb0e7c040800900ce41c405580ad00e208cc05c807c815b02ac1cf8081001241c43c040ab80120e7c58a40a78d62084c09840899a82399c1a48e8880df02e40378dc900eb0e7c119806680130024012c39f0112019a004c39f00ce029c03a8025001201bc04080e304660d0442886e90e86171c58e80ab06de0d2c32d40a780ea0094004806f01020e7c03380e304660d0442886e90e86171c58e80a701570f4c32240a7873e169c0334075804a00241cf82810c2e038c0fe402580de0092004c06f073e019c00480750156103203ac06f00120e7c03a91e7073e0cf40334075873e019c1e983d5090d002603a8009015a029c05a40c397e60d145e140a7873e0f541e9806f00ce2f640538281073e3bfc07080e3018631140ff40c3810221ac8c940b580120f4c05a40ad80120f541e9806f073e030c0334009873e019c03780ad00120bac17483d91dfe003c07a40dd97d62fb42d840ad873e037417582e907b23bfc19680ac81bb03741cf806704662e3a06ec075073e3bfc037806707920f2c1e6873f0e62002406e810d01c6029c1d781ff178a19ea086c39f0b56019a06ec39f1dfe2f8c5f287970b6202c41d78f4c80130374004810d1c860b0c665410d857a1ec206ec4a90f2d02d6037839f00ce0f5421e40ad801e4a3459f801d1acd01d61cf8eff00de003c0338233017202d42e387430d2a02b403a83d305d603d205ac0b5001201bc1cf8067046602e4040810d01ba0f241b4885b069e33641a38cba821b0e7c05a80810d620ab434980b91dfe003c1e982e901eb0cb49468b3f003a369206ec271033102d61cf8067046601bc63e83d3016a097c69485f5239102d61cf8c7d07a602e40338233016a171c3a180c394ca1a5205ac39f18fa0eb41e980b900ce08cc040800f00ea1a543a1859f0732319407a4075873e2994033406f8102003c1cf806704661ccc3a0873d01120194037868d0592173c77f84890d5a0eb42a586431bd601c43588c7d073202d40bd80c3177a2c4c881406f873e02e403380890e7a08cc03a839901ba2bec1cf80b900ea0e6406e873d00ce08cc8bb8089010201ba06ec081049a412494c407580ca0e7c0338089001e01d4061c25f15c902d600781c280eb02cc1e9839f0102471405c80670e7a1d046298075163a103c5ea807081670e7c05c833b00cd01be4258644804701941d68081001e0084528401d916a007426b84db1345007645a89a109de2e8a00bc01700de008c472801d113e22ac026918f1185007600b806f0046007403780171186008c47288ab110620cc48c883b0cc602d43768005016502d69a78534816701bc00b8023124622ac419883d10120a7204ecd8d1ae20adc65a407b83660e4a03ccd711b420d1c6e7406f801a229a027cfad0fc1009e2fa84d88047003c24d8017802a186c013804f07ae005c011860d0c3e0f3c143404f809e0f4c1cf80670112096412a814d18ba25c4037807b1bda388c1a382b900f2399203dc25904aa47340078255004e008c40c82b10e66123c5f88bf3120a229c2d8804d03fd01be12c825504b637c471282b11c75013e05c839f00ce009c0118257009e0f8c1d5876f03fe01ba027c0150c3e186c013801700461834027406f84b209540118161179e121c06e8970809f0f2c143402983661a6200fc01504b2459200cce471c520ad474540158032007c090801900ca005400cc01907ce00a4454800d118a01340c292431afa08c47b6819102bd00a600c802900de01ec0278d7d01d501ee0068019016635b400c85c71b0a35f405a891100f60612037c0290032171c0278d851afa02d445784b90309013e6b68018805300a402788ad26b22292027c00d11e100a6493800d117900961cf8067013a0f6c1ec81e8803f353400cc019001a003c00f81851236220c04088e6803f0064061804f04690066007806f018600640148025003e22f445988a3117201940868887115a01b45d586af097a04e41f4410d9d6e211403287fb115a) (ReplayFast.packedGroup 6 0x6546da40538e6e005c799864700a63cf440b87011cd203bc0b1820f0c2236ec5ef848b025d0496398873718da0dcc0bc873d002e062c0db818d01ea049412182fb060202fc0a8821081eb1bec37b801301e903b60a8897301da062411040c9819236ea108c9730421065e6b88db525ea31440cb8dc284ab4bd40a2425395e20034518423b848e08de0ae8af0846b03a45c842259cea0d246ab40ed81da265a03dc07b073508860768960843f003c123421181da25b2105c0ed132e00344a8416f8bae1c940b74065925e0034499800f00ca24f2076c2e700ca003c3a28235129d01664fb811700b203b43ed4205a5a21d920f4c5e32636296a0cac6830329075e52e8325129d073e1ab884a8177073c05d84db14e5074e263801d089e03220e7c0bb129d072653388d514ed06fe303823683570adc1e2419b85be2e0201cc6a700710606096886282e710340c24161942a089c0b88a9682bb0134513415999920ad467540b5816a3e4a0abc995009a251a086c00f0219053e0fb85b70cca00920a2c0c3001a2b6a09cc149027a061208fc1e301b904360eb824a82071f043cc4101885a18a408f40ff8c6e0092078cde31a620d2c71a40e586f21a2c1ba822481af37b469c834b1cc9034606e8024818728340c48a26815f36ac1028d9c814b08cc1cd400782e6001a04cc0810735023e007922880c30ddc1ba830880b7098469c405780fe0092024c70f0725009e0138df101ca39da003c05b00ae01840cd81cf037e07240408017004a003c119873d03021ce457d8e71028a058414280070d7e14142848049060e0dfc0478151048a076408081e5018617d45e0905e811f023c1cd4049804a073c02b873d0e72020400b80611ce20c1409c80d10aae0292003c025039e016c39e87390102005c0c0814502c20a140308e710336072400780070616199c20d8098800f00940e7806100b61cf439c8e7115f6020400b8181033606fc0e48233000e04343858160800f003c32e80d706160dfc04c804908aa114c5ef905f000e2fdc6168bb517e209cc5d74099a4aa143202dc09900ae01840cd81cf03921ce46d6808100b60dd41bb83070612029605787390e7a00940078d711b762f7c6e7834b096a394c68f80f11e99026602b808100b6073c0e48017004a003c119873d0e661ce40f48145048e091463681b301320e1c1ba8c210c8a075c0ed80a50ac63d0474683050d8612cc12940998e7201840cd81c901fe0c24186828502723d0404c40ff8e721cf40d98081002e05140f4818100b6066c0e781c9004a040c308833f049e175407f830706ee191432a81db25fa094a081c1b3028a08cc08681570cc2197c0f180bf243e074a06ecb091ae1015e02b804d0336073c0e48081002e0094119873d0e661d040c0873903d203741da81bb01a2016c0a7828506ee03d43228e47067e19540ac824903322b4c2be8103135105661168f410a2a0384513414f86120c1c10c81a882032bec73b8df103b203961a58d3c81bb060404080170e7205740f4873d00ae0134030819b0392003c11983b50376497c7da80d1036a042c1a085090c221b0c18483771c7e145452340578bb201840cd81cf0392020400b800f04661cf40c0873903d2057402b80fb02160404284847701ba08840fd821f01a20d0430886c306120ddc2188e3e81a305140c0886502c1015e92f800f0466039412581810102005c39c815d001e07a40cd81c904660ed43c68057061a0c1c2d686611eba19e411a80d1106a2972072c733037e020400b87390e7a05640c0815d001e08cc0f4819b039203941da8145029e0c1c21886eb06ee391a072c3b500ad03763a087330e7a00940408e5300b616c406e8c17068e309a04cce131d3501f6072809900f9039627184e71329026604c82570422039204ccb8b0422095a030c23300c2082c0b980990355082e030800f046605cc00d406184aa018427184e709be003c1198235041629745338189214e08ec091425580c205cc119825b0017138c26b800b04a9096e007801b046a1334539420f801e095c0c4820f09de135c4ae40618e72018212cc00f15060624578425784ae2e4426d899484af13bc26b8992841f093426d820e84ab138c26b8b8680c30604040801700c1094e0e481bf02a909360078ac503122e42120c00f158606245c5420f801e257c0c489948417003c4a7418985560624105800d004a001452786f31d6e20f440488f30e29082e006800f14a200344d683bd001e15cc02780eb05cd0626006800f14a1032e0c680f4805706240154025804a020406541cb801e1e32065c20f1481019e5ae800d14a101760bc808101b2073c02e859f0b5a4cf2001c2411ae609342e48241021e176423c8253001a019c0b980d9041602040e18f230946032c12b83210006388c7308e4b0f161dd412a40cb81b2176423c84a30b4a16b412b80cb1c4638c436986c91c5a072c71940cb801a043c00187830fca027c06592251d29095e2d685a5199e33ac36986c919ce072c67640cb8b5a169408785d9000600ec3c1878b0eea095473080cb1d4a3b8c33080fb1c3209f468642558c5e1daa033c5c900cd094e1298c45046a2972129cc45009a291a126c5c90322019e120808100cd09066228238847b08f453984d314cd08f627484d714c508ee2d6805c8473)) (q (ReplayFast.packedGroup 6 0x2047918107032d031639c81671c8500de39c80cb030a01d439d8737005200940078163030e064c125824502da00dc02e8f12806f043c01b80c7001a389c7448e85013e03143c38f0b00ba3c5c73d810113c23a0c0a58c76832702047918192832f01d403d41938e6e05b429a87391d1239ec28f81e8830f1ce40658185066205b412e80750e6e009400781650f02059c0c9818702fe01ea0c3ca5b030e29720c9c075004a003c0c4817500f6061e75b883b0fd61bcc1a64175801a28c450f831f045a253a0b3c075013105960408f2282c71ce439b8ce919ae00a4672808100ea0ddc66082910ca61e6c3e6880102c63c8c66e416393c230d40a9c1e30735049601281250212022a0a1c2170312295207cc08105ca1db479a40cb80ea05e2055ce931a920d2473740a9990e31041a48c6e80ef0a34403406f8e6e02044d78189134e01bc7ab91a902c6072a037c9af001e1cbc3b289b90ae2013c03281790312269c39c854f0afa26c4037875b0d5e15442d681f3136a35fc2b789b3107a036425185271ff501be0c483b9134d00ee007873b1eae15f43c083ed0a3631ec11e803b240a12e442287fb1fc628a201dc579001e0724539866d082610d440987fb030d00d639d800f14ba00d47ab857d02e900d60078a5d0e761ce4289802901021c942eb816d02621c3c01a8a15031e3d3407584c3032616c41d280e707e611b49474035810205e41cd851b010243840b28f352356218432580f90a4e29543368df31cf231d466a8077028500ae4d7804d13f90046014800f0466059c0378c21002202ac01a81cd03b600ec289802a807701bc31d808104061c0201ac0291b590046040801702ce00440f8802900de0d84610873f0e6202a402581530c7600d438086e30fd100d602581530a5200ae32c8f368023059c03780070052020401a818b1c8e00ec00881990a3614bc6fc8e111bc239fc1448142802302040b3806f0052308401a818b002200ec398873f000e005c0d780cb0a2602c401540cb82ce01bc1b0863b01021c04371838e802318ec00b80110372067473486f70a521964065403b8f8601ba01ac06f0f860204014816700de0d840cb80071bf23a2c7148cdb0c62027c341803b1cfe3ccc920845108f200d40d54197a1c2057a037c1670052009457d8081000e212c37487430b8e06640d98609184201ba0c7c1b1148d00ae0c7802a82cf00a4012864501ff08cc07f863b010200a437287010682059c0cb800f015603fc31d80810dca08cc007868b0e020d040b3878d032f1cfc0098ca30afe3bcc0f740ff805203fa077c02502ee05ec07741959ea605ba057c025001e02ba058c0a9016103e607c8248805301d4014800f0eca3bec28740b181620612037c0810cee19f403780f98b0a15f40cc406f804a02043088659109601ba056c12309c602b207bc6c30baa03e42d840af94be296c9228a5c807700ec3178481109d00a603a80af005218f431d80f7031b00343c081598212049207bc63f01ee009431d80af18fa00a4304808102be2dcc1dc8725095e0c0c12840af805203dc31d863f0c1200940078159031a09140ca80ae831b02040af819521c10586040816082b300a400786690eca00140ac85e2805306340c480f7005218f431d8639004a003c334819703c207ac3b2807b0de615ac5018e891c8a39f443886d50a3a3cbc2ef8123205a075a0f5c0f70c7600946a186f300f507860078765032e03dc3048081109631fa0cbc18d031203dc3048081001e1d94549873b032e0664386819521c2085c09184b9134d065e04087250c7618fc304802518fa065c012800f048a029a0cbc1bb21b60ee41a085eb1d7d0656040884a831b00940c689af001e297439d819514aa13a486784b914b506560078a5d004a1c345138a5b018e234a0c6c00f0cd21d94002816b14b503de1eb80f70cd205ac012800f140621c44398f2f0ff63adc0c3cfe304a505ae0ac8025001e29742b58a030b6644aa0acc171004903de1eb8081073601ee0078765000a178c52d80ef03121a8a024c53b046d00a60ac83db001e1d94392921502d62a4c0d980290cfa01ec07b8e2f009103de2c287250366003c97d818703d6402428892b302a203da0c3c0810e4a4d8c304800f02f20d0405e8ebf048d01ee040800f07b61d943928a930c1238bc0e7807a80531c94014416b87b6003c1db876482b305ac1da815882d702040c6815902d606640c3418d87b60e6a0c3c3db0c7618fc30480250102003c63e83411526301494d416b8e1a19f20acc67d001e0f6c122863b0c7e0204012839b0e1a066405340518a2e01440ac820902d5014616082b31c6200941048ea7030e014449b8224830f02040c3416b804a02040c3914d126e05aa0a8c0bb001a095a038c0250de601c2097ce5f1a6a0d2471c411994b63adc3798119107904260848024824b00940078ab7142a220c11340ef801e29dc52d8bb3131103262e99236816302c47774053804605e439f87370e7a0dac7d883730a5607740f0812500a6146c2978013010603246e48d8d18a235c465a8dc30532201a064c1a7032d014e1b580231f6214ac0ee812506e605e439b801700a6012c0d380ef04a9014e1b9873f0e6e1cf40078185017a014c92086df0a1a0322029c73d06e6061405e8737084e014c6e48d8d196a) (ReplayFast.packedGroup 6 0x1d0c39381cf00f102ae011800f046609140c8818b002217f40a24063801e008c11982450006009402a8a4700c6347a053c19100ad022e0458ea31d421b2472d4023804605e203cc003004a003c1228078812f31c41a28c4281173d6473086c50da6398a037c1bb06fa08ac17c806e80f7000c0128c1917e20d145e0407580761e32020c3cb008101be177817280cb370c3698d9a80af000c02b405d800636b2026c00301a100ee2cf8d18806b04c40d686b0805741fc426400b84b2030c005802c8053131c24f81d2801706240a789ce800700ac00180750e5e0204014800b02be06ec5c4400b80ea003c3b28029001600d2014c075001600a4513807b0cde05aa014c02b001e01d4026400b801601d403d8075001e00ec12980c5001600ac01481df02a21cbc0128fdf0d5e081201dc075018a002c015800f0052077c0a88003062601ec7e691588053032c05e80028017000c06580bd001a003c00589b900060c4c4a783c70fea20247b285e91461002e001800b062648ca005c0cb0006069c03a87390e761cdc014800f0ae2003418983c70fea1fe47b28f2f0bc217942da84c700162db482c84d714e1002e26384e90016098c01d89b28017002c7a9823c8077098c530857d0fce067c7ab402b805600340658189001e287c00180750ae2013c05e821a805701d4007803b0eca00d401d80750e5e003c3b2808b00ba1cbc03a803b001e1d94045806f048a063c39b81c100560194419816d164620f47fd8c668117003c012812313fa03ac07e898101d24bec126403b801e01d401d80a70ec900ee03a800f14ba1d94002812514b63adc41e880925ba030a001c03b00ea291c001803b0312284a001c0750472000c03a8081011608fc65c408b818e00ec03a8025001e025c52e403b80ea003c01d804d809a019a01dc00d00ea020401d80ab0042022c4f340ab80ea00ec39c873b0e6e00a403780cf1eae15942be813700de003c122800d004a02ac2db814f0bc21c4c4fa40cf8e7201d4007803b048a0034014802502da04dc055814f005502ae00689fd01fa01b412189810d8208d201dc0750076029e002806f801a056201dc00d00ea1cdc01280cf010200842db800d00ea063c7d44003800600ec03780a7016e01d405580ef00ea063c040872b0041033e0b6817f0a6a2d6a055c0b700ea0204012800f02be01343d980a9800a2e52053c0750076291a04bc005023101be01d8003016e032c03a87390e761cdc062803500de01342db818f0e1101be05b80250102003c4fe81770f66154c1008b95156e1eb41dc8f65191a46c433681a1170615f41ff8195045e01ba045c08102be017201dc003018e00ec0624089874a202c08940558312050201dc0cb00ea020400b800f0076033c06a813300aa01be00b8245025a0ee4089839b05062dca02ac0cb0076035406780250e1e175c0c4800d037a01d439c872f0e761cdc0148081001e01540f8874f0332099c2d8806f01e6048a01dc025019606f403a87370102003c125803b00ab0e6c053403b8196003c03a824b004a062400681bd0e761cdc040804b1e6a1d3c0cc8c0b04ce01bc0eb80970435000e00180c4806f003460183c10ff21b647978a6f121e3d4c53440038112003403a8737005202a40448003001a02ac04540038e6e1cec397873900ea032c04481850006040438785d700520204007810700aa00ec3a7813110d600dc12280f38ae206240068081002e013c25c821b0286090c7a980f307f500de02a8081002e04c4099800f077200da083c025220200344128a2e82031ce439b8029004a020406381010a361bcc0cc8d368203003400789b90312287c1dc81bb00ea1cbc39d8737010229dc02a803b006f00dc1258836818f003403a8737005202a2044c0030e72032c0c2825d004a031c04480c5000a1fb42f140ef800a0562044c075047201d4002800f14ba296c04487d4818f031c03a8a46806b01d44d7800f14ba1cdc012803522021e9a063c075001e019c4f3804d00bb053c550403780aa144c0dd90db00ba06a43a78f12805701d4007802b138627744fe40038e72032c0c280750e761cdc012816d006e03bc06385391e260fb4001806382ee279a001c7371ea601d40078a5d135e295401a80631302000c0be40ef804a03bc0bd80ab801a1cdc01480250de602ac4d440ef801a022c0b68075007600340078579031229dc11380ef00ba2db48dc88450ff607a41e3403b8e6e1cec7898f53001e01d43b28189001a1cdc080803b143d040600780750eca003439d8737097200ec0a1408b80ea1cec03789b6806f022c01b40999f5a3ada045c73702da14d403a8029004a026404580a9832e009400786f30ad602ac129804f015102ae33783211cb102a606187bf128502660bf85e2811701d439b8535001e00a452d8a5d0112289c33792dd1cb221c436a8eca8113022c01240378e6e022401b8739019606146e381651b66147c0cb4089806e1ce403a8081073636a201bc16d0e72032c0c28037015201d439c80250e6e026404440a982da1ce4012873701122bdc0978075001e078c054811b0156091c28a815681571cdc0b68739004a02240f1822d004a1cdc39c816d015204bc03a802901023c8c055807b031a147c061829b1d3d031603a8238806f1ce40658185006e031439c873702da))) (q (q (ReplayFast.packedGroup 6 0x94322802701ae00ec0f2803d007e40dc020820b0a6e045c8db8d00808300240018025010240dc1bb815f017e237a01fc03d00760094001802b034e035c00f80f1004e1914003834b052a18d46ab91ef0d061f043f282a306ee09e4695403d80760094001802b034e007c07880270c8a001c0048e071d4e2c64341863107661f043f282a306ee09e470d403b8012000c0128c5b18860d2c64540358056069c00e800f048e083400c8003004a020411187270e4a082c0af803503b2212c57d403580060094007853501ae02bc18f8175013228ba015c179003b02e400e40198032007405c8018803b08cc00f8003010203048b08dad07a6011a00cc00f0496000c0409306801300d400c803b0022002400e802b007e001c0d3800300a100ae00e803b000600ac09e8dac805700ac00e80090076000c01e402b8006009400c803b0c8a00d4003801d034e007c7148c1f1bf2391c74586830e6200ac14b80ff1d0d00ae3188003004a006401d86370c8a00d4003801d034e010c39f81a30162037c23c848d0d42352c015403d8bb2156c06440358032007401d801f000600946108e291bf20ae41588e8b1c8e04fc01a873d0c8900d604087330169006600e803b003e000c04081bd03a2458400c401d803a00ec0018cda801300ec00e800319b608cc0408043001208540e8916103fe00f402082131f2600d40fe807080830024119808122c2000c00f813d018100f600f80031c6a3a9c15a8e648013002400f8003046600f41ec80c0801300ec0048499092e1cf400180250c8a03e457d403b8082071c01d823307a60f54023403d803e000c2d3803d0ebd00ee0128041008a00ec00181c7009a04f403f404d8082011409f812b003e0dd49524047803e000c6c680471ae1011604080450735011e1588d9a808b01040268045038e00ec0018025008e039403f404783aa079c020804d038e010c01d8003004a01fc5ee8bdf06f631642b180950832111c1078dba808b0114023804d801e09fa023c003004a00ec02081c701b9011602081c7007604f40264041810201041cd801d0006078c65a4029803e000c0144041803e000c040823307a607d40a6403b83ba020401d839a807f04f4086403b8102007c001823307aa07d46c6830f033500a60a68052803b020401482330082456c022801f0052001c01d80410466007401f8003004a003c1238d8d1b8637246b8807f06ee01dc6bc4045808200fc0408047008a0242023c041008e003c0148233007e09fc072803b00ad0126001809b004901060148233007e00ec00180250092010431b4049808e007c05b8029000e00ec0c28233007e01ac345805d0092000c04090370416057c189800f20c2042c07380bb148e3fcc09340498466087a023c029007608cc00180250102011c8ad811f0735011e0148233007e00ec00180250c8a01060868dac8053000c01d801f016e053401f8028803b00fc01d80b7003e000c00e814d005302cc069401d807e00ec05b801f0102003c00381850052195c959867d05ee109c22b84510892127c020801d097e166c023804901061102023c67d011a021c0234041800e007c00180408093000c00380b708f6127c00f8025001e007426784bf0b3614cc5b6817b1a5234c46ab8cf102b60452023c003000e007c05b803b030a00a41198657004a0204008915b1e6e2c1c06e40298052007c05b8007046600fc00192b30cfa109c228849f08f6011c020c0411c55011e007807d003a0624085895b09de0902020c09f1d323a4423e92248053007c05b8007007e000c00792b30cfa109c22880291d323a6c74882d31e1638ac3eb8f091a1100fe01f80070006011c01d801f0272372201fc03f007602dc00f8081002e000c0a680e3026a18e40208f5106221a1c1188657190a205c127403f809200ec05b801f000600fc0a682b7029235c201fc049008e00ec05b801f0006001c0c2803f1c0a3a8409a8e990c5634343658ea505e23864146827d0205014e00381848093011c01d80b7003e000c7188007029a052404e40478076007c05b869b02e6000c07180bc807702dc0e88047007608cc029808102a60122029c00303a2020413a80b7008e00ec003805180ca372201dc08103f200ea024c01f000602047238e290566001c0c28e8b04ea01a201ec01f0006169c40c8b488077007c00180511cc207b4667401f8092018c0298023032206dc0c5823300060094007801f007602fc56981b306ee0e1401e82f901da091c0f281d902aa24ec03d8027088a4cb201ec0490046062c0018191007601bc05f403b80a601cc0f18023009206440c5800300760ddc3c7403b80a601cc0ee81e30046029a00fc0530046001c00181af007a01cc0f181e700ea01e41da81af0bb208a47c581b500be16a401d801f011a4cb2037c2fb00f100f6024806300a6008c0c88007036e062c1198003017e2b4c1be808b045a082c01e821900dd022e02981af05f208a2024c023046605140118233001e012203ac30105fe08a2031c725000631b2029c0630102008c02982330322001c0018025001e1e3401d868b073618da029c07500a601ca03cc023000e062c001808a80e7008c0c88011000e062c00180731c8d01d60118063000e08cc001800f00e9018e0118191000e08cc001808100c606642e380ab00a6) (ReplayFast.packedGroup 5 0x2040118233073600340098025001e094c0e28833110615c4047883d15de14d440480050dda454c5794001801a008c00382330026043c004801f000600940078e8b18f238a46fc80e1076600b400582530f8e1f244198883231e1dfc3ba883d15de0004545857f0b8e09b2009c019017205e40078067010200640078247003a057c105801314be1c1c094823a8027020400c800f048e00740af820b002602645274013800e00741058019001e092c90180150102005c00185130afe171c00980270626070c1e387f91e5e245c2b0803902421d0c07a81bf0896131c9024027803e02040d28172803b00ec00cc01f0006363400a8cb5003208cc159819a803300540018cb5001231440bc801919fe044417340198012000c6288015196a00640e18d9b0236082c39287530012000c62881c31b36046c0038dc9005e007c6c6800f003a11e423f8026803b027c01840198006001c6e4800918a2007c6c68015196a00a46b880191b9a007423c8a8b109a3c04841830326710076004800318a2005465a800f027636ec08e847f028d006613982ef1af10056004801f0006003c00e8019002a05e40d380071b1a31446b88d9b25ea37241d987c10f921f943ba89f7151633fc36486d508f23734013c4b51b7500660bc81bc802b00740078247000640dc01581a7003a003c12380190012000c00a81d915a608dc28a8e46802b0074105802b034e00640078247035e00240018025004e07bc00a821d06ea016c0248117012e316a013c02b034e0074007824700320024001856503ca2b4c11b804f04a500560158035004e069c00c801d001e091c0d792030012007c04081ef002a146484081fb0dca00dc8c987010e621724302837b01ee018201bc5c519461cc424681a2802b0074015803501b6009c0d38019001e091c0d78081002e0054040801f002e000c01288511a8e04140444035804e00ac0d3801d001e091c00180250102116c01a803710a2016c01e820b02be02bc18f8a24807b007401dc003001e40dc1234037803a003c1238003206e006400e800f048e00d42bf8093004e00ac0d3820b006e028c39f930c806f15fc01b857f000e06bc00f8081002e044c066859f045d00de0078067074a02040af8009035e07bc001837d017e05746018a2a806b116c04980270056069c00c801d001e091c0d780090102005c001804b03b607640c091c315a6044c296816904a608dc1d2816f18063e645b840278056069c00c801d001e091c0d780090102005c00180350126116c01391c3009607640c08ea915a6044c934816904a608dc1d28036804f00d401581a7003a003c12380190006)) (q (ReplayFast.packedGroup 3 0x6245234001804608cc00980250102003c006800100422adc07581f7231602a2000c00d004608cc5508025106620ec76a8fe90002178c0118233001e004c07580810109000601280010cd205c401180110026178c00280bd0051001601182330026003c05b80d9000a01b407581f7011e14d4376871510d221c43318f2f040e20cc2de801a800b00340118233004a003c09185b7015a33dc2a287070c06060c00289c2800300040058081004608cc1cd800f002a048c2db8017000a4bb40c14017801a008c119866f02c1005601182330002002c040839b002601b404781090102001429a80210dda15c43828b448017) (q (ReplayFast.packedGroup 2 0x8c0524003800a00040098003041a007c7148023000e3a2c0048c79001603ec68340058002004c3df8005004608cc040839b0046004c0878009003e000c63c8e291c8e069c0e18cdb002237e404f80331d0d002e0508058800b00040018081206e057a000c0230466000400280551429001601182330002) (ReplayFast.packedGroup 0 0x2004c3df80030102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29416 : (runProg 6 (evenMask 217) (s29416,get4 s29416 0) p29416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h56 h60 h64 h78 h84 h87 h91 h93 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29416 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z5021,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1774,Z6422,Z1774,Z1774⟩,⟨(R u49 Z2499 49),(R Z7482 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z167,Z3884,Z167,Z167⟩,⟨(R (R Z962 u23 23) u27 27),(R Z5198 u84 84),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1962,Z6871,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7754 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4528 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1190 87),Z5436,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2090,(R Z7081 u64 64),Z2090,Z2090⟩,(R Z2996 u124 124)⟩,⟨⟨Z483,(R (R Z4849 u29 29) u93 93),Z483,Z483⟩,⟨(R u91 Z1393 91),Z5755,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u107 Z2273 107),(R Z7325 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z764,(R Z5072 u78 78),Z764,Z764⟩,⟨(R u107 Z1828 107),(R (R Z6568 u28 28) u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),Z7576,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4084,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1064 u23 23) u29 29),(R (R Z5258 u29 29) u93 93),(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1993,(R Z6918 u16 16),Z1993,Z1993⟩,⟨(R Z2759 u62 62),(R Z7845 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z372,Z4585,Z372,Z372⟩,⟨(R u56 Z1219 56),Z5483,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2176,Z7189,Z2176,Z2176⟩,(R u45 Z3117 45)⟩,⟨⟨Z512,Z4876,Z512,Z512⟩,⟨(R u126 (R u94 Z1563 94) 126),Z5797,(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u109 Z2319 109),(R (R Z7352 u16 16) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z824 u78 78),(R (R (R Z5116 u29 29) u78 78) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1866,Z6760,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z7647 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,(R (R Z4212 u29 29) u93 93),Z263,Z263⟩,⟨Z1111,Z5284,Z1111,Z1111⟩,⟨Z2046,Z6955,Z2046,Z2046⟩,(R u87 Z2833 87)⟩,⟨⟨Z392,(R Z4751 u78 78),Z392,Z392⟩,⟨(R Z1305 u93 93),Z5610,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2222 43),(R Z7253 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 (R u94 Z3204 94) 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4926 u29 29) u93 93),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z6230 u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z7390 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,(R Z5157 u78 78),Z898,Z898⟩,⟨Z1888,Z6801,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R Z7684 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4427 u29 29) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1141 94),(R (R (R Z5366 u29 29) u84 84) u93 93),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2062,Z7023,Z2062,Z2062⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z434 65),Z4783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5717 u29 29) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2240 107),(R Z7295 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3300⟩,⟨⟨Z607,Z4965,Z607,Z607⟩,⟨Z1669,Z6298,Z1669,Z1669⟩,⟨(R (R Z2458 u16 16) u64 64),Z7421,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z696 u30 30),Z5028,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1779,Z6438,Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R Z7502 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z178,Z3982,Z178,Z178⟩,⟨Z990,(R (R Z5211 u29 29) u93 93),Z990,Z990⟩,⟨Z1969,(R Z6880 u64 64),Z1969,Z1969⟩,⟨(R u113 Z2712 113),(R Z7764 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4549 u29 29) u93 93),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1196 87),(R (R Z5455 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2099 u120 120),(R Z7162 u64 64),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3037 107)⟩,⟨⟨Z489,(R (R Z4853 u29 29) u93 93),Z489,Z489⟩,⟨(R u91 Z1407 91),Z5762,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2299 45),(R Z7329 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z775,(R (R Z5079 u78 78) u84 84),Z775,Z775⟩,⟨Z1838,(R Z6688 u64 64),Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R (R Z7596 u28 28) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1072 87),(R (R Z5262 u29 29) u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2017,(R Z6925 u16 16),Z2017,Z2017⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z379 u16 16),Z4618,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1229 87),Z5494,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2197,(R Z7201 u64 64),Z2197,Z2197⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u43 Z525 43),(R (R Z4905 u78 78) u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5978,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2324 109),(R (R Z7358 u16 16) u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z828,(R (R (R Z5139 u29 29) u78 78) u93 93),Z828,Z828⟩,⟨Z1873,(R Z6767 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2557 113),Z7669,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z271,Z4236,Z271,Z271⟩,⟨Z1128,Z5298,Z1128,Z1128⟩,⟨Z2050,(R Z6970 u64 64),Z2050,Z2050⟩,(R u56 Z2844 56)⟩,⟨⟨Z396,(R Z4759 u78 78),Z396,Z396⟩,⟨Z1317,Z5617,Z1317,Z1317⟩,⟨(R u107 Z2226 107),Z7274,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4936,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u94 Z1652 94),(R Z6240 u16 16),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7394 u16 16) u64 64),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3496⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z907,(R Z5164 u78 78),Z907,Z907⟩,⟨(R u45 Z1898 45),Z6824,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R Z7695 u28 28),Z2628,Z2628⟩⟩,⟨⟨Z309,Z4449,Z309,Z309⟩,⟨(R u87 Z1177 87),(R Z5373 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u56 Z2066 56),Z7032,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u65 Z449 65),(R Z4793 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1347,(R (R Z5724 u29 29) u93 93),Z1347,Z1347⟩,⟨(R u43 Z2244 43),(R Z7302 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3318⟩,⟨⟨Z612,(R (R Z5003 u29 29) u93 93),Z612,Z612⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6310 u28 28),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2478,Z7430,Z2478,Z2478⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R Z5060 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,(R Z6454 u28 28),Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R (R Z7530 u28 28) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4012,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z996,Z5217,Z996,Z996⟩,⟨Z1981,(R Z6901 u16 16),Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7822 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z4556,Z354,Z354⟩,⟨(R u87 Z1200 87),(R (R Z5459 u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7173 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z501,Z4860,Z501,Z501⟩,⟨(R u91 Z1411 91),Z5769,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2309 45),(R (R Z7333 u16 16) u28 28),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z810,(R (R Z5083 u78 78) u84 84),Z810,Z810⟩,⟨Z1853,(R Z6715 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R Z7629 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4158 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,Z5269,Z1096,Z1096⟩,⟨Z2022,(R Z6929 u16 16),Z2022,Z2022⟩,(R u56 Z2789 56)⟩,⟨⟨Z383,(R (R Z4740 u29 29) u93 93),Z383,Z383⟩,⟨Z1254,(R (R Z5599 u29 29) u93 93),Z1254,Z1254⟩,⟨Z2202,(R Z7226 u64 64),Z2202,Z2202⟩,(R u126 (R u94 Z3191 94) 126)⟩,⟨⟨(R u107 Z547 107),(R Z4912 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1607 87),(R Z6028 u64 64),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2328 109),(R Z7378 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5143 u29 29) u78 78) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1879,(R (R Z6778 u16 16) u64 64),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z7675,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,(R Z4274 u84 84),Z277,Z277⟩,⟨(R u94 Z1132 94),(R Z5342 u84 84),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2054,Z6988,Z2054,Z2054⟩,(R u56 Z2852 56)⟩,⟨⟨Z400,(R Z4767 u78 78),Z400,Z400⟩,⟨(R (R Z1333 u28 28) u30 30),Z5631,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z7285,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3239⟩,⟨⟨Z596,(R Z4943 u84 84),Z596,Z596⟩,⟨Z1659,(R Z6270 u16 16),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7399,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3503⟩⟩,⟨⟨⟨Z158,Z3863,Z158,Z158⟩,⟨(R Z931 u84 84),(R Z5172 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z1925 109),(R Z6838 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2647 56),(R Z7722 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4516 u29 29) u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1181 87),(R Z5377 u84 84),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2076,(R Z7052 u64 64),Z2076,Z2076⟩,(R u60 Z2960 60)⟩,⟨⟨Z465,(R (R Z4802 u29 29) u93 93),Z465,Z465⟩,⟨(R u94 Z1352 94),(R (R Z5731 u29 29) u93 93),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7306 u16 16) u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3326⟩,⟨⟨Z616,(R (R Z5007 u29 29) u93 93),Z616,Z616⟩,⟨Z1754,(R Z6346 u64 64),Z1754,Z1754⟩,⟨Z2482,(R Z7443 u64 64),Z2482,Z2482⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z752,(R Z5065 u78 78),Z752,Z752⟩,⟨(R u107 Z1815 107),(R Z6530 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z7563 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4052 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1005,Z5238,Z1005,Z1005⟩,⟨Z1989,Z6913,Z1989,Z1989⟩,⟨Z2731,(R Z7839 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z360,Z4566,Z360,Z360⟩,⟨Z1215,Z5475,Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7184 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨(R Z508 u78 78),Z4868,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1445 91),Z5782,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2314 109),(R Z7341 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z820,(R Z5092 u78 78),Z820,Z820⟩,⟨Z1861,(R Z6732 u16 16),Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z7639,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z249,(R Z4172 u78 78),Z249,Z249⟩,⟨Z1102,Z5276,Z1102,Z1102⟩,⟨Z2038,Z6934,Z2038,Z2038⟩,(R u87 Z2829 87)⟩,⟨⟨Z388,Z4744,Z388,Z388⟩,⟨(R Z1279 u29 29),(R (R Z5603 u29 29) u93 93),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2206,(R Z7237 u64 64),Z2206,Z2206⟩,(R u126 (R u94 Z3199 94) 126)⟩,⟨⟨(R u107 Z556 107),(R Z4916 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1617 91),Z6118,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2334 45),(R Z7384 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5150 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1884,Z6788,Z1884,Z1884⟩,⟨(R u113 Z2603 113),Z7680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z4350,Z289,Z289⟩,⟨Z1137,(R Z5347 u84 84),Z1137,Z1137⟩,⟨Z2058,(R Z6999 u28 28),Z2058,Z2058⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z405,Z4775,Z405,Z405⟩,⟨(R u94 Z1338 94),(R (R Z5710 u29 29) u93 93),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2235 107),(R Z7291 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3262⟩,⟨⟨Z603,Z4953,Z603,Z603⟩,⟨(R u94 Z1665 94),(R Z6280 u16 16),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7410 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3522⟩⟩,⟨⟨⟨Z162,Z3875,Z162,Z162⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5182 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1943,(R (R Z6847 u28 28) u64 64),Z1943,Z1943⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7749 u28 28),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z333,(R (R Z4520 u29 29) u93 93),Z333,Z333⟩,⟨(R u87 Z1186 87),(R Z5389 u84 84),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2082,(R (R Z7058 u16 16) u28 28),Z2082,Z2082⟩,(R u126 Z2979 126)⟩,⟨⟨Z472,Z4828,Z472,Z472⟩,⟨(R u91 Z1389 91),(R (R Z5742 u29 29) u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z7319 u16 16) u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3337⟩,⟨⟨(R u45 Z627 45),Z5014,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1769,(R Z6400 u64 64),Z1769,Z1769⟩,⟨Z2486,(R (R Z7452 u28 28) u64 64),Z2486,Z2486⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),Z5022,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,Z6426,Z1775,Z1775⟩,⟨(R u49 Z2505 49),Z7484,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z172,Z3885,Z172,Z172⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5203 u84 84),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1965,Z6872,Z1965,Z1965⟩,⟨(R u49 Z2688 49),(R Z7755 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,(R (R Z4532 u29 29) u93 93),Z341,Z341⟩,⟨(R u87 Z1193 87),Z5438,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2093,(R Z7117 u64 64),Z2093,Z2093⟩,Z2999⟩,⟨⟨Z484,(R (R Z4850 u29 29) u93 93),Z484,Z484⟩,⟨(R u91 Z1394 91),Z5756,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2275 107),(R Z7326 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z772,(R (R Z5075 u78 78) u84 84),Z772,Z772⟩,⟨(R u107 Z1830 107),(R Z6628 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R Z7577 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z221 65),(R Z4124 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1065 u23 23),(R (R Z5259 u29 29) u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1994,(R Z6919 u16 16),Z1994,Z1994⟩,⟨(R u126 Z2768 126),(R Z7847 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z374 u16 16),Z4586,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1220 56),Z5487,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2177,Z7190,Z2177,Z2177⟩,(R u45 Z3119 45)⟩,⟨⟨(R u43 Z516 43),Z4878,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z5818,(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨(R u109 Z2320 109),(R (R Z7355 u16 16) u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z825 u78 78),(R Z5117 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1867,(R Z6763 u64 64),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z7648 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z4214,Z267,Z267⟩,⟨Z1114,Z5287,Z1114,Z1114⟩,⟨Z2047,Z6959,Z2047,Z2047⟩,(R Z2834 u120 120)⟩,⟨⟨Z393,(R (R Z4752 u78 78) u84 84),Z393,Z393⟩,⟨Z1307,Z5611,Z1307,Z1307⟩,⟨(R u43 Z2223 43),(R Z7255 u28 28),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z587 u16 16),Z4927,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6232 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7391 u16 16) u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z904,(R Z5158 u78 78),Z904,Z904⟩,⟨Z1889,(R Z6805 u64 64),Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R Z7686 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4428 u29 29) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1144,(R (R (R Z5367 u29 29) u84 84) u93 93),Z1144,Z1144⟩,⟨(R u56 Z2063 56),(R Z7026 u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z437 65),(R Z4786 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1344 94),(R (R Z5718 u29 29) u93 93),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2241 107),(R (R Z7297 u16 16) u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z608,(R (R Z4980 u29 29) u93 93),Z608,Z608⟩,⟨Z1676,Z6302,Z1676,Z1676⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7422 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z5031,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1780,Z6442,Z1780,Z1780⟩,⟨(R u113 Z2509 113),Z7507,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z180,(R (R Z4006 u29 29) u93 93),Z180,Z180⟩,⟨Z992,Z5213,Z992,Z992⟩,⟨Z1970,(R Z6883 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z7765 u28 28) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4550 u29 29) u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1197 87),(R (R Z5456 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2100 u120 120),(R Z7166 u64 64),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z495,(R (R Z4854 u29 29) u93 93),Z495,Z495⟩,⟨(R u91 Z1408 91),Z5763,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2300 45),(R Z7330 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,(R (R Z5080 u78 78) u84 84),Z776,Z776⟩,⟨Z1847,(R Z6700 u64 64),Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R Z7622 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4150 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1078,(R (R Z5263 u29 29) u93 93),Z1078,Z1078⟩,⟨Z2018,(R Z6926 u16 16),Z2018,Z2018⟩,(R u126 Z2780 126)⟩,⟨⟨Z380,Z4673,Z380,Z380⟩,⟨(R u87 Z1230 87),Z5498,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2199,(R Z7214 u64 64),Z2199,Z2199⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z530 43),(R Z4908 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1604 91),Z6006,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2325 109),(R (R Z7360 u16 16) u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z829 u78 78),(R (R (R Z5140 u29 29) u78 78) u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1875,(R (R Z6769 u16 16) u28 28),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z7672 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z272,Z4252,Z272,Z272⟩,⟨(R u94 Z1129 94),Z5306,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2051,(R Z6972 u28 28),Z2051,Z2051⟩,(R u56 Z2846 56)⟩,⟨⟨Z397,(R Z4760 u78 78),Z397,Z397⟩,⟨Z1327,Z5619,Z1327,Z1327⟩,⟨(R u107 Z2227 107),(R Z7277 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4939 u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u94 Z1653 94),(R Z6242 u16 16),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7395 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z908,(R Z5165 u78 78),Z908,Z908⟩,⟨(R u45 Z1899 45),(R Z6828 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7696 u28 28) u64 64),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z315,Z4451,Z315,Z315⟩,⟨(R u87 Z1178 87),(R Z5374 u84 84),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2067,(R Z7033 u64 64),Z2067,Z2067⟩,Z2942⟩,⟨⟨Z455,(R Z4794 u84 84),Z455,Z455⟩,⟨Z1349,(R (R Z5725 u29 29) u93 93),Z1349,Z1349⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7303 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3320⟩,⟨⟨Z613,(R (R Z5004 u29 29) u93 93),Z613,Z613⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6326,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,Z7432,Z2479,Z2479⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R (R (R Z5062 u29 29) u78 78) u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6492 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),Z7552,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z4030,Z189,Z189⟩,⟨Z999,Z5221,Z999,Z999⟩,⟨Z1982,Z6902,Z1982,Z1982⟩,⟨(R u113 Z2720 113),Z7828,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,Z4558,Z356,Z356⟩,⟨Z1201,(R (R Z5463 u29 29) u93 93),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z505,Z4861,Z505,Z505⟩,⟨(R u91 Z1412 91),Z5773,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2310 45),(R Z7338 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R Z5087 u78 78) u84 84),Z811,Z811⟩,⟨Z1856,Z6725,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7631 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4166 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1098,Z5270,Z1098,Z1098⟩,⟨Z2028,(R Z6930 u16 16),Z2028,Z2028⟩,(R u56 Z2795 56)⟩,⟨⟨Z384,Z4741,Z384,Z384⟩,⟨(R (R Z1275 u27 27) u29 29),(R (R Z5600 u29 29) u93 93),(R (R Z1275 u27 27) u29 29),(R (R Z1275 u27 27) u29 29)⟩,⟨Z2203,(R Z7228 u28 28),Z2203,Z2203⟩,(R u126 (R u94 Z3193 94) 126)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4913 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1608,Z6050,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R Z7379 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1880,Z6779,Z1880,Z1880⟩,⟨(R u49 Z2579 49),(R Z7677 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,(R Z4276 u84 84),Z283,Z283⟩,⟨Z1133,(R Z5343 u84 84),Z1133,Z1133⟩,⟨(R u56 Z2055 56),(R Z6991 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 Z2853 56)⟩,⟨⟨Z401,Z4769,Z401,Z401⟩,⟨(R u94 Z1334 94),Z5646,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u107 Z2232 107),(R Z7286 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3258⟩,⟨⟨Z597,(R Z4946 u84 84),Z597,Z597⟩,⟨(R u94 Z1662 94),(R Z6274 u16 16),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7401 u28 28),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨Z159,Z3864,Z159,Z159⟩,⟨(R Z932 u84 84),(R Z5173 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1930 109),(R Z6842 u28 28),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2648 60),(R Z7726 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z330,(R (R Z4517 u29 29) u93 93),Z330,Z330⟩,⟨(R u87 Z1182 87),(R Z5381 u84 84),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2077,(R Z7053 u16 16),Z2077,Z2077⟩,(R u60 Z2962 60)⟩,⟨⟨Z466,Z4804,Z466,Z466⟩,⟨Z1353,(R (R Z5732 u29 29) u93 93),Z1353,Z1353⟩,⟨(R u43 Z2249 43),(R Z7307 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3327⟩,⟨⟨Z617,(R (R Z5011 u29 29) u93 93),Z617,Z617⟩,⟨Z1755,(R Z6348 u64 64),Z1755,Z1755⟩,⟨Z2483,(R Z7448 u28 28),Z2483,Z2483⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z753,(R Z5066 u78 78),Z753,Z753⟩,⟨(R u107 Z1818 107),(R Z6532 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z7566 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4078 u29 29) u93 93),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1008,Z5240,Z1008,Z1008⟩,⟨Z1990,Z6915,Z1990,Z1990⟩,⟨Z2734,(R Z7841 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z365,Z4568,Z365,Z365⟩,⟨(R u56 Z1216 56),Z5476,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2155,(R Z7185 u16 16),Z2155,Z2155⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨Z509,Z4870,Z509,Z509⟩,⟨(R (R Z1465 u84 84) u124 124),Z5789,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7342 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z821,(R Z5094 u78 78),Z821,Z821⟩,⟨Z1862,Z6742,Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z7642 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,(R Z4186 u78 78),Z258,Z258⟩,⟨Z1105,Z5277,Z1105,Z1105⟩,⟨Z2041,(R Z6936 u28 28),Z2041,Z2041⟩,Z2830⟩,⟨⟨Z389,Z4745,Z389,Z389⟩,⟨(R u91 Z1283 91),(R (R Z5607 u29 29) u93 93),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2212 43),(R Z7238 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u126 (R u94 Z3200 94) 126)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4920 u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1618 87),Z6174,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2336 45),(R (R Z7387 u16 16) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1885,(R Z6792 u64 64),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7681 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z4352,Z292,Z292⟩,⟨(R u94 Z1138 94),(R (R (R Z5363 u29 29) u84 84) u93 93),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u56 Z2059 56),(R (R Z7000 u28 28) u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z406,Z4776,Z406,Z406⟩,⟨(R u94 Z1339 94),(R (R Z5711 u29 29) u93 93),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2237 107),(R Z7292 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3263⟩,⟨⟨Z604,(R (R Z4955 u29 29) u93 93),Z604,Z604⟩,⟨(R u94 Z1666 94),(R Z6288 u16 16),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2435,Z7411,Z2435,Z2435⟩,Z3524⟩⟩,⟨⟨⟨Z164,Z3880,Z164,Z164⟩,⟨(R (R Z958 u23 23) u27 27),(R Z5186 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1955,Z6863,Z1955,Z1955⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7750 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4522 u29 29) u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1187 87),(R Z5391 u84 84),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2084,(R Z7062 u16 16),Z2084,Z2084⟩,(R u126 Z2989 126)⟩,⟨⟨Z475,Z4831,Z475,Z475⟩,⟨(R u91 Z1390 91),(R (R Z5746 u29 29) u93 93),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u107 Z2269 107),(R Z7320 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3339⟩,⟨⟨(R u109 Z657 109),Z5015,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,Z6402,Z1770,Z1770⟩,⟨(R u49 Z2490 49),(R Z7467 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z5023,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1777,Z6430,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R Z7485 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z174,Z3886,Z174,Z174⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5207 u84 84),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1966,(R Z6873 u64 64),Z1966,Z1966⟩,⟨(R u49 Z2694 49),(R Z7759 u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z4534 u29 29) u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1194 87),Z5442,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2096 u120 120),(R Z7127 u64 64),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z485,(R (R Z4851 u29 29) u93 93),Z485,Z485⟩,⟨(R u91 Z1395 91),Z5760,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2277 107),(R Z7327 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z773,(R (R (R (R Z5077 u29 29) u78 78) u84 84) u93 93),Z773,Z773⟩,⟨Z1833,(R Z6652 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z7587 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4128 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R Z5260 u29 29) u93 93),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1995,(R Z6920 u16 16),Z1995,Z1995⟩,⟨(R u126 Z2769 126),(R Z7850 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4587,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),Z5489,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2178,(R Z7192 u28 28),Z2178,Z2178⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u43 Z519 43),Z4884,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5856,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R (R Z7356 u16 16) u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z826 u78 78),(R Z5126 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1869,(R Z6764 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z7650 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z268,Z4216,Z268,Z268⟩,⟨(R u94 Z1123 94),Z5293,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z2048,(R Z6961 u28 28),Z2048,Z2048⟩,(R u56 Z2841 56)⟩,⟨⟨Z394,(R (R (R Z4757 u29 29) u78 78) u93 93),Z394,Z394⟩,⟨Z1315,Z5612,Z1315,Z1315⟩,⟨(R u43 Z2224 43),(R (R Z7256 u28 28) u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3211⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4928,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6234 u16 16),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2360 109),(R Z7392 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z905,(R Z5159 u78 78),Z905,Z905⟩,⟨Z1890,Z6812,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R Z7687 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4430,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1175 87),(R (R (R Z5368 u29 29) u84 84) u93 93),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2064,Z7027,Z2064,Z2064⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4788 u29 29) u84 84) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1345 94),(R (R Z5719 u29 29) u93 93),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2242,(R Z7300 u16 16),Z2242,Z2242⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z610,Z4990,Z610,Z610⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6304,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7424 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3653,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z724,(R (R Z5057 u78 78) u84 84),Z724,Z724⟩,⟨Z1781,(R Z6446 u64 64),Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R Z7511 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z182,(R (R Z4008 u29 29) u93 93),Z182,Z182⟩,⟨Z993,Z5214,Z993,Z993⟩,⟨Z1976,(R Z6885 u16 16),Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R (R Z7767 u28 28) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z348,(R (R Z4552 u29 29) u93 93),Z348,Z348⟩,⟨(R u87 Z1198 87),(R (R Z5457 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2101 u120 120),(R Z7169 u64 64),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z499,(R (R Z4858 u29 29) u93 93),Z499,Z499⟩,⟨(R u91 Z1409 91),Z5767,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2301 45),(R (R Z7331 u16 16) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z808,(R (R Z5081 u78 78) u84 84),Z808,Z808⟩,⟨Z1849,(R Z6706 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2527 49),(R Z7626 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4152 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1093 u93 93),(R (R Z5267 u29 29) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2020,(R Z6927 u16 16),Z2020,Z2020⟩,(R Z2783 u120 120)⟩,⟨⟨Z381,Z4675,Z381,Z381⟩,⟨(R u87 Z1235 87),Z5502,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2200,Z7215,Z2200,Z2200⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4910 u29 29) u78 78) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1605 91),Z6008,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2326 109),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5141 u29 29) u78 78) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1876,(R Z6773 u16 16),Z1876,Z1876⟩,⟨Z2574,Z7673,Z2574,Z2574⟩⟩,⟨⟨Z273,(R (R (R Z4270 u29 29) u84 84) u93 93),Z273,Z273⟩,⟨(R u94 Z1130 94),(R (R (R Z5316 u29 29) u84 84) u93 93),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u56 Z2052 56),Z6978,(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 Z2847 56)⟩,⟨⟨Z398,(R Z4761 u78 78),Z398,Z398⟩,⟨(R (R Z1329 u28 28) u30 30),Z5624,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z7280,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z592,(R (R (R Z4941 u29 29) u84 84) u93 93),Z592,Z592⟩,⟨(R u94 Z1654 94),(R Z6244 u16 16),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7396 u16 16) u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨Z151,Z3861,Z151,Z151⟩,⟨Z929,(R Z5167 u78 78),Z929,Z929⟩,⟨(R u109 Z1918 109),Z6833,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7711 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R Z321 u23 23),Z4465,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1179 87),(R Z5375 u84 84),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u56 Z2068 56),(R Z7035 u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z2946⟩,⟨⟨Z459,(R Z4798 u84 84),Z459,Z459⟩,⟨(R u94 Z1350 94),(R (R Z5726 u29 29) u93 93),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2246 43),(R Z7304 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3322⟩,⟨⟨Z614,(R (R Z5005 u29 29) u93 93),Z614,Z614⟩,⟨Z1731,Z6328,Z1731,Z1731⟩,⟨Z2480,(R Z7433 u64 64),Z2480,Z2480⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),(R Z5063 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),(R Z6494 u28 28),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2514 113),(R Z7556 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4046,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1001,(R (R Z5236 u29 29) u93 93),Z1001,Z1001⟩,⟨Z1987,Z6905,Z1987,Z1987⟩,⟨(R u113 Z2725 113),(R Z7829 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,Z4562,Z357,Z357⟩,⟨Z1212,Z5473,Z1212,Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7178 u16 16) u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z506 u78 78),Z4863,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1440 91),Z5774,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2311 45),(R Z7339 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z812,(R Z5089 u78 78),Z812,Z812⟩,⟨Z1858,Z6727,Z1858,Z1858⟩,⟨(R u49 Z2531 49),(R Z7632 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,(R Z4168 u78 78),Z244,Z244⟩,⟨Z1099,Z5271,Z1099,Z1099⟩,⟨Z2032,(R (R Z6931 u16 16) u64 64),Z2032,Z2032⟩,Z2827⟩,⟨⟨Z385,Z4742,Z385,Z385⟩,⟨(R (R Z1276 u27 27) u29 29),(R (R Z5601 u29 29) u93 93),(R (R Z1276 u27 27) u29 29),(R (R Z1276 u27 27) u29 29)⟩,⟨Z2204,Z7234,Z2204,Z2204⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 Z551 107),(R Z4914 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6098 u64 64),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2331 45),(R (R Z7382 u16 16) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5148 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,Z6781,Z1882,Z1882⟩,⟨(R u49 Z2588 49),Z7678,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,(R (R Z4325 u29 29) u93 93),Z285,Z285⟩,⟨(R u94 Z1135 94),(R Z5344 u84 84),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2056,(R Z6996 u28 28),Z2056,Z2056⟩,(R u56 Z2856 56)⟩,⟨⟨Z402,(R (R Z4773 u29 29) u93 93),Z402,Z402⟩,⟨Z1335,(R (R Z5708 u29 29) u93 93),Z1335,Z1335⟩,⟨(R u107 Z2233 107),Z7288,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3260⟩,⟨⟨Z599,(R Z4947 u84 84),Z599,Z599⟩,⟨(R u94 Z1663 94),(R Z6276 u16 16),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7405,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨(R Z933 u84 84),(R Z5177 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1931 109),(R Z6843 u28 28),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7729 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z331,(R (R Z4518 u29 29) u93 93),Z331,Z331⟩,⟨(R u87 Z1183 87),(R Z5382 u84 84),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2079,(R Z7055 u16 16),Z2079,Z2079⟩,(R Z2971 u62 62)⟩,⟨⟨Z470,Z4812,Z470,Z470⟩,⟨(R u91 Z1387 91),(R (R Z5733 u29 29) u93 93),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7310 u16 16) u28 28),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3328⟩,⟨⟨Z618,Z5012,Z618,Z618⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨Z2484,(R Z7449 u28 28),Z2484,Z2484⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R Z5067 u78 78),Z758,Z758⟩,⟨(R u107 Z1819 107),(R Z6562 u28 28),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z7568 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4080 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨Z1991,(R Z6916 u64 64),Z1991,Z1991⟩,⟨(R u56 Z2737 56),(R Z7842 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z366,Z4570,Z366,Z366⟩,⟨(R u56 Z1217 56),Z5481,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2173,(R Z7186 u16 16),Z2173,Z2173⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R Z510 u78 78),Z4871,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u126 (R u94 Z1558 94) 126),Z5790,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u109 Z2316 109),(R (R Z7343 u16 16) u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z822,(R Z5097 u78 78),Z822,Z822⟩,⟨Z1863,(R Z6747 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2551 113),(R Z7645 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z261,(R Z4188 u78 78),Z261,Z261⟩,⟨Z1107,Z5278,Z1107,Z1107⟩,⟨Z2043,Z6942,Z2043,Z2043⟩,(R u87 Z2831 87)⟩,⟨⟨Z390,Z4746,Z390,Z390⟩,⟨(R u91 Z1284 91),Z5608,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2213 43),(R Z7247 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u126 (R u94 Z3202 94) 126)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4921 u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1625,Z6176,Z1625,Z1625⟩,⟨(R u45 Z2338 45),(R Z7388 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z883,(R Z5152 u78 78),Z883,Z883⟩,⟨Z1886,Z6794,Z1886,Z1886⟩,⟨(R u113 Z2605 113),Z7682,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4425 u29 29) u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1139 94),(R (R (R Z5364 u29 29) u84 84) u93 93),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2060,Z7018,Z2060,Z2060⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4777,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1340 94),(R (R Z5712 u29 29) u93 93),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u107 Z2238 107),(R Z7293 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3293 126)⟩,⟨⟨Z605,Z4960,Z605,Z605⟩,⟨(R u94 Z1667 94),(R (R Z6290 u16 16) u64 64),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R Z2456 u64 64),(R Z7413 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z165,Z3881,Z165,Z165⟩,⟨(R Z959 u23 23),(R Z5195 u84 84),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1956,Z6869,Z1956,Z1956⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7752 u28 28),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z335,(R (R Z4524 u29 29) u93 93),Z335,Z335⟩,⟨(R u87 Z1188 87),(R (R Z5432 u29 29) u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2086,(R Z7063 u16 16),Z2086,Z2086⟩,(R u126 Z2990 126)⟩,⟨⟨Z477,Z4833,Z477,Z477⟩,⟨(R u91 Z1391 91),Z5753,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2270 107),(R Z7321 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3351⟩,⟨⟨(R u109 Z659 109),Z5016,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z6406,Z1771,Z1771⟩,⟨(R u49 Z2492 49),Z7474,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z5024,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1778,Z6434,Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R Z7488 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,(R Z3980 u78 78),Z176,Z176⟩,⟨(R u91 Z982 91),Z5209,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1967,Z6879,Z1967,Z1967⟩,⟨(R u113 Z2708 113),(R (R Z7762 u28 28) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,(R (R Z4536 u29 29) u93 93),Z344,Z344⟩,⟨(R u87 Z1195 87),(R (R Z5454 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2098 u120 120),(R (R Z7136 u28 28) u64 64),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z488,(R (R Z4852 u29 29) u93 93),Z488,Z488⟩,⟨(R u91 Z1397 91),Z5761,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R Z2294 u124 124),(R Z7328 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,(R (R Z5078 u78 78) u84 84),Z774,Z774⟩,⟨Z1837,Z6666,Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z7593 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R (R Z5261 u29 29) u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1996,(R (R Z6922 u16 16) u28 28),Z1996,Z1996⟩,⟨(R u126 Z2777 126),(R Z7851 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4588,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),Z5493,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2196,Z7198,Z2196,Z2196⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u43 Z521 43),(R Z4904 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1582,(R Z5968 u16 16),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R (R Z7357 u16 16) u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5138 u29 29) u78 78) u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1870,(R Z6766 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2556 113),(R (R Z7651 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z4234,Z270,Z270⟩,⟨(R u94 Z1126 94),Z5297,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2049,Z6967,Z2049,Z2049⟩,(R u56 Z2843 56)⟩,⟨⟨Z395,(R Z4758 u78 78),Z395,Z395⟩,⟨Z1316,Z5616,Z1316,Z1316⟩,⟨(R u43 Z2225 43),(R Z7271 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z589 u28 28),Z4930,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6236 u16 16),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7393 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,(R Z5160 u78 78),Z906,Z906⟩,⟨(R u45 Z1892 45),Z6823,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R Z7693 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z300,Z4432,Z300,Z300⟩,⟨(R u87 Z1176 87),(R (R (R Z5372 u29 29) u84 84) u93 93),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2065 56),(R Z7030 u64 64),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z446 65),(R Z4792 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1346 94),(R (R Z5720 u29 29) u93 93),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u43 Z2243 43),(R Z7301 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3317⟩,⟨⟨Z611,(R (R Z5002 u29 29) u93 93),Z611,Z611⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6306,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2477,Z7429,Z2477,Z2477⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),(R Z5058 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6448 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R Z7526 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z4010,Z185,Z185⟩,⟨Z995,Z5215,Z995,Z995⟩,⟨Z1979,(R Z6900 u64 64),Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R (R Z7768 u28 28) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,Z4554,Z353,Z353⟩,⟨(R u87 Z1199 87),(R (R Z5458 u29 29) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7171 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z500,Z4859,Z500,Z500⟩,⟨(R u91 Z1410 91),Z5768,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2307 45),(R Z7332 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,(R (R Z5082 u78 78) u84 84),Z809,Z809⟩,⟨Z1850,(R Z6708 u64 64),Z1850,Z1850⟩,⟨(R u49 Z2528 49),Z7628,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4156 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5268,Z1095,Z1095⟩,⟨Z2021,(R Z6928 u16 16),Z2021,Z2021⟩,Z2787⟩,⟨⟨Z382,(R Z4733 u78 78),Z382,Z382⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5598 u29 29) u93 93),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2201,Z7223,Z2201,Z2201⟩,(R u126 (R u94 Z3188 94) 126)⟩,⟨⟨(R u107 Z545 107),(R Z4911 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1606 87),(R Z6026 u64 64),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z7377 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5142 u29 29) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1877,(R Z6774 u16 16),Z1877,Z1877⟩,⟨Z2575,Z7674,Z2575,Z2575⟩⟩,⟨⟨Z276,(R (R (R Z4272 u29 29) u84 84) u93 93),Z276,Z276⟩,⟨Z1131,(R (R (R Z5341 u29 29) u84 84) u93 93),Z1131,Z1131⟩,⟨Z2053,(R Z6981 u64 64),Z2053,Z2053⟩,(R u56 Z2850 56)⟩,⟨⟨Z399,(R Z4763 u78 78),Z399,Z399⟩,⟨(R (R Z1330 u28 28) u30 30),Z5626,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2229 107),(R Z7282 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3237⟩,⟨⟨Z594,(R Z4942 u84 84),Z594,Z594⟩,⟨(R u94 Z1655 94),(R Z6248 u16 16),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7397 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨Z157,Z3862,Z157,Z157⟩,⟨(R Z930 u84 84),(R Z5171 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z1924 109),Z6835,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7714,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z328,(R (R Z4514 u29 29) u93 93),Z328,Z328⟩,⟨(R u87 Z1180 87),(R Z5376 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2069 56),(R Z7036 u64 64),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u60 Z2949 60)⟩,⟨⟨Z460,Z4800,Z460,Z460⟩,⟨(R u94 Z1351 94),(R (R Z5727 u29 29) u93 93),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2247 43),(R Z7305 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3325⟩,⟨⟨Z615,(R (R Z5006 u29 29) u93 93),Z615,Z615⟩,⟨Z1742,Z6342,Z1742,Z1742⟩,⟨Z2481,(R Z7434 u28 28),Z2481,Z2481⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z751,(R Z5064 u78 78),Z751,Z751⟩,⟨(R u43 Z1793 43),Z6510,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2515 113),(R Z7560 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4048,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1002,Z5237,Z1002,Z1002⟩,⟨Z1988,(R Z6907 u28 28),Z1988,Z1988⟩,⟨(R u113 Z2726 113),(R Z7836 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z4565,Z359,Z359⟩,⟨(R u56 Z1214 56),Z5474,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7183 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R Z507 u78 78),Z4867,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1442 91),Z5778,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2313 109),(R Z7340 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z813,(R (R (R Z5091 u29 29) u78 78) u93 93),Z813,Z813⟩,⟨Z1859,(R Z6730 u64 64),Z1859,Z1859⟩,⟨(R u49 Z2532 49),(R Z7633 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,(R Z4170 u78 78),Z247,Z247⟩,⟨Z1101,Z5272,Z1101,Z1101⟩,⟨Z2034,Z6933,Z2034,Z2034⟩,(R u87 Z2828 87)⟩,⟨⟨Z386,Z4743,Z386,Z386⟩,⟨(R Z1278 u27 27),(R (R Z5602 u29 29) u93 93),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2205,Z7236,Z2205,Z2205⟩,(R u126 (R u94 Z3197 94) 126)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4915 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6100 u64 64),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2333 45),(R Z7383 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5149 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1883,Z6787,Z1883,Z1883⟩,⟨(R u113 Z2602 113),Z7679,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R (R Z4328 u29 29) u93 93),Z286,Z286⟩,⟨(R u94 Z1136 94),(R Z5346 u84 84),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u56 Z2057 56),(R Z6997 u28 28),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u56 Z2859 56)⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨Z1336,(R (R Z5709 u29 29) u93 93),Z1336,Z1336⟩,⟨(R u107 Z2234 107),(R Z7289 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3261⟩,⟨⟨Z602,(R Z4951 u84 84),Z602,Z602⟩,⟨(R u94 Z1664 94),(R Z6278 u16 16),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7406,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3521⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,⟨Z934,(R Z5178 u78 78),Z934,Z934⟩,⟨Z1939,(R Z6844 u28 28),Z1939,Z1939⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7732 u64 64),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z4519 u29 29) u93 93),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1184 87),(R Z5384 u84 84),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2080,(R Z7056 u16 16),Z2080,Z2080⟩,(R u126 Z2978 126)⟩,⟨⟨Z471,(R (R Z4827 u29 29) u93 93),Z471,Z471⟩,⟨(R u91 Z1388 91),(R (R Z5738 u29 29) u93 93),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2251 43),(R Z7315 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3335⟩,⟨⟨(R u45 Z622 45),Z5013,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,(R Z6398 u64 64),Z1768,Z1768⟩,⟨Z2485,(R Z7451 u28 28),Z2485,Z2485⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3682,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z761,(R Z5068 u78 78),Z761,Z761⟩,⟨(R u107 Z1827 107),(R (R Z6566 u28 28) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),Z7574,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4082,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5246,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1992,(R Z6917 u16 16),Z1992,Z1992⟩,⟨(R u56 Z2750 56),Z7844,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z369,Z4572,Z369,Z369⟩,⟨Z1218,Z5482,Z1218,Z1218⟩,⟨Z2175,(R (R Z7187 u16 16) u64 64),Z2175,Z2175⟩,Z3105⟩,⟨⟨(R Z511 u78 78),Z4875,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u126 (R u94 Z1560 94) 126),Z5791,(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u109 Z2317 109),(R Z7348 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z823,(R Z5101 u78 78),Z823,Z823⟩,⟨Z1864,Z6758,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R Z7646 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,(R (R Z4210 u29 29) u93 93),Z262,Z262⟩,⟨Z1108,Z5280,Z1108,Z1108⟩,⟨Z2044,(R Z6945 u64 64),Z2044,Z2044⟩,(R u87 Z2832 87)⟩,⟨⟨Z391,Z4750,Z391,Z391⟩,⟨(R u91 Z1296 91),Z5609,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2214 43),(R Z7252 u28 28),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u126 (R u94 Z3203 94) 126)⟩,⟨⟨Z565,Z4922,Z565,Z565⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6182,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R Z7389 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z894,(R Z5156 u78 78),Z894,Z894⟩,⟨Z1887,Z6800,Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z7683,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4426 u29 29) u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1140,(R (R (R Z5365 u29 29) u84 84) u93 93),Z1140,Z1140⟩,⟨(R u56 Z2061 56),(R Z7021 u64 64),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z429,Z4779,Z429,Z429⟩,⟨Z1342,(R (R Z5716 u29 29) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2239 107),(R Z7294 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3294 126)⟩,⟨⟨Z606,Z4961,Z606,Z606⟩,⟨Z1668,(R (R Z6292 u16 16) u64 64),Z1668,Z1668⟩,⟨(R Z2457 u16 16),Z7419,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3546⟩⟩,⟨⟨⟨Z166,Z3883,Z166,Z166⟩,⟨(R Z960 u27 27),(R (R (R Z5197 u29 29) u84 84) u93 93),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1959,Z6870,Z1959,Z1959⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z7753 u28 28) u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4526 u29 29) u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1189 87),Z5435,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2088,(R (R Z7067 u16 16) u64 64),Z2088,Z2088⟩,(R u126 Z2991 126)⟩,⟨⟨Z478,Z4837,Z478,Z478⟩,⟨(R u91 Z1392 91),Z5754,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2272 107),(R (R Z7322 u16 16) u28 28),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3357⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5020,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1772,(R Z6410 u28 28),Z1772,Z1772⟩,⟨(R u49 Z2495 49),(R Z7478 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29416 ok29416)
