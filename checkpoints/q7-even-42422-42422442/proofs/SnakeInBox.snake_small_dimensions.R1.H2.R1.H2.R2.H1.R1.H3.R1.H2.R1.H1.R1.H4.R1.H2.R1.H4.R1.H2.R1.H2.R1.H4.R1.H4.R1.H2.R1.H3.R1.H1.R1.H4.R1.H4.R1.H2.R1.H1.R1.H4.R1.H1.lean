import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s35209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 11476983951) (lf 9371846796239801221150) (lf 11476983951) (lf 11476983951)) (node (lf 8707854107422429315212) (lf 122606956314666) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846266603) (lf 8560118002699601379364) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3375481) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 1117024657037197352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762089264516544363790356) (lf 2097247) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 8781713125362212110384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 1810635) (lf 104463000387596) (lf 1810635) (lf 1810635)) (lf 13872496543863466164280)) (node (node (lf 1466531) (lf 1080976073842098252) (lf 1466531) (lf 1466531)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 140750642249748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1157564758855909568))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401449) (lf 9372026940224896368670) (lf 401449) (lf 401449)) (node (lf 8781650092566125297806) (lf 140752454975524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 7674638259462424887334) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080497671) (lf 3383707) (lf 2080497671) (lf 2080497671)) (node (lf 12953526455) (lf 8265006136212335362102) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 9126969352) (lf 974919) (lf 974919)) (node (lf 9445818464107210014896) (lf 1153051259327840312) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080595979) (lf 918841538850160698) (lf 2080595979) (lf 2080595979)) (node (lf 141300197744825) (lf 9372026955618059157562) (lf 141300197744825) (lf 141300197744825)) (node (lf 794717) (lf 801728704132038670) (lf 794717) (lf 794717)) (lf 9445854497302006923448)) (node (node (lf 31338833174565) (lf 1080987068958376032) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595131529) (lf 9372062994310682837068) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 1071947981517602854) (lf 15906676933) (lf 15906676933)) (lf 3375377))) (node (node (node (lf 13221601413) (lf 3473755) (lf 13221601413) (lf 13221601413)) (node (lf 12550824083) (lf 1116994970222805032) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 14161412144) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 8707800042780114944038) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219407) (lf 900827138461597726) (lf 5436219407) (lf 5436219407)) (node (lf 102816351084699) (lf 9371864823832450269238) (lf 102816351084699) (lf 102816351084699)) (node (lf 1630359) (lf 7674638242969750470664) (lf 1630359) (lf 1630359)) (node (lf 8121131093) (lf 134154378182736) (lf 8121131093) (lf 8121131093))) (node (node (lf 120957017735308) (lf 927847087293972544) (lf 120957017735308) (lf 120957017735308)) (node (lf 1614019) (lf 8265069192104676802624) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 101164599672846) (lf 2089183) (lf 2089183)) (lf 208915397509212)) (node (node (lf 57728186064937) (lf 1144001175226744862) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772278987) (lf 9372026976508780085344) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 12751994942) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3309929) (lf 13356032135) (lf 13356032135)) (node (lf 34638441930775) (lf 927853678659469352) (lf 34638441930775) (lf 34638441930775)) (node (lf 132506252353737) (lf 1044957721445335096) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 114361021104176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 151738241949714) (lf 136352529055784) (lf 151738241949714) (lf 151738241949714)) (node (lf 69823216705591) (lf 7527136375461634375738) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843417) (lf 78074720927756) (lf 1843417) (lf 1843417)) (node (lf 8523800631) (lf 1153035866970128452) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319071) (lf 927851485340483656) (lf 1319071) (lf 1319071)) (node (lf 7822338331541218279556) (lf 8265060189303468556360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1310740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9445881521099734106334)) (node (node (lf 7315267597) (lf 9150422816960100646942) (lf 7315267597) (lf 7315267597)) (node (lf 130305886871749) (lf 87970460360718) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 1071986464424575084) (lf 136904835915977) (lf 136904835915977)) (lf 3162419)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 16040419471) (lf 8855355976573503766558) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 1728672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 127554355527716) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 7379535399074901999670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 990910679573217476) (lf 1062965523690389572) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507191877809) (lf 127555295051826) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458889) (lf 1080971125167358006) (lf 12416458889) (lf 12416458889)) (node (lf 17114325175) (lf 8265069188806141919290) (lf 17114325175) (lf 17114325175)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415)) (lf 13872496542763149099064)) (node (node (lf 15369281669) (lf 954876383787122766) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 8265069198701746569292) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 792723705108496420) (lf 7047258181) (lf 7047258181)) (lf 1157561459784024256))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 4362477609) (lf 918834384642424872) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 14966636582) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 101166210285606) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593097067773902854) (lf 3506559) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16711688377) (lf 7527172402059630149686) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 6125057697579801018376) (lf 1777875) (lf 1777875)) (node (lf 9445818463007429755056) (lf 129755123646526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269899) (lf 954870335869190202) (lf 1269899) (lf 1269899)) (node (lf 106115288670369) (lf 7822320312737077985344) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305045) (lf 936836692953399310) (lf 15101305045) (lf 15101305045)) (lf 1007731)) (node (node (lf 26940786663433) (lf 1144046259834699888) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906121) (lf 9371900865823608832078) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 11812470832) (lf 15369543845) (lf 15369543845)) (lf 3522833))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 12416606373) (lf 927847081589604392) (lf 12416606373) (lf 12416606373)) (node (lf 6510223433) (lf 950373882396278832) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735759) (lf 104465013653546) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219401) (lf 1008895937332641822) (lf 5436219401) (lf 5436219401)) (node (lf 1126004372998078618) (lf 9150512902146787754038) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288981) (lf 97865662087176) (lf 6510288981) (lf 6510288981)) (node (lf 16443662549) (lf 134155988795496) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960965571011592206) (lf 1008911876090232867) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 8265096213702441074752) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 127552879132686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 10994736881380117200906) (lf 7527091324072197799966) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551710789) (lf 1004392885984198664) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642313) (lf 15839002732) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 4899020805) (lf 3244399) (lf 4899020805) (lf 4899020805)) (node (lf 93696104730989123407855638) (lf 1144026463994478632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898670280) (lf 14161576004) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 134152230699056) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 837769590745808950) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 8855301948771138011194) (lf 12953575611) (lf 12953575611)) (node (lf 761931) (lf 10738565132) (lf 761931) (lf 761931)) (node (lf 16712130743) (lf 1153049061915164752) (lf 16712130743) (lf 16712130743))) (node (node (lf 15100813471) (lf 1008916278633300040) (lf 15100813471) (lf 15100813471)) (node (lf 1630279) (lf 7822347338732888768584) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 11140382740) (lf 1876163) (lf 1876163)) (lf 9408965512754617893054)) (node (node (lf 1351139265060569100) (lf 7600923336363444011038) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 114912724033677) (lf 950356287928270862) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 6494001601647080685604) (lf 136905372803273) (lf 136905372803273)) (lf 3178809)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 855780697633505422) (lf 8855364983772758523934) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644899552838074382) (lf 130856850292846) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224444023324234301610) (lf 17181212708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167489035) (lf 3375485) (lf 5167489035) (lf 5167489035)) (node (lf 66524279136297) (lf 8264979114614571089974) (lf 66524279136297) (lf 66524279136297)) (node (lf 729171) (lf 140753059438696) (lf 729171) (lf 729171)) (node (lf 141303419347153) (lf 114361557975096) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101165808402568) (lf 1144021519950659638) (lf 101165808402568) (lf 101165808402568)) (node (lf 1581121) (lf 8265096210403906191418) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1153035863212032012) (lf 1728667) (lf 1728667)) (lf 141303956283625)) (node (node (lf 10847144912192706764834) (lf 1144027568137027662) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852564549) (lf 1044925284241702948) (lf 7852564549) (lf 7852564549)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3473749) (lf 4630618117) (lf 4630618117)) (node (lf 16174817457) (lf 1080963973643681832) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412361) (lf 1004403883382341674) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 107763280150566) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 107212987236382) (lf 13892706439) (lf 13892706439)) (node (lf 34638576115755) (lf 8855337975369133785142) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1153011673687425032) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 127556503011396) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550660251) (lf 1080971125435793466) (lf 12550660251) (lf 12550660251)) (node (lf 869299194036617376) (lf 9371846814931498893376) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810645) (lf 140748226936846) (lf 1810645) (lf 1810645)) (lf 17114816755)) (node (node (lf 57727112241161) (lf 837756396002148382) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 9150666037728258162766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 11946688562) (lf 7047274535) (lf 7047274535)) (lf 3277077))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 12349489316) (lf 1116998268757737512) (lf 12349489316) (lf 12349489316)) (node (lf 123709085573325) (lf 1062946276331118640) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 129753781469226) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023082331209736) (lf 1116999920575774750) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1564735) (lf 9371900852629469298742) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 104462731952136) (lf 8120967257) (lf 8120967257)) (node (lf 1117027414004498644) (lf 17181802604) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86441664369572064459407374) (lf 1080969474624847936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115941660810297348) (lf 8855446067257749012544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345441489) (lf 17181032462) (lf 141302345441489) (lf 141302345441489)) (lf 115457101795695841518534718)) (node (node (lf 3288686629) (lf 9150404802561591132190) (lf 3288686629) (lf 3288686629)) (node (lf 59928551661581) (lf 1004403881100640264) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807751488355205487820872) (lf 1062953976402378814) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227943))) (node (node (node (lf 13490004101) (lf 3408241) (lf 13490004101) (lf 13490004101)) (node (lf 101717107957927) (lf 1144027563506122792) (lf 101717107957927) (lf 101717107957927)) (node (lf 679955) (lf 15570985064) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 8560172052492199690288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237139) (lf 864791188510081078) (lf 1237139) (lf 1237139)) (node (lf 106115691372703) (lf 7822320309438543102010) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007699) (lf 1153012773467504652) (lf 1007699) (lf 1007699)) (node (lf 17114783927) (lf 8781713156148537688168) (lf 17114783927) (lf 17114783927))) (node (node (lf 15101075617) (lf 1117002671837872200) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 9371873840927309676616) (lf 15503794375) (lf 15503794375)) (node (lf 1892547) (lf 12751192084) (lf 1892547) (lf 1892547)) (lf 141304358904033)) (node (node (lf 16040468651) (lf 9150449838557864919070) (lf 16040468651) (lf 16040468651)) (node (lf 130306960629957) (lf 1062965520066510862) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117020816129425608) (lf 1153012775078117412) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 1071961176731336846) (lf 8855446048566051340318) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967695) (lf 1004403882979688484) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194637) (lf 1153049058962374692) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758472325) (lf 3473789) (lf 13758472325) (lf 13758472325)) (node (lf 1405189058262908968) (lf 7379562420672666271798) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 680007) (lf 140753864745076) (lf 680007) (lf 680007)) (node (lf 141303419314353) (lf 134152767569976) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878685320429704) (lf 878307492936286266) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 175926223028272) (lf 8855446063959214129210) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956932425629850) (lf 9529622542) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445854497302812360920)) (node (node (lf 15503646887) (lf 1117009268907638868) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614601) (lf 8855446073854818779212) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 11141382182) (lf 16443580645) (lf 16443580645)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 11289920813158002606098) (lf 927843783054671912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223439) (lf 1044957720505810986) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 130853024677926) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288457229) (lf 878304192522305566) (lf 3288457229) (lf 3288457229)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 1153012773199069192) (lf 1827015) (lf 1827015)) (node (lf 9224480056519836713138) (lf 17181474884) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14832377997) (lf 1144021520219095098) (lf 14832377997) (lf 14832377997)) (node (lf 9445602264933327044768) (lf 8855355995265201438784) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1040479) (lf 93468018163726) (lf 1040479) (lf 1040479)) (lf 16846250171)) (node (node (lf 31338833158153) (lf 954849988058611742) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 9371954912317672259668) (lf 5302231115) (lf 5302231115)) (node (lf 15638257863) (lf 1044936279357980728) (lf 15638257863) (lf 15638257863)) (lf 3408159))) (node (node (node (lf 10134610055) (lf 3178857) (lf 10134610055) (lf 10134610055)) (node (lf 16376021156) (lf 1008916274136809512) (lf 16376021156) (lf 16376021156)) (node (lf 132506252353743) (lf 140752455073840) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718415) (lf 97868346441776) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 107215269134376) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 9150666024534118629430) (lf 35738356211743) (lf 35738356211743)) (node (lf 16711885013) (lf 129751499767816) (lf 16711885013) (lf 16711885013)) (node (lf 8121147495) (lf 1153029269497610302) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140627843104918) (lf 1144019869408149568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 9372026958916594040896) (lf 117111478853765) (lf 117111478853765)) (node (lf 9445746397716005191840) (lf 1153035863346249742) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141304358953199)) (node (node (lf 7315218469) (lf 7527109338470707314718) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114947084) (lf 1062965519663857672) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487591464) (lf 1062963872007028816) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326251))) (node (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669479) (lf 1144030862041055272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728659) (lf 15973736558) (lf 1728659) (lf 1728659)) (node (lf 132507192107241) (lf 1153035865627951152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 900827140072210486) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 9371846811632964010042) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007643) (lf 8781442889593360089100) (lf 1007643) (lf 1007643)) (node (lf 66528440393785) (lf 1153055660595642472) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 417827) (lf 954875282128011340) (lf 417827) (lf 417827)) (node (lf 15503777927) (lf 9371900862525073948744) (lf 15503777927) (lf 15503777927)) (node (lf 1925283) (lf 15838576660) (lf 1925283) (lf 1925283)) (lf 141303956250817)) (node (node (lf 12819243151) (lf 7822320294045380313118) (lf 12819243151) (lf 12819243151)) (node (lf 8707854109071898132676) (lf 129756532932628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 8560081973902582349860) (lf 7449976939) (lf 7449976939)) (lf 3408193))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 286739) (lf 286739)) (node (lf 16040419495) (lf 7600977379558972555294) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898083468) (lf 116010289201200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 104464611000356) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 1144046255204073512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632852) (lf 2097375) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 1153051258790969392) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805764233) (lf 1008906383028650038) (lf 10805764233) (lf 10805764233)) (node (lf 17114325179) (lf 9150503897146556252218) (lf 17114325179) (lf 17114325179)) (node (lf 2056413) (lf 107761535320076) (lf 2056413) (lf 2056413)) (lf 13872496543863466033208)) (node (node (lf 1351717) (lf 1117004870861127756) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 9372026963314640552008) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 140751447654420) (lf 1876069) (lf 1876069)) (lf 1157564758855778496))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 532529) (lf 837769590141796392) (lf 532529) (lf 532529)) (node (lf 8781650092566125265038) (lf 1004396186532397094) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 8560081975002093977638) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301854223) (lf 3408255) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184567) (lf 8855301946572114755638) (lf 136902151184567) (lf 136902151184567)) (node (lf 581655) (lf 792721504474628104) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 107764890763326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959676955) (lf 927843788759089210) (lf 3959676955) (lf 3959676955)) (node (lf 106115691323553) (lf 9372062984415078187066) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241820749) (lf 828750301896310798) (lf 6241820749) (lf 6241820749)) (lf 9445854496202495295672)) (node (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 8265096221399022469198) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 11409817642) (lf 15906676901) (lf 15906676901)) (lf 3440913))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 16308986035) (lf 1144016568389681192) (lf 16308986035) (lf 16308986035)) (node (lf 6510223437) (lf 14966718512) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735783) (lf 96768432144426) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288440841) (lf 918841536971112478) (lf 3288440841) (lf 3288440841)) (node (lf 138001260109995) (lf 7822347328837284118582) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023575) (lf 8560081958509419560968) (lf 2023575) (lf 2023575)) (node (lf 7852564565) (lf 17181573200) (lf 7852564565) (lf 7852564565))) (node (node (lf 14765211788) (lf 927848738507571264) (lf 14765211788) (lf 14765211788)) (node (lf 1630403) (lf 8855365002464456196160) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 7010591488410552565774) (lf 1826975) (lf 1826975)) (lf 208915397443676)) (node (node (lf 57727649128457) (lf 6863008537417445982238) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 9372063005305799114848) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 13154648132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3342697) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34638307680295) (lf 954875276826345512) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 1071979319209607224) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946225) (lf 127555160834096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1243039678052057092) (lf 139651063988264) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823216705567) (lf 7600923351756606799930) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 8707502790911056789516) (lf 16711885001) (lf 16711885001)) (node (lf 16712130803) (lf 1153051260133146692) (lf 16712130803) (lf 16712130803))) (node (node (lf 12953329823) (lf 927851487487967304) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 8855355999663247949896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 17181179924) (lf 1892581) (lf 1892581)) (lf 9445881521099733975230)) (node (node (lf 7315169293) (lf 9371783745845017919518) (lf 7315169293) (lf 7315169293)) (node (lf 112713566560397) (lf 122606285078542) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803301) (lf 1099008062188847212) (lf 136905372803301) (lf 136905372803301)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (node (lf 12819161231) (lf 9150503881753393463326) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 1826976) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 129753378816036) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 7527109351664846848054) (lf 1515577) (lf 1515577)) (node (lf 1098999269854716114) (lf 1099000917779185732) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303419347177) (lf 129754318340146) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563942537) (lf 1116992774085738550) (lf 14563942537) (lf 14563942537)) (node (lf 140200551833759) (lf 8855364999165921312826) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826971) (lf 130851279847436) (lf 1826971) (lf 1826971)) (lf 141303956300021)) (node (node (lf 125355399856260) (lf 1008919579315667022) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874249) (lf 8855365009061525962828) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 828752502127525924) (lf 7047258149) (lf 7047258149)) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3375445) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446953) (lf 927841584031383592) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412365) (lf 1044957720237375526) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957302051020) (lf 7674674288259443916838) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 2039993) (lf 7600959378354602573878) (lf 2039993) (lf 2039993)) (node (lf 1827033) (lf 6493992579054663139336) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 134153170223166) (lf 7852679219) (lf 7852679219))) (node (node (lf 1532059) (lf 1008908577555300387) (lf 1532059) (lf 1532059)) (node (lf 141300197695665) (lf 8265042170506912530496) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305037) (lf 1044923084010487822) (lf 15101305037) (lf 15101305037)) (lf 1007723)) (node (node (lf 57727649128487) (lf 1144050655733727352) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 8855446074954330406990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 855780696961564720) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490067))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 16443187379) (lf 954868679756480552) (lf 16443187379) (lf 16443187379)) (node (lf 7583965257) (lf 1004417077924724784) (lf 7583965257) (lf 7583965257)) (node (lf 17114734831) (lf 107763548586026) (lf 17114734831) (lf 17114734831))) (node (node (lf 1225023080049508360) (lf 1008913529518686238) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1126004372998013082) (lf 9371873831031705026614) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973385289) (lf 101164197019656) (lf 5973385289) (lf 5973385289)) (node (lf 16712114405) (lf 17181769832) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 1008911880586788928) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 55531042086981) (lf 8855392024062220468288) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348696) (lf 129751902421006) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14093884496544902398014)) (node (node (lf 12550758539) (lf 7600878300367170224158) (lf 12550758539) (lf 12550758539)) (node (lf 59928820162629) (lf 1004393985495842824) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 15973220462) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 4899282953) (lf 3285391) (lf 4899282953) (lf 4899282953)) (node (lf 93696104703966975552176150) (lf 1008919572671741992) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1080987069898653896) (lf 14966882372) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 17181311024) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563219) (lf 878304194132918326) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007709) (lf 90169349013516) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 8781713142954398154832) (lf 17114783987) (lf 17114783987))) (node (node (lf 1581217) (lf 1008916274136809539) (lf 1581217) (lf 1581217)) (node (lf 5302198343) (lf 8265069196502723313736) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 11408850964) (lf 1876131) (lf 1876131)) (lf 141304358969585)) (node (node (lf 11879669927) (lf 7822284265248361283614) (lf 11879669927) (lf 11879669927)) (node (lf 130306960662733) (lf 1004403881503293454) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 91270471270436) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277113)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 1071961176731369638) (lf 9371873817837565493278) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967755) (lf 17181696160) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 1153029267752779812) (lf 1941613) (lf 1941613))) (node (node (lf 5167489029) (lf 3391869) (lf 5167489029) (lf 5167489029)) (node (lf 66524816023593) (lf 8855274924974350483510) (lf 66524816023593) (lf 66524816023593)) (node (lf 729159) (lf 1099008066416705644) (lf 729159) (lf 729159)) (node (lf 141303419347121) (lf 127555697705016) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118757994446984) (lf 864793387331960867) (lf 118757994446984) (lf 118757994446984)) (node (lf 35738356228145) (lf 8855392020763685584954) (lf 35738356228145) (lf 35738356228145)) (node (lf 2056395) (lf 1153049057351761932) (lf 2056395) (lf 2056395)) (lf 141303956283577)) (node (node (lf 10847144904496058220550) (lf 1008922877850550356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 8855392030659290234956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852564517) (lf 1062939682751217700) (lf 7852564517) (lf 7852564517)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3490133) (lf 2483200005) (lf 2483200005)) (node (lf 16107700401) (lf 1144014369366392872) (lf 16107700401) (lf 16107700401)) (node (lf 62127843434569) (lf 14161362986) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 114360350015526) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892837519) (lf 819744752982736926) (lf 13892837519) (lf 13892837519)) (node (lf 11585104751532957909018) (lf 9150485880549023481910) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 129755526299716) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627475) (lf 1116994973108994106) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231119024) (lf 7600977398250670227520) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810637) (lf 90169483231246) (lf 1810637) (lf 1810637)) (lf 17114816747)) (node (node (lf 31339370061861) (lf 864777994169024542) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443769480) (lf 9372062995410194464846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 140749435043890) (lf 7449927719) (lf 7449927719)) (lf 3293461))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 134152768077988) (lf 1144019866924613672) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595533) (lf 1062965522348212272) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040943823) (lf 130853293113386) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 8855446061760190873654) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901705) (lf 107761266884616) (lf 8120901705) (lf 8120901705)) (node (lf 2023543) (lf 134156391448686) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615247) (lf 1080971125838446656) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 9150593972437638709312) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345375905) (lf 1153029266276384782) (lf 141302345375905) (lf 141302345375905)) (lf 141304358985975)) (node (node (lf 3288686605) (lf 9371765731446508404766) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947140) (lf 14161084424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820840) (lf 1071961175657136190) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309863))) (node (node (node (lf 109960357789828) (lf 3441009) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 1008922871206674472) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 15571083368) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510795824) (lf 8560226095687728234544) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302679) (lf 878307492667850806) (lf 1302679) (lf 1302679)) (node (lf 140200686117047) (lf 8265042167208377647162) (lf 140200686117047) (lf 140200686117047)) (node (lf 679963) (lf 6789167508031340363788) (lf 679963) (lf 679963)) (node (lf 16577781943) (lf 9003074085033454960744) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1144024267454660680) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 8265096218100487585864) (lf 13490512007) (lf 13490512007)) (node (lf 1892515) (lf 13153894420) (lf 1892515) (lf 1892515)) (lf 141304358904001)) (node (node (lf 12819243175) (lf 9371810767442782191646) (lf 12819243175) (lf 12819243175)) (node (lf 121509793800333) (lf 1071979316391034894) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465800) (lf 93469494558756) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3506491)))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 1071961176328683662) (lf 9150593953745941037086) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405532717199) (lf 14161313828) (lf 131405532717199) (lf 131405532717199)) (node (lf 925805) (lf 1153052357497307172) (lf 925805) (lf 925805))) (node (node (lf 112159649513604) (lf 3506557) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 974931) (lf 76974940848136) (lf 974931) (lf 974931)) (node (lf 132506789224625) (lf 17181376568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118759605141640) (lf 900822190994817082) (lf 118759605141640) (lf 118759605141640)) (node (lf 1441187619047669808) (lf 9150593969139103825978) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810525) (lf 738678309348737038) (lf 1810525) (lf 1810525)) (lf 9445854497302812360888)) (node (node (lf 15503515783) (lf 1144030864524427348) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 9150593979034708475980) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 936839992696242214) (lf 15638241477) (lf 15638241477)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3473751) (lf 11074084997) (lf 11074084997)) (node (lf 12550856883) (lf 954865381221548072) (lf 12550856883) (lf 12550856883)) (node (lf 7583965263) (lf 1071979318270083114) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666995278) (lf 134151559610406) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435940877) (lf 864780749256523806) (lf 5435940877) (lf 5435940877)) (node (lf 138001528610995) (lf 8265060179407863906358) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023647) (lf 93467615510536) (lf 2023647) (lf 2023647)) (node (lf 2007157) (lf 127557308317776) (lf 2007157) (lf 2007157))) (node (node (lf 10738679948) (lf 900825489529700416) (lf 10738679948) (lf 10738679948)) (node (lf 1153027619828400288) (lf 9150503900445091135552) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 778271) (lf 96766553096206) (lf 778271) (lf 778271)) (lf 1144052310303654074)) (node (node (lf 57728185999397) (lf 1008893184392364062) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893214411) (lf 9150666041026793046100) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1062950677867495480) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 16376070308) (lf 1080973869248479272) (lf 16376070308) (lf 16376070308)) (node (lf 123709085556937) (lf 14161428530) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762366017742) (lf 101166881374256) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013756563) (lf 113260637044776) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 9372026953419035902006) (lf 69823350956087) (lf 69823350956087)) (node (lf 1777877) (lf 130851011411976) (lf 1777877) (lf 1777877)) (node (lf 8121147447) (lf 8781587032269226901566) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104910) (lf 1144021520621748288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 9372062987713613070400) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 1153052356020912142) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358953151)) (node (node (lf 7315218445) (lf 7822257243650597011486) (lf 7315218445) (lf 7315218445)) (node (lf 100344827939109294114897932) (lf 140752454746120) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205353373736) (lf 1071971071261786192) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391789))) (node (node (node (lf 2885804043) (lf 3391859) (lf 2885804043) (lf 2885804043)) (node (lf 105015642841255) (lf 1080987063388209192) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 16376291444) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 8707908134668730171440) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12282159251) (lf 918841538581725238) (lf 12282159251) (lf 12282159251)) (node (lf 12819325111) (lf 7600977394952135344186) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608356753915930) (lf 1153018271025725452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440295481) (lf 1153055660864077932) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 15972810772) (lf 1990851) (lf 1990851)) (lf 141303956119745)) (node (node (lf 16040583345) (lf 8265042151815214858270) (lf 16040583345) (lf 16040583345)) (node (lf 8117504253868195217548) (lf 17181597716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742763) (lf 8707655926492527198244) (lf 7315742763) (lf 7315742763)) (lf 3440961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819193999) (lf 7822338308443889827870) (lf 12819193999) (lf 12819193999)) (node (lf 1695823) (lf 122607358967856) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 107763145932836) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 9076626847213796245654) (lf 1144050653250650152) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 140751649882174) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 1153052358302613552) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12416458903) (lf 1008913531129298998) (lf 12416458903) (lf 12416458903)) (node (lf 140200551866527) (lf 9371864826031473524794) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810587) (lf 114358605185036) (lf 1810587) (lf 1810587)) (lf 113643491687329514818043960)) (node (node (lf 2751766533) (lf 1144026466477916236) (lf 2751766533) (lf 2751766533)) (node (lf 57729796874309) (lf 9372062992111659581512) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 140753326931988) (lf 7315726437) (lf 7315726437)) (lf 1157564758318907584))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 864791188308672552) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092016033906830) (lf 1004399485067329574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 8707655927592038826022) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 974871) (lf 10738532360) (lf 974871) (lf 974871)) (node (lf 9445818464107209818288) (lf 114361960628286) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1302683) (lf 927848738104918074) (lf 1302683) (lf 1302683)) (node (lf 141300197744817) (lf 7527172407557188288576) (lf 141300197744817) (lf 141300197744817)) (node (lf 761941) (lf 10738581518) (lf 761941) (lf 761941)) (lf 2056315)) (node (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013001) (lf 8855392031758801862734) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 801737501433020464) (lf 16443547845) (lf 16443547845)) (lf 3457297))) (node (node (node (lf 882795696314450053) (lf 3375457) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 133603213631667) (lf 900825483422728232) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965261) (lf 950367285326413872) (lf 7583965261) (lf 7583965261)) (node (lf 132507192058063) (lf 8560081977201117233194) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435924489) (lf 927848736225869854) (lf 5435924489) (lf 5435924489)) (node (lf 855786745484361882) (lf 8265069186607118663734) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002143725928598) (lf 8781442887394336833544) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724918087124272316500) (lf 129757942218856) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14765260940) (lf 954868685058244672) (lf 14765260940) (lf 14765260940)) (node (lf 1663171) (lf 9150512907644345892928) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 107761669537806) (lf 1843297) (lf 1843297)) (lf 208914994790492)) (node (node (lf 57728185999369) (lf 7084369466302363254814) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 9372063014101892137072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 13959954512) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080978823360118984) (lf 140752455139384) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 129754184122416) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243039678052057092) (lf 837769590141796387) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823216672799) (lf 7822284280641524072506) (lf 69823216672799) (lf 69823216672799)) (node (lf 1777865) (lf 1152999579327774732) (lf 1777865) (lf 1777865)) (node (lf 17114800375) (lf 8707908152260916215888) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813471) (lf 954873085252239432) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 9150503904843137646664) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 11006148628) (lf 1925349) (lf 1925349)) (lf 9445881521099197104318)) (node (node (lf 1351106279309082636) (lf 7379562407478526738462) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 130305886871693) (lf 1004393985898496014) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388489) (lf 140753327358060) (lf 132506789388489) (lf 132506789388489)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 1335429) (lf 1335429)) (node (lf 16040386703) (lf 9371864810638310735902) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465358) (lf 122608298491966) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 130852890460196) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 7600896327959819272246) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109380) (lf 140751649931332) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507057856721) (lf 17181327410) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139169) (lf 1116999922186387510) (lf 14564139169) (lf 14564139169)) (node (lf 17114325151) (lf 9150512904345811009594) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 134149814779916) (lf 1728715) (lf 1728715)) (lf 141303956300009)) (node (node (lf 1368103) (lf 1080977173353726030) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 9150512914241415659596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 11007164452) (lf 7315693637) (lf 7315693637)) (lf 3195139))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1409392645) (lf 1409392645)) (node (lf 7583703081) (lf 954863182198259752) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 1071979318001647654) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307833233612) (lf 8560118003799113007142) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13892706443) (lf 123158389325859) (lf 13892706443) (lf 13892706443)) (node (lf 16711688377) (lf 7822320307239519846454) (lf 16711688377) (lf 16711688377)) (node (lf 1777863) (lf 90169080578056) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 17181425726) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671579283) (lf 1008908582051905594) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695649) (lf 8855337980866691924032) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843421) (lf 1062937482520002574) (lf 1843421) (lf 1843421)) (lf 1007675)) (node (node (lf 31338833174537) (lf 1144050657881211000) (lf 31338833174537) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 9150593980134220103758) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 1044931881311469616) (lf 7449944167) (lf 7449944167)) (lf 3178773))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 16443138213) (lf 1008911876090232872) (lf 16443138213) (lf 16443138213)) (node (lf 7584096337) (lf 1044951123838697520) (lf 7584096337) (lf 7584096337)) (node (lf 16175194319) (lf 114360618450986) (lf 16175194319) (lf 16175194319))) (node (node (lf 1225023082331226124) (lf 1080953531370700830) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1126002723126591642) (lf 8265096208204882935862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901717) (lf 7674674271766769500168) (lf 8120901717) (lf 8120901717)) (node (lf 16712114389) (lf 130857722298476) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399822) (lf 1008911876090257472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 9150539929242110165056) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 130851414065166) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102)) (node (node (lf 15772115115) (lf 8264961087021922041886) (lf 15772115115) (lf 15772115115)) (node (lf 44535388872717) (lf 1004396184519131144) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 16375873652) (lf 62129453998121) (lf 62129453998121)) (lf 3162407))) (node (node (node (lf 9740205152082650513412) (lf 3342703) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730988573316399126) (lf 1080977167783411752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 696403) (lf 14161674320) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 7674701315354766327856) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080563207) (lf 864791188308672547) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117051) (lf 9371810782835944980538) (lf 140200686117051) (lf 140200686117051)) (node (lf 761883) (lf 1153011673955860492) (lf 761883) (lf 761883)) (node (lf 16577880247) (lf 1153051260938453072) (lf 16577880247) (lf 16577880247))) (node (node (lf 1843361) (lf 1008916280780783688) (lf 1843361) (lf 1843361)) (node (lf 6912860231) (lf 8855365006862502707272) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 11811553300) (lf 1925351) (lf 1925351)) (lf 141304358969569)) (node (node (lf 12819243179) (lf 8265006123018195828766) (lf 12819243179) (lf 12819243179)) (node (lf 121510062301325) (lf 14966439950) (lf 121510062301325) (lf 121510062301325)) (node (lf 1117024664621465828) (lf 7674593222366639472676) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309881)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (node (lf 1071953479747289230) (lf 8265096195010743402526) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 114912858300559) (lf 1004393987374891044) (lf 114912858300559) (lf 114912858300559)) (node (lf 893035) (lf 8560226089090658467876) (lf 893035) (lf 893035))) (node (node (lf 630797) (lf 3416479) (lf 630797) (lf 630797)) (node (lf 1405158271937331240) (lf 9150422830154240180278) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 974937) (lf 140753462091886) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 129754720993336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118759605141654) (lf 864793393975787578) (lf 118759605141654) (lf 118759605141654)) (node (lf 1441187619047669808) (lf 9150539925943575281722) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 9003074034455920082956) (lf 1663131) (lf 1663131)) (lf 136905641238713)) (node (node (lf 10847144912192639614982) (lf 1080980471888609364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 9150539935839179931724) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1071946882005975076) (lf 6778560549) (lf 6778560549)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 864793387331960872) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 14966669354) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 127554489745446) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394254614662) (lf 878301993499017246) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11585104751532957843482) (lf 9371846809433940754486) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023635) (lf 91268592222216) (lf 2023635) (lf 2023635)) (node (lf 16577880243) (lf 130855037943876) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627467) (lf 1116999922454822970) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 7822338327135587500096) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 794719) (lf 91268994875406) (lf 794719) (lf 794719)) (lf 17114816699)) (node (node (lf 26940786647049) (lf 900806791724859422) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 8855446078252865290324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 12349341752) (lf 16040927463) (lf 16040927463)) (lf 3326229))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 16376070322) (lf 918844280247222312) (lf 16376070322) (lf 16376070322)) (node (lf 123709085573321) (lf 1071972721602969648) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 134151828045866) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 107214597963816) (lf 3422724115) (lf 3422724115)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 114358336749576) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 17181818990) (lf 8121147507) (lf 8121147507))) (node (node (lf 105014166282383) (lf 1116998271643877440) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 9371954901322555981888) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445746397716005191888) (lf 8707800029585975410702) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304358985967)) (node (node (lf 7315267627) (lf 7084387480700872769566) (lf 7315267627) (lf 7315267627)) (node (lf 100344237589254090412032012) (lf 14966390792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 936856485370658884) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326247))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 135802505339063) (lf 1080980466318344232) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728707) (lf 15839420524) (lf 1728707) (lf 1728707)) (node (lf 13577312605488242360368) (lf 8707800048277673082928) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237127) (lf 900819985864507427) (lf 1237127) (lf 1237127)) (node (lf 12953575583) (lf 8855337977568157040698) (lf 12953575583) (lf 12953575583)) (node (lf 1007691) (lf 93467883945996) (lf 1007691) (lf 1007691)) (node (lf 9372063017957968363702) (lf 1153051262549065832) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 319523) (lf 1144024269602144328) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 8855392028460266979400) (lf 15503843527) (lf 15503843527)) (node (lf 1990891) (lf 13959299092) (lf 1990891) (lf 1990891)) (lf 141304358772929)) (node (node (lf 11879637135) (lf 7527172388865490616350) (lf 11879637135) (lf 11879637135)) (node (lf 130305886822541) (lf 140752454795278) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117024664621449416) (lf 96768029491236) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 9371954882630858309662) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 14966620196) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 93469628776486) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 1515703) (lf 7600923349557583544374) (lf 1515703) (lf 1515703)) (node (lf 679959) (lf 720654014831771656) (lf 679959) (lf 679959)) (node (lf 141303419117745) (lf 8560226100085774745656) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1269787) (lf 900827140340645946) (lf 1269787) (lf 1269787)) (node (lf 175926222979120) (lf 9371954898024021098554) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321749) (lf 747685508603494414) (lf 6510321749) (lf 6510321749)) (lf 9445854497302812229816)) (node (node (lf 1035927981061849222) (lf 1144030866671910996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013061) (lf 9371954907919625748556) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 1044926383753330726) (lf 15638241445) (lf 15638241445)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 1008908577555300392) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 140752455024682) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 17181229094) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288457225) (lf 878307491057238046) (lf 3288457225) (lf 3288457225)) (node (lf 105015911211163) (lf 8855355989767643299894) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826967) (lf 96766150443016) (lf 1826967) (lf 1826967)) (node (lf 8121131123) (lf 129756331606096) (lf 8121131123) (lf 8121131123))) (node (node (lf 120957017735308) (lf 900827140743299136) (lf 120957017735308) (lf 120957017735308)) (node (lf 1597507) (lf 9371864829330008408128) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 7674638246268285353998) (lf 1843423) (lf 1843423)) (lf 1711434936395595868)) (node (node (lf 57727112224777) (lf 1080950779504033822) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 1071957877122252856) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 1117002666804314152) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 1062965522482430002) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 104465416306736) (lf 1974385) (lf 1974385))) (node (node (lf 945853788618670227) (lf 123156241842216) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 69823350956063) (lf 9372062982216054931510) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272265) (lf 134149546344456) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 1153052359242137662) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843072142) (lf 918844280247222307) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 7600977402648716738632) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 1153055654555844622) (lf 843877) (lf 843877)) (lf 141304358887615)) (node (node (lf 3288637453) (lf 8264979101420431556638) (lf 3288637453) (lf 3288637453)) (node (lf 130306155323595) (lf 14161117196) (lf 130306155323595) (lf 130306155323595)) (node (lf 136905372803303) (lf 140751448309840) (lf 136905372803303) (lf 136905372803303)) (lf 3457325))) (node (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 1117015860944044072) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327135043605) (lf 2097235) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 8781695110963702595632) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671546503) (lf 927848737836482614) (lf 10671546503) (lf 10671546503)) (node (lf 105015911309471) (lf 7822338323837052616762) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 97865930522636) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 1368227) (lf 1008918479804039244) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 2097172) (lf 1990819) (lf 1990819)) (lf 141303419248833)) (node (node (lf 16040468623) (lf 8855337962174994251806) (lf 16040468623) (lf 16040468623)) (node (lf 8707800064226900869260) (lf 122606553661476) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960491) (lf 1153018272636338212) (lf 7449960491) (lf 7449960491)) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 16040583339) (lf 8265060166213724373022) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 122607895838776) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846282987) (lf 114360215797796) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 7084387493895012302902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 140752455188542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363505) (lf 114361155321906) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416376969) (lf 1080963977066709046) (lf 12416376969) (lf 12416376969)) (node (lf 12819292319) (lf 7822347331036307374138) (lf 12819292319) (lf 12819292319)) (node (lf 1827019) (lf 127552744914956) (lf 1827019) (lf 1827019)) (lf 13872496543862660726840)) (node (node (lf 10773348921001831055364) (lf 1144026468625399884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 7822347340931912024140) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 747687708834709540) (lf 7852597349) (lf 7852597349)) (lf 9482770504547611443392))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 925745) (lf 900819985864507432) (lf 925745) (lf 925745)) (node (lf 1712209) (lf 1004403883113906214) (lf 1712209) (lf 1712209)) (node (lf 131957302051044) (lf 1153018272770555942) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 43432789794823) (lf 3473791) (lf 43432789794823) (lf 43432789794823)) (node (lf 1581241) (lf 9371810780636921724982) (lf 1581241) (lf 1581241)) (node (lf 103367511432038938879508502) (lf 1062937482117349384) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464106941382832) (lf 127556100358206) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269907) (lf 954865386523361338) (lf 1269907) (lf 1269907)) (node (lf 141300197744801) (lf 7600959383852160712768) (lf 141300197744801) (lf 141300197744801)) (node (lf 761933) (lf 882793497424855054) (lf 761933) (lf 761933)) (lf 1040507)) (node (node (lf 31339370061863) (lf 1117024662070427760) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 9150539936938691559502) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 828759099197292592) (lf 16443547813) (lf 16443547813)) (lf 3490065))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 918839882200645672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62128917192777) (lf 1004410480854859824) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 101166478721066) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219405) (lf 954870333990141982) (lf 5436219405) (lf 5436219405)) (node (lf 1126004372998078634) (lf 8855364996966898057270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 1153018270757289992) (lf 1777753) (lf 1777753)) (node (lf 16712114419) (lf 130857453863016) (lf 16712114419) (lf 16712114419))) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 9371873836529263165504) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 114358739402766) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2089087)) (node (node (lf 1400875) (lf 7379517371482252951582) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 122606285029384) (lf 1679437) (lf 1679437)) (node (lf 66527500738601) (lf 15570567272) (lf 66527500738601) (lf 66527500738601)) (lf 3260709))) (node (node (node (lf 4899020807) (lf 3211631) (lf 4899020807) (lf 4899020807)) (node (lf 65425170161703) (lf 1080976068271767592) (lf 65425170161703) (lf 65425170161703)) (node (lf 1080987069898670284) (lf 14966833214) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 130853695766576) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 151738241949700) (lf 837769597188259894) (lf 151738241949700) (lf 151738241949700)) (node (lf 106115691405495) (lf 8265006138411358617658) (lf 106115691405495) (lf 106115691405495)) (node (lf 2040025) (lf 9395404812) (lf 2040025) (lf 2040025)) (node (lf 16712130791) (lf 8781695128555888640080) (lf 16712130791) (lf 16712130791))) (node (node (lf 12953329823) (lf 1008916274136809507) (lf 12953329823) (lf 12953329823)) (node (lf 8412670172895966150788) (lf 9371864833728054919240) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 140748494503956) (lf 1990885) (lf 1990885)) (lf 9445881518900173848766)) (node (node (lf 1351139265060618252) (lf 7527136360068471586846) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 130306155323589) (lf 1004396184921784334) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899593) (lf 1099009161700474990) (lf 136904835899593) (lf 136904835899593)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 16040583311) (lf 8265069173412979130398) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644900102929432590) (lf 127558315409512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 134151425392676) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 66524816023607) (lf 7822257256844736544822) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364932) (lf 1062977069569114216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 107764488110136) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14564139145) (lf 1144014371850010678) (lf 14564139145) (lf 14564139145)) (node (lf 9371810785588751548574) (lf 9371873833230728282170) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056403) (lf 17181016076) (lf 2056403) (lf 2056403)) (lf 136905775456441)) (node (node (lf 10846928731713944436742) (lf 1117005970372755534) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99135164195684672269221896) (lf 9371873843126332932172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 936838893184614436) (lf 7315693605) (lf 7315693605)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 7583834161) (lf 1008906378532012072) (lf 7583834161) (lf 7583834161)) (node (lf 5436465229) (lf 140752454991910) (lf 5436465229) (lf 5436465229)) (node (lf 131957302001868) (lf 104464745218086) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10671480967) (lf 89620801191966) (lf 10671480967) (lf 10671480967)) (node (lf 1531963) (lf 8265042165009354391606) (lf 1531963) (lf 1531963)) (node (lf 2023641) (lf 8560027915313891016712) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 114362363281476) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671579275) (lf 1008913531397734458) (lf 10671579275) (lf 10671579275)) (node (lf 141300197630113) (lf 9150485886046581620800) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832804045) (lf 1071944681774759950) (lf 14832804045) (lf 14832804045)) (lf 8523833403)) (node (node (lf 57728185999399) (lf 819741997224230942) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 9371954909019137376334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 1098975076840013872) (lf 7047274567) (lf 7047274567)) (lf 3195157))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 16443187365) (lf 1080969471201902632) (lf 16443187365) (lf 16443187365)) (node (lf 114912858317001) (lf 1044957720908464176) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 127554758180906) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023082331226120) (lf 1080971123556745246) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 9224227823600260169882) (lf 8855392018564662329398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 8560117987306438590472) (lf 6510288969) (lf 6510288969)) (node (lf 16443547861) (lf 134156257230956) (lf 16443547861) (lf 16443547861))) (node (node (lf 10551960982613777367054) (lf 1008913531800387648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681079912863791333380) (lf 9371900858127027437632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 134149948997646) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14093884494345342271550)) (node (node (lf 1053944578863022218) (lf 8855256897381701435422) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928820162573) (lf 1004399483054063624) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 2097312) (lf 66527500509225) (lf 66527500509225)) (lf 3211559))) (node (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 105015777091763) (lf 1117005965339246632) (lf 105015777091763) (lf 105015777091763)) (node (lf 942163) (lf 14966980688) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 7674728336952530599984) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3691241495) (lf 864791194952532022) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 7600959380553625829434) (lf 12953575607) (lf 12953575607)) (node (lf 680011) (lf 91268860657676) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 1153052360450097232) (lf 17114783975) (lf 17114783975))) (node (node (lf 15101075617) (lf 1080973874818842696) (lf 15101075617) (lf 15101075617)) (node (lf 13893181639) (lf 9150512912042392404040) (lf 13893181639) (lf 13893181639)) (node (lf 1990887) (lf 12348489748) (lf 1990887) (lf 1990887)) (lf 141304358969537)) (node (node (lf 11879669903) (lf 8855301933377975222302) (lf 11879669903) (lf 11879669903)) (node (lf 130306155323533) (lf 1004417075643023374) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 8560036937906308562980) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 1071961176731369614) (lf 8855392005370522796062) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 114912858267791) (lf 1004399484933111844) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194661) (lf 1153035864822644772) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 3441021) (lf 13758472331) (lf 13758472331)) (node (lf 11511308769138242404392) (lf 9371783759039157452854) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 729111) (lf 140753864646772) (lf 729111) (lf 729111)) (node (lf 141303419314385) (lf 130854232637496) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118759605059720) (lf 864793387533336634) (lf 118759605059720) (lf 118759605059720)) (node (lf 175926223028280) (lf 9371900854828492554298) (lf 175926223028280) (lf 175926223028280)) (node (lf 2056347) (lf 1153051256375050252) (lf 2056347) (lf 2056347)) (lf 141303956185273)) (node (node (lf 12282290311) (lf 1117009266760155220) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 9371900864724097204300) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 828753601639153702) (lf 15906709733) (lf 15906709733)) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 11289668611578869858322) (lf 918836583665713192) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62128917192783) (lf 1004417077522071594) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834702) (lf 129753513033766) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1006739465) (lf 837759151492251678) (lf 1006739465) (lf 1006739465)) (node (lf 105015911276715) (lf 7600977392753112088630) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 8560036922513145774088) (lf 1728663) (lf 1728663)) (node (lf 16846315699) (lf 134153572876356) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805797005) (lf 1144016570873266234) (lf 10805797005) (lf 10805797005)) (node (lf 1153027620231053472) (lf 8265060184905422045248) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 778319) (lf 7010510423617259749390) (lf 778319) (lf 778319)) (lf 16846315707)) (node (node (lf 57727649128485) (lf 927828389891735582) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 855785095008075832) (lf 16577798375) (lf 16577798375)) (lf 3359007))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 134152768077988) (lf 927851479636181032) (lf 134152768077988) (lf 134152768077988)) (node (lf 132505178595529) (lf 140751649767472) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718439) (lf 17181261866) (lf 17114718439) (lf 17114718439))) (node (node (lf 82814444134824463330082835) (lf 105564055535656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 69823350956091) (lf 9371954895824997842998) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 127552476479496) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 17181868148) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191075032088930599054) (lf 1116999922857476160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 9150666030031676768320) (lf 125907840344261) (lf 125907840344261)) (node (lf 8302034753247350751392) (lf 8781587005880947834894) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141304358985919)) (node (node (lf 2885984269) (lf 7379535385880762466334) (lf 2885984269) (lf 2885984269)) (node (lf 100344827885064449117683724) (lf 1044957718224109576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 1062957274937262148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195179))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 1117009263874179112) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990867) (lf 15839518828) (lf 1990867) (lf 1990867)) (node (lf 13577312604388730732592) (lf 8781587024572645507120) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1499287) (lf 900819985864613942) (lf 1499287) (lf 1499287)) (node (lf 17114341567) (lf 9150485882748046737466) (lf 17114341567) (lf 17114341567)) (node (lf 614427) (lf 96766418878476) (lf 614427) (lf 614427)) (node (lf 2039929) (lf 1153052362060709992) (lf 2039929) (lf 2039929))) (node (node (lf 352291) (lf 927853686511222860) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 9150539933640156676168) (lf 13893165191) (lf 13893165191)) (node (lf 1925315) (lf 15570108436) (lf 1925315) (lf 1925315)) (lf 141303956250849)) (node (node (lf 16040468647) (lf 7600959365160463040542) (lf 16040468647) (lf 16040468647)) (node (lf 130306960629901) (lf 1728532) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 7674638258362913259556) (lf 1925227) (lf 1925227)) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 4362477609) (lf 9150666011339979096094) (lf 4362477609) (lf 4362477609)) (node (lf 8191291231262545068174) (lf 1044957720103157796) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893005) (lf 96768163708966) (lf 893005) (lf 893005))) (node (node (lf 2080497675) (lf 3359103) (lf 2080497675) (lf 2080497675)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 778263) (lf 78074452492296) (lf 778263) (lf 778263)) (node (lf 9445818464107210014928) (lf 8707800052675719594040) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080595987) (lf 918836589504331834) (lf 2080595987) (lf 2080595987)) (node (lf 106115691389105) (lf 9150666026733141884986) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321741) (lf 792721504877281294) (lf 6510321741) (lf 6510321741)) (lf 9187586568371679461560)) (node (node (lf 26940786663461) (lf 1080987066810892384) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 9372026965513663807564) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 1062940782262845478) (lf 16443613413) (lf 16443613413)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 1080966172666970152) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1004403883784994864) (lf 5436448841) (lf 5436448841)) (node (lf 132507192090831) (lf 8560226090190170095654) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435940873) (lf 900809546275553310) (lf 5435940873) (lf 5435940873)) (node (lf 138001528610987) (lf 9150503894947532996662) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023623) (lf 7231916385199915925512) (lf 2023623) (lf 2023623)) (node (lf 7852679253) (lf 130855843250256) (lf 7852679253) (lf 7852679253))) (node (node (lf 14765260954) (lf 918841539252813888) (lf 14765260954) (lf 14765260954)) (node (lf 565315) (lf 7822347334334842257472) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 1153018271159943182) (lf 1827023) (lf 1827023)) (lf 208915397509228)) (node (node (lf 31339370061833) (lf 1116979577059868702) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980235) (lf 9150666047623862812768) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 140749837697080) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3260777) (lf 11208417415) (lf 11208417415)) (node (lf 34638441930791) (lf 1144024264971190312) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353741) (lf 14966784056) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 107763951239216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 151734014066692) (lf 123158389325864) (lf 151734014066692) (lf 151734014066692)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711950553) (lf 17180983304) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 1153055657777070142) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 7822338331533634011208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 96767761055764) (lf 942183) (lf 942183)) (lf 140204578824383)) (node (node (lf 7315267621) (lf 8855274911780210950174) (lf 7315267621) (lf 7315267621)) (node (lf 114912724082829) (lf 14966423564) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 1062977066146562152) (lf 132506789404873) (lf 132506789404873)) (lf 3522861))) (node (node (node (lf 10403029131) (lf 3252619) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 1144037459110920232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632900) (lf 2097363) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 1153049059767681072) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282224791) (lf 954863187500105782) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866551) (lf 8265060181606887161914) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 101164465455116) (lf 1810643) (lf 1810643)) (lf 13872496543863466164312)) (node (node (lf 1400995) (lf 1080976071694614604) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 9371954905720602493000) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 140750239547412) (lf 1597603) (lf 1597603)) (lf 1157564758855909600)) (node (node (lf 12819194023) (lf 9150485867354883948574) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132620) (lf 122606687879206) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 101166076067876) (lf 16040960235) (lf 16040960235)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p35209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220241ac8a1106a129a810c6eb0dde16027d4c2d91f5240827a8c4731ea1418627c8fe0a0bf11cc26d848a9003200c400505d914e209e43b8826823714ec172811aa0b70a9c0885059854e0cea82bc74b1fd6152a786c543060a3c32826c53d02ca41327efc3b51fbd4156173833085e304941784547899e111c2a3505385f63eca828c4770a313f7e17d82c9059609147ef504f80fe0082826c0ff060e3c02825c4a1072141263938fe0a08f14ac22f8554a08b0da41c8504386923752808c5432021046e393811b1dfd410626784490a9140461758f0c909b1fdc3ff88a1109e1edc426901102951f0640187c0a07f08ec37482fb05051f9e44387e68dc71b9c3718580a07b14b48114fc391423f0a08dc11b1fc140ee7d4814aa07322544498742a06f1fdc3ff88a1109e1edc426814b09da152a7edc2db1fb63f927d2cfa5113d3c262a180f306023c2281ac5431f3f0c047cf50338c921072818c54105f2056428b8762a05f150417c8f009fff3ffc3db502d8e661cc42c0502b88ee1cc435c4ff18b2e17ba3dfc7bf1fe20c62814c5410e6a0c143b4502588e64092813c36909894096297848aa04711cc245502181de3f3280fc5210a6a1fdc4228891063215343378742a03b165c313501b876e1002243c473090d4066427884ca02f1504186864b0ecd40561b984c49f73178c7dc487f8b6a165c43f50138c6219d2808c4970a95403e32886570b014036305865720171b1c3658580a01308ec16250078e5a1d02802c23b0591400e31e86430b01400627381149ffb14e47fe4fff914221127e1c5391f850bc62a182f101fe05627fec54b108a22847e1c7b7113e3f0a7dbc4e71f6d3f5629c8fd49ff705b4296813e9ff30bec1644f6182863d841284ff79e063fd618b8ff3909a3fc642787fe9fdf138c2f487209f9714f426f8fca9fdb1c9c7818fe11fd721147f4c8a1113d3f9e37480ff04760a7c1414fe58a721b8416d874a9fc721147814fe18a721b84172874a9fbf07342c04fcb82de3f2a7eec74b1fb7227c4508fd98fee0c5a7ebc2dd0a763f562908fa11f8e224c24a8895108e152a7e9c36f07653f4679487409f9f22544494fcd8a760b54091814a9f9714b43bd8558905f221c4174fc9905a3c0a7e3c5390e4e3e843a58fc5912622544514fc3829612943a54fc186061d8a7dfc7350dca15043b782ed0ec53ef607981149f771d042a58f299e52224a7dcc6e50a8217742c087330c7a1d827dbc0f702293ed617f8fb384760a0a7d8c84f0f7d3ebe03280ce9f5b1c0c7d5c84d109e22227d4c3171f4f1edc7d2c8a10fed3e8e07b86f105053e8639387409f3f03cc786462f8a7a18ba7cec4d70a6212227cdc52f06aa12222e0c5c10b7e13127ccc7350de21d8a391c17d0b821c8a7cbc5970bd93e560bf8f94830f05cc0c34f958102073a7c8c25f0b663e42045c08b0a313e1627184c48fd318047c647cd83021ad413e8f850339157626181168323139c372871e831f05cc3f487eb111a21ac3e687c70322063c2ae8001030d3e4e3d8886b0f8d3e460b981a103212036421880c9f1f3db43e14f8d87ca0fdc28c4f8b87c614627acc0811eb13e261b980209f0f0cfc23e83509f0b004c1234f8389ae13127c0c5990bdd21fe33c85ee8e4701840ce471b8e3612bc391485d90fe21727bfc5ff0c4d04d609a813300411e2e3c580049efb04cc164478d8f1a00127bdc5a30c4d3de61fa862c9eef183428c4f758c0218b21b3c34107ea0d9a1f8c33f0b2211f41a943e187e20f8428c4f738a260ffa02ec05d09893dc61a083669edf0184262487d901621ac43e4f6d911a1f323e8c5b50e2217b23c7c78f0fa13dae3128f698c02180c28c47d7911e1f5a11bc0d5046d3d9e09582c89ecb169c7b1c17b1ec300fc0c547e18fc222343f44f5f8682010c2d483629ebb15d43134f5b8682010c2d483649eb318140e747b382ea06423cac7950f653d5e3028626880712c414343fd880614041fe4f559e5a050a7a9c4d71ea314c4245480990fe20227a7c17b008616a40c54f4d8c1e02340e7462f8a5213542ab462b8c5615943174f4b82ee01340c94f4981462d127a3c8a10f6d3d1625387bb110e20e25d8ca1f01462ec27a1c04b0b62064a540ca810d8229d27a0c08d0a313cfe35985990da13cf636b87071e770c6c79cc885110e1fea2fac5f5136a27fc2e589fc902721dc40945f58bea26fc2e489bc8beb17342e78a1e8be717d42b185f29e6f06ac0cf8cae9e6b14f426f87770ab13cce09281569e3f14fc78f4dfb9bf60f2c6fb4f31859a0ed639c87370b0104be788815f025e00821d7c3b5095a0eba303c6090c0e1462797c4e5022d3cb6093812900413cae2728118905b211c2edc895105917662ed855d0bb13ca644a88469e4f0ee41ea4f2587861092791c541098a1d4c28c449f894a127c3a54f218a7e0dbc1dd844f083d3c7e1b784229e3b1cd43b24f1b8a7a116c29585549e330eec1fc4f1784120b2a78ac53b02461cbc0a682c78e96046e3df884f1151044608d84b102210b16163851705893c4e2d685fd0c753c4607c812d02bd3c3e2cc85ea9e1b04c40ac4f0b867e111c220834e9e1305847804f0785b23bfa782c6650cc23b12781c535099214742a54f01824a056277fc0ef02953bf628f844307a901fe03f80830a31) (ReplayFast.packedGroup 6 0x1c7a88dc59f0c4d44661a3847e910b0ef428c41018202221288bc8a91f62053a88ac64d0841444e28e86c11e0620b6416847ea0eb14b483a511181f20082887c6d7221b1c9c29c510b8c3219ca884c065071d441e11e80dca1e316941b15073a0e611fa86dc3bb083942ee2968556a11f1cbc16f82c6a0d313dc205504181f203723c9c793107940ce81986fea06f182c0e7503389420e327dccf47108a153a7a1c3b908113cde11d827e87bb0f7428c4f158dd21c7a450c36f0755225635d873c911f00f4244488d8202221e02b84c4910b03ec010487b8a6e43c243bc4e721b521b6290908e90d710d485d45358a6a40da426c535109904be2a1812e90cb1dac7dc486382d641a242bc2e31e29215622b903290a714d4820484f8c02189a401c1a91e6d08de0bc82368e9706c47a1414d8a7605322a7c5350a9d08e60bc8238832705d40c9419582ea06520e4c17703910d3e19f834e86a30cfc1a84353867e0d4a205c5370815120e236848288ff11b423f454d8a6a153229cc5390e95054629d8150829314ec0a4414f8a76053a3a6c5390e991d2629c87488ea314e43a844118a6e1042207c537081d102629b8408881b14dc20647df90061f7a06bc84f01ad1e9e42787a6902b213c40a483b911e20ea3c6c88f0f19201e44788068f5f223c3d747c5911e1f1240dc87710351f7643b87dc8f4b21dc3d247ab910e1eaa421c88711091ab644a86ac906f225441b4819912a20623edc8950fb520e645088388fdf22843f747f58fea21b2420c7f510c5203e3fa880e8f3f210c3cf479d90861e723f5c86b0fd51ec643587b08ac322342b0478b911a1e2a41fc88d10c91ab643d86ac8ac3214c2b0483d90ae158241dc8550ac113ee42084fa907320f427d4837907e13ea253c83b094d1eae41c84a68f2f20dc25340d78f56035a002c79700091e463c88004a13f1cbc091909e8a8f14d42a3510581de052e29d814a8a9314d42a45103824a058407981588e9f14e43a74f078a763c1a864c4e72191420e0b69082a05f058c8174fb7854a3eda7cec4731f391f362df87cc87e300d41f84f338a863cca78ec5411e393c9629f8f2486bf0d041af436586820d9235cc4770d71037623c80dc831705ec0c5419d82fa06722adc53d0ab5156629e85588aaf14f42ab45558a7a1552247c473091d12262398488891b11cc24643c5868a0f121b0c34106c10d8e1a08362883f14fc20f437b86860dea0e7c17f039d108629f8420883b14fc20e44238a7e108a212c53f08491da62a087688ec315043b047658a821d92123c181048d05762a1815c9e03150c78041578a86055a0acc54302b1056e2a1815a8ec715043b147678a821d9a871c4dd21c50bc60b182f0a0571bac8154f5982fe3d627a6c17f1e993c6e26e8f1a9e23150c7885101804243fe0788112a1fb00f41fd50fb89c617a438f50f98e661cc43218fb920161c6a87bc08f01a1057e2a1815e891713642988473091543d61b884c4a1e70d241c74eed8882186477650f1829213dc205448b8d9a122a877c3bb07fd418e8318702a1db1664368856f0bd943ae2db85f0a1d314fc1b784c4a1cf06c46f54fc18a821b947e050e587361312871c53d0a56116c2ab50e1845a19d286fc89b103b213c40e48339066226a823c53d208d4376372876b21b140fe15580f7207d436e37282ab0e3a1c843638fb8a1b315047e0c7351f81435e0798f0c8a9714d42a5508f89a2423a86ac2910db61c0a869c52b08a20fe2847d08f0e813e9614e908c8f6f125c3db43159f4a0c52868c7f7063120464438810a0fb14e4397907c913f228429c889f0e95433e145871ca19b1cbc29c82e10dc21d2a7fecffd2197125c24a82c6a1931ba41528720a18f0aac38d501b8c26406a85dc06b2175431614886db0e0d430e22e869ea18303340df80ca890311b424050bf80d6034283dc53b20f51ede29d831b0fee1fec45088870f6e22140a584a50e0d42f6149831aa17742b40678811110e1e8a85cc36b072121ce33b8885110e21ca129c17b04a542de39085b9098942d6372871c8f2700144218792a12f0bfc84b4eff8a760b9477f50858a824212819c36f206542ce2608112a163112c7394833909e20ca857c0d10f53200c3d44821914220827cfc53d02d23e7a7cdc4731f3542b62e784d300d60dac21a8390a1572144854c801063921d643b8874a14f12c4261871c9f5f3ebc08b50a58fee0c6a851c4571e3d40ee29d903a9f470a747d1508f8e06224e8478892a1433f3c3fc50978e6a425a84fc2e3058f14e4163509da0e61c0a7eec5391fb93e6637885411f31426e1dd85189f330bfc7cc8735212a1da284cc5150801425e0959004a12b192c3c450938132050a82bc5350a421c9c82b4f619ec20954848c5a704a1423e44a8882850308ec16281eb04ff09fc2618280a097412c37f42c7858e052a846c0f72117136c08a50898a061414164508788da1b04241508585fe3e62841c4e120fd4206095813ea0ff03dc14e8114a0fb1b5c16b8fdca0f7052c7d3cfa7063541e67d28318a0ef08ec14e8254a0eb3cb409e50738bb6220a838c6d71f8d3eee29a84d10a423eea7a9c4731ea541be068821d05ee0cc23f8c8950fe141b6236834908fd1f9645087e4a0d7220c38150698a5a419e092813ea0cb14c409f50639fd2)) (q (ReplayFast.packedGroup 6 0x18b294cc16b02753ee605184391f72053294bc36b0862102a94ac4e102e20452322c64506ea1072949c52f0776114c311835b07f14a463188424a51f0e842cd803d06c94a360b69152a38310bc8e05263899e10c42a45177899e153a382c6db0b9e1c12716c4d30b924692700c4370c6a38043a48495094215248bb84089c03229c4548827203210242498548999f33dc6fa81e31cc932ce01e859b07420d8a657ccb31c0237bc0d68cae996732cc0d081b9196d32ce66781a31c5932ae268854f24c6212a654ccab036e06ac0e18ca8995732ac0de81a5196537a69468e6a995737a4655528d9c220774687528b9c9e38240e88e62a4eb49d47085271a51649c467a81d919d549c60ed9270a517342470581d71ca14a260ed8ebca50f06940d58df4a50b19e47cb52839d5239240ed8d00a503268c2e4896ca4ff0fbc233527d9cba380c0ef8ea8a4f700ec93cc5a3031549de3d48850a4eb343c0eb8e56a4e7381c68281dd1cc149c60f18df29bd306c46f4526f801a003c810526d89d21522935c7650ece1bbc81652698a3e1522933c0430911499616886311e39486607786db09a20b9490c91f9a3f2152a135c12b028505e60ba817904d5498e43a8672a447488c42352618a624202072c7b101c913be3de88270f7614ec051836b0f5613bc205525f8256050292ec4f50811496e2818505059549661e180209f37135c7cd525789ae0eca92ac04109113dde0e78f4d1eed05168108766827704ec2828144a4a71cf404a91a6a4a321043e5524f824a4936299813ea4971cbc90752498f7245ba923c51307f149162d28580a48712c426083b0a3b7476c88252418dc2415a820c12d208148fe38188930e8948f607c8f0088331064233523b87721032888c5130ec903f607e9110a4730ba419b51558a0a140c17c915505f21d8a91bc2f502b94276360909ca42f14ac90b52358166056a84ed09d08fd48ce17b8766a463187c3a15229a4522c72915d22b246648c4721523383a2077467a523183ae33da915cdf5245637ca917c1d103be3942916c1d91cc948ae0e98ceaa4530b7c50e522789d6152a241c52309050e8e1d18397098948962dc85b70989488e40c83d8a4431b84907d20f0a9112061a48480a0c71c9c8318538a43f40642a4521d8e063eac2a4521b8dae1b6c56b521989da13ac163515d899a1b04292915ca42f117c2ad521589ba1562909c44d0a99484616c80ef0a6a0c5a8e6c12b239947ce1ac8f9ca3c717a415491e30e3612fc36583b323e60eaa151c2a30dd2478a907c89f108948363608702a417138c2f483aaa1f31b943b190f90ecd48261ab862307f100164078004a40f021c010520581661092901c61907b148062b08804a3ff18147bd51fd8de247aa8fdc64b0ec947e68308844a3ef19348fac453084147ce01e8f70a3e30d1428c51ef84a21cdc8f6c5a70da147ae3258766a3d3192c78e51e780d6033a8f2c779054647828f1c7791fdd478611882e90665477e28e8548a3bb192420e51db9ffe3c0a8ecc5b52059475e261815ea397472c01051d5a05a1d828e9cf0305be048c4228f4722093ece25884af05ce3eca77fc8a51dfd474609182e30e5e3ff285ac76f216920f641e880d069d473e00491caa39b1cd416451a386de468a8e5c533012e3d528e4c7270dae1cf437f865f0e91471e0478142a2d3028c8b4840ca38b032c0a4808f023a050a8e1c1cd0595470605180ca8fd314cc28c4655877a14cc1fd83f9026e1fa2327c6550c9e16028dfc5a106c546de3b087630c620b448db840ea37b0dec262508f81de423a8ddc8910e79447e051911ea3731cb441c51b790521f040a65173a2e605228dad0190a9546ce07a8072a363210c38151af8e6a1da28d6d15b028546ae1b7841ca35314bc81284890d760d1c81951a789ea0f628d2c843102240ca8a5c61922960f4a8d1c6591e49468625784c30225467e0208360a33b130c08a519b813200828ccc51507fd465e051814ca32b057c057c0ab015e00828c9c5cf2189464622983bb2229463e2998f2d027d46361b591489e33114c78c518b85fe1da2825c06b0b9e412a8c4c76b0dca1c828c3c6e50ec1461620780bd0ce9460e25684c1022d4606370910ca2ff1964212517d877610928bdc5a91ee13cfe1288f3f04b545e62618118a2ef209c425517581e604628b9c4a3081545c62158f42a2df0b7c0919104a20303d4880516d8c6a45ae207840d094645a627b8148a2cf0dbc23351658e4e18d43a484a1081d446688c8f2ea2c70aac088516190b220fc31c515f897e10920acc30b02b1457684e8482a2b701041b1515980fa026a8abc52d028145562618158a2a711848a8c52d09ba155a8a7c12501fe0c1c0ac514d87b2452e27a873ca233138c26084c30762446438f508f8246423a8a4c0a310f5451e18691458e6a1d8a8a1c8270f79405602c9014a2831294381513f876244f625f8720a27700f401c83fca27301041b2513789ea1d2289ac4f90a7144ce03f809aa0c33d1c7f48effa0c23bfa898c3c10c7e1072897c0810589448e2b786d0a20f196421040fb81f6441a88bc0972245185e30b873c9fc30b9488b8fe0a25b184c339512b8e5e44a636b8538a24f181c20d83c4a24b0d2488951198d764462891c3bf07f5448636b9056a23f0dac205511d8b3e) (q (ReplayFast.packedGroup 6 0xb2c0f881ef03d62f945628a19141e273431a8c2d04be318c1958c94958b14fc29e82e515a62b145f5c63501462fca5f2c53f0a8214f42a18a1d175e2b5c0518be504be2fac1948be299230b4429f85410a7a150c6488a1d24522ebc56b80a3256e07d40f58be6992308c4168853f0a7a150c64889dd1432283c1708635139a4adc0fb81eb1875324611882d10a7e14f417182e516322c24548863501464adc0fb81f517e5322e172823105a207f40fa92b7258a4ba45494c5f8a7e14f493f4c2980ca03425e4d2f30a16142416881c7059612ec25e92e12586317c1438289049230a410d8bc9183a4ac40eb8bde9853071c6148c1d1796069495f8c7298bf164c285850905a2071c165853f0a8607dc0fa8bed183e31e41198c3f05c627a464184070d3a31ba61fc53f0a82150c4f980a3168d308629f854305c627a431a89ee983f14fc2a189d517b7028c571459398be307c2c992b3097a12ac5ed8c8b184230fc7b0811704760adc01c92b1260608540ce85630ada4c2c0c580970c5a4cd261fc59317b6322c6418c5f06224c7c98692d3266d308662f850b097a090406e4c1f8a16142460ac18102fe0b325edc593097a12ac08b92b30072164c62f83110466307c0c0824319061a4c34386990d3a4c641268bdb179630725edc507097212ec27e808103d6073404d85c307f20d049224bcb986a076463b474b82ea1d2a5e4cbd5183a068c6144593987e4cac62f92b3062213f42559315021208cc60a82ab1792307c5e5824b20464ca46178c2117b632440ba80290b261d2c615cf8f030d307e285850917ad3056285850904922f5e98e82c897971a646414bc997921a646178c2103462f6a5e4cbcb182a307c0d88bc8979730ac5e581a517ad30ae0d181bd185530fe9958c5f0a1614240f981eb0595301661f8c049c033804984533b8a16142416481ff05994cae155932aa6734ac45f6532ba656088c62c5333985e31640cf81a903564b566108bdb2646324262fc3110a82150c62f830f053a4b52989c17f039e15dc010530f83a2307296ac31125664b54641931326664c3c7ac9337a5ae093499acc771886077c60e53338a8615041888c5f061e12ec25e828502fa3d8628584fd1ec14c3e96a8c830a8615041888c5f061e12f4255827b022e4c3c10a92d3186a31dc0ea8c42a5a719ec9695313a5664cbc64183110a8214f43c18c830e22096a96ac31125aa320c34c92d2a5ab0c4496a931319054c5628584fd027d4b5625d8c5f062207cc25c81fb0b864b540c0933318be150418881ed0a0e14240fd8611256614f427e8c830f064c54805801d001e0d041fc809aa6670c4498c8c82a663169c0c55279807e49e2968c081039e3e4e01f85650315317e7c9831118ce4b8410f8c43053a0c4425d84bd1906317c14182330d3231cc96b81bb049a30727c9c3112586319a649cf9301bd322e9688c668b27160c2ca85930b1e322c649804106cd4cbe2ce8f62a65b42ac781532b86224ca62a0853d0f054c9e5ef8c1d03ba310a992c1172647167499052d78976150429e84ab25ad4c8601d818aa63f1424285820705994c760f682cca5ab12ec2a084bd0a864b52928d251030d4c6e41f8858a63312ec2a0853d09561e0c3c286990e3d4c5e34d8232a62b150429e869d0f094c4e2a0853d0d261e1297ac68f046538067008bd7036a307a700c1b725e930fe5fe819f036e2ffc97c8c0e983314fc29e83a708d12f461dc87271c012f3e5e88c19182e06e45e74c19837e06cc5e44bd1987e30640da8bd0a6230e9c039530fa5624aca986c68125a54c2e2b8819b00414c2660b8bcf037a313a983c5bb03394c1625c84ab0b761a341d685f0a60701540288214a60315042a1891912b60b8c45e52ff93d60d244f252fb81462f8a970c5410a864b8497d92dd25fb4b644f952fba5c215042a189c5154e309e1718a86984b309c61f8c1703423092613d2fb182a06cc61352fb834e067c60c52f98b764bde02a819ca5eb070c5e452f399060cbc60552f186460c9460952b7897612f495b52efa5de30945e781a3182d4bbe977819f03522f22977cbcb036a3052608c635192a0cbc60852ed880e3c4a802c50b0a124012625cc4b0d223162847c6e1211d4bae7c792c8a5a34b4462152e98c6a3252973c4cf16514b9629091d0a5c3150c97092e385ba0b6c16b89c2a5c315042a192e1152e0b544e952e18a82150c16982d913c54b7e26791f8a58715042a192c30a82150c96f89b305c6294a96fc5410a860b5416b89c0a5bb0b9417089d4a5b7012c95e52d985be2bb296bc71f0f054b5618781f305094b4e2a0853d0f094ac629f854325614b461898c5ea59f199c966c5ad0ba94b2e15b830ea593013495e4a138a7e15042a192c914260b844e552c98a7e150417182df15954b1e3568796a58b14fc2a08b0f05ca2a32961ca3513624b0616e8a42a57f16d429f85410bfe19e432d52bd8b66064a95dc07d01694ae602685b103254ade14d8286a56b10e42268a6ca567142c27e8142a56301f494e52af8e421c742ee900aa55b13248ef4fff9ffe053a955c72720ae125c2648fe114594aa60518a2aa54f064c952c5d5254721043ea529d80a202d2630d29d18c230fc0db8c18a54313842ac529f89ce1c8294ed29d189e06ec60b529d8366070460f529b8b46) (ReplayFast.packedGroup 6 0x14ec3968fcd0246127441c40898a3202248934c998de23ed264ac1611f79324612d82510d661b42645c34117f9321e23a834309ce1b942624c79a43e226a635c61f0c362602633c5eb18463bca632c6190d823bea631c8a31f9e1cf2630c5311819312e1a0834521a5311e3608ef8987f0ab4372876f253d30f61a08c0c98771cec28c4c39855a139c85a4c379dca39cc3318ee698631b5c9254c2f801e30b62b4818a984b145c09f4c23a5022682602c51d241d200e6548c05100637bc0da8cb698430d041a184e50761307e9218f2a9833048c60bc2e3182714e4608c4a502950af615e8518981f150423a834317e71bc45f9496385c6465a4afc95f085610f44b1495f92ee10c44af4c0d89b61222603c4e5075930166548cc31bf2068c7114c0186820d0c9054bff89b22ff6298848897eb139c23a83430dd22fce07b84c497df0ab48004bed814634825f5c93f0692251a5f3c3c3083d2f963b59186979b11148854bc988ae2282562d0f71ea92a0e12682c494bb14a42444745844e289a39fc73f09d61d12513c61b0ce5284e29692a086671e8c2849327266a2f2c5e48c67158a0ccc7ac9005142629745138a830c56305c99a93270a7e14f41e383ef07ea31bc6238595006e061c3e4880d1e160d3c2198a6a944f1e8c2848a13266a4c9c5e58f5917924014562833314ba181425c85410a7a150c255868b0d221de46258c4f17ca0fd41d58a27188d2976993933517962f246338605179a1a2c348877918de297463984b90a8214f42a184ab0756289c6354bcda66a2f2c30293270a7e15045418bcd18f24afc32d8c730ac619c431483ef18dd29762d08f78944f0e1452f89b514ba296490c8a2697cb18b45e7c59f04b52f3699a93270a7e14f4541866924fe31ba541c5410a8628c44de82e515052f2e621930f18692f261748f58958b320c284832d1815284e28487a314263094977829b158a0cb46024ac58f464ccc509c5090f464c9c99a8a1305362f3c63082ef25624afc8028f59042d284e3d19335264e14245628e01179e16ec154819d14262f1e003801101352b1628487a325f20a9c6304a138b76165c7cb83f52609142656282210b26142429f85410a7a150c52989b3149229345128a130dc2028c90c8a5109164aaa562c7a31885284e2a0854314a626cc1728a2486cf01042d083668a131e8c6218509183a1e8c284932703a24cd461a8f5905f640124e5c6470c821602284c17b13962b141248a13031615942b485090212302a284c4bd0a1603742848081256514262858509097212f401081cf05924cec10280629397272c562ca130316169c2ce92d71905284e01f92b29397142c28485410a7a092416689cb18ce4b8414f87831905272e2558f4f09fa1224284824f0492142c16685410a7a150c1878273053e1e0c3d185932666326445dca510d82292a3d1c9cb03f631e44e592f1139607e42c9853f0a862fb456289e9080e150c29e8593158a27b45098f4f11761e8c27e84ab2566122401f89eb031613248ef85a7108a3fa48878c8313e20aac98c4ac5939607e42c98bed14263d3c45d853f0a7a13f425580a31682122459f851d1fda474454e82fb15c5284e4e592f1142614f42a087851905284e4e581ed183a2f2c3498c8293971e8c63348bb8f4622ec4e58a13065e321a509c7a3181a272e97888bb9176164c61f8bec91771e8c0fc8c668f472f243d181ef18691e8e2c98541139614fc3d18b470a7a2d5410e84fd095622ec509843917de4acc0478081019a1e9442592ad169e495424483e90135284e2c989cb0f4630fa45dc5931792272c3d18c3f17cd1e8e4e58bc905a2164c29f850b0a12150c3d181f703ea07ac1658be71876307c61082e3187a27a434e8407186d1e8e4e582d10a1614245098ac525c20b24165824103962f1c2a1853d0b2627b445e88bb0a7e27a410e84bd0956045c03292b3011e00e421c80d10042026c3d187a500de204442589b313ca4ab485689eb13e21b348124bc78a86164c27e84ab0496408c4f582ab13e24ca43608c98958b0b4425d84bd1589284e4e582d10b2612ec25e8a13158b0a741434a1385ca0b4429f850b0a1214f49708a9d15420b2c0f881ef14262a8c051843917de1a745fa4a1385ca14fc5f58a9c93972f241688bc714262f9495b89cb05c60b949628bf306520cbc6458c2e93970b445f292b7046214fc2a18bcd03e2272a509cbc7158a2f245098be583d62f36600832f1879284e16892b717ca284c21c8bf306522f341978bfc979b08c42a081ef186e30c4611825f146606b40d78bcd183230e25f9d2fb03de3002509c53f0a82284c5874be585a24adc2a0854317e52f1e168850b0a1215042a19005059607ac5e38be517e730b44e94be597e6142c28482d1059607bc5f2832f25f52f96285850905a20b2c0f581ef200a2f945fecc13185d2fce5e3850b0a120b4416581eb200a14fc2a08c2d15952f1e285850905a20b2c0f581ef03e24014118853f18220b945f98c2f065e4bec5158c0717fe06b40d081af178e2ff49918c0e985f14fc5fa8c2f18ca4aa40d681a1035e4b52608c53f0a86272e6088c2d139530462a18c2d1822273a616cbf318260cbc603825f17fd304e632825f185d2fce1958be58652304a562c23117920b4429f850b0a1214f42a18c91200a)))) (q (q (ReplayFast.packedGroup 6 0xe49b6537b8b4a01047b853798a4e0f6c86f873ca3771cb489391ba98c7318c8875377895614629bac5411e9a020428c8733039d4dce2cf85a1091d4dc6118833aa24f14ec893536f899a134c5b952d7a5ae1c0a9b6c08101354dae33d8212a113422484053698b3e1b4277fc7bb1dfd4d9e35d823504a94d961bb8424a6c714c428c506f8e4e41bc88753618a4e4d429afc08704314d76792842326b702c401053598ace091a9abc531091d41be83788a2a6ab145409f5353a4aa40aa6f7cdef23d5100e2578402a25f44bc04d53518e5a48c207dc12701f54d3e17b91ea9f8b443c3938fc524614d36171912aa69708c4198533d85de0cc28fec12b04764224162825102864696040933ca30f0bcc3b991fca11b1b048d24ee18c3e02541ec4c3188ae461a382c70526962d44881851f088630c455184d10a922124421908d1dc130c617e8c30a6970f1c0b080f31e66416c94c803922b130c66188ae8a67b00fc04d4c3189a20b441858c3116b146de36b8adaa34b1c9c99e5167920e242401048898762459c1d74839813a1092382c88916a2134428f89ef0dee1e248468705154620e4596843d105a15245a5884918c20d1c8d285cf149d20e641c8b59211a1c9c268851f0a96211c837cfcf267920e627280f712a625442a086f1210a2ba4091883908e631847a88d2121d216941b48371168640b421580a3236d20e68428ae910722d2a382c889211a2d448378704a63f1c9c907508d8d82423426d8b4a8e0b134428f8b2d087a152442488430e0a293a837c88909ca41bc846c6bb0d823d445a5506f91122d4428f84d10a9621244218ee1a1aa293a444c52702d63b8450c84d1111241bc4e782a1211a285c360882d13fa467e272907e911313444449019263d416e0b5905aa0df134446788cd02d60f1c1539299022200e49a48a170d8243544de50438de20bcc07b82a102d64a6408881151f0713949a54ee182d60f1c37b82a7253204448ce906f01ee3e9483f84e51f06467c9a582f30efe11ac8218bb516f610fc1a48ee0a69700e414390af80aa01ca837d29902d60a9c0888039078e1bdc837877f0676087485789a1133e2b4c5e0934920922ed445284cd0d82210c9a550af82220194047852709a2152c4288443215d41be94c816b054e044401c853b078e0bb483789a1133e2b4c58c81230e5a4d245da84cd0d824cdc441934ba1aa29ea99bcfcf0bb6149c26686c108fe4cdc384482d887a0d244168548a0df134494c816b054e0444032808f0a4e152c42887a9088641ba9a4c4db243e419488b8f2ca68f19643b48513268b1084212836f08d54d0e0a18735025611cc2a085310a32183c1e2809b24aa196425791aea67f1464303933e9e83150439a8f4105954d0630f873ea67f19641e248398a4e13442a5846d08e21b0441c533d8c3e1cf299dc6c1266520e64238fcf108a14ec29381230e5a20e499bc3c90e794cce2219328a6571b04994cfcf1032149c30f925285db0bb40958735059605ac153919d066207c48d7531f888649a298ec17b04a1410e28f931d23a22e0c8218bbca63b2c4c57a9043887a410a98cca17262b1aec987c4db1ea14c3604a80caa617089418d52e385b20b5454b49d3a5c6274c4f15309a1421cfa79ec2dd113e125c79e47b782460b543db907aa60b0ee405181492286102a439c8730e0d41ee09182d520f54bbe9778dbaa34f13ac8d3489f8dae0b7418d907b0fee13e444f52f385ae0c547b052f19b5239ac2a98e60a5df3a842a98e9ea5d33d1c7f4814d09f244a279bc2fb1e6d4b860918ef385aa3bca96ec6ff25af224c39e52d582fe41d40408020a5a71b6c36b8aa69d1720e443742b19d5239441588e8aa58b028c4f552c3868611d426252bf83ee07cc3b452b798c2136c8788f50a20312c488052b383da07ac14352ab84824a12954c4a9096e044a942c0f101b94a0625484b702294676257919ca4ff3f940ce525d81ea018a925c18102fa0a12755ce5f1cd211f46b64d719ae23a8c23e8eaaa16712b485952459afa3ae423e8ed693a70b544e951138a62136c889522d80a248a601c8072a43f318429884db1ea216941b192550275482e18190d9212a46ba8efc229145d46e60938181048e15ec79651978ab2155c23087808e1311b429188368e031c0424a8708a30f19348d550738a4613342e4834920e61c22893c1232371449612d82510d66091a792c0ad1e4922ce45988b50041445e07a806f0225444e6308f510b4a04f492a8362a1a70b5c86950f78dae0b747e350d38dae148c3608fc6a16b137422a8556a057072c04d48338a4e1b041a49007106611fa808c4ad0aad274e16982d713a51c161488704a00b133c8924fe181de3f8243bc76b10ed3f960be930a9f7b0b6c96e47d18b321f427dac60525351ab60e8922c88e3132488940d788e2035a237c46f0d59321e2a08c869f671c9c7f24f8f8b6a4a127c1c29b1f653de6299911682b303fc0ac48558a822152700c0f31c01297626a8a5c942705b45094f618e5e0b5c8944f0b848640aa77cc63524ba1d3260cc72705ba3ff23f9c2b30fe61fc47d888a318313bce3df814c9dcf108c210837724b1388e0928161027d151e2a38447109621d433b4e0182ce40426f7c6ef0dd640b480187649a4311cc7c14cb788620dac2044ca99e8e) (ReplayFast.packedGroup 6 0x149c7a886bb20dd1eee1c187970a4e253c4a580f701f60a747978a4d00e201bc01087bb19322b9c396894d1692133436093a90f72220c69084a50e061bfc0dd81c10e5a149c04a861f246207a43ef889c9a432b9c091930502922d0404e91a2929b50a463047bb87061e5c07b829d1e5e01c41e38b550dae1eec5a4894d15ce2f9e11d8251266209524a6d3bd12934ea445147bb81ee0a74797807101f6253c4a5806f00421394630853127924e6c1ca87bb10ae2b9c41cc23b1e9e09423ddc09d01462f9c5a0409388e63484874836901262d021c1c7970a4e25344a4853b078e2cac269843f28622a8436d80ef0f762d2423683490d82024423f9033168220ac41885c91e8e3fa441a87a510362d44824836907062d5432491b115ce20e42808425013a4c3241cc26b011e471441c83d4a3633d1c077812305be449c0a88839876e20e23ddcaa10db62cac2698c610a62136c7a892b71ebe1aec364800b24aa09ac573916f28661eec14591b0a8670abc1238250a8631e5c595843f0a4e0f1c07b829d149a173ca178b4906921b04819542f8a62136c95b942d911e045aa15c6f105fe46baa14c54101ee1bc414e8d21072a3cba1afc5a106bd40ce269903290674dbc5398a59145e20cc84b8a3ca47f1b6c91f5427a8422a42a12c8a31f9e508e2939230a843149c803541f89a620cc5dc541d81ee0a7408b48258446505a240c22f0b921eda049c3b901464ff2048c523099a11b421783b90a760dac1a4911f1046209440c85db0f560f5424080eb01da024c0488790a2170894885481f888a025440f92029f4f048c16a8fa70299506e0a7914327f940ce23f88310bb6204c4419032a833172c38054179e761c0aa0ac2d5200e428418b4f418e6a3d04a09c2cb2823183c1e24f27885e3c9aa07c3b50a31503636090f78a4e43da654c8191dc10f2629383c9200d205616e910e871b20441c6449d81460ee4293853b02460b54396814d260a1ee424e88368793502416a8123087e149c448889b113a3d1c654881510023f340a683c90632128c05e838ea817187ca04c72d05aa149c3a19407913a5016400940384460c62a00c631235d4ffe05180cca7fb10bc205511f887e0ee488f53fb8dae215a9a1c73502564d0c165530984464c228f4c30323d14fe63608ad0a613187c984831c9f130d0c7c453f79f9e1cfa9fac22301a14fce7e79340a29b20647e7914c903f03343d4881ea7e31e840674d579aae154c697512f84760bec89750f189aa495487853ef8b42165c1d553ed8de20c243b453eb8de20c248f5535d86de4d729f4c77123d5480e222809524054f9e04e80cca60b14ec98253e58c321cf2982c3b9014610bc9828149093220dc3dc53e3877246ea9f0cb430b922c9a9efc6f106121d9a9eec1d11c214f6e393872d15d9013e027811f02421e463c887b101bd4f1e16c80ef278d4f6636d828f0e054f5e14780ef20751c261dc8708a7ab19ec10a53d385ba0b6456b53bb85aa4eea9e8c22914fd240e3cb86f705a20b5416e82d915222b5c481890502561cd49058527059612bc36986eb0dde073430f923f0b021b049e48acca76f140c9db53cf84b6167c64853cd8d821d029e3c527278d40e63fc84f920714f1e18b93c720754ef69de910f16a94f2e28a8142a7931b3c7a850958ec642543b453c78ff213e430f9038a78b0de42e153c3825214629e0c827106113ee41384faa77f4ef457382dd16394ef616a82e316a94eee16c8a90984b140c61253b996920b5458853b78a2e050a3cbc6f702d61e5c29684e10aae420c153905b210204547fd9299007203d403991b9073e09541288c6102f6169c796857b0da14ebe2e0819ca74f15a42b885eca72315c42bd86f5258530ee2bd8577068a30ea9b8c5690ae217aa750c56b0ae617b23cbc3c7054e1e5c94c905b275e4e9c18886f726e21c1431586191d423bec9c88f6505da410c9bf4ea19d421aec37e825b265e3bd29c8c6190a4e4a640b582a70dee3bec7b28f3f27214dc63cb816b054e4dc29dac52720de29fa9a5c16b054e4d2a9d9c4250d0a107a9d8c4f507a91e5e15393a7078e1bdc82d92990f2e1dfc176904300724ebc9bf8f6503164d6412a53af8072006404d537f99224d641284797878e1e5c174937e9f8b149c8378bb88f2f1dcc0b58527274e4d2c16887970d823f145dc479782d64a6482d803926964e9c3cb53ad81ee0a1a9d5c0f100414ea629d81230e5a4cda3cbc3c70136187c16885270a76318c5dc8b1d08da1334091872d23764cdc17783b924362b5c5d780ef0c9a3c941b48796a6ff05ac088929926fa4dfa9d3c16b24c214c461e84db078e4ea41e393a6a75347cc88b9065054e3e949a491b926394e9e0b5921ea2f7010c8bd53a58cfa1d829d1c5650ada17b29d0c37700414e7e1d385f2a73b049c12353738082050a8d6c531091e3d4c9b991aca1e3135481e90f114b94e6e1cf888f06c54e661b98d2087b718140e743d787ae13a41ed53978cba18aa9cac4cd210d4e4e095873505954e4632e86f70efe0cd477a82d10b96318c53f538f86e60ec29c6c659235d0a06173828120a94e2e358873aa713028c2054c638e4e318a6f1c6191bc54e1e2b285750da146de36d91b6a70b03ec37881010042065c14353838cb2119a9c0c56519214dfe92d9080a6fb)) (q (ReplayFast.packedGroup 6 0x1e423eec2e5184d1e46230845916622d1c1a4911f27821e42241c09302da14b40f384e10f2e1bdc8cb41e78d82079c1e4809314261dc4270852d02da155c21387970906420441286190fba204c1488a4502da14b4840852308da42d451a93e3149120965518291149d204e291846d150e2a648dd90b507722a723eec52306921724819464f8c620c0c3b4448383ce0f240498a130ee2148c266846d09c214b40b68557084e1e5c840864f20e618642418619099a2a1c1c18a348c9f13345518ae90db64ea483544838e5a46ec96b83b90db62a7422a8a9887ab0ee49fe43c981260f241499083051e0a2c270816d022a03a41ea8fcd27521ee21eac09302da14b48408a2287931b04984434d8a5a05b484041e7a106024e04981e70d764c3c1a683c9052629ca1e4c34d03ce1aec98783c91622502c04943c983ce1aec987834d0126204c42b434d8d82079a134c0b907a9079e0498c6304d2024c1e38483155e134c0f38acd069a0f24548434d98c24adc020853104d5079e2418269155e0d243c88831105e1f7444b9427069a024c39a812b06060b2c0e380950446187c0f3448384d20f1c07b9049051650bc1a68093052620ca134c26901260a4c241864e8f231334291847e84d3120c04982690f2220ac35d930f0d822092415c6bb261e1b0456647918f22088c04948259f522c423c8c09304d21e444128a3c84d31e44241834d01260c0c51782d904d21f947ec426981de1b6c13487b7846a47323c8c483069a024c11487b727760c6c3fb8f470f221aec98786c1162245bc566479184524eec18d87fb10861fdc7a388250f221c0454885cb01de2c640a7809d0146428c58447b78126120c3db86bb261e20ac42bd3c7159920ae36087b78f6e125c24a84cd069a1cd4095848301260f1c18182cb039620ac16c8acd0a624d0a415c12b069a0c0c39a82cb039a0b2411a8c15012608a424184e50f220c6c8d787f70fca09a44828acd279240823dbc09309060d34181890304521e44a0b86d3235d120e1a6809310261edc14582930de203dc2728a3d05aa0c24143882b27da192c241822f14f520ae28790e9093a29aa241c3c70906192c32c81f708ce39b23dbd0490d764c3c3db86c114e51ede82486bb261e204c1a68093045220ac5888fa70f6e027405185cb17460e348518bb490571b048244825904a125c83d482585aa48c2409d09706991e46114831b10261fec24b84930f21204e114831b282e1fec25284a10f23210c43987010b960e32241c42f088a0e36325865917550d360498825069a2c741c68ad707870a3c7d4438d87860f1c07b838d053a50ba1c6c3c3069a2dfc412941f16390d3641283c301260d348d186bb261e4dbc241843f113e0a3c37e8a91159a0d241c6448395e6423c557434d8786024c1e380f7113e0a2c149942f14e6227c1e383c301ee0a2ca1786c106990e3636b8f61213e2294251838c869b024c3cb8825277e0f0c9b7834d09060f245884483887e1b5c291834908fe20ac4188fc51e8e3fa49748813016e14e41c784f90946052a1a6d36f0dae259c579896b16e63d8442b909f0a46228c050809f01d6176c23f8483069a1e4244fc0930786209444f822325e628f244fc2291e7a4bcc57948258786024c44f8b7f2362209435d930f1771209656b828f27a6486c2698824913f04ac1e18093078e227c77f828f21ee3f727e2c82b10623fa440d93b10a713bfe44f809305ba1b5c09583c31dfe1aec9878fc49dff024c16e86d7078e43dc9b787031102220c4218fe90bb63bfc29c8acd155e13ac83650f798c24adc2989372913f227c14583c720df0bec8fe489fa3be227a79ec2290b9e3cf244fc09305ba088c44f43c389ca43dc35d8f511772139487b86bb1ea2024c1e1829320dd0f0e27290f70d763d441e1809320de08a497986c1162143de1e1809321ee2c74293941524930a4c53f50f7a1ee024a918d07b094a505a44fc6d7113e125ca0b43c389ca024c8d8921b27a60f0c35d8f511f8a2ee63608bb89f8b3f141478fdda81a2b327e2c7271fb90f0e04991b107862b5c631c28f26110f0e04991b10f76024c8d893d30dee1e5c3c184e50786125c24984cd113e21cc10e822f04523f146458f5127921b2446e8a7b14d6149c63189cb08ae184c35251b1a362477e35d9076a363024c824829314fe468e049904905260b749da506f812650345395049a612024a80ac0ef113d348637990f490e7028c1dc941a8fbf028c0a743c387861eee149864f851e28ba1e1d3d324361c0ca0b88430452477c77f8a7e87071b6c11685cb052221ca049c79707862b9c09592ab07061eec55087df01262d2436084cd08da03bc36d84e50a4e253c4a5853b0c3e293414890d5213a4b5c4408883068e13d441a88192652480c1b48427085e2d441d68b4110aa01c4037925887871e5c1c187bb15421f7c0498b4927524922049c54109ca253c4a584730a623d448f993c901262b9c095873504d64aac28c807f004203d403793991e5e4084125860f0599024e2728f510d921aec9e491f308e615040778527129e252c091872d22de4c143dc87bd16823f3c413836f0c9e1cf430c8b5110aa115c1e083c30846408480a93ab01251f7e3cb87bb1542149c5aa904911463f3c3ef908d16911f7e3cb87bb15422d54172838309ca) (q (ReplayFast.packedGroup 6 0x213418c51bb8fea1f528dac2d5258146c60488a64a34f46d43ff51a381de0b640a751978f8a061a8c9c2dd25c5457616a82dd15f1452e0d492da843f089410f8a7aa2830c4c6d4511f813a3c82883c18102fe0b1287ec09d220d42d62818762a1530c0c78e503b80b60672243c5a10b3e121a414c8290f820522811c5a10c4d3e9639386d725b93e8e2b686269b7f14cc28a90fd1e5936de28a81409b6715e43134d63953245bc56f4acd80a200824b3c4cd2419247e293914a912f133429286c127b2224c803483389a6464a3f1c4cd0d8243523cbc6c127b1120609992aa83cf0c247798fa30e4a08d4159404f86221bdc0f3804f0e8e2e7a1e1c525046f1b04803404f8fc608dc0f383c30f2e013c2408091212a2e423cbc091212a2aea240c1e7046e1f8c93083c38f7612041e185250d82013ca0a8a9087872b341e18b1089034eec24081230f2e40ec3fd930f10861aec42b448195221204630930f15fe0d5435d8af309a6259a3f1c23703ce0c4437b829d0fc61e0c9248dbe8fc708dc0f387e3052641fc2728fa504ba0c4437b8ef31066225c53247e3853a425c7d2823703ce0c4437b8dbf0f121f8c29286c1282a120448f8afe8fc70c449dc83091b6d08de0f383110dee08dc5cf80930fc6079c18886f71b66358c3f184d1122e212442181e70622408a84ac5332101408e37b920b06061b4c8d087030e0e1b0451685cf21022ab4299925b027601c48154db3851646749054d63a4c21f8e4398d630fc5252604793f48fc7079c3f184d1122e214440081e706221bdc0498317151e0b443608c25129242523f1c7e31ac70a4c1478a228fc7136c268891710a22004049831711d6239c168930f27921aec364900f184a25243b4423783ce0c4437b825d10e6408c84b823b0f0636cc6b180e1846e03543f1879501c2037c01a8470a04721cc14e81e706221bdc81187831b7e0a4c521502383ce0c4437b8c251de71bc4184909498c7110c4124b9f8f06373a578c2230639247e44f88978a2e49321adc6cf06b6123a439c4d1122e214440088471f9e21143f7852102460b54854486ba7ee211a1acc61b173d079e2a284e103ce0d640bc886b112e013c83f9011223d21ae27090bb210615142308091243e404455c908f15f9079e270854520220d640f3804f112e420c88f8873152d079e1ac84e12176117c0f34359a02213842a28359009e420c44b911f1526438c2958a890aae11441178a8d014621ac51148978d821494803941511220a2c7a38c631f990d6680884e12106079c295855708a2225c09183c306b23bcc567489783ce1384295855708a2109c87190112106247c5788b07112e2a3a48fc1e706b313842958557206629720f3c4e12176420c2a2835902460b541e181e701222ae20f3c4e10a52297481185a52736044c08880e903cd0d668088545216a15148088529187a297490f83590122247c9a4511f89022a2a85ac48115f942a639682b5063242760ea87429de72a3c7798ac29103200418c47e5845e0c620bcc52b08be155a027c6c10a4a1334236853b0db60a3c16c80ef27b242748ae8881067e00d47a387e5106a3c1c0a78179009d258e0918962a13f2054455880120e70b74a01506b844642a2824c22f01464b8281ec309270940ce1f4813a9de708bc0518ef2808b0d744478044a02314b48404fdd80fe0f12022d26700891efe3df814a9fb3403c9f64fc5801a403a7d6c4d1122d3e9e29293949e7b173c3804f398966146277fc525200d3a2e7458b630b9e299a745c5cb0b922952736c303239936ae29584512022436a631c0e9022931462288556984f11248bb4bb98b0218845dac3bd12d70734308496785b24f6479c831692931b4c3788a9109a23eb448bc5210a95244e290890389a2487244fc64b27d9225e05184d30db60b6407784ef029d222e854888a90e71dc490b4857892e4502418c225144d20be32c93ec90570b7482b48258c3e02548d394229027196423243d38a4e1d0c27a83d28f2f0b5418b479182460b547dc4383852608a418d409389a20a3c9084091812602440b683c709021e5c90f84e102da0f1c630852d0aae40f42d2939b022603d435d83470682109c8a991f3210204fc796813b122a2544047872d0c324de2048c79701221204049816d0a5a4204572812321062a7c16f80ef0db613842ab853b0f222ca42698813169618645a58b2909a6420c54f84e10a5a05b42ab84270706292a409c427028e116459f92c509de05423c8c16d0a5a4204572872d0a4e13842ab8427078e454c85a8b4b14962cfc30c85cb045a0ee4315823318a23a2c33b4481812614b40b683c70902487c8f9813f0252026c09d448385260a3c5164481812605b4296908121060244270855714261e5c2418481051e2a3c30c940889031e5c049816d1426138429685570122420c840879109064f1c5568481151d120e409828f159e1164241481390262b3c7d48b129027051c3b884590d3a0c3c24182d91b5608a453c908f14751e46049816d0a5a42048418091216a120c14780910126420c0b6852d210242d49e384839586127454743c98de20bfc9c641e7851640ea048c09309c214b40b6855714261e5c37b81e70792420c84084830f024b4c22c87910fba204c48b8adf15c6244c04848138e5e252429c47918d82) (ReplayFast.packedGroup 6 0x203c241822309a221ac226854f10a2200442488430dee15143c485330286145c09388e519561b4c375824711e24c3c12a828b0e060c6c16a88e891e313442a7884910861bdc35d88f10e061b441459090995711342a7885110021d8c168831891e313442a7884918c23e6c1a38e2d10e62a22241c16b013e0a544078137052a21ac37b85450f121344226854f10a22004241930f1dae23a416a87e491d31b0454748e5a326500a241c08f04460a54435844d09a2153c42887a9019a034440085930dee15143c485330d76120c4729387223623a447687310da216942d383f911e2027403286f726fe460c0788f2f22fe11a2478c28b15e123b628c84b518ae1d8c0fd876091d30f7c76148e598c20fa4761486b90e62a4a241c4d123264484241480f89a21fb65518a870f6b148448b8795908e3f3c37cc72d0c361d0a14ac5090a6609ac047812b0dee0a541c087950d764c3c9fc87350a8a1e2437c47958a6609ac0478295070213443ca84828f5b186c76847958dee142439a85450f1204ac29986f98df214641dd83df1d861bee2268439158d1be625a920a8937088c735448395b6245c30d886a8703134436b882a852b13445518521122e113430d822710a2151c65587a9153218c4066938501462a720f2c43927fd027e0b5809f09a2245c14a887303ca1b6c36b8a9709a2245c428880115e21be432587ec83cb164c299826b0702134448b885110022bc4135808f02561b4c14586f90df6134448b88511002211c3ed86f70a8a088c7dd83190e4a0b4416581c703ca060c79f8ecb24161e0a14ac8451e8e148436d849b094a1b4c37b92d3052a2a1c091912702920edc04e80a323ee2a7214ac545241503b629984731f16318204fc16b0cba0f1c268853b0a42245c4228847109221447a385db10861ea414a848310e6024c47488e511da2a3c84384710d8200d438186ff052616243ca80ed01d6037c3d687b50f16203c090809f069e05341c283890626033a476c09310e6134448b88451fd2205454b88eb11ce136c98793c90d761b2480187ed89a2245c4228fe9102a2a5c428880104463eec18c872522e60b445468769097e4c12241c4d1122e21244088843108a20847a3865d078e14ec24180ef2432503c8b78aed15ca31849878f9b068e1aec6b1870308920a2c8c68ae3260a0da4884918289072a1c3968483282a2a7a241c72d261e1aec7dd429589a2245c428880102d614cc157812b04d6142414a838115e2024c26889171092210c42385db0a420f1c14987ed01d6120c84384710d8223b407080350dfe0f7c06f85890f621f1c0c38fbb0e4a146462d8c7b049a306a476c29309a2245c4248843108e176c290908708e21b0407080350dfe037c2c487b50f62203c3e3834f030e0e1474393b11c0d1fb6149865d078e14ec241879589a2245c4248843108e176c42286c128190e06095853308e6318498783e30d7614643928fba852b05ac28485450a6609ac09584d1122e21144108f470cba0f1c37b853b052a03bc90c940f07022d3c4a389450e6a482c25a84bf0a324c141ef8b3f25c610e48c68b28870304ac284853304d6134448b884910861bdc2a2847309b631849878c3d27920fa41f183f50d76146437f87350e7217143c1895920a2191c34f42958a6609ac04c8097011e1204268891710a21ea44248843108e176c4228521078e23cc47888ed11de008402380f5283e2a7c84384710d8200d438186ff0b120e0407580df0f5a1ed43ca878b101e1fb404f834f052a1124860438191de23cc0958f470cba14cc1e3853b070207142e793f715324dcc54e541f91de23cc0958811108614cc26884db18c24c3c7cd9293068e1aec54c8a9d0e0611241b5828b071e506e0328116a82f11242a751f5877647d2949c4730a7e0eec22986452525503e26889171092210c42385db108a1b04a07509b8a7e426a8b9c439014620847a384f909ea45ca998c23b0a6609ac128825501324cc2a0ac6c11f75503e86a940d87021bfaa04c3bb18614ff629f83bb08a6191478c86230c4241429fbc439014647128b6c0a322d9011604c8044a6b70fbc1f2841c923f0d1c48f40ad815a4d6a9fac5330a2a04dc2005169833208622d7d3ab22d10e0629084d108da421c2388835006a16242d7838127c717541a793c7900e216a9e0c0a3252d4ef69cc8764a777212c43a9398a773212c43a8744a2d310e48b453b5814645aa9d8c24d1d8144b61dd844f270a0ffc318912ca757128c2074dbf9b7e050a9ccc6310e894e360358390a70b0eec22791aaa4db1ef47a38827108a49b420553798a7e1914828530d8872147c2a488451e8e20849865293a526503a9b9c4530776191429f836f2262414431183571e3141462c083b520a14d0e2768548a4cb028c7a38821029e49948b4530d87724c260519172a60b0eec22991dca5d311741d952e3897e12d425785330a8204dc28c83bd07c640842f283aaa5bb14cc23f834725b34f2c1fd45478b92151a96bc19724b9413e25b80f5209d4b160c6863104294b0632c8b3ea2f312bc8bc50c58b964312955caa322de2ba28b8c6d3094a128436d814b15360b443b486310cb245c454e52598b423dc2926c705167149263ee92d9154d48c60ec8da2a43b00a490dc58f030d462e378918aa42f1ffc80c9176a41b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c7af828b04a10e3e5708347011e456c77e8f27076e215457143818a6204ac39a826b06064d4c16541e789a2245c98786bb108e079c9998ae083cf136c298826b24aa44bc29884db04d6495442488430a124c3c36486bb0d9e30f423984d125a61c0c1458bdb139644cc39c84d11092210c96986ff0b8a211c37b85450f0618b434f842703ce486486a8a5283cf4ca454d409f88ea47c2001c4d1122e211c7e78521013e0e0437b888d02d6079c2a28789212e000c59086c1071e40f61848eac871f1bc416887630e4a1d020f3c3810006027c0b586f70a8a41ac78188450fde0e3c09182d503cd3cfe32491f4871f027c001838120d63c0c42888012806027c001838120d61b0404f8003070241ac2688f03108e176c435834705a221443d4851d0dee223437885331e7e3c641c7840107fa144c3b486850ec50e3e047809701320e3c07b86f1053a492c84b892520793cfe31186f1053a4f3c79f809903153cfe299814325ba145c79f506b911a425c590c4d11642245c7fcd40510a12c8626882d5122e28ec428829320d5223607b86f1053a492c07d85410a6611cc26d8c61187a045c1ae888d23951cfe047838f8872028c11180cc87030e3c001809f0e7e13441c089171092210c37b8447149621cc5908a431f730a4ca0c4e2d89a2448239fc38f0006027c1c0873f0d7641dc590473f871e027c00183810dee111c2688917108e3f3c2ed88450a6621cc58b886b068e3eec39f91730c263c648964b2190e61b0458b4447853a111c83b823b23dd25ce8f68250888f04ac11d8ff8871f027c001838f09a225cc48b930f0d7631841a383811092111c43988391641111e2238e2c949721cc5904839853a20e463049739f360e0429984d11706245c439822f089a214457c87a909b603dc14e826b022e023c614438f89a2245c0018f9b261e1aec6308341013e0e044b985a50a66449c1c78a4b225a0eec229864507fe188414e86c917b61602525c8490a6613442188a4b0b9e050c08e91b51f710e3e89388491022000c7cd930f0d7631841a0809f070225cc1ae84d1026e025c1f4838f225a14fc07680fb0d921cec2bc93a1226144b64398b0ea24f449c04f438f98c20d1c26d80f708620dac1c7829d2835449e14e933092e714cc2688973122e21cc4228af902564a4c5b891731f75442621c8b26a18311242268b2ca12310e459f508788020ff41dd8468a0373b3c72a81d51cd1400e4ac934d12293cfe34893a4995714847d04c99969e4d34572440b95c6028c21c840a97cf4fd40a140e1a2e62d1a001c4d100060384a0b474995ca425c5a740e1908e3f3c001809f02d6038447887489497204442184db23511d2629988451fd24d345f387491932212440884d1089232ac5a58a4b0b9e01ac8568391167e0da49824cab8de215041be829d01ee11cc26d8c61022e0d744468072993321147f4934d1092204442184d1169e112498786bb2096294a5f3c72d053a025c04c8fbb0d761b049878947128a40f45a74547844e151a070c8491022210c001853302d61344070826b089215848258a348ac31aec360930f15c9038604f829d02d603842b08bdb83024c722b0c099012e0a7407b85611932246481e4561853a2f9c57640e1853a15840708f3e8ac314844238fcf0d823e82070c521108e3f3c98786bb1f41000e268891700060384237c8471f9e23c2070c003109621d442887a91092210c4238fcf108a3fa404f816b09a211bc29080e088df0a7407b853304d62b7c2268f2f146a019411680cf225a2f6a070c29d01ee03ec04b80990ac2425c83b82950d764722001c09f053a03ec0b580e100050a562378b3100e23cba070c8451fd24d3407b853301c20a543a48b4b128a251c5948b4f08ba1394797806f00e2227c9f580211e5a143c2898f23072a3de23a4c72d0a42211c7e7884508da1b0423891270e7a0d1c80d429581ee14cc23984db18c23e6c61e811706ba24ec59885410de222347aa40e18e5a03dc04b809908de1bc47dd924b0d761b04987894701c22ca2001c09f02d6211c2998cab000609ac5728ae915be117414a400399560a7407b80fb012e0264001846f1932158648c891501c22b7a237cb3112b2256c070cf2f00de0082001c5211092210c4238fcf0bb621147f4825d078e134436b87270e923cfc9ca86c108e2038437f873d067e00d42c6846f0b5a18541a78805101615843d8800301bd3cfe9988ae499570a746308f9b10722b7a478c5210df10a5628e85db09a21b0496e409f852a024c14a809f02d613444788cab1ac711342a74cab91e2134442288491e8e210c8b790c5146a04ac284853304d6026404b848109a2212442190c5108e3f3c4228cab24321b6c077853b1e7e358c525846d106a0da428e84e509a21b04238861b0dfe0d1c39e85c507621c940378c1511b20082476c3bb11d93cfe11385210c36151a6b1c6f70a8a1e244258875108a2cc422682270c361cd4932867711da0eec9f04caba432134448b930f0d763e6c36d8533108a21247a3884322de1bfc2e48adf166204ac13587350a8203b2478d2190db603bc1e384d10a762d64478940f169523c62a08533122e21147a392ab025609ac39a80ec91d33ca43a148e58f62202a435c51d08fd203e23c8477048d120e1dd8f3908490a5604f816b052a) (ReplayFast.packedGroup 6 0x2b0c9b98aad099e251681294028fbf22345a3895b169e25642298f0326f24dcc42886230fbe2cc2446c521225e22347f68945128e4dcc893488d88a623bc54f88f326f24dcc7818623153221443efc3ff08921ea4047888d222a08749f3429582d615143c1848b052a46a439fc73f05b203bc8378f030fbe211239fc12b0a662b4478188510f521cfc0a151a9852a44b616e912c8fbf3d1c3ef512d887244b214ac4050a4215143c1812b0a6625ac422885114861ea424082ab17b6050c0478097013245fc0778fed12b6008483580f5052945fe0f28221144920ae0b585450f06122c415512fa25e2cfa837cad1044610e416c906f063144b6a01906f94521fda521cb4f20c22a7a4b5cf0321221532415c533025644844b584e7025614cc240850905562f6c12d809f04d6025c04c904f0042045c032806f26461c7c25a86d30a320edc8968a4320de245c4288801105645c6565916985b2500a837c4cf09922da2521c521148641bc781884510a23d1c41087a922d203bc9fb5169a7822ad2837cad120de2de2521c72705ba415c26784c914862ab2896d12d167e2d1c897cfed153944b6290912d166241bc553512d8a42449c7818fed108a2a6441093c0a24f2a7c96f8b2892d71c2c388871309ce04ac29984810a121b2c3638bdb0286027c4e580970132413c010811700ae015426285c30a1a402c310896aa243193443950cf8a66050c1f48488a0df03bc835c4390146133c429836b108a49b4410887aa0d30c0c8d7502b886e20c2608c64b17c91d3e7a38fe90e9a1d3c27c8c10a04f3f5c35d82dd20ae409436990cf062d409616e87f70ffe14d47f49019244e127a675c1e119d5404e422854c977711345dd5005868a0d04200500392aa2d349498b449fe70a3418d4fb98e9e128477c4f41a032245a79ccf2103fa4e12793c3bb26c93bf63b991fa858f1b841634c9989b24092631caa516b63fb45a64b2190a21ea40f2808f04d52c0638f88958c362252525c7271487028c7f04a37a6e64a4c5bb463f8e7218fc4394a2990423d1c051894d829e05342519068911b19344468872923f14842a6488d8a26114c86d864506860ed431183f90b361a8a439c53f0776114c79c90da902b11347f9854e8e930bec8b48fde8e0f130414346ff85aa3fe2367c84d280511c62728c0e871f00fc8ac43818bca11c2070caed22de2a9a001c16b0006038443984d10dee151448b8845108e212c7a38fe910ea45bc1c08789249a0e3c3678fcf02461344290872d2752186439e86bb261e2a7c3788309261a4b043b346cf953611343788309148e1d9c2e5822d20250e3e9a68fcf055e2cf4290872d0c324ea439e931519310e062688917108a3d1c423838122de3f3c2909351071d11c62ef8580871f1cb454d86ff282a2cd21c0c4d1122e21147f4934d1e8e45bc4238123055e400c4ad8b3d154e4c349d480f701f60a745a38c990c9a50bc8f9845726b903860b5800301c20e0423886f70a8a1e24268891701262124425884310ea0e3c31585618c3e3b421c7c38f212e1bfc51b8b0115fa1b047dc438f957a0e3c545447189a2245c049884510963fa443a881508e215845908a4b089a08bc30c86770b96290a2b0c4d1122e21147f48815108e3f3c40c809315b611044124471960a2c8456043818dee15143c484d1122e4934423884b1f9e21d41c0852108e21c1c30c86cf1de61584392873c8e0f134448b884b10ea21244218545249a1bdc3c484710d9e2a1c8628a348d9f151439a83030c561d949c18eec88e32b841c7c44d0e6a0c0c9de438189a2245c4238fcf07022c842b08ae127b614849f2438189a2245c4238fcf10321b3c2208381111a4c3c63086bb123d0e0630c84410a3e1b0492940e1800603841c0838f113e1c942688917108e21447e78801284611c237fc29d01ee2534a174471a12e28dc205c29315e10e3e26889170126211c42888191f9e20046318af1052628a21c0c3811642134448b8845108e3fa440c8fcf102a318c582438189a2245c0498845108e3fa440c8fcf102a318c56041e790323f3c63140e182d6000c0f380e1070215043a384d1122e211441088470a7603dc44f86f1212e1d2428787250a262b84802933715be13dc2728855204e102a1c0c0e102d6000c0f384d1122e211c1c08ae126762b921c0c64b02d6000c2a286f724161cd41818765070209ac280851b0da612fc2688917108e20644228f470cba11c499d8a9f01de110c04a838f09ee0ee40a48b3f013a4eca238c53b15362cd4077940e870304ac181873505960734325876505921bdc2a2920b0dde1b4c25a84c3095e150426889171092210c4238819011e04e48158519000e010401f803924de0edc7a081170516092c383819d0b8a2f242d586931006291c522851f087a0e3a070c16b0006079c2688917108e3f3c4228fe901c232645768ae10a424232070c16b0006079c26889171092210c4238fcf108a2c8496986cf111a11c43609005068e1bfc1c085c509ca2f24360851f0c3e4234070873c96430a74837488d953e48645a746cf967a486454d438f8c3e0f621c0ca9924322cc20f3d30f09b6318436786bb0d92079c29884d1122e21244218847103221144108f470dee15141c08ae10a420e3c0a1811d0a2a145c093930d1de6091c571917110aa)) (q (ReplayFast.packedGroup 6 0x255495688531051255616a82df154a3bcc289850f14a21bc407b895512ae0b440518541108a21447a388210f52305c251840f0c621d9c3c48bb3165e1394690845d241240b25d9c06b0442033a586c8ed01da000c58680a3087203b40b5800315d615042a28521224e153416c8851152a1ea407b86f11de629042878229019e01940358af709ca131414e918291db05ac0768003201a23b421c8c3c91db000c0b580ed201a30640918b4517661cbc7fe8fc30a3a21145d38c2711d930f6001816b183230f477e500d96462bac8968b0c9fff10e47a4ca291dfb21144464c1985c6306261ecf4712c628a460cc2d516b5305e09181491f9a3d2260ac46f0a992ef609591b893a7464c4e94bbb85ee3bf2435c4c910d52e96268936e96eb139488b47d18d021f425abc43b23092c8627191e295bb134c8254ad18a423062277c43509dd2b2e3b590f8959310d48c64ac3a0460fea521c6e50ede4d3a51bd15f0ecd18fe267863e935712843a8463f8892028c31f47959e0614743ca499b88de153a4cbc44d08722c2a4b5c4ad2279243e21c844915dd242e0918fe91e8e1cbc60b42c781de0b1a476cf9b16dd22360518439224e153c27684e9092605348a193888a6b125c29a4829969a3e6c597473f89da153229ac0a310521032241c6e520d10a56309908681db0a5484b80ec888f426c259848321b6027421388ec81db0a5429a800302d6111c07686fb8dca193e32c90688a6b0a5439a800302d6111c07686e50a42193c2d784e70a6604ac2a0809f06061da431886fb05b214d4226822f24262144425880110ea0c6c33a828b0b8a3054165900d0e3d14d616c80ef0e6a1b9429085af0916500c5d284c90a691bee29086fb111a2b1a327c521052a000c0b5844701da1b9439a85af0c9e242c8c5464f82d60a54223800301da1b9439f864f0a6604ac2a087350a4203bc4878659270a120c860809d11db3ffc2a6464f8e6a14842d7864f11d9243e14a8735000605ac22380ed0dca14842d782d10ed2242e318865911db14845a1844d111b4ee42a6473f852a000c0b5844701da1b9455190690a4211349dd854c8b5f028c21c91270a9a0b4442287691e8e208431885ae81db15143c48735025614cc39f890b01da23b407782d9111a26745d348eda10a1cd42a0812b0a662b64564822f11d9242e2a287890e6a2d14446d09b096a436239fc5210a8a1e2439a80a30872449c2a682d1108a1d9441092650c624eaa223c29521ba148422382950e6a05ac001889f0a4214cc095873510721cfc0768ac9132e0b647fc48398c9221ca076c7350a8204ac29980ed04d51cfe299812b0a821cd404f8545224e028c21c82d90a9a242c4228851241620843d484af096a12fc1118519019e0edc1de8065252e408455985e525d1111e14a90dd052a1cd40b58003088e227c5524447800605ac4aa853302560a542a08735013e1514077920b224212d437586ef168a146483583bd165e160422e862306ae4b8c1fe4295800605ac14a84470e7e40fc0b5883909161484487885109ce04ac299848105562f6c0a1808f012e0264446490f9e06484c5de488d90021ea48b48adb1222088c226802101a203d4a0d483996b21484226854d109621d44ac895b107225ac5a348398a4211342a68533044e2c82223c73f178a2d6c22685210a9a2144400940305b2111c56e473f8e7e22342a28785207e243c24584e7187a1c9c29088391596484c4298acf16ea447c7f048398a422e9441c8ac2921f122c8978521121e3c0c7f6884b154623bc4798875089a25ae1dd8533090209ac04b80990042089c513837701624a42487cb4b14861134809488d888e2232440c88110a12236290888d121e2b2c7818bbb0a99243e98786bb1fad22365ab8aa5107311343efd06120251cfe39f903f0a4225aa39fc44723dd18fe1b5926c852b0a5407b84470dd20a9482944479072111a14ac29502d604ac2998003111a1cfc4d5848b0fbe18fc781891715a2125c16c899a8c7f21444009171280614cc095863f07760b6448747df968e0eec31f87de935726b44d58bb327fa0eec229863f26f2188c2cd864d0d3d1cfe2908a37204e122c39f502789ce14842998aa701de028c21c906b0a9a2cc4422885108ba17a47a388210f5245241b483b300ca471251bcb5b15ba0b64893488d82d604ac299800322fe28dc245888d20070b743938acb122e125429c8c63a80a22aa61ec4c9204d223689783bb0c7e223251bd17f025614cc61e8c631596265e78189171332265c5d384cf146d30f6095853308f64c3c61e86bb1fae400a8bfc52123de25ae24591cb080a1484299896b108a214483087a904d6023c8bf51ef8a4247bc1729126a3df2a948e5c2dd224d4726947803d06ca169438f4fc385ba3f0a8d4c4391451127e0a6814f09f2127a565c2dd1ff10a560b585450f062b2c14a512788721534514884495970a94299907704d608ec365809911ff062c128482b8d2e1a2c1fe429582d615143c1812b0a6620ac289873909160a543ef88ff121e03bc16c899b133b1324565499b825614cc4cd899d17524dcc5bc84cf159714d4a01490f825614cc488890f1596114c32293790556402c311825b0b523c6247fc2dd11fe41be83089458fee500a47fc2dd11fe13244a248ff85ba04ac299890111fe) (q (ReplayFast.packedGroup 6 0x952223c6351a5d0a5609182d50299052616e849e81c303840b580ed184e3c0c0a492e516623e6c5a7414995be3e6c57240e180c221147a38149052a0384372816b22de111c2e680f7054a22342738c0f054a03dc37283bb0a66196418493ed0cee0a1c39887330332045c2c08073007200f420086cb0b2e1c7a2e6c061108a3d1c0a48295024603842e6916f02d6211c7e788f1154519de0588f268b9b1b943248f3f0ed61d9c04e82d10299111e477814b81ee1ba40a540e1908a3d1c14a814902d621443d488471f9e0184076890b01c203dc37482a5111a2cc4224844711e22d62223c88d16620eec229864d084202745d98a52852b03b40b58061029219dc14a8ae90dca2124408844701ee0a942e6888d15bd111e33b816b00c203b42238659270a2b7a2e6c2a50cb220a49f64447899e1484076816b0a6601840a48677052a2ba422686e509ce212440888451e8e14fc5438659088e143c4148105146a131403585cd208920a628b850f0cb21134372816b122a2464273853f0a6620a479284c501e203d4849802090531ccc26786e506d20dd4414871f0b8a21ea414c9151232402a223c0ef0a7e1da41689105023a111a14ac3bb1e7e215414a467781da05ac5768149108e3f3c422806120c22a1c33b8828911b3c849c2820d041e0a1a43dd38d146920a657482a50dd2139c2a287850a424f6c44a871c8cef0eec229864d1862108414acadf013a112460b414982d621443d488451e8e018407680030a8a2bac8b78aa502921bc432c8309270a1d9c5288b2f08921e248fa809d17650526076800315d6242c5ad406181da20a40308439089211340a482950cee1fb616a81230dff148436746778872243c7cd8f03160d0a5603088290872112422681490dfe214440080ed00c210e44cb88291246249443b80ed00c210e40b58676829305ac0768ae3164e2d0c7cd85e921223f8c2738f4722de2a741529189161901860a48061052a0b542a784971f9a179e7a38944852b052437f806082970a94925406182920184446816b10520a540a58845255a30f20a5c1230dca3d1c3f7916f02962a7407482a506120a0c11a872d05650a560b582d105be2a74152848b0a422cfc95688471f9e25044a18acb0df22d0a0f2d02d1fb1052648f814901da01840b58ff915c50526076806102d62b8c414888d0dca139c2a2853305a20b6454680f7054a122c14385211472065c2a6822910a2212c3d4887503ca05243b591ea83cb28e411482a501ee248c49285331e5e01940388ac482932bbc234806b01a23354047829480c3052403082d51e9101867a4891f0a6603b4414888d02921b9442288ed10a21ea41688fc30c621da4423848b00c2132428b85130a1e1dac2ed88211e8e028c2a084e70a4207942f380f7054a492c6078d21161e40b4365871e8bcf0b644758a9311ce08bc1558b0f019e019488c41e58ed60b44273853303ca03dc5808f2283cb0b6405184e715122a4c564822f055603a47d740618a2e144c287876b05b20b44372854109ce24a44938a8f162603dc1528287045e3c8c2e0806103ca40b41bd808f0bce0d5c88e840082933d2448f8829111a0b4443d82df0246028c37284e702d603b429988451e8e3f0c47681490c621dac07484970ed2321c28785130a2e3c8c58583710fda0a949258b0f205a1c7c1ab859f022e0e641fc4b0b85a20b7c0b580ed0fda2c06372854109ce0a94143811700aa17041bd487b82d603b443d92ad15ca3e6c6138ade90f703b40b589151232028c414888d0dca139c2998845108e3d1c4108a2922e63f0c47685db1f9e0b44318876b0ed22ba428785130a2e14845858f9b15ca13245878ba91e460da443d80ef150e0a945804ba9820a040c88c4b0f8bce17848164b0b8dca139c56f8ac901d203bc7918a87054a0a1c0cc819706f522360b580ed111a255458592ad161e3bf45d48f9b184e2dc277ec1230e5e432c2a74c3d967e3e6c6138b26961f2c1c7cd8c2715dd2c2e076816b111a2554422885110022c2ca018b0d92162d1a585c851100203b40b5888d0cef2554586429596162bbc8e485cd052a19da24fcfe91e8e127a586c0ed02d6500c571495592aa0b8c16a8b4692ab2b8c16e8b0e911b05ac4148955255a2c3444682e305aa122c5a74b0d92aa4ab40b5882901da22342458b1705ba2b924acc14f029a125c9a14955814605ac4148845108e21447a38a291f9e1ea41688955024645bc4b182d502922a9c07486e9054a1484143819714a6256437c8b5892b3256477e8bb3166125564228a2905a221443d4884910223d1c051882909ce05ac076853312aa03dc37482a524960a0c1438c3d21921c742e28117049a019402a833327ee032c5fa8497011e42e47aa8071161930f6076882902d621145148955054a1ba416880f7050e492c42887a9014615143c28197187a3bf45864fc390423d1c9da4c3d908a28a40518c3c9dfb139c299845d1802045c032807101963cb48e34c3d90a21ea460b91b5183308a48f34c1790a21ea45d98a34961b457456f4955a3261f7457645358a9a153c274853491db028c7a3882114520b443b3863122d520a6586812302d6000c414843911d920a6586812302d6000c41488ed968a0b54290884d063208a453748299e922c34476816b0006151429982d50a42) (ReplayFast.packedGroup 6 0x91c24f40df81be05b409d40df8eb205b427081131426150406f875706ba05ec01f8c2d20e90d762a0816d0eb24aa42968a1301be1d5c03f908321021384089875d01ea42cc87f8771229242ec22a8205027e0d7428a84251446300c23280992625300e0b684e1022603d49218c2100824b52511d0ed04b2200e0e78575048d11562a0816d0eb24aa42968a1301be1d5c03f908309c2044c079875d01ea43fc3b891492176300c40185f3260e11545114c038132114493f8a23816a0852401c16d2176420c3ac84e121fe044c07a8a1301be1dd4296908101e61504954875700fe044414580e90ee245244018465016a490c61080411f89200e296854508aa43c43158803144617d660185f49007200c6d689be9007200c0ce856f048e36926d6ca5120f629026d2c803033a158c2b78d898da209626afc5271dc1288e6fc8e451cf5204e16a82d91445037e0b6875909c242cc8d090ff210614b48408a130ee2452485d813f0a2e1da406f9255008200fc04c8d5f0762204a6afd0ed0b6a09649ac85ec81bf05b43ac852d027e145c09484e1022603d48418a130ee245242a08bbd1d42037c35d825902f630b488040dfa10605b4270811301ea14b409f8bbd022236946af8dad1b5e328c06a824f004e037c6c487b1037a1f1c76d4bf38a822fca3acc52d02da04fc094816d02761d6403890e30135221e07a888698070244745475982da04ec0b68a1309c200e4916807301ea015c02a854118061d642624e4583b2391282fc3e9073e487c1b04fa38ac63e8a819d38722351d663ad875904313f165098541239241d43ae91c49d434e9c750907486bb13840b68a130a8231846458fc50eba4714819811320ea0d747ec50338a5a13849e48c6102da40cc85d4fc58a5a417c36484e102da322c9e48c6121763f14819d03327353f160b684e10a82468408987691f8a472607880f502da41d496a817d0421471e1cc805706f541d6296816d01ea413c83a51c582fa05fc10a51bd87de18aa827c0f1209d3f9e2a08755267d181e303841307890bf617e8fe69f0b17bc2f686e91f093c168de8f051d76197c75e51bd9d7e3b1c3358ecc8d5b46f491786ad1c8546f66fa8e0b03aa37ca7c1c0f7054e41fc82d9299095e3e0a8dcce9b1c22068471e51b589ca044408a813b027e01c451cc4bd147146ce94c8f6504a1469e0058246a32f3b5c37e8ecaa32706e40d68deaa31b38cc0d08e06912b22542cc8c388fc310ec7e1423985321f8411c4105821a0414262505581ee0a0a628c52b18a10a86150816b20a9462e175816306693d067a0889aa3130a9c0b58334a2ab058c0929155027d4616267843d26c23ca493447f38e5e048c17187f2a2ff469c18c517182da013a8b5c6e50eda43628b4c8850b012f960b484e10229156629681650ab12196432873117c9454e0769094a2931db45095143861a440a85dc4e12175450607990018556400289ac003009d40963fb9025109a3fa424a9134a27b0bf4881500d860e4032897c2f52205449e07a806f1e5544867688e11223f076472b511da3ae1da288cc4531e3244c432291178c46160287cc6cb0b2e1c6a41ec33f1079432e6e091411b6942ae17481cea1271b943b3487d85823e32362c47d1f0e21f43625087896209dc843509183b6368a843c723033a017c2625031874240c282ed2eb030d414e59584351681412e008800900e5411601a8f2e9b0300cc01b8d809acb359401980371ae535966b280351c091ad635786b504b13b760289103016908e635582389db7162c0c34dd39db6374c2a98edca063166c2f8502789ca3e24010806f0759408e17a9234a0271934352412d825a055a806c0ff016604940af417182e24a827f5c115236604427ecd21f23e64d227d7c30722053d160b592609e5f038c47283529e4b035406f4e27834606d47134efd9dfa22242354f2199be0e2475c4f17803a003c04d400d8036003404d4efd89c6137c2354ee9806e201c30e834e9cff0f042124da7877210ac30c92230a99228693b80cc8e7f1cfc4504d2f82ce03cc3b786e52061348617a833899d733ac73f86651cf133ae33486671dd1333e0798167246d30f609180ef05be054260bc5850b620e2c33585d4976716243a58ba9869e2d6640387ce961f16548cb4b0d9b1a2c2e0e88da28f5710e448f47518f561d42583d35f039d2c0609887351e2e40a2565c60d039d2b262a18125013d2b165468feb1ec12a36268854e881b20847f4840c94a7318426d816b0a62487c1539299027e0d7408a8a398a2e049c82745558a5a15524cbc4e70e3922866c48d8b038236420adc12502b51eae3d58ccf03ba34223d5c1e303be33da3a8ce0b19d6333a39fc73f036e06cc6dc473f9b5a06ec6d345398b8246f2279c8211e8e4c22250c44f1141124e28f84430a9910264378879104240642a6854f09d2124c204440d881e1034250913689e313c429c88a511521eac7d884f302a113c627c84f11e8a054229ac16522a5129621c8fc3108a1cfc29a4411829e053425184a509ee13e4208905d0ea12566422895892e714b40b7855892470594780490f8e6a1d82477c0250b0a0f44476c389069d239e8608b2b08962d4244ac2ad253d223616d90791f6521ee169831690ab18d46f0482989be1db42ac45cd845e42ac909449f92e6)))) (q (q (ReplayFast.packedGroup 6 0x257c2208c0113190be63b782f9066946ce1578fcb13160aa42bd801f25ca26448f78247236630e28f7cfcb13164b948f3d0431321478e374854301fe4b0a450c8a10a9147663fa87d8a3af3da480e45878b0e0e247c3436187d20d820a0c533028142e6280842496af2d5c85c4495922e125488651cb995a06a46f550a5845e0b6c7dc90a4a39314641ef9132a36f14541fc51b582c2435a150c23105413f8e2988e228e9f1d3c7f1497389c21df44b94411887610427dccfe9104218d421d8fb888230b742084151894605428b2c0f31e652536946853a882318d44a680a30821451626686c1247d3dbe14d828089df1b6c8d180ef09dd14e67b7853886730ba419c4d9d8a0618424accd9d0376361a31fc0a30c7e46a44ac513f8dce17743904d2184623482476c02b11d918f631e8610a26f0bcc1435129a32632d260cc6e5212647643b14a2994521e8460c51138a5e4a4a888c231247144062cc86d10be315bc2f846798b2e19e43134257a7161cec35b8256a1ff16241c28665069e4f1c2e850e18b36456a750c5b1035e3a82029c053246236347a78dc2a1a3131413c93aea17716c485d4f358b5a175479a8858a17f16c40d890bb8baa4a8c7a550b580823e2c899509182ee01ec024878a9e5f11f42c680d50c3e3cba6d8c83f0c75368e8ce929e8d8b1a743c440e58362039230ec03900fa48b40fe9091270a026a072c5b1071200ac2c68bb30e96187495240538c2648c46c68dad007e368c0ea8da9265e3d946e38dcd1ac2014c6da82491b6203546da803508fa16346e7832b0d8a3e1c072880a8d8b0e146e2855f8d3a08ca029cdcd08fa1bf42af837d0712014c652455f806a16347c386c5101a186c2af8a7790c21742029cdcd0dfa01cc029805520024c3c6cc81af14ed3e1e01a8f86a1670fc401a847d11c942460fc8edca0f706942d8804d254d41e6987928ea0eb16c4750c04d1d4136b66d68ce8a0c748c46e44b0f961e216a7f9c5b11d413ea601e91be9f03368c0eb8d8c9e8b1a3c3154f359eda1d2a795c6950c553b8665b8dad0c561a4c6e74dada122372265bc985193336a467481d31b4532562ba862c930b2614586cb0d1b51239647280e6930b49e443dcda91b9207546d1474384523fca1acc0af025d013e0278359172d013e3a18b9d0dee0c440b6853b009e4a34506812522251d0e4c38985226a28340b08fd886b313343608359173a3c0c42388491f9e210c77f93d9160a2b0489e913514190d660b6804f141a13841a68c95160a0a2c3a18b9d06b228347d4829d15811d0e14585250e5a3c0c7fb884705a63f3c5608741053e1b045d0435985160d648268ac086b31cb4292887b0ff23f3c3a087430d8214b40b28ba11e6a0d623a7c2dd0e9d0d8695b8360960305b485d494d8f8222ac3de882701464592411c8230f72253256ec4e3227d1c7637484e721923e0438e4adb85ba36b256cc2dd12164342569c1230f7d219626d811687af025430f83d686370ee477040cf8f52200418d80cf05160194795471989ce1b943b588650e3113d6268843109ea4a5c4108827108a229c2a484eb225113d626886d709ea13a49074acfa42e0c6a563c28f10f52af62a1914f27212ac62668aa38d821b5c8314a9385b20b7c5744a53a26e32da51bc6e5228928c68888a36939f1b3464c494589ce0aac08b4909844242fa483d2250bdd215e450854c8f4f03cc79981f9220518260b09140827b04f451844f19602056a0f3c1e7108d0f1630483c4827b13c4569813d069a2a4a278c4f1154608a409e8a930a421e9c428880106320c74168829315b2440c4e782dd15b61cd437287690b5e196456347a78a423c0c2498853159e2af47cd8ab0827b13c4551813d05ae0b5456d9143139d04f609e81610f4d20a67fc854a8f4f273c091813d09e22a8c0b686ff15a504f62788aa30f4e2b6442b8ad30a5a20a456d82d7027a273c4858944827b215c09e8ad290af1e9c56c848b159e1494264854b108a3d1c2788aa3200203a40798fcd139d1e9e278872d0dee14ec5698fbb0d761b0483a453b9426037c3c0413d82ca14b409284f1154603cc79991032176138404e82d1084e325409e81130516023c032831701961e9c3ff44f182d613c455e862b0c3e3722278c907121213c442b853b15a5215e7cd853d14a514ee29984f11c46273c7cd8ab11e8a2a4c4838909099e11242a7884512162b6c2a08a5289e32b3c89789cf0a6605ac83c8ad90d82133456e8ad32176438c2288ab1158e0dac05180df236e2b6c29d816b21022a4c9a682e3114a13c442180e910ae0a2c94a4add959e41e456c84cd0d8214cc0b589071212245c424884310220a9c8da8ab11462112456e507982d6241c48492992002026407a918ea0eb4c3c567507189c60eca6dbc5331b6e10025f2c0f317c93f6e37290b510513f160c0817d04fd23b62c488ec9f0712e425684c1096648941cd85ee9e6705847994ea183264a8c2e94e8b80060242722c8650d3d37e618680b30ed2144c28b84250982057a6d7c5250d8241c26d6c72720f244a26d2c0f1200130b6643895a81173d34302808b039d300e2e590e0949f05ac7c14a23851e3f6a3aec2d905aa2a523acc0ef20f51196092815881bf037c50987750ee208ca06fca130ee21dd406f8455844608841138a4e86bb) (ReplayFast.packedGroup 6 0x14b406f840d024a30ea219c16509c21ef2206c0df093a12640a68169081a233c4d389a91ec222a47d88962881b037c24c814d02d210344b889ad11a20dac219874d0c6a229c41380a3081d103606f849902d21cbc46088d31ec218d445288a71022209c43a840c8e5f126424e80df029a4dc40b4872f02d2007400b80b50b9205b40518d2a8e5f25d47b088a71152209c7d88b01084e45b224ec4990e5e037c2968169029a0abc2bb857b09221cec564845f11b2260c24e88d091b314b42bd82af0aee1cec56491711186234c86988c691ab088c56c47bd81e62af222fc45f16011cbe397896d029a25c439683411f761aec360935712c91cbe39791850f7920de1a0935712011ef6397814d106e309c4238fcf0e5a14843de483782d2053424c872f086220dc1578577003a073c0b48431099e05342a7884910a2204440088f911fe087446c831927d60b4c48690ad11a923fe325801d002e085c8a180b491f30b44a0148d98d3a1a4c4624837855e1e0c2bb801d039e14cc1a084751906395c7618c3b1b9e04dc9fa8d0f0d2a074c735482d9cae39ac0ea8ed08f7b1d0435d834113061b049ab897a8e5f05344d1816909321ef40a689a30e5e232c16a838311bd1cbe4d1872f05ae3ebc482828f062d1ef63fd8811215a237a397d1431349179e645899289331cbc0a6895702d2179c4a784390f7a256c24c88451fd244ac411c2d122051ef68a1872e8bcf037c2f3872f91b205344ab8169117a028c397894f01be4fec4ad472f88ea0d0c21c8f4909320b8c16f884912b623cc4088bf3215a139449e45e7855e15dc2bd897689ab135c645449986824ab4630894689231354645440d8876134c2e4836b16ad0ad6264882c82cf05a42bb85710cba18d432d84671ddd0576372876f246505360a682ad055e007c2bd815d04ba091c007856911fd05360ae82b5029a05a41a0894f0872059c45e80f3185a1cbc37082e118c2251c2648c048547139c00780170e1e17a4039811882cf253c21c82df1e91057627382b5029a0abc0b484750686007400b815d129e23cc07b8bf317ea478c6169301117a02d439792fb0922038449f415d855a139c007801702ba1de42068167093203dc1518073022d12662b8801711aa067424c416782ce348224cc2b5120a05a4007801f003a005c05a88b309320b8c52189108933028c21c8d431a6e46a40d681a727e110360ae8779055a0ad40b4800f003e007400b82d105de241421c840d098603cc7f788b30c7e23e2206c15d05de0ad448282d102d2003c00f801d002e321c488872f081a01cc600845d11f61264248c51f077210e429b81230146208c9868491106d103621c82ad09ce003c00f801d002e04640b388b30c7e23e42f48c2082bb0ad40ae87bd1209057615684e702d2003c00f801d002e179c3de813d11aa10ec116898b116634bc0b380f322ea05744888065013a18d420693f093173d2425282e30c6224443b790928f7b003c2b48bf503160cca2f3c2d102d2003c00f801d002e0bbc09e843b1e92126617a88b2856b05340b48fcb055e179c29e8bf511e6028c61e87bd104e1ee4091872d056a24fc1dc842f0a4e126215ac72d0a7a2fd447980a3187a24944a9843b056a037c4ad45e7931222f215ac7c111561ef4413863505c626ac207414d8c120ad409182d502d2028c2f3814c9313137c2a184750a5a04942ac876d187525de39d852d15910ad60b482b511961fc44678017003a003c00f853d17ea22cc1698311055e15dc2b88b0101be109c469865b061e18d46e947f18eee284a15ac1690c120ad23a6c2d70e990ad639685210fe225dc16a81231ffa0ad40778593122125de3f8800f003e007400b87ab11a621147f490cd0b2622ca3f8cc8701d20d0c23a84e717e6003c00f801d002e0ad445982d30f5621444008317051a22c215ac5210e5a0b540918fcd15a61ee43f88fcf213a0ad24afc0f3190d250e2308c00893314dc41b84992711249626f8777208d1d3639786350e9923f609191da918b0d041a2853307f10a06372876b202d027e29e852d0256027a0b4c281131605b40b442f982560c3a0b4c281131614b44a188fd02d2231417c8991211e420449249438502420c4c5416985f20a044c584e10a7a05a407992c3128623f43748abc92870be4140898b02d21384079853d04ba45049c8486d92ce1b0444184659f9e3bfa17cc28101be262a140c2f9131e0d0463089890502250c3609135118a058488182d108ca38b44c844658502250c89a88c5060a119449288fd0e5a1b6c147886c85f30d0463089890502250c23a834309ce0be44c88541190e2fcc07988fd118a0b648ed8f03023a13e40918847124a3f3c39a809f0a66508c4bb42f98502250c17c88fd0b27164c5fa42f9868231844c484c90502250c16d9240850305ac140812b027604fc2998f1685cf05bc808428185020b9c178c01f0af60bae12383410af60a9c630849e85cf420c4c5892523ce148417891d111890a0624589891f96262c15482f9124a3efc4c882eb118a3fb447e82e7050203b48fe42eb85f22494154800f0aee15a417581632316056c198877903de062c3138441a0c6363217cc48b13123f2c4c5851d09920aa423a82af0e5a46cc462854305e2058c09288fd05f2264461d86e105c214cc9078977084e)) (q (ReplayFast.packedGroup 6 0x369a17ec2810a8a05a421c83110f56211c42588191f9e21d4412898102ce1b949cc902882cf26043c28167130d0a0689781690a4210e42a6884710320a0418d893e850305a4067912f0502148421c84c70a9a211417e884710323fa418d8400881f138c1d84401930e3ecc47d42818a8624643d588451fd20a045fa88ea85033ecc140893886d70d0463043398ae2005c8f2819c8547147c5e8426190de1d12074c2a104c203a40768261081e03a424c816911a60a8c467863502d605a421c8545119e10241a08345117a08bc2998c610cea19cc46385c50c264ab4462840110a211a404787a918523082151c00f003e007400b82a3207e22ca151c7591182133c370816b06d503a6207816908720984007801f003a005c07480a3207e22cc22388c1099e129c46785210a9221147f490dd11a60a8c7d983391179129e2678d63108a20847f484a70932234a253c6e10bcd111e0b480e90146103c00f800f002e00741308439207e22cc2bb85710eb2233c458819d045a1264469865b0c6a10246d08675035e42946de82ad11790dae45e82db20ad0ce6118877906710a8e14582ad117a22c416d8229159d03a600b801d081e02d40b4826117c62fd40748499054624445f18bf508723d2469884a505ba18d4479877902790a8e0748017003a103c05a8be317ea05a421c8571033a34747a482e505b2097c4ad82ad1a4503a600b801d081e02d45f183411a4e139c00780e9190e4b0c223875905462304695838900e63272074c017003a103c05a8be317ea007c00788b304c203a424c8017003a02d45f081690a6e234c37084470eb223041b584cf094e20d44138845252e13a4429444791a605a42bb8571119e196c223440f9e1209860b480cf04c224c4207891d0872247c42284e30af615c400f801d002e135449c895f181e02d445c824711d6067405191a900c22fb41318d1c89ab20847a3916d1f72208c45c440f819e24c40b4840f108a309a207c36b0872208426a840f252e18d439784e9127224643c8874c89ab3fa441084e7013a028c45c895f23c6333c49c88eb09aa2462130c0cf02d21d6448e87bd123205a406784390682007400b82ad225e31840b580b5117224a497d80a30c7e14745fa8d2320d6098447547bd8a661d6448e84cf0872122c494851d09ce1e4445c895f22062b248f1893905a21c9491088ea8f231eac42280a320d605240748c8712711d6622e8c008e9b257c45c472f8c6218d40ae89388bcf18d452944d585b63be2263c6e50ed6451a24cc7350a820d1423a812b0fd111c642383b919510a86067893502d20d0423888d1014612644d1843918c2266495688451e8e3f0c8d482a1121a0b948d189ad05da255a150c631285626b431a82dd134e0a844ab4499819e0d3449a4471819e24d42388f9f134511c6067893508e246d44d64471819e24d4700895701e6150c3a38471121a4e4416d84c7248111c6067913d126910ce2908c14881b1b044c942eb816a028c698414d8d822652067c0cf029a0bac178c2ef149d0a562bd801f05290bae15782f0852b410c1754237886e13441a0800f08ea007c1a1801d002e318446392ad1092212c421881110ea43144598c03215a18d4460843311a5055e2bb85690c4d033e26a8157081a12640b48237019e028c14a87c111563d842f384711349179e05182950f8222ac7b0816d21c6024406f804e819f08dc0678157081a05342f3872f229e438c46188cf0aee15ec2b484910da2189446386c11bc51cbe20685e709ba033c0ab814d06820d0c0b2872f0aa64e9c1d5472f9e36230c46785770af615a424886d10c4a319446345e7846e13547d788ca846f033c0ab849902d208dc05182951e8e1fdc8248ac7027908de26a840d029a003c00f801d002e08dc4598759120908de26a80cf02ae103424c83410db60a3c2f388cf13420594871898114ba149c11b89948bcf053424c840d02ae1354169828f0db605a4852930b0ff6210c39787590e9a259c26385e68eb3137424e472f9196037c46944d582ae033c206872d06823eb47dd88470d761b047e7872f11e22652067c157081a12640b48475068613543ac84e517e6134421c854f158a2144471822310020e0c06782d511a51d6626a8157081a126423a834309ca4a345f988df134a0a4c11492f289ab055c2068499029a1354272928d120a1eec46f8229093a1d64465449d8a8603cc881830d272108de24e82368e9b1b6c1a08ac70ff6210c9ec89670d761cbc4c944d582ae12640b484d109aa10e42a788471f9e1cb429082370e821aec41b472f89ae123226acac70ffe406421c8a8c893b224c4b3443389ca2fca0abc14d093210cc0b4840d09aa26644d1851d0992238411484390a92214421c80cf0f222342067c12501e6440c0b0815705a20274067446f85a623f2219c14d02d21264206928d01be269c4d6843308222342206c40d029a12740b487890e5e1d34237857b0ad210340a6849d0f121cbc36893710f7a308c62389928f7b05a40a6849d081a1e24397874d086e2e944cd474d92de269c4d089950862119695686c108ca211a397c16906821cbc4b789a1086214848bb88471f9e401c35d93568e5f05340b4872f08df268c4b8843708de45da397c14d26e20d04298872d091e1aec7658fbb1845103629e82af08ea) (q (ReplayFast.packedGroup 6 0x18f65958b2f0006279231ac445089a2d82309c04f1741179e1498aa2857f154c235401b8022006c00e807d1ea90af615f82bc8a9f153c29088e88b2714b490a435187120d42294c2dd2049146e261908689eb00ac5d944e98b2a3ba2140c52705011356399863c898f1b9444a42b58a3e0ad21e9c01d07a50d2e2ca834a894f17fc33c44a5854e2f6a251c76d1fb512762c88f86811b0234a0844919896005a223d1c50e911046113881e8813149c84644018ef22c821e9c01b239d0db629490f086a70b743ee434b806e0d4a19ec6e70b764a7a19cc22f0f7e0c6424b88148637048c290920c8333066414342eb8a6614c47b842e789c2139c3c442a180820d9c1fa9257237d01162978044852b0a541508df703563852150c1a5033e39ca14ace3f1c4206dc6f64281885e0c6a0bcc37d06f505a64f586c113e1059e78684c32051033e1868659016628c46fc87532239029621b8166802f005c05280a7801e007404d9298814b033c04fc16b2129005e06780a7028e029437b81690af600742b4801702f20a044a7809f09221cd436889470d82024405a893f0146357422f8780850305e406780a7014a0a04048897d0932427c4d24281814e45c4052417982f2029c89a80a482f3029405386f70a8a033c0a38169003a005c2908003016a3eb40518439108e34c440c87830636126449f40cf82f205ac06780a5014e0a040bc8295054223ac49c82e70efa24bc71682d104620a6c19842e7852a15dc06789390502029437b81690ae224c43bf865b0c6a124437b857b0ad224a436886c11bcd0a8649c83450aee15ec23a9219125e14f439d811b023a14b428c4295814a05e437b829482f3033c48c80a7014a05a40bc9135125d05e648c84e10a8a02440b680df124224e40bc841112610a060678281142624ba140c0a5014e000c053814702d2007400b82ea82b311d461d40a7814e056481a8161014d05660538159019e24bc06f8571014a1bdc079854309c24b0c2bd904d0de90566053912f02b10986126848e82b3033c0538f09123202942688169068203cc0928c6122060584799892905a2027428e8261123a498c27a88491272210c0ac879711d5098605384e502c2029437b914f093908de393941481d30a7479b40d78d822592053c169014e232c0748439019e22e413088d30e6a007c0078017003a08dc45980a509a214842a488491086035c5dd88bc81af1b6c1a0828f27b2259c35d80d684c3033c45c80a5014e03a400f800f002e007411b88b304c20ba49a54261917a0b6c46584d1248108de06788b9014a41dc37b83410af615a463086d081d305a405380a5119e232c11b88b081af4d5c46340a78922029c45e80a5019e22e446386c10a4a15ec37b85690da2027c392873511a61b5c06b896711063f3c3a040d7801e007c00e8017051e41dc45940a7819e0b9c45c40a5814e0a0406788b9014a05a415085770fe2035c2b8865b11a6233c31a88cf0aee15a4313861b1d99029e05380e90672098406b895a86731d1c05380a505020a840b48577003a15c400b826106721ddc4a9865b0c6a02d4051843b1aad0ce6130833d02d2029c05180170502007405a80a505420d0419c8925128624f45f58d52867b124405243398e8e05a42bb857112a6196c31a8d5a84c30a847e580a481d3029c15080a5019e3f2c48c40a78542029429e8bf5054202940678169001e007c00e8017014e23ac3f8916701ae104448840d7814a45ac15040a7814a0a8406780a7229224e416c853d08ea3ecc4548fb10a5a30ec08e9104814f0d34052c0e9019e24bc13089a5060603a4067892f054209844d28fbf129e1b9414088cb02d228dc8d7876b0c62268439a8541115a0cf41a284750256126428c897d18d6146c29883b9085a264c885886f10e221e441088191f9e48ec7a183d907a6508c9a080a7014a128c1b68031069613e4394872b08fa1e4c3db80d684c303a414088cb02d20ce420089a108761f841304401854203a4200894f019e24bc3bc82ad23c10ce60748401129e033c4978281054205a400e80170c6218d44d082e9067208c405a8218880303a414082a102d2164c4658a4b12090a0607480cf05023c24497428182ca0a8481a898882cf102481540e981d20a840678169003a005c14080b502ce100422344718dca1dac4874447888e148421c8471123d111e49090dd130d1006290840108721c9c223891f1fc2211c40c831b124210e47a482dd11f6479449f44478aee15a44618f170c5a187c04a8ce2880310e405188c31172437428f88d30e4e0c6c17ec81b1132508a151c67d0cf6344405c8e78819721443d480ca82cf0a8c2a28467002e007405a81690872033c2bb85690c4a0bf40b386e50e6a10046aa8447119e260428f85ae888f10e42238f49094a0b44a0044478c32230a200c4390146230c46788bd20d208bc31884091799059e2b485770c4a15142338017003a02d40b4843902ce1e147768d590146233a151c54508ce005c00e80b502d210e406782fd1f7e100405188c3119e0a8c46944018ad215dc312843918d6355217ec5690aee189449088b91262028c30c8d5485030a8407480cf02d20a0417e892112620a8c4af893885fb15a42bb82810c4a1514233816908720bf46358dd885fb058c17e82810a4205a449f8953012a) (ReplayFast.packedGroup 6 0x101c3a449938ad215ec4c94a6386860d140b349cf85aa1efa366c2ab0d9a273a529c30f13a63ab2527c30927da3f1443149cfa14e273a521cf0b146f218c83449cf8d9a2ffc15589cf128a32cc38d4a319fea124a515c3b522d1221637386e3076a2212511c6e9053e1c7a243c473090e3daa502c17d02fe08424e8cf690c4d26de16d82dd13a126b616b82dd13c126ae1028ea893371b8c957499785b60b744e64993921e0d1490280169323078c674498f888610e455b498da11e2c624c4c6e920a90a0e079830705060a1c11e819706b126060f78e5692f70b4c0ad44518a56114487742ff8de21cd417f876292f335846e1847d1b9925de1ef83ed0a3125c60848dce924716b487f48819fa2245a431c659002e403a42bc1b91be920ce16c80ef0f7d1ff637c90a10fc91fc635185530d411e961e086108ddb1bb4141455999f633940608d108aaf4d14233454f8a2614541644535864e14d22a1c2a50dd2265a0adc15b242514d61978e5c89e3089c42b44018c42445a182cfab27b10bce2ce85a70e3d059e212801681570eec32c915f20d1024e37287688113059c044912f140902260558afd01262e5c04492e5172102ae055840105e6380450242f3860a2e540498b9701122e4490c82f2860b02ac1828401966a260481a8a04860b02245c88305108a245c48f84cf084e2d7c200844d17250c167008a0501262e5c83082f395723dbc055c0ab02d62cd2049c305140a024c59a82f305da2bf2179c305140a024c59a84f1172a30fc3b7897b12f2131c60c82f3157230e435d8089172214848b787b91f9e401a278c089172214841828a0501262cd47d68845108e3d1c7e7916f1572461c37c8b92894705ac6e7430582ce02245c884a3172a13441828afd0e5a45543b98b930c3611342a744a3815634bc59a4305860a059c8178163098613c20b3c0ab166902262518a130eea2cd40b380891409128e0b38a050946218c59a44a389462e54509877702ce25c2251cb9702ce28144bb8ab91f662294421831114261bdc3c0853516be20cc53141678fe22cd494c905b0072026c0948ffa82b708bc44040ab93122e5c4c091431409022618681250a5a059482680891246128c0ad8ab915fa12c425b84c3172a027405585590aae4fa45638fe7084e2e4c3fe8769045e1e945658ee1019902261828735024a150c29681651246059c0ad84b7011126264bb8ab90e4e26224c5c1611b9d26264c08a05144618245ca498781ee0a949594981930e2ae40498980930f024c5cb82dd20c21fdc3a18a628127261c0498ab8930f1fc45c889871726262457e942b0c6219640528b8693131fc45c8898717260b5418d822b14c5261e3f88b91130e44d45ca498792f225ec43b47f193122e4c4c387f11729261e4c48b93130e2e5c049877127d62ae24c4c989172e024c8418ab8931325dc55c82dd20c21fdc3f2409385b2037c5c88093172a1b944c48b93089a08bc7ff8b870636247c57e88451e8e468c04e8303268d262616c8a6304520c6c86e8afc930f420c55c8223051e40524c0cb9712ef26044bb8afc93030d345c88521130228148e88afd23be3f5a4c0c977227a2bf24bbc2d713022e444bb8494930326045f28a0512ee2b624c0c28b054a41f45ca49778452298a4bac2fb053e47f24b8ca050622182429d42fd85fa0a024b7cec51c12078c68345c18a72170437a496da1ce32b24b2c1a51c51258e6738d7903b635aa4afccdf1c2206f4765495b9a1e3b444acc1db1cad250e28282cc927324e470345f18ace17c2486ce6b121a395a49cce4d03a23982492ce5727ba39aa490c343068a107400b463f84823df22efc6470bbe1a9a291c5230c7d244601b859520b9243e326801713951c2629b8708921b074c6874901988630d40e98bde8e571cac480890d03a63422486ce51120307840ea8cf491ff067402a917891fb020498948fb87761912479cacb0a3123ae2b1912291c704ac16546578cae1bbc83448e191c225646cb48e191c236e40d08d9091c306940d78d8a8e63045407891248d5f1cc4357876891b30944892813f00262ef2468c44d0886299a0a2c5630ada0512460c2430d71137e2ab855b09be1e02459d4251f6522c616d92208197032c95642cf8e6a0b3a24ac3190fee1ffc7f4901909291d763ae89d105a62782426c12305aa213418b40ff81fe0c1c8ca40318b1a00c41a748ad915a03040648c9c915b328c05f8d1e8ec71da43438762914f14bc84d489989b2131244ac7271fc1224e2ce85ec90f305f40bf8212904f209c65a487181ee14e4144486f9e521cf2429c00b00e5174e2c285f922c2174a413c8271c6920de34e83ae906b2b0c3154827837a37aa18ac31523012096155871e90471814316481f945629c417289b6903706ac95c435f88e612cc254925906be00f41d948158b661eca138c271260d1fa69e385d48fc312dc25481168fbb3d940a147c18d2218923dec03d24b11ede2c581a50b6217522f7c5970d1a17ba27ac38909e91e5e28884ff02851e46348846a8efb167c7bf476d807211d423c807d15991d6625493768ea7068c3a4474d8a660ffa3a4c5b325921d068dd863a8e5f3af40608d4a8e57399467b81db1c85184e3098b3c8bcf13342f3467985260a3c4d74675889211345b1467388e64d8a31fc4cb20d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4470881d91cae07c476a858f19be151418a837d10463b0c9b680411afa3ae42748ecb158a01e2274d36d00823ae41be81f11daa1a6c23384050bf207bc0f58d511c7a1d4c96484e90f9d208e0ec8e5703de1f6605f8d508bc707ac71e43159da2163c2a283151d864db423580411afa3ae45628042862b0c5475c839780824db218ac7d91da20f2c52a40798cbe4b32021c65d0d361a247658ed507124b32018c0311d7201e42d080432642208a021c0311d720c5402180790b42062a18ac8df1bd101e676880311d72343c7a785e28063343c4118031072e39aa018c823006201e493d8ed080f3208c01880791a1e0c544818ec3074a4c842d393c91dae022423e8d7c9207076c72b81ef11df02ec6a84823904637a220cc67d0831208e68785e31da238440eb8e5703de354405d8f2b1d8500c668780311cd637a41cbc1e110463b42018c07900623cac1a38f45075d00c646f8cdf1a1e01e41be810d0a8a3b442c68031101a21840ed8e5703d638f447783971d9606c42d880b70baa354432f82091da90e5e6878ed107a205ec2ce869b072e062c00791f303e202246be847d1dae119c87681ef0bc239fc80548ef902e337a46fccdf1a1e38440eb8e57119307bc31bc0b71aa110960fa8d5080f301e421286371047168c411890c90db093474646cd870a0d3a31bc0791bd1109668780791cd60f3e0f08ed080f301e431b8fa91d7201e468783cf0c6e1a5476186cd0d1e3b2c33f810d070a02ec21c8d5116ba07bc21288df1cad18de1e780791a1e04342a28ed10c6e3b0c34484630bc6109601d807300ae014421286d78a024f2a324c109027518de2138ed10c6e1a7c05d81fd1aa118de0f193231c210f3e086854508d63b0c5f58d0f021a0f3c33a40799a1e21b403c8ed119be1a5440b40798cba337c0868545018a3b0c34d86891daa01e4202846280f33b2c66f810d119217e42d68585004a0f441c488ef12ba2014406883d107e218431b85d50ba21b5c29081c50d7a240a03bc07900ee192246fc1d71c2121b666f8d0f10da0432464ceb903c63d7c708486d8a8a11ac40bc0c51d851fd62d0915a8fb30e2c1c38ecb21c23ae2366c3cf079a3b447d48eb88c5318a430289248c9326046a845e383c6384218ac3cf07a23b0c1cf8eb8821b284c08642cb9d72337c71e80e51d9509a60ef8e6a834f07c488f410d834e3c2408641a7821a2ecc0958c8323d2192418a81a705f63ab488387d9054a139c8648bf5227e178c7ef41a7859639ac32483150fea139c8f488dd10da0aac74d913f034e28bc53286e10d9a41846be8a73102e149c393811b1f8e11f47f084f7018209a20d3c1a7037e38f497b8cde90db4f445aa47f5844621b2324c16b22210c561658e6b044226ea165c12b18fe320c8f48231062a1924756910711ba03dc3ec89870dd20a9427390c917ea0b2a3ecc86d05ba303a324c65d055e07e40fd81ed03e6354476a8e571c7a01ec2fe85b303921f643fa80a30c750c5611891e9025631fc64188cb119227b450e89bb062a0bec07b86491436261c37482a509ce4324165c2cb216e178c1da464985260a7474d4315843a27344cb828d062911c6324847091bb4f4c5aa82e515411f5e3658f70821b262c0864543a6361742251cf211d9504365f284a31426043460187d714a64efc3748543219203dc1528ead11ba126c0f681f30d1e395c1428ed1049a076470848dd8d762cdc5738b55121622442938fa08faf301437287470cba192c8f58ed50fae39ac11488dd11be21da3ebc2d1043a07e40f681f30632354472b8e3d0fee013403d85fd0b663d1c31c886910ce1e3c3eb819522de0722602c94b129e21da601c9ed140e300c52990c90bd226ec4fd8229087e39ac34d8ec2980723244658876821b04346028c0310da303c56c8229182b46c453e4c0f973a02445e14c05821a27b450e8a1b13ba0b5c631912a821b0434601812327d621b45ff822310652ffe55d809115a921b659b809116a504366e78a1b140e4fac4ee89ed139a0b4c36d828f10da3a6c18b8a15021a1fe45ff8f5094a7294c4f6830f24923ab24e7c123139d300e57f8091163530060eb8d0e97db07dc71e4be597ca2fb25ffcfcf0d7650825f6c23308aa39aa5f5c62b1da12f965d9816f1b9d2ece3158bb31da12f8e0fb91b897c316147f94bdf8ace3d725e8c60d0e752f3697f89e6852326cc14889c497772b943608aea9773014c6e449919b9226446c64bb599fe37fc0f18e949767186c30f8b988e3b06a46f8433d867a1c725d0c567192906663798198972f187c68b42c785ca0b1a11ec23d20812e5665e80b71a752e4e2d98193237618e25c8c0351e5d2e1e37e8e6296bf1b041478f3b27b12d5e2ca8186966b10041fc488b8db60a3c381c88b0e050c6e16a831a86c301041b04abd8ed62af229ac5351b812c862d9863a8c0f14343034b0f92423b9a57ec7391769261e37489868037002400d43518b120d42569c6f1226d2b3e33292ec8a3712dc28d49938362305a460c343132500c61e880308efb1cdc460476f8cf61df2263c76f098d0f4e00883d2808b136c0224acd87764462151c67f05452b262929144958b00cc5874ac383623cd255ec9211c892ae601e905e954712f482746078a02181a546c58b20f529c67c483b293970ed44e58bb88e93) (ReplayFast.packedGroup 6 0x343c1f783f507ee3b0c75c834b19be3e0c86d817325ea46e430e821b1aa20c8c203855b02e90d2e2ca80370346012c1c38ba925790c7e086812f0d1e099e302901c84cb1a3c63f8c83016e02ec66f8ec31b9e0e9c2f79317273e042c08185b7065242da0c2c5970d1e31fc64181f50b7635440f58e5703ae343c1f78ec3017e337c7c192f901ee3e120baca6d089a29aa0b9c2330c3a0c7c10d412f9daa043400283c71da217e41d281731cae05dc0ed81d91a1e384401f932f1eca05ec61793211d963b5c7a785630b0616b475c833f02ea04bc0ca8e3c825f3b4476a8ecb0cbe01540fa8073033a35440f99385053a432407b8e9b025e465c8618bb082eb3ae419f8ed11daa3b2c32f8ed702ea38f40c2804d0c3a35420bac05500e60674864935721862a020b9ced10bf20f1c0b99323264207ac7a78ecb0b06169c71e8eb90b5a07bc76b8175067e35440268185032b06bc74d82490b7235f20c2c1750cbe16b42fc92bd1fe61f3c35e883a82e73b442fc8e110b1e078c68781ef03d6354471e81731d96197c0d284e90bae3ae20b9ce1103c6343c63f8c8303d638f42d981ef1aa201340f68ead0b1e17e41e38c7d1902178c0c291b9088e043c0838ec3244a1984203863b10d2219c3c78809032a0994133826302e63ae483c8715206105ce0b9833f06960d3c41d84cb0d7e0dfc39492c68bc7163c2fc85d71d7213a41f486611d85175e01b905c874b3b5476885f9000a0f1c66f85d70bc6395c0bb81db1a1e4cbc76585850b5a3d3c75c8f21074a00ac41e81c51eca3a6c76b82490d563a322f1ccdf1da217e40868005078e07ac71e86291d96161432f81b1074a13a468785e30c6d18a6086932f1192343a2ebccdf1c22175c3148e3c89d30fa40f784e91d8518a676a81a31da2076472b80290b1e178c82e8d508bc707bc08645d79da238440ec81351cad0e9666f83a51d7116e6746858787e21aac90044478d364e7c1569316826b07ac086c10d0b0e49ec09a41938b62175442c885b1eda201c0c98001069d04d609a85d71d86161c73580051c22111c76586711bd22494101820907ea38f46a88eb9070a2a32223c587094e04d62eb8ec30b0e0434002892124f63b5473583c718fe320c7088de9124a0fd475c80370b2a04d476581b7070a0d3c9e392ce826b0fdc1f28f59057a18140bf808100720fd42cb84470432014409a8f8d20a21cdc2dc901d159a3b72223c59702fe015497c820100723d6409a84468baf04342eb927b0b0d175e2c3800507de37a22c3ce6b1da2161c2f18ec31cd6175c4168209018235422ebc5d70bc61aa47618e6b1da23b2c3368075021a3b5449085f9105a02043148e3d03561d246a88753040a042419b84548ea73a6c01d817b00a208140108ead04be03ec09e4629924200ec0bd80550042062c2b180fb0339178e76885d71cd601d408680050b0e3b4476585851cd619b401d83c718fe320c1f683e91d72178c4168081040608243058e3d1aa2081c0e781ab103641d409587cf2392201c39b82c30c52093c76b867587e235f2314cead1c7a3a34131817b1d3609fc8cb813d0b4e243a2f1c6a11cd611540b590588baf01d4991810c88330144039410d9cd6337c0868419000a0fbc2c6c0c31a1d04367358ed1021a161e0f08d0e821b3b440868cdf1cd620b420c8cdf000a0fa42c38ed5041202f46a845879d72163466f8005078e4cbc76581c3074b3c8447693c700f1043666f800500ea37a473583ef083100c65678424800b04340188005074a49e470843a58b0e0e9401c809b1e8a3b2c03e936d1cae175c2f1867f0c55178e2c58ec31aa23b5433284071e2621a442e85e3037625c474d45e38b5a17541be904a8baf3cac2c3d279074a00e49b68924874b49e41d244e98e9235421d2ce110b0e3b2c2c5895f09d23b0c66f83a518fe320c2eb83af008216841758f752265175e1c5854500861fd431a867f1d723b542d685d510b6201c22188ec8b0f3d141d244e99e560e961d2803f1cd6026c03e849d9aa202f466f43a599be39ac1d2841981923b0a1d2ccdf1cd638440da80290a8a0e94765858b093a0df40c3858b036a1f2c42080bd259e354420c8ed4893b38442c58cdf1cd606d4235867d1daa1fd479092cf10b23db405e892509d235421d2c5970d1a18a2002c031000a00e41d28f6501363d3c76b904b1d720df46be847d093a00d447243a5874a3842233c27909890e96768803926da447a134c10700e60e641d290d0815300e498840759da239ac0ef8e108087110c33a40058062043466f82690bc64cbc7658043036207147b28f4f1c7a3a6c76b8eb903d6092419f802b03ea395c7468d7d1aa205dc03d80d50b0e0124002404399be1514768804306fa4cbc7658585007e4db404d8e5700fa354402487531c7a16c485f8f4b0cba03943e987d51d721e7c42085d700ea19ac76140758b5200fc175809b025201d42a28467080a02a4001813e8ea73b449978ecb0b0a3d947a78ed71d7207dc76a807910b6201c24e8d7c80873d7c75c932f1d96161401f936d0136395c03e85fb1aa2010c05f8ec2808711ac231865d0d12010c2028ed510b216b46d845e3806209a401f936d10590c5607d802084d33b44018810d1c220c5413444e9a296080471e43159c22337c76881d91cae0c540d185e2862b)) (q (ReplayFast.packedGroup 6 0x141484c47fd863214a63fb85291e8e3fa427684eb182508e629087fc81d70acc24b80eb04722a9a521c4c925cd28de3728a370d8e290a55bc6bb154d23a628e861b11d23c0a440c52111012a9e2908f41200d0c2e185910283cf079c2494431955210c455b48798892110c59247a1899a2d7a21bc52111e210dc63c44f380a63792208c64b10f10d6e297835a819b089c04a80a30772033420887a109da13ca32cc65927bd274e14e80f700e2045a44dc0271e49207604a8b9689df207444d42858dd203dc1528284867b1ba407b82a505f60cf414344d389a6028c277435393a60d4a4e2c52517290d4e1a992fd154d0d4e1a989c497671b6c4b340ab813a02aa4e2cfbd13891f9616c93d68f7f186c11287e50f7e13b481c4ac9851e2b225aecb5d0111207640e83d697634d8486f82809753501ca114b958a4e02225aec525279929ce0298ca688cf1f4c539443d8ac610f213bc27708cd2d661f7846a885310a459b443d8ada18b2214c429087a10ac593435180560d42562ce4b1ad611f472a4a739d7633541c48eae94a729cc5298ac4959b074c682412d8a664b6207cc0f902590be609282f894e729cc6704ac59a7602ec7304a8183de298c0bf81ed24d529ce67b80c11a0929b620a808c94a7031c05c8d46932714cc6df4981983631040ee8bdc92e3339c681847d1a19257667b80c51cc110a6595842916811096810842492b34ad42248f3914b518a67c08ce8832b18a40ca8e1e9207110c52348e5a3b218ea134c2691cc6396c0e28cbc834f069c6fa8cbd037a398a2f1c10d0bc632f246fc59d0316001ca0e930691930e9c01d90ae8bdf476456743a5874a17ba44ccd4b03aa34e22f1c5e31cc10c7e18f8da8912739349448d0490ff02ec6a0486d8a0a46da314c1950c5237d2433c1c5036238a2431c5031ee52186282919882bf03cc0af485b835e3a6a41fc4691e4e11aa41dc5bb112504d62bd834510c604d2413c039215d208e8c68e909037391c74a81d91bfd18d62258634902f205c8948e28902f205c0d191931bfd205e65681a1199520260b5813e8ea70c8c22046bd8d7a1d4c74981a11c111fa670681d91ca51f4e3e98eb10716334a3e9c385070e335a3dbc43f08862962394c7291d891e7e6568cd903b232ea3a9c7530d7919d633a8ebc837306e47048cad038a37fa0dcc79f037206ec66b479f9d2606f4665478d9c92380c0ec8ea88ea706bc0d28dfe8e830ca409d46cd8d9a209a0f1cd4b19c2078c699473783c634020a2d3df03e605140ce47299c12076472746cd8d9a06940d88cac8e2b34cc0ec8d388d9b382466b81a31c691afe23988988d7b38d46f581bb1c511aae75e8e0703c6341233ace4d03b2381a31bc1d91c3918a60d18cbc8bdf2e5467b45e3817e34ea2dcc10b02061312172c2e105ca277a2dbc17b201516ce07e815e8b2304e47ee80308b0f03240618d04821b043466a80c1193d0c7e18f8d2480bb0b0c35b824680b302d402c805c8ab73c74565876489d312d428787608997036412344478446254a212c5c323a90ea671d8e3108fa35a21d2c3a5193602e464f43a5817a030c670437f80e6139c443405980b202d21b1c0c91b890d0e63d8c6908fa2fda18fc0bd19490c560cb831484d309a466b81bf1d2509a60e181c1199509960ef8ec483af015401c8268834f069c65681c31c11069e0db81b519ad06568e581b5033e32d20c2c5ad0b6638d20b3c1091b9104d61a18166825f0df41b1410d819202f46a340b7857a23ca03bc5b30e824b6a018c139026e1462012c17f076a2b2a002c10d004a00c433f85ff1ef6009408680310cfe31fc6418e11000a2f8c03b8cdf03ee38f40d28ecb0b2e3e0c43f8f8f07521c3c08384c480ef38440d18bec800b38440188025021a001403b8e57180207dc71e8e1103fa35442538ecb0b6204d45ac8f4a8063001408680251da200c4765812f016e343a0b9c1e31a1d04be2c283c703e2395c0bb85fb034e38440978f651e9e3b5c75c833f03ee38f42d88194825f069c70883c7025e337c0fb8e3d0b623d3c75c8f651dae07dc71e81f11cae18746a88f4b0f9e201c33a412f834e38441e381f71c7a04bc761899310b6201c4768f4f1d7104be1e383e909ea3ae2018ced1004a04340188d0f021a009405bc1f112b101de08681f1004900c6768932f034e3842012c005078e3b54097803124f6337c0128ecb00ee38f40d880b71a1e13d475c83e7102d02de2d68cdf078e0fbc1fa8ec31d723c8433285890fd223b203bc10d025e00c493d8cdf24f2343c05b8424804b0434097803124f6337c76a8005078e4cbc6878f4f00ee009475c8d7d067e0c7c72b81770bfa05cc71e85b3009606143e792db035a3a6c12782491dae3a342c88586830b05dc19f88070f1a0fc406a886d1dad05ce018812f021a4cbc68781f504ca3542018c12f1daa04340028e1102e63b2c0188e3d030a35440f78e5703ae343c1f783f5026a3b0c75c880d0cca0e1443087b6830b38440b98ecb006238f40d2858b025e3b5400292c90f9e201c09a8d0f005e417209ac58b078e0fbc1fa8ec31d7200dc36640319daa05cc7658e110b1604bc0868005078e04d472b81d71a1e0fbc1fa8ec31d7200dc1c2834f100a20fc01841739c2204bc76a810d000a0f1c3478597030a38f418f8e5703ae) (q (ReplayFast.packedGroup 6 0x3c8c7486f801e21da3d6c00f20151e5600790208ea7003c8164705801e3d522f5c00f1e590ed600783b48b93003c7984581801e1602010c00f004115ee2b58db28aef15dc0dd89648aef37ac0d78dfe8ae33a4c61a8e088ad33b9472081af1d3d099670482651cc5151e50a8091176d126693881f10ea1125e3a986ac8863110c21844919e3a1b943c4446589ce1c7a227c4b509763e32223c097013203f600780fd1e0105ce70881731da1039e01980e6881b1c1450f436b881a0dac21784391731103621d8445089a2e221b5cbab08862e2a1a2d041015d0d060298dd8859f05fc0c0812b059d056629087bf044a125c8bf414d916e44d449940d782fe05ec91540a78a5a0594833401f8a06491a00ec00f02fe481a00bc25b04aa469c0c5400f86d6007400b88b10ad2003c2bb801f003a15dc2b486270921007e3128f1702b1007600f8017068a029c00e814d0682255c4a3893f0d820ad449e8c3101ad0d060a6801d01ae23040f3801f130644d4461415782c204ea0a6cc4b01af15dc2b48627003e029c3c480d70f5a053206bc01f014e1e242bd85690da23b5a00ec01f014e15ec2b486d11346103400e89a10f12035c30d8efa81af055c00ecc4b0039029e05380d7003e268c206857b0ad21b4400b85770ae20d046258627118a113c6334341814e007606b801f134610342bd85690da2003c2bb801d12fa026c31680951a29035e30d861f1342312c4be40a78aee15a445a8627003e003c00e80a70efe035c04d844681af15dc2b486270af6007c3688017068215c44628427089e17ac2328efb1dc63bd40a680d7133211f46c240d78b92035a0a6c01f029a269a232c01f0c3626a44d38995029a4ab44238fcf1955029e2bb8569116a189c00f8017014e231424c8427089e151c30d89a7132a119449845478a42007c2a389a7132a24c40a692ad0e5a21ba2a3c01f0a8e26643ca89348a8f14842688549108e3f3c4788547123922d662580a69163116462346cf82460b5428e86ce9143023c09d47b5a24215fe356855d865e110214dc29b048d11d6092816522ad05660c58158803f007c1a08017068a15dc2b484750a6640141fd84530c4d11d600f85770ad218b4223cc2f02b349c44c68750826b139c2ae929e803f0aac78b801f0a66005c29f8bf5001e30bc46c401f802e3c5c299853f08ea15a409b801f1242231432689d0803f005c29f8bf5068231846328f1709ce31ac0b582ab08ea0d140188725026e14cc047857f084e114c22783ef18f2007c22388b102b204d404e88b51142253c4a98a430f6a2462450c44711424b8449748a1888e228497089289143132428e88a0916b231c46588cf0f2a22e2458c16b0682318473688bd120a454c45a88c711a6132428e88b0920b241444689a4917b253c07088bc888f089c223401f8556005c2738c6b0a7e2fd42bd801f049a091c24c8785218e429c9924c79803e4494128849905861e148904c6b82da3142632c00f003e15fc057916498c7091c12a454d94121532625c01708a6311e3268920987f0ef47b483f8977b14cc8c7813f0af62ef424f4c3d98c214c4239854102561cd485a8142860b13441828fac98770bcc51b4c37890214cc1e9919b04d50bce36582f304b52dd609d8b75186d245e17d90088a533fd448b43178a520b7418b4a398a62136c63082a7253205ac25292550682045451c90649447096c9918a22987303d41ae4c378132463a263cfbf055205ac82d84e7098e4c843984c35834238d2616d367200d2136290884c9853148498f4c17843a305c3344c2383aa393c72a86fd1c8d30866a08d490dfa353a60cc43b086a2cb2453cceb1d0a3bdc3388eee8cdf19bc7398e7b0cc239f2337c66f0cd61994740466f914e39d2334cc370cd219bc7784c178cce19c4775442997da10a259dc9e700062cea60ac4d10e052dee1de83fe94c7136ca1646518d5a1d4404081cf159619449f6498d83e207bc53148818e4e2202275c98d1431123e297848e858f13ac163498d931a2f0231ac0430c6a2dec21f8b989827049c892442d885a148a607ce2b1d3a06c466646e789c61b9a4c4d22d0431241e4c48906823312b426081189413147c28e80888e0b1c145044c05963627740488afe93a7110c4e9471d981e3014713871c981f3014658819f197130166638e271bf926ee60a89ba9807214c08b4c018bfe196a429c01310a5274e2268a08826b15a409a46c38222185e01d825a89e3062c39843598d86185a183c44d09e10a0e365825a847b274c11e80f3060e0a0c0578359097e01bc96b4bed889244225f5c4391685094e0c0825293131c34872435da11604444c48013224a4c842b3835c931304542728073001600ec89248a78cbe39da373c6e721e91bb622b83ae8cf311cc453423f847e1bb2130cf4f04c110b635d825a819b10b406642918cf20a4246fc2d52805174e2d685d28c0f4c8c46f40798b0a01e2283c5070c0d146e1528988897b12f428d47f587ea1fd2460c57f1181221625a888491b3420446c4283853a0a0a398d07f0e61174e32f85d297cb06ac83a40af8166005c05747398e72470a5f1d22b07b61d4229acdb50a6a097c6cc49d389ca274a3fec2dd0ff9242693b89088a530b742944b23a26a2c8a5cbc9f300062d6a5cac6c1154d16f62de86a696bf) (ReplayFast.packedGroup 6 0x17d641390af007649c20cbc2310c560cac19785f524f205f41fb809910ee42040098197224917d6197813a8b2705f401f892885c70b8c0b7c9730dee194c56c816f06560cbc3158bb510364db4296804114ba420441a416f82de25cc2c980a70dee17cc2a285f51d952b664b98ad88ca725cc3298ad982de18ac48c4835a7023e52329c653065e04ec2968653065e0a2c37b8835027e4db4040812b0082073c52e9380906b194c4b9862b0ab9194e32989730c55194e145816f066a07b4890452b97424da2228c52b08a236ac1dd865310692ae600c800b01352a8e1fb908094f700e40884a438bd604fa51cc2dd20c21fdc3a142ad8cca0ab2499c065126523c67e288f092cb094c4b243598a4a0d620a2c1f7028928ae55c813a9263093c49849d38d6e274a4cdc17d133516d60bf85b4848b0bec88383b505921ce41228580944306043598580943f00fc1fa809a828b05f40a248858976221218ac17d062928662d1859d0d3d26b64d6910c9287140c4a142758e8e0c440b680a721060d344a7830f1b81045628882f901ee044c08a803900e609d444345798ad605ec2bc862d0d59285e6198c4103aa31d24d3c9a71e992856915869324e12846037913b004127be2be8d8887ff0ffc7a692708b7b16ec2de486187a6050c09588610d262f8a4efcf4f25b1274e1618bd0939f306c63a81df188107666198c7503b2306a4e5cf4d006126f678f8853161d26a62bb8cae934f08ec2a749a599b232f40ef8cac88b3116458049a3948a10fc52349a18b2e18b2465c2ab1195267e7618d0f018a337a2fec5fd00f607224cdc07d00b60082482cc4d189e1462283c6a90a0e1a822dac5b51209266611d829d04a126563c18d6693272bac573800313a9104e3748464878b104c1e2498d8112110c2178ba292ff110c04443dd87d60f72440c881042d239e4c6897f11cd26362218445015525fe4bf8983270a113459c4983919a2faa4bfc0ab166e4e14466497d8f2a41a24abc44d089227f2466c44d08762d02440c273042921ae349868f21911cc62a380888cdf3da42d0862c892312448d7466981ba0082275c4d11101131e2d18f7e894b19bc60b866d0cd1111e37186be85ef354476180bb1a1d0bc634786930e350bb63c1890c855b16241c285ad27c5087e7e4886a82e306040bd82ab04a1046e055852d1f96046c4668170823702ac08d809102de0ab410f42e382de0ab609d80990a5a05bc09f85170276138425282a7117a045210fc0ab12fe131a08dc16f0a5a3f2c5e2811b21022c7a08dc16f05c6048c08d821f1b8102ae05582ad05e204f2156c0ab253202ac17b82e923120bb4156877e85ef02ac22382f505ee13aa223c0ab1632111c50c82df02d63702223c0ab133e04940b19023088e2eac5d88b988937167c2c0421f85de04f2055cb51043e126c50c80ab0e622c6416a823315b239741848bc08e6302ac398829f16a2087c17d9009212e3cdc3c281eb1cd51cc65a88a7b177e0a4c10f80ab053a08cc72d449b9f5e02ae0558a1916a2440c8b282e503f2126a055c13d01de2d444ab8bab131a25f44c1873116321fdc7a39061234602ac5e0498d92ae2eac09e80ef16a20b645cc822313062c640488bbf06321fdc83086fb1781260e11189ce92fb088c5a84957827a03bc5a882d90446028c0a78f470fee1cc65a882d90631125e88d825a855b0ab40b58bef233a044407a84a50e6204ac8409299081a140c01c862b26da0b344718497264609342324731855a05ac088929900724674273873105e6062a172c2e50c122336172912f09e314ec3c442e589e223344f782e51432131e8418fcb02d60d34153905b253230e47fd80390bd5103604c887685cb151427889ef02d6233451c905b2532285c01c84c9081a28843bf90011f6e369407a813d0bd6008443b86e1027e02044e9850318520b4447182e4881b27bc82d929900720a9c51c816b119a410c26382ed081a30e45de44f192fa037c18882e70f1213c406f816114322334372898312ae26344de822906320c7416882d3051604f407b819903cb0bcc11f81e4931b14843fc87ff1f9e40648038f032631260e06f8a190dca193c50887ab10a2200457889bd051a425c09e44f192fa0c4406f878922860b9c46686e502760aac8b182f3007228dc278497d92fa0c4451080a70f0925f618887470f0a029c4be87470622233409d87850a7614b47fd900122c6145c01c88bc92fb1d1c188816d0f092596371871e92af05844ef4953986631040e88c1a929f029c1a949479c5e33447518ea701ca3aa249fc3af08ba1e22246c24f09190a6e0958127053524f674a86fd1d8924d680d8b871cb524ce60781ad038a38fa498c5a726420442497c40320fd24a604b83149243036c1609124923b3af470381df1cc124666e48d8d03be36a2482c60b0b0123c63748101050d003e0078c3691a7003c5ba40ad801e02b20f2c00f03c908f6007823c828b003c0a24425801e1092467c00f13250c5600783148b6f003c2db4025801e00922d9c00f0b65232e007899a918f003c51548c5801e2cd2461c00f1395221600788848803003c20046e3801e1b8a07fc00f01fd23060078dee8e33003c38c48bd801e2a8a45cc00f1fb122de00790268703003c1c048b5801e4142458c00f22250406007810090ef)))) (q (q (ReplayFast.packedGroup 6 0x11cc6198a1706ce132a2a8cf630f2d12ae255851109fe1f72255c4ab0f2e144425984ff09524cbc1d5813f1ff615440b586c518fd12ae3cb84ab24f2285a255c4ab2349154625a84a9104914d6124871e8957144427f8143265e12ac1f7803f08ba05ec23c84b309520ec429a8a17010201bc01045358466014c63f44d99866132e5ee81d3188112ae25984a9075a4c8c1d544a7a642326a244ce4f03a6398a154c2a9253111461e682ac888b39345668e6085530a9c15443278872280a154d2790552096a177c6f30e0e170a154c59f0c5a17fc300860505524e1c239853105de014c0b7803f064e04fc2859132864f0c9c8ac821685df167c31682a9270e1804301927908e60ccc17142a98c02180c315877918fe0aa4171c0311b9d0aa625584bb06664cbc390405f8ada158c02f416f85de0aa40b7857f0d22014c91582e3087a0fd42b9868b12721dcc3b7844524c20c9c162809701322ff41208021095a12bc0cdc19b0b851116915843d07ea0fdc2b9856f0ada254c5e5873b1f1a122409b809910ee12b425785c300b6015445642ef8afe05bc3bc82a7279d0aa6029857f02de0b8c4a98bcb0552167c177832f8c5a14c47b442a980a60aa2177c59f0c4228841538250855348ac09b8cb682df014c915857f05c618ac1f7893907ea446c3008fa302de1dbc154903314ba3e6c244877f1e1e12b4257928b26b61da41958327064202ac39f92b4855315fc17180532456254c5e5816f0c56167c19282a9026e026419882ef11b10cae33886651ccd0c960b789d085c7096c19682b980a632da14bc2bb05723e320b7c3f70c55057604c80970041046e33586651d99040674a81db19fd018e01a82ac80bf13644b24053865e08c403184270236014c0f881ef052e040402f8f4f07fa3d8c299856502b90406213836b1e3e18d202fc11b046205bc171813d00be0cac1928053052e0cbc4c8808102fe0264478810115a61dfa171c32b065e017c192821d0a690a5e029823100c6046c0b782e300be0cbc1958605203a1142029c23100c6046c0b782e300be0c94197832b00a60a5c22884cb0c52205c30e84a704350b8e055895904cd05be30d811b00c6017c118832f06560b8c21d844d089605bc52c8f3914d505be195832f0462017c0318427052e3e8c0b784451f2e1c4412d84cb865e132a0b7c05f065e0cac0b7845189962382222c8e11e9e49ec1d742e384ce18ac14bcdbb1b3e0a5c17181a12646364a08dc2310236186c118811b0ef61dd4031805f065e0cac2ab844b088a109c2f9855108a229542708c5088a30a5c470862b24f211422a8c44b0876109c3178b6916de295c5b885250aa1155e0318427065e45422a8c5cb099a1b047d2426791a202ac2228a6481630ddc058841e80c70cbc03182670997168c1d3426784ce018c02f8231065e0cac4708551099616842c181f103de155c8de862b0abb14cc0a0925f02520f6a2abcddb1a52363c6cd85d71ba9154603182311eae0cbc03182310995099e0318231065e165c13383a7099718a48de8dc4874f09840c5426780c608c4133434199ae332c0d78cb482df08c47d18ff080c70cbc031816f065624c4361818b0b3a017c6e38341065e0cac6da435d8256049c631411b8a8a1dd408d4341835e3662188c1cf0aca15d400b4297852e36ea171cdbb1b3e06b465342979b3e06bc6ef4261807e04ea0cbc4cb06b905be031832f12620cac1978063046209546e48f4f0c36187c533816f12f229d20b7c52f04c1018e197899100c615740bf832f0656063c53d84e7052e3faa031c32f132215740cb816f03de07c402f8231065e02641718063062201cc41f8dc486230df46e283e9273e0c446c98d2d1bc2375c6cf8ddf0b12175a188c3111b2a346c6c38d9125924a8c03c43119b8e36646e58d250cbe2a32031c55d03de0cbc0cb816f03e2017c11883110682018c6e283e9271e20fa1a0c55d02fe065c04c832f10ed018e25684b100c50c462998231065e4e8c0ae42e380be08c419588170aee15c49cf8822852f449c43b4197865e0cac2ae8991031f29ec9b6416f8aba017c1188325065e0cac18885450eea046c0cb834105c605bc30d8d931b3e4bbc6e8825f031e0a5a171c55104621dd42a2811b0ef607c41978c510c360b8c542885514dd0d062a2811b0c3637620cbc2310eea151408d877b00be0cbc1958197068245442f943418c3615a20cbc77b00be08c4197832b11c24e7c40b415d827e04ac7ca4119874e4e7c386837e81071c546a5405f84620cbc19581eb03ee07d40cb805f023205749388a7b0136020c9a2855706d619d20aec1f50232017c0cb81f703d608c4197815d065e0cac49886c30316158c0cb81eb0b8105765398dad00a634b405f803f0682026c04185568233065c0f5832f088207dc2c9815d00be065c0f58231065e0cac7a7883b12621b0c0c58563023217062fa919f25ed04660fa81f7023245e460f917d257e11a400f459380be08c4197832b0b261dfc49884e70d86181c0c5841308ca158c47f4593832e07ac2ae405f832e07ac197844104621dec197865321c607dc6d581970eea151408d8f4f1b6e3d8c2c985630ace067402f85f30a7a3c142a885c10c3631d2329c32f032e07ac3298dac904f3b1466c81c51d29194e0f5852d08822f1c0be803f1485) (ReplayFast.packedGroup 6 0x18464468a2f1e0628b2120c1350306008c15585c30d261a6402ecbb5103601740f5824126fa26a22ffc0230bfd129e7b184a68bff1ddc2e1c2ab1d3504d601181350b8517c630292748b870aac6ff413580463d8c99082ab02690f361e680c519a50f3606283cd19ba328423e8088826b33fc6658135018a3a420dccf4f0a66050c4ef869527e9063e0f7927082bf08c45268439089217fc5249409148903ce56791d90bf9017e3f48ecc80470a2c0c7816d0045005e1458045002e49c2011c28b008a008c0f680170b8649c2011c28b008a08c401193210b862f6c1289271062221bc49081ef02be06e41a9402385160114118805f02f63d3c00b886f03d62514079802306a6251c34c8eac80bf0a2c02f80450462170c938831102fe07c40f781eb10de205c0b9869d0d321aac8c18945084641c407986350851170e145805f15724494011c28b0f4e122c0c7805f0f46011409581b903da07cc0fc81fb002e49c4041825b04a2076409c937b057644cc01c9183102e008c890869d0d3219d4211856f8fa615ca0dcc28b17b621bc273818f00be1e8c02282310e721b8c32986870d3a1a6438f87ad03724c84081848f03d64df42e183110d560dd41b884290d7a18d2247c1d9142a221c373922883730a2c5ed886f00be0114118918320e2170c0f581f5002e108c3c68675085206e431a4017802e3d8c9db817b008a123c34c86830ca618441a193ca891f3d8c9908017008a123c297c94509861192247d3b7182208c41268609091e0c3c256c94304d5123e541845186a64a0a011c5e9106e2b7200bd3211ec63d3c0229183087a301c0228f4f1ec64c840c5843d18c2008c2288699220217c400b826b24b63b0c66f81f90fb111464ad8687038b11446818c9b1a1634146848d07079607141564451891e076c7628ecd104e3acc2288ebc891f39340628cba887b1a744ad43438a0236720c7c3a7008a063c4c843119d521cdc701418f80be01140c7844080bf011402f831104830d0c7b186c70f4608c429987a70132025c5ed825111b221bc09b824106a60c3c3c68f4d17a2203c28c4241921e14cc12088c3001e22147f2848e86870d0c938853304a224840a143439e9e4c841fe81358d361a7409a431180be117c0228231062210f47a78343126110f622f823105e249c406c864b02fe07b435787650ed21b4434e87950a5e2dea188c7a31ec60364648825108e614bc6068311025642d2188c80f192244942978c0d024e3e2a06cc6b10da2136c7cd825104a6091c06c8c0284a71cd416187832241017e22f80450462094c12a83110d6e005c46187350586017c3c1843d1ec6448202fc5170a06094c22788850bba017c431801f21f644e2188c05d0621123e2ee93c486230c44227804507fa3d3c12d444f8d361a7438d4311808a0c4402e843da4e23d3c9908111068714cc5f3431184a6117c118805d06860bc40c580070012003c188434383da07c412987690dd61bbc461801685e31e0c0b9405d9ec6096a022c6930cfe0d0c0bf81ed03d6181417887a300ba12b426084bf09661d9c227862d0cd601142b788eb04aa005c21e89d310f9113e1a1817f03d61814178844e80bb0d0c0bf81eb0c0a0bc402e844f8b3e16842d19357279d01761a1817f03d6181417887a30cfe1a3c3498a810c5a19ac2b785c3095e130c25a804511d6095400b843d13a60b0422740459f3601142978117031630344298251124201741f0443d8cd615bc1a186050c5a19fc3498a8102fe07ac17887a30d2a095400b89d305820f84247843c8cd70d0c0bf86050c5a1e8c20084770cd6095412186b70a66022a335c34302fe1814316840114421b24335927904a119ae1a1817f03d61814178862d0d2a10f629989df279d0bc633f868f0d260bc487c896b0dc6170c3d6434386861a5421e853304d6050c4ef8c12887b1e9c34983430d2a49d493d85a3230618b40c59131000e002405a82f686872f6c335843d157249e434786930f46096c12891250b3e0d0c51083b50256180c01886731b464f3a335d2790d26188431183f707ea30349e7865389ce232a31bc99715ad18d640f8635087228ba31ac2db05b22702317ca4d01c226ca314ce191be206c4658460797da414a2ffc903149917d630e821a837b25b40de81a5196917ce4df80a314dd17065cb8b5482033a5408081db1c8d04060808cf285bf17043ae89f105be2a9227acec509ea3aca2ebc6371c6d172e70282ad1c19156e04081ed0ab517063ae8aea8b2707c4890457f9cbe32f473184f51c3d15ce4da80a314ad0cd619a8053066115c614e807d14f604442abc051004115461478ab08a1b144425bc8870bd502be057851109fe2022057c47309563d6c28684ff096e1e5c01f80af1eca412c04d83c707f2157c6468bfb2166325a057c0af0fc112de2d1855086871a4c63f40af88e612ac7ad87971eca0d0c3cb84ff0a2204fc1948233049200fc2ab92790a1e11cc2558f5b02f6143423c84b5096e15c44cd915903f202bc14483f90ec61a741a98c848ae312ac27f87970a2204fc084803f0316159412485571f2a30cc997927908e63d6c2b88c8917f231746478bf117b203542b445718f2e09247b2847309563d6c63d8c5b17ee2e446344569867e00d41a890911009155e288850f17ad12ae7a784aa8997)) (q (ReplayFast.packedGroup 6 0x7b4006ca1524e9002600b818b000e4c847a780090d3a1a6c120800d028a0b2a006c0171e9e002434e8427001a09040118231043a284c3d3813b18c206e416683430ac2184a1a1c88d068626ec31b87310bce2b521a1c54d108e3f3c24a8727103a2d744db42cd8b820d0c59d854d059a211c552932b153d0d0e40e8b36859b2cec2a68a090fbe211c0b4932881673b447468ed71d722e446be401780121a741664009801a005c0bf81ed068600243ca93b70ec500261a1801703da1ccc3b184bf096a130c25781ef03e20dd47a69115001202cc3b8869903d60034120802304620f3435d938718c212141ff8f230da612fc25783110d5608743d3812705be44941458649076610a460a86cd13750f361a1801703da1ccc3b184bf096a12bc2ba81ef048200340f883750012078c3558f4d222a02cc2a0869903d6096c12c82470016036c78885190c920bac1d9856e86eb05fc0e6897c8013005c1a1818b0016002499080b31e9e090400683fd0ee207bc0f68f4d039e2b2c88a85750ec6091c25784c3022e093c2468015802a3a1c1ba8d7486872c0411880230f0602ca166c241001a05ca059ca1301650606084825a816708c40118241001a005c0f781ed02fe230417893210bfd005e006824124e24c840c0801703fa17fa00bc241001a49c47a781810462008c00b805d26420f3412480b30f4e4edc1a183c105f20b321e6c64b0d3e0f349db8760879b12bc25f83ad21d50f06187845083032c04120800d24e23d3c00b805d049e06041248e8712c60dd675e8eaf17223b021a1c241001a49c400b805d0316002400387a3015e02d410d8723033a16fc0828dac816709040069271002e0174124824f02f608c41a181f901660b141e092828303090400692711e9e1a1c00b805d0492093c1fe817b04620604162928306ea0d0c05983c186a60f0428986450ea50f063b187a50f290dd6120800d24e2005c02e8f4f049e4d5c9908014830349c4990805d049e06021a1d1150846144c1e084bf06ea1ae42c0418183f23d3c9ab83fd002a1b5c88a4015931a0f344b8400d84823d8c21286870d3a1a6458086110a821e9c00a800d178e06040f681f303f21d5c0ec8675010613542be83430f4a44cc85a80390ce115f67b181d9001a18a401c89bd0af918a67b18675059e020a2bec5910881135628a85eb084200e4020867083031094343869d1602184400a800d01b213543ca81810a2e1d8a26acbc70f4e15042b68733033a1d8c25a84bf22624aec10d8f4d26fa00c48d04181884a1a1c34e8b010c22005400680d9178e1e9c2a086991ec609047ca879503b219d43b185130ea6191495d808304361c8c0c082cf817e1e7a0c0c03900e616e427283ab20ca3dc206cc30302561ce44be4015884a1a7458086110d0e090400a8303059e18a200ac09701321e9c212869d1602184434c86871ec60904011823101b200540c0817d02fe15f433a82590da23e6c03984d51e7e07e43c686cd11ae204c45744d582fe05f400a80b50106017c366840711b503662998099084a1a7458086110a821d1c34c86871ec6090432e80d90bee0ef439984d503da07ac3b184b526ea00c42f580471b8e372c6cc8d8d034a2e4a06cc533012e1e9c212869d1602184434c8f630482008c7ca87950cea194c009840d01b2318400f8f19257e02d40418c91021219c61d7856e81b30904212869d160218443298127002610347b18f9503b21e5429980970f4e1504343802304620f8c85a87570ea6191405a821b0e46041406c825a8ca73d8c7ca81d90f2a025c04c87a70a821a7434c8687004203d433b86350ca619c42728a708ce30f8c04b80990a820d9426d811300b214e4018866b8eae086a329c0211422221c26d83648c6b008433b867503b214cc3d3854107f2007c45b85150ec64afc0fc80830ade221c085813e8adf1b342b7462995fa25f2308c425004608c43c1442584823d8c89081f10ab607ac0f781ed04621e9c7568353084a13a634d912109d24df42ffcec31aa202fc66f44e98cba3b447618ed51aa238f42fc80bf0e92337c8dc8109212910961208f63224207c40f5869f072e0b2c9be83c708490e5e1f4839685970b2c768442598c21e8c3d382411ec644840f8855b03d607bc0f68023046210942ba8afd0da20d4c76f8d7f21663b62212c3df07da05fc7ca90950256003c45a8c910212194a120c0230d261a3c33f869504823d8c2ff90a909d20f1c31083f707ea303404c85551d9623043ca81f30ec210943a9837106f201cc7618ed51d72359431445ff848204d47b182310046011434a867f0d1e1a4c2ff862107ea0fdc1f283c70f461e9c04b80990c22120484a812b021218d4031465386f2497231ac17d1fca22d2031cecb00c636047618ed51d7218a64af82ac80c7265470d8e131c2e18a403145ff8f4e17fc308c30f06a63ab22ffc7a3025618b430086030e7207e421086730b870d9c761852b248a26322aac18113dd13a6349867f09d21e8c0068ab90c5a2e843008603048e00c412c88b90a5509063498695008a19244cf41358d2a1a4c270855480bb206c7b181008047017401185c280bb090409a818300461a4c34c82ab00b9090612085ff0046057c2e1869d05563a42120c5ff004609042e1876b0916087418e87ff2032184453f8f0314f1) (q (ReplayFast.packedGroup 6 0x20c10d8303224a02fc122879e859708c412080170f061e9c34981c90d3a19d434380f7053a3bcc37883090a260a1c3c68c2503ea020c2108063026b04d40f14289853a4f3a120c28904820b2c5e7800885971e8c120825b04a21acc144859f10d603dc00686d108e63184298908b07ea04dc3374241853a0a2433f800d001200042b386230b3e42a4120428983924482122c1090881090655c8022839307bc0e482410d321a6c2ff42418482072400681eb03e2091434f83970595091600b800d01020b340e4800d03d607bc0f8817f001200042b285410ab63e5434e873520d212d425f925d084646840078590848300340f881eb0d26156c00080e91eb1072600681eb03da07c40e482890d1e3d64311812b0482091414e82ee8513003404081ed03d607c40e48533051203dc14e92b3096a12ec178828903da07ac14e892e85230a444df42f1826e03a44d388f285232a145288a7d225a29ba144c00d05e2318414487a703de07b40f581f10392464400b8231043a002400085650b56156c7ca86bb0d3a1dac8e69069095e12fc369824b07561af417f8ba5061e26cc1488702861f454c52c8a4d145e134c53542ff937e454c53e42f1801a07b40f581f1039214cc1788009000215942a08f950e6a41a409584b521690bc60f88289001a0e5c34f8081002e0b364c382310f063bcc17f8aca851300340f681eb03e2072434c869b0ab6000407b8987059a166c81883a120f243ac0cc824b05110b3629989a707f1094e09c8f691f1a16420deca59088629520c4c1ef0c3a1e7a006c0170019040659980a313cd0116534843f14bd003600681ef037a1a54347818903d60404761815f11de01120f1cb3b166d06f60b9818983d6040434e86930d321aac4b7815f031219240de41898aee25ba080c189020219fc34993b703c61d9400080f7053a096c11f81990b3e17c42c041e382021a4c0f6927483130404349817f24e9040693881f103de05cc34e86ab0202061636b8420820305cc21381010a662182080d27103da07bc3d381e30622040409ac135064e281a09ac2dd05aa028c16c8afb17122e3c17f898e820326443d3817300c649c41188001130e0bc2031c76b088610bc5078e8b175901166898ced034a33c2011c24704b1005600485ab261e1e9c000864b0ad61c640318231002a008c0f781f90202238c941818505bd005608482490029008e3d380630002192c00485830ace08c432e8135030a062424f8253004607b43b184af0986045c0398047059a011450581e714350b3669a81fb1a9101160518bad03ce2e32011c21b059a0c0c1238853008a17cc011425383d607cc95f88e30f99061614880031d161eec59b406381be0002022c34110ce24cc05f8d4880031e9c11880170002002402285a70b461e0c7a78d7d1d723b5c768804d8c3e42ca000c009008a16742d385a30002158c118865d009a0aac863844f0d0e3d3c1558465097e139c1d584c3007e1bdc12980630a5e01cc0e48047078e0ab415d82f705f23acc0c28e3085f300d485989231da50bde6bc81851ad10aee74c8e8f216635ba156cec91d6242cc6bb40639d223aec75280631c65094e97b894480c7097c0d78a33135e0b74512404d89ce0024022859d0b4e168c7a78017000215ac2b2823100c60624155848b218e11942278687097e0eac026852f0a0242bc039841d00a204d41298ec11a0a3af47578d7507a242ca129c429131a0ea46b8825f086218da0fdc1af1fe5018e7a783fd0d3a431a022c045002e0024118806305e21b2c059c2ab04b5018e02286930d2a49d40f782f6808b0114004868f0b3e1a4c86380450d2a00242d0868f000219fc3118563178e06740e483af0d26005c11880b31d861edc03141c9a6fa17d2022c017001215ac2b385650ac608c402285990b4a1eb437a87830392448463f81eb1f2a0aec1654045808a005c0008231055a1e340fd835304b20aac12942ad801215947ca81eb03de07c40228017055a166c1cb82ab03910ab62d5869909d1011612d82ad0d3a448434e80090b4a16642b385650ac607ac7ca80450dea0b2c63f82bba6fa0fb422991c70f4616e484042ad8012166400b86cb039107ee3c688e306a5072611887830b261a7a09ace9110fe33fa079cecf1a1a076c72a4017802e2c02026c70504d600440e783c0808b00242b585650ac61eb200bc69d14250006118830f069a07b400b804504620c3c15781fb03f2002409a869d0d3200047498e971c8e3a440798d40800308c400481ed03f207ec00b8045026a0aec7a787830dee1a6434e830f055e07cc2c1865d059a000470e8e4f1a7201340c2c1af17c1000616685fb00023aec6a48ec7030a17f420388e4800317ec0e48d351a8e35346a281af07963fcc00082ac83933a8403d8e331c7217bc0e442cd9c6e352c7508ec4857708c400481ed03f6005c022813505061e0a09ac1352242169c0c4830f224202bc64182f904aa0aec279843d028b04e48e4413594324482011cd491a6a327c0728d44802f0aac00480230b42005c3118c61157204d42d186950d1e1a4c0fd81f903e615ac11885c31d86428c587803900c61edc059c1bd1d95008e00b8231061e008c7a78f6504920aac1a687830165008e0f6823122421a7458082ab0f05005e118830f03da005c12484ac802f) (ReplayFast.packedGroup 6 0xc847b182490aca42247ca41b981020cc47c990aa835f014c64c8053032e157415441979b9236a40f08ce883131a2c33d93c5080105d60ba92b5087602aa0b7c16b02dd036e06d82c105364cf4123416f80a605bc48c82a907ee060c09f41859eb20b0c7c641838a2e142c28885050582022a0afc15f1d9d05b639a8aca82bf383c0ef8e68826b260c46680aa822b0a9420941138fbe13b41634111825614cc46340ff879e343a079c26f259503a600081f101261e2205fc0811e9a2b2c01840af9d9a077c70640ad826e0b244e5406382d6115202fce6d26e9008e0288055042240dc10c4019800208ca00bc01914262c0429d80170d22011c011816d09c214b429e813b027e4a048ce811114f612da023c17b02fe1ab2011c023003225340b684e101be14b429e813f022a04ea011c04700450176a098518808f037c1a69083129d008e0b680190a7625345808a130d0a005c270852d0a7a04fc09d85110046044c0eb8988804705b4296813f0a2e04ec5098b010d22005c45e826124f900660b6852d027e04ec155900117b6145c53d88bc802b30645a1844b164d0026206813a80030034000869524f649e4349899e800300340578f4f02f6197400c81ed03de07ac0048f631eca00fc99791a5010215942c187a3078e14cc8c887a7039e04ac0748481001e00040238735239a472412488b7055a03cc15d80151d6e353c71d8385035e15ca00ac6fd03f60bdc8598e30801300640f781ed03e200347a7813b276e06e401180090002169c2ce87650ec61a7425784bf030a0eac00a4023801a00640f581ed1e9e008c34e829d04fe3b4475c8d7d1a1e09341e890b31dad008e00c800d03d603a407b81eb03da3d3c14e84032566045c25f932126460eac2b2904b039d006600c86870d06192c000868903fa07dc0068f4f0cba395c7688ecb1d7238f46a88ec30b0a0e1485d829d10b5006600680191e9e3b444ad8eb91eca3b5c0268d7c803300647668e5303b6342c0068f651da61a7475f8f4f1d6a0f2c8598d7a80331a74580800d00ba00fc7b286990d3a05ec118865d0032000407d80ff015a02fc011838f1e9e018c02f80f280470914011878280c73d3c9ab8f630b060e3c4c68ac500be018a05fc29f0f05018e15d80631842101c599829314c1018e0318d45080e104c5c6406380c635dc68c85ad159e0e142a14063a1660be4764405f80be187c75e405f826a101c14e841308862eb40488a0e8033003402e87a31e9e3d947b18583011e1a6434e80af02f6060c118821d0cba1d1c55e87a700c6006405f805f02722ee209acd4b0796351205fd357078e02fc15682bb01e616b408483af0fa618f418e87f90ff61ffc3ed8843203207a42fc863910d221742ea85d11f5a2dcc3f18aae803301740068f650d3a05ec55e80630f4e1d1c0e48f630b06159c2b1808f0d323d3c0c1821d0cba0a2c12a8247032e004c00c80d3157204e40ce83c71e320ab405a821b05a203cc09a81af02be0c643fc87db03d217e42e98749184104d61d48e31208a35a2079cec11aea42cc75740638f4e1a74006817b157a3d3c7b29357007e1a64118889f01f60c240c4829d0a061c9428b801f015a04fc03180f31d21018e34e8abd131a35c403181351a9e351423e8d1881e73aec7608d751d5e1bf423e90b305fa2e9a02ec6990d3a00347a78c6112c6224c7a783fd03b200b402e80f3038a025404441c588fa2b140ed8eb280bb3d3c2d3824f00ba4c840e241d992c63d3c6848d031a0e16141e58385006a02241a789711016169c12687b1094e226c67e41c9922e020c00040ad815a2c3a07fc12501fd02fe299935507f1020e181939280bf3d8c2b1803f178e0e3c899819d0cd5008e14f8413049a0a12006c2310cba003400b81c904821a1c34e86930d3219d40ec872900461bdc3b584e7000203dc152814b0dd21c7c3d18189010602fca0e8039091e0dfc3d6837d0bee017c2d684070c7621a442e85770bb102fe0c48083207e052c273867503e61e343d38245283a00e44de80bf085e028c21c8a06817f25545018443141d008e00680bf004607e4122c099012e0c520fcc00d0046062412086870392005c118821b06121e0a0c4c29d03ea07e430e84032839008e05f87a30392090434986990e521a7433a8687002e003411880090002158c2b3856b048a16941f183f306ae008c3c682cb03ea18740c4838b0f4e4e4c12c82470026103431e86cd102626d2165c083059a086a011c0090ace00040e482410d2607643ab83030a32049c01142458012158c0e482410d261a7433a824501060b2c166d2f7059d0b2e05f824523220724120869301061a7400f8699001216ac2b5856300020f1c3d187290cea1a1c006865d04361d6c18680990a66025c1fc88bd0c6a14540099285027e092c165837b06fa359435e85cb151a175a165c1c904821a4c0ec869d0cea1a6426285b909ca15ba122c2410d261a6400485ab0d761a7405f801f06b600040e487290cea005c0068231043a07e430e81890f1a1d8c1d7838b095e130c36987a72726468408b82df0c7a0a2c5d28702817f072412086930d321ca434e8675002e00345e382cb0012158c0ce80bf0c3a45640c4804107160ebc36681bc817f0b2c0068bc70012158c0ce82310482005c3c18ab90d26072434e86750d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b440608d4b008e032466c81fd00a202e400e8ecd18ea31dc754831301521a0476281c10c9a4aec3039041041208341be86ad1c6e097c2d887b30faa21042ec824d038902a609a841b00621d543c2402f824e008200ec27f1cca007475e802f0c62031c06080c9044634246a58cd9264602a43518b0111cd007600e8cd904fe399405e8d4b0186342401780fd1c6e3d3c99780e3071d03f600e8cd904fe39940618d09017a352c03e802f007e062c2b183152075007600e80b99da205ac0d740a9807605ec03e838f245a4e1494e82f502c603f200ec10f1c6e041c028827f003a1cac017803b017218c420c80a906fa0e7c76281c91d6616240c983c7071d043e017817b04fe0074395810703fa014401d8e65017231d463b90af03ae139407883991d2a4ebc262820b04fa3aa416282b1062628d2083c27f003a1cac017803b1cca02e463a8c77258a38dc85788c903ae0df41cf8ec51d2a3acc2c492cf10be1fac0de81d904ba0a6200ec27f0c6200bc99181c91d8a00ec732818b0aca160c2d38ecf1b9200746a581071c6e2f94084893c820f09fc7328455005e4c8c31887f10076062c2d38ecf017205ec63a90af037a0424085839908ae288c11e8bf3127a0a4200ec051003a08041028481160d038e1e384f4817309fc73280b901c6084466c40e3805e02e40b38e95049e3b3c6bc80e3234a3d3c1e390b31d65038e0b38e95021e041c73280e30c6231d463b81811d8a06ac71b805511024eba0c0c02f265e02e20b3c02f017239940e081868173038c6a58e6501723422071c02f01c633640b3818f1cca0604395418f805e038c66c816703ea38dc0d68e950e8200620b3c247007e070c0d48ec51c6e016c98380fb1335038e01780e304fe399403e817b03fa059c0c3d32f1d89059e01d80f100a201cc2728c7518ee07040d58e951c6e082c08493af247a09dc1b7929c81c700bc13f8e650e56080471b81ab26463b12017ce0b005e038c0b3818719b201440d1818f0ea1068e63a8c7701523b140d281bb04de38da0c3c1b50346061a0b3cc7718ea00bc07181670d5a1d446e481eb19b2011c0fe8039026e02fc0a282c3250907ae1388e37005e059c3a88e6501c6382c01481eb22950a1601882c3017d09c6017816704c3080435641eb8f9e1f140f581fb87d20686020915882cf09c4071855f1da1038e0fd8cd902ce00bc7058e9501c606cc0d081879cca07d471b40e3805e07ec66c8e9500a2382c6bc803304c2038c14281870b2a3acc1d0803d00e50a1601782011c6e382c3e18f6d0509038e1308e0b1af200cc01781fb19b2014475e86311d8a3c142c585ad1db61f1c3e5825b0f6221042ea837d070a3acc01e85a506ca007423d80d301c50a167c889aa84c309fc35641fb83f6091e13f8e6483f7032475e402f9a9609fc732802f017a33620f5cb571d6500be705827f1cca07ac02a8e37033e09840178d4b00de0d8412341eb84c207ac017827f03f63b1402380391cca382c0db86ad010200840698d7900663b6c0198c9284df075c74a426184fe1cbc732424792223aca0f5c27f1cca018e0318dc8805f352c1308751005e09c498b402fa4e21d447058ec5005e0694123402fa4e21d440f58e0b1d8a162c684802f04dd09fe00c827180a63b42137d05d1c6d09866a58d0901763af2123c1eb1c6d08ce23e8568843716645104211838606d4762932f1c1507ee34b8ed0830306a40c041bd80764bdc2b1818a8303080471b4173a1ba482a08bc47712a605fc302858081f3127473540f380622c3206dc7b7037a112453240b3938e2b244fc409f913234ea02ec0f5110e045a006c2ab08c9002e000800d042202cc04f800d01b6057c00586ad266a273c02e878304b604ac040816d027e42d4325837527da16ac2f28697021224744d280f9000e4c1c064891d1cbe03cc6fd83cb0f6e068c71240f9923a1ab49b683c7019203ce72f90b31ad9002e356800d0102027c02e80db01661e0c4e79335008e02fc32882591006004c00588771571017600680010d5a273c99a805d23d208c202ec0f300ba00040c0891881e7003400086ad139e4cd404f820501e60adc12c40f3810202fc12c825b01e603e4119405d801a000435689cf266a09641188001139e04ac35682c3001a4cd40b9850104b604fc02e81450d4a08242ff405d8a020b0c0958081000e026402e82610a0d05ce00086ad058600344e793350435036e00b809f813e1d440298172813f1ed40fd936d000214cc4e793350102096404f8f95017e3ddc2ba80da813f1ed40fd809f26d907ee00089cf266a1ed412381fb04b2096c040800b04660cdc0038099027204dc05f82c300620174130c64d20261054138821883f71ed4123800103f5091e120825a83f7273c99a80810d421aa40fd8647206e0e5c88885ab004a00c2120c32d035d08ce13782b7100508c605f8918843700c448c421182722462006c00d0ea107f601c807d0aad07ee1ef83c483f335cc6b48d7701ca35e20fbc59f1ead07ce3be858081ff03fc73541f18a6e0f541dc84fa83df188c46041ed82fe15e20f4c08123921a140b6878483b7153c7a641d98d5a1cac7b1932f0b4e07120e4ce651d8a199c76641c5926a406c611893c8373122468341af80a60ae40d781b912323d6455182a883730ae40d780530372) (ReplayFast.packedGroup 6 0x9042988c6121ee41940a183e901da22fc123878512ae3b0a120c0830482084481f8b76849727fc8fc8ab28423020c12591350421092e041910305a238b2123c12b13f208cc45890f6848b40fc041817110de18241228a0122a6079c5b342458c12122c1208f03108a21447f488011f6641cc4e3424193f22ab4089915312fd08c600082fb2195083e37b820f1e1208c2107c2410476083a120c0530dee08ec041804f241612fc98281e713e908c6118822501060844112823ba26a020a118c225010644d4500422581062e14112900313fd08960298161173d083e09580e9819e013a041c05301062df41078af3165603a44fd913d02c23f8c8818aaf21ae2dcc168823081d3014c0418b7d1656083c579823b0e6a3bcc1118c3d155e2dcc5d286c11115020e0298b2b041e2bcc041823b1e1227ea041c0531656083c579812b0a821cd4372830301063f0460890690412473407480ab044a186c6208d3b003a18ac08783dd1cc202ec67b423d8a66426c031420f80a6083c4fd8123165608f45bf824116fa02445b087e5155e1bc414e83091de64eb412293b68483014c595872d041e27ec09182d5047a2dfc4b4886f015608bc18c88330fee2abc3f78309056608d428d420f92d2055c02982af16563f8c304820f16f908f6029823d16fa2cac30488d513f508f60298b2b1ec222ac400823d11be27ea11ec05316560b5c3a38fe30479055e07d816122ca15c40ab423b96fe08ec84f8b7c84772dfc16e903f20de2aba119c23313f6037c13a8a008467014c11d854504661e14002423380c608ec4fe804f13fe08cc4e3848b212e27e44eb84c9086d08ee11989c7009e27fc45f886f140240fc4eb82d7092a08a44da423383ea27ec02789ff117e018c2a285210f5621147f48fb314021b9443789fd08d208cc4bd89d684671eac4228fe91f66280421c85210e6a08bc2e6815b1cc2097c95f8e32809f07d4027823313f2014c36089fb0422280437b8fad060a211c4e38fcf07863e644eb4233809e07d44fd821114021504031847304660b4498784db0d760c144e386f101ee21c429c824b275908ce4fd8ff90f550846716823713f20b5c16d84eb13ae271c35d823b26ae3d3c12c404f83ea018c1088fe322062e94168804f227a08f411986c11c5a2a9c57c423d96e636bc5bf404fa2060b447f1804f155e2dcc118c55116fd013e88182d11fc608c402782339c5a2de2027c6db051e440c16881610d822ac4489842b249e013a118ce2d156908460fa81611fc6440c18590d7174a0b441078211155a2e545444211851e14a2107caf3155e225c5b9420b80a61e2400241f787862be20fac053002d07be30f801c80c7014c031801716d5018e0f7805316de07d45778b2700c627dc0fb8b690d820c1489e8aaa83ef018c7f189f683eb018c4fb81ef16de134455386c11fc62da20f7c0630c1227da031c053164e018c577913503de2dba031c053164e07d45b88063226a2dba0fac05320062c9a0f7c0530a42258459391d106362dc4437822f16d9018e86e8b6d0a8a018c02986e50e6a2c9c041830321b203a41128e5c80c7014c3728735164e0b4416c939301262aac101806283d718ac00e41a38d161a340d141d99cc232f41c38e5e83af00e401d8750839302e470f81b71bd5071612c871304a1070e02287508383014c39a878300e906be35b86b104b106b6095939c83572e842cf832f26d106a63a88f950d59066e1bc819a834b163473541a39d72337c1c38ec2833f04942d941938bd619a20c7c12b0b91061e3728c3a81ab35b475580d5049a39620c2c24f040609247348e431cb235b406a82328307088c0298783003239aa0b7c05302de169c1278183121a1e243888053121a1e143958f7b0e662f7c7d1818b000e4c847a783c7149e067422a857e830705bc7a791ff030314cc5af814282df48ac0fb875080eb011403a416b82de3842029c16b054e0cd4174805282df077c00e41678ea21ab44e793350461058e7bd91ff0c02180c48084d90a31014e0b1805324f24a62029c16f00a648ac0b3892482df05bc0b1405382c6014c0b7cf592531014e029833302c60aa463f927507ea0f941f7818106460ca432a803102de2f6c0f782568303014c6e7416f87de0fd41998655092d058e0b180530009058e0b7816b02c505be120882d04824a647a68f9525a2183419989cf05c5059e120816f04a1058e0d7833a826b341c0f08e6281fb0b94549813c81e70ccc07940f9877e4f0a06dc27304f60942022cde9124a3d6408380f923d2320c07e82a926fa1c7409a859f04b20adc16180450cfa08645368c7f05c501166f4892526da010476183af1346036c13a8044826b249430280fd0c59041e492860501fa268207cc925040237a407e937d01f103f60838de9124a3d641fb83ef07ca188c3108de9124a05fc6418c7f057a03f432385df0b7a2622087c1830309041e6f489251eb20f941fb83ef07ea188c3108333025624940bf83c7116a191c2de8ec31c22337c75c8ed5069638f207ec12b116902e69438e63033e3822054c6f106120a749d64063854a4eb200ec0a904fe399400e8ecd1da21a1403140a98172005c13f8e65044e0074766827f1cca3af40608d4b019233646e4820f021202a2071c2090d5902a674a827f1cca3af46e480c71a12)) (q (ReplayFast.packedGroup 6 0xae602989408567014c52642b180a6252a00cc05300310ab60298b3c8553014c52342a780a6279a14fc05315350a6e0298b368523014c5a2427f80a62cfa13ec053168d09ee0298a4884ef014c571427580a627a2139c053153909c60298b4084df014c5a7425f80a62b9212cc053153d095e0298b48849f014c5a6424b80a61e22123c053136509160298aea8483014c51a423d80a62a1a11dc05315c108e60298ae68467014c48a423180a61e0a117c0530f0108ae0298784844b014c3c3421180a627c2107c05313d907de02989ea83d7014c4ea41c380a627ca0b2c05316b505660298aa48293014c5a9414180a62d2a090c05316a9041e0298aec81db014c57440e980a62a82045ca2101b9002e00585050a22142c28b800101d20fd47a7922b0256022a074c0011e9e002c09581668017002c7a780e900024c9c3a8898107c103a6000800b1e9e48ac22f83d317c60b0c0e081c503850096345810680173d3c07483f507d2002c2d2800100161ac422f80470d5a020456580250382243c2ee86a281d3014c1fa80e901d600644e740eb88e612ac7ad40e987c60fcc28c80cf80a61422066c3af002d02960b880a48167014c3c4890d01fe47fc6f440a58ad605ec2aa40839f36005a027c3bb2356005a021c4a30d22119a016c4491b89005e021802d002e013c06f8063010602944eb89ff09a202cc4fc8ab7261d02ce00b80df0106010c031802d014a27fc268804f172a275a052d143002d010e00b80b3014a010c01689fd024a03a45c040b3814a00b430489fc805b013c0528043005a2bd40fa8083063608a452d406382e221ba016c043005a07d43f68082805b010c0fa8083002e013c48d886f226a2bda00bc053002e00b40278af900c6048c021915d0dfd018e0168a01005a3f8c5bc851d0992152c4238fcf00c618245c24063805a3f8c5bc81f7009f013c02181f5041e03340fa804f01661cd4021812b041e020c11181e716ca14cc41c80630f5621444008319063a0b4414580cf220627fa067c1f50086013c107808303ce2d9407682d904622aca027c1f50106029406789fd01d603b4604804e81d702945b1862b03dd013e05280cf13fa00b45c1804f17021b94095873503ea020c0f3852116c616bc11e40cf814a00b48da8b82809f033c02180eb009d033e052802d170604ac07580cf13f903ae02181f5047502ce1228042814b0504090814913ae03ac02180a504661bec4ff40a5808604840a489d7025603ac39a80a50cba08cc30d80b3003a19e431541498086052416981590472020a0acc0df01d505260528121138e05068a180ea824303ac090804302820b640ac414181d6029406f8083008608bc290913506362acc54486e5028103ae029802d0cba186c00e80eb140205243c2898a8293014c315853308ea05948de84de81d7010c01680a5023e2ad2052c65d005a02940758b670c3207aa075c0530cba02940fa8785010600b40758af91b9e03b40a440eb814a00b407581499f5e2802075c0530246010c16a8339002f005c04140a58086029407591350243037c04140eb80a6010c052804f0dee19742788658814b029406f830b0106148490988471f9e03ac37c89d681d70294021830b079208ca052c0df0de209740218083029203ac090942b0c62010c32780a500c50486041821105a203dc152819909ce0a9448d85210de2113490988451e8e208409082f30ea508460218159010503ae18d82d502461cb4426822b203e3d1c3f780eb1f990526029865d00861e248428af705aa40f20a0c7350b5e193c0314121a7da20bc31893b500c5047e07782d90f7d03361228224805b014c00b8053019a1d1c3c2802d1b9d033600080cd005a36a2066c223008500b6021822303ea03340168042819b05840298043002e020c3fe80530086005c04189d705ae03344fc84c90a3a45fa066c48b0086033413a8210819b014c00b80430e8e0892050c1d50039025605f86748087014c0508b3103ea020c04a85310a662ca45928f03108e3f3c0218409165d010e3048042812b025483380428143450c021409582c2010e02981f51276028404a804310de18f2021c05303ea020c02180a1012a033443c891f108e2c9408f8471165e49849958b28823f014c0fa8083019a21e448f884710322c941408062819b014c0fa8083008604ac08f89e4812b014c050804313ca07d40418b2d2182247c4258875012a04843a287890c62120a04ac05303ea020c5928493108e206428f846b165a02844f280cd012a480c0318307076e43f2090c12b01da050430d8ddd07de3792050c053008604ac4f281f50106028408fc53301da04fa050c053166207d402189e501062c9443c84930226211c54c8fcf01422cbc31e926108122ca2050c9750087014c4f281f501062b7c02192e51661010e02989e515be07d4041804301422cbc31e8fad108a3d1c8b78a99184a227a050c053127621ba021c05303ea020c56f8b2d218210ca016c05304221d1c04182410a3a13247818845108e3fa440c8fcf1e123ecc3938247138e092c47a88f705ba2b443a78149048a454c82b84f7023e04843c2813d008611ac55486df0dba0d643198d83014218641ec802d0f25091e1088747044a014c3a382450f0a0cf2120c21104823f8c3048b768483014c09587470106) (q (ReplayFast.packedGroup 6 0x73404686ed002e0c2c1c481df1cbd016e03e805b08be154c23080171ebe019a02dc0b900fa016c03b83e908ba005c033cca51b8e0e246e1405b817201f434e807707d2117400b805b00bf32f40e48e6280b701f434280b900ee0fa422e801705fa0bec1ef83ed007e1a7434880470cba028402d8bd317aa32ec0408223050a04dc02f80b704320d1417a405b803a17e4033806922962e4c3e787470f5e03640fc805b18e631c41428f251d11016e02d8be081b3393c1c48e4a814301f434880a080ef02e401f807d0d220074342869d0cba469403b837d019a036470f81d51c39036606c8e631cce161456140d983aa02f48ac8d3880ef005c7af846305f60bf420285f900ee033665e81d5197502e603e86910d3a00740668017018e1a74348801d026a0e2406c80c30172340a06cc0b91cbd033600e81350b0a19741be80c10b62175442c8f6d0e96031e65e81e11935030665a8e1f018633ba05ccf4f0ea101f600082f90bc6022c020807d0172287c0bd85a90d4603047af917b09ae0ecc53884c1024e03747a986b3121d030600582f8817300042f1808b000e038c351408b8116161c4ae408b997a33540638c9a80b71bdc118404d8d2208aa021c2311b9d00ce003801d00320b9c9978d6d006616642cd815f009a397a019c019000e4cbc0b380470066010c38b825a808717b432b822e80671c443e880d9045d001e08c80070d1600cc2cb81370032010c62083248087001c34582e6806714f42a0822a800f006493c80070a7a14fc60e8c4318e606dc17382230d220acc13d843918dd001e0038119026e006401981f50086016c045809705ce31047218f8d02da08aa045c01924f24df47268e431c9e37cc0db826680b70fbc5ac839926fa30cc05c40438232010c15f8019018100ce02d81f50065016e3488019019a016c2f140338232006493c8039011600cc08487f500e642bc916825104b6318435993d526d24df43858188811704245ed4033827204dc348810b01163da493c81090206094412d859f0066288487486e7037d022e259847306ce0eaa019c59f027204dc7b482531442144c1b886e71e4608c2003c1190066042c0198019000e071c045922d27aa022c0fa87f5002e00645ac82e70345022e019801924f2071c08c808b0d22154c1cc8c5f12a602e62dc824b0dca08aa045c01924f2001c05c8119027204dc04580db021a0dbc9f783ab07ea039a086c01924f2001c05c808b038e24e40fa817481cf0d7c7b540db8a7a14fc0ba8c6e8117006493c808b183a0744621408b8066046409c813724f2022c7ce83ab179212cc1b882531ed206bc08480a50936096a045c67b0066006400381c7023204e409b83f506be1ef42d083951ed2084c084810303ea2f6c2dc875b088e08c2019c007038e046409c81370032010c06d808b0066043417c83b31fa60fd41af85a109720dcc95d8f6902aa4dac31240338d22317c019408b8116046206dc1190086006462184e5008600cc060c5e305f2016e03e83f50082026a019c139026e0fbc34885531112121c1b34007823204e409b801900b6310c6208e631ed200cc021808b000e130492183b307ea16843e0408b89ca010a003c119008604e409b8f6902fa022c003801100260dcc53883b1098a1a442a985a10f2a1b8c112408ba83a4eba019d279003237d408c8d6d00663104621810900aa396c0dd810b02063b6c9d787c704ba1ec43f580e7053211ec37b93ce80b707140e3801924f224e408c81c700b601540b0810b007242bc09c813724f2030499c808b07ea025c25081d1016a34ca045c05503ea00e4857801924f2022c1d5836f0e460dac95d867b01b6085a045c35f0cdd016e0be8119027204dc0218305084e032408682f917a62f5403e805b07ea010404543058232010c00c9279057e24e2045c2a106ce16847b4802109820dc404591ac857f04e409b83ef0d22317c15f8367073a121a15fc3ef0d22154c1834043802e1fd402182f907de0afa08cc0191b5204646528363038b1a441734119803236a46058c090072071434583051a4a030408c8dc4860b1a2c18441c5a4f2363400c8da9038a0c340bf8b0a838b071400b830503ea0fbc3c8430d80322614469937c838b49e46c680191b520fd49be8b0a811b02342c881c1850a07140e041bf8f2a08c20dac7230d6a04120d9c1b50366215c65e41b3837e06cc65641b5999637fc0da8e5a8617269413283891c0907261c48e5e817302e40e48e34861307d42cb824b245a1394958890702e203c40fe43079dfa092a066c04301990c166e28dc3070a371a0d1ce611cc60e1472f40438346010a094c1290256073c2b283a685ff198c32f8e6285fb336c75a83891d8d0bee65a8e31071238d217cc3af08ce005a0f2c36f002d066618482a501ee066427386f103c90a8e30d801c81fb137400b40bb8ab203f405d80c71a7d03f61518d5880a7014c07e417380a605ca0f4c05303d10b7e02982de802b014c00a410180a6040217bc0530c0d078e02981e285eb014c31742f180a6264a177c053127d0bb6029849085d3014c17642e780a61152171c05306a50b4e0298bba859f014c46e42cd80a62f320b4c05302d10b2e02986128593014c17342c780a622ea162c0531de50b0e02993da8583014c9df42bd80a6482a15dc05312a1) (ReplayFast.packedGroup 6 0x92a029c24b00a60aec172822b0156139c155807b030e03b203dc48b02820aec8e981990279014e172822b00a6092c14580ab00f204f4146813d09ce1b94179848b00f629d42378a3e80f705c451b4053849601ec055822b00a60aac2738171030d01ee115807982960662029c05305ca21342458ff7162501de11390b0802b4c8c25984ab0eda107c00b80770446005463640778a22143c6228c49070a2412036cf4d1eee03ac1fc406b819e029a033c1cb00ce0082020c3af002e01ac0368041198101b61c2838b197d01ae1d780171ce6330c1c38e7080cf033c23c8133016e18fa02fc0751f6a03fa02dc4e5002d01663d686e303e5012e98185ea80931ab430086030ada159408b8bcb0a3100a6356922b0c02180c2b68565022e03ca007c01f02ce04ac4e786ad0ea2033c9be81d703ea011c7849095001e01bc0848999245a42bc00b8251050a0adc01483bb24fa086448e8449089610d417b8997071a2eba020ce6f071239ca015d1ff121900a61f683df050a04fa013c5951855007e00c801f00b200a41b384730fea0fd4020862b03da00ac01382a10d164cbc03a402780b2007c01483f5004d00ae2d082eb09720dcc2f5866e805300a417c801f0b2e00ac00f805900b6012c6218c41009236a202dc01f00b22f4c5ea80491949012e064836318de31b4024c137064900ae00f868b1cd63b0c0648cde8053007c02c83ef004e01648de801e804f1a4403e401f80b2007c013803f019e012c014932f00b601ac02f801700920c7c01591a5027202fc09b845d08b607fc06d404980b601640138029265e01ac02f80171cbe00747318585197a007c1c7820d078e116c733806711da001417785ad101a1bdc53b402b80b6390c0bb8cbd00d6397c015833f00b2009c997805f002e398c01f801f008e027c024807b00da0f1c22d88ed000a20143c580d3012e0bbc7c4840e80db016c721809f00f632f4024817700d6397c02c802700524cbc7318bc700ee01b41348f63030a158c440819c80db016402d8cbd009201ac72f802b004e4cbc02f806c80ef32f472f802b067e398c3cc879b0f16201c06a835080d73d3c013405b80b2009c997801f00b607ec1f48397013e02f4050404b804e016462080eb009500a6014802700d601dc7a78e631c3e007406680e51cbd01de013932f00b101ae00e80cd004e007c02c80bd013e07ec025d32f00b500a602c8027003e0e5c8d283c7265e016402d857e804f007c00e8059134a1ab41cb8027044e08840ef80bd00b624646998209015e17e41008deb00962e4c3a3816b0d2e154c115402780b21ab44d29335139e007c0238027040601dc2dd8029036601ac10084bd03fe005c18f83a3026e02fc38782790e7206d437a838103ea0bb2014c9cf266a1ab40138d6d00ee26946fa802900b2007c1cb80790f8e1f243d8880d010e02147928e58810b16ec02c821b0c1e0a1404240879ada397c00e815f0c3e0fc2042c201063d01e600e921b1be901de00e86ad00b2009c1018e67003e0e5c6fa858f134a00a402f8265034e494403c402780b2007c3568397004e005c02f8e6b0d2e00ca013c9a51c3e012c0ca801d1bea00a41be921d0f921e74036401f8bc6007c00e8077134a1ab406482091ada37d47338201004e163c0ca8e1f18564b6a03bc059265e3d3c17c401f803e0df402c85e3003a398466a891d0442075472682091d7e0804719914b0faa210403c932f1d75007e02c85e3003a005c04281d500ee31bc6368cd5123a3714726838f04120f1c6ba8ebf04020814719914b0f9e201c7a7801f1d5e02b41f893b080ef007404281d5044201dc02c85e3019210d45e98bd5134a028465d8ca50412336c10082050bf232d46688b2110d21e3c40a826319924cbc14283e305f1021603b85e300b239840ec84490342002c0fa80aa80ef089c2258e6080b3031c0d280c701ce038c05c808b07d601dc06083a5010e48ac64c890102de08ac105816317be1b9404281530592016420b810517e60d72043c605010e08240e7820501b10306213855325e2030c67440b9874a022c3958119032e154c060822b040a022c08c81970aa60e943958209010e05b404982010172092a071c3a50116038c395810d032e03fc10480870aa602cc115816d040a024a060c72b01820e9208cc1a5018d04361d280e30e56030606381a5040202e6060801d018e022c34b80b9036204d2071c0e30c55039e62080c317b9038e063808b0d220692063c08b197a326c06381dd03a600746568cbb1f6a47fc03bc3e70d1a1a4403b405b80b60b9a06dc00503d20366176822a814f02047bb80bf0251028600e89a503aa469465d405b84460be4050805b19a6117c22c8461014e2f1c00b92bb193e0db408082cd0692028c13f405b8442088c17c80a117a62f5466f805b0d2205f400e89a503aa00fc65d936d010208040ff831f033e04dc0a2816d05e9028611082f9017a001402d8691003a077c0ea80a101b20e3c13040d988ba080406c8016814335146a4809f1a660e248d2808d88ba005a03ece6b19be01d405e838f1aa101de22e84a3002d01a63aa822a80cf0bfc733866d1d8d016e05c807d0d221a7402d86ad1232154c03383df266a059c4e781c10061019e03e869d00b602e434889190aa61ab400e933504ca26940b389cf072e)))) (q (q (ReplayFast.packedGroup 6 0x4e2a2802d003e004c021860900f2024a021cfaf003e004c37484e7005a010c0378c2710a21ea42248065019e221c4a487968087007c00986e9054a05c42738043007217ac7db813901f60bcc0ae9321003223f40b380490c59010e0f3802d0026010c2a2807913b1010e37480f702e2139c03285450a66050c3828797276e233c2858071007a109c26284cf184e06041b4884910220e442e290c9009a1a4441780c68027010c009807d02ae03ec02d806f00e200841e981e70159016e02180cb002601f40ab80851e06211c2ed829d00b601cc01d8039007a0a2421681810159016e02180cb002601f40ab80851e0621147f4829d01ee00b402a805b011e0a1c369808b046e26b2047c0851e06214440088f880b7015405480128087004c032802d0a8a0a7483f813b00b6023c613844910a21ea4068821d0086432c6e787570589032e06784db0a62223c6308473002603dc01680cb110e131403980b88197151437881828117022c4f1407d853a2f6a009c0650a8a00b40098a95226a01f44e1844322ca3f8c0b0809d151e228406540ad9606000c4ec4085962a000c4ed407d93860354545402d803e08cc016813b011e01f411d800900de09042248909184d01f6119802d078e22e412f807d05a6034a03ec02d09ce3edc8008da50556130c89282f3264100b603280db03d608cc2a2810905e2122c12f8f0310a21ea403e823b01c201840318005089a089c0688085011e00b203ec0db0a8a0bc4245825f021201940f580ad00e201f2056c4431e06212440884c9056a0d2435d83930b8a04540c8823d0226041a03ec10901b61514178848b078e0394221825f1e0621443d4810b019e01940f5806f0482038c047879700fa1aec0738107022608f437480ad0229039e08486e5032202b605685b881cb45ec1418f7080fb151410f83471e0621443d488491022211c7e788450a3a1324085810301b60bc403281eb0466110c15a8071048217ac071808f07a2050c3cb873d09fa0b0c8b986e504ee01f426240e381a24704116827701bf001405b80de81a704ec01c808f1e0621443d4884700ca036c0f5823308860ad48e080cb01a601bc13b809d0c3217ac0f28005027e193485c40db9fc6097c78188491086132411981570c1208f412282d321aa090206ac5331c4502ae26d941c8143079421180958c9a0012049c1eb0026270a03ec36921e6079203cc2ab0916033c0b8801b0026007c11180790ffa01f403083bb010a00b40ae847901f600c454b8a8f0e4a21bc4748004805b14cc38288cf005a185a042c3bb00de015c0288c270892107c8be884b08a618c443a8a27000901f60b8900101ea002203cc22303ce1ff45458079160900b6229801902dd004e03e8fe3010a01f400d8013029a007c6308109117228ac01680bc802701f4042825d0036024c00f853109b6495498786c9019e4f2463084732642094489288d9035a004c07880a1089204bc86783f50129028605593af0d7a290489a89b08127006c5ed930f0d76136c298825d02860474093912524ce1c1407a886500de133c613884510923d1c4218f0727b22782042c48b00fb021403e828d051e1824520408580fa02141468a3a810b0a3c12e801b0a3a3c0c4258875010a056c22682d105c60b7c47488310e4a18c40494085800a006c14584c90a3a2f6c12e808510de0b8c414408580361474264828f04ba0b7c414407d8036148403e89270b9a3fdc996800505a20b6c10e8411126d01f600d852100fa1734002808513b644d418b8b1510de2c5a042c25d003613247fb8f0324220b8c424806310862ecc4f0407d82c2459488182d11fee28c40448009006b014400f401b803628f2000c0010009006e00d80352286277201ac07d0ff6210c11c8147010a2c6c60282930122028401a8b1081434c3c63086bb1e7a02f201ac23916360a4c3fd88430ff23f3c2ed801b125614943f184cd0d82259c7d38a9108fe1c0436c86d5058a00d42e385cf0e4a20f430a873c810b006c03180050472021408f8a90810b01e400d407d8472006c03e89dd01420b6454880d50526021206acaf10471028611c801b0e860e0c548808580f22c6a03ed143003708e458e8a3d01b6006c5488a390c12277200dc0850002021406a8b0901ee036c11c8a3d045224b407d8157128a277416080a301ca01c402e806f004213fc00d8be880bb03dc4a280710dd20a9427382f3019e131402e80e3022a02843d6818b00f9039605184351451038e05b85dd02f1021611c8a3d0452021206ac239147a08a406a8085077614cc229800b00320fec78c80071cd5035611c8b1d01aa1c9c5d48afe81bf02fc0f280c281b72c6c06d82d10582440c4ee40db947a08e41148b1d221e22ac40090bc81b3028406140d585ba40344ee4017813e079400b408584560064735405383ca107a002c08500a60012042c0df0109034e293914c819b142c2864023824e4a12008c0110045032629980f880e70df403940c786fa11a200bc3b3002d030e1d5801681830eb400b40bf88ae005a05ec355002d02e61ca8016816f17a400b40af8bc2005a056c39b002d02ae1d0801680df01bc00b407180e2005a053c373002d02861b88016813f138c00b408b9646041a043c3030446006472e408583ea08ac002407d80521814007407b8cba) (ReplayFast.packedGroup 6 0x4b400d82230442003400a800b1ef2004404c800504f610e400e801300410076006801500163de42998c6f000e21b448e801d00da07547264021848e01846e2400980a2002405a401b801a005400585330776054c1fd811901320454058809501ea17ac35b8104801305848b28051001100561518025044e0044006811d07ea0f94020801501d6006c02b80b10042030c01584af019603c40714021801a089c008802507ea010400d805500a20054085844b00ee37dc7378d3d052a388401b80272571006e012800d044e00441fa804100720054040812b004211e400d844b18de043c011401b802a181401280eb07ea0474008800d005e030c01584af019603c4104801b00cd00be01283f50022003403e8479002a03ac01884b9021e037200ac025001a089c00883f5008200e41fb812b023a005449281a31796254c49c928b065600ac05381e501c61d5403f802f1f1900ae008800d01ce030c04f807a802b0094006822700220fd4020803907ca0fdc09581370272033c00a804b187d00961138011001a0094070802b245606e409c85a30cca33e499080c5198900ae00680250286168409640258022003404940118032004401282271cd500460128011001a00cc5294011804a004401580fd025600ec01a40118a7a1504008403b801a12a425984cb09b231b43b680a8806b00ac0128597029a04ac0978533001a041c0648127024a00d402790db08960ddc0ae80e0806b00d405a402b8056003401d872b01ae1d3201dc025044e14cc015800d012e0304099808f00d6003a012c02b001a14cc00080250076036c00583f9077a4cbc0a5402580020034012804d01fe0234098882c804b0004006800b004a3de40869279121900ae0578049001600ac01d80bd021100ae2998075005649e4081402b80ea1674005800d105a0fe402685b50056081c0ed40af800201260aa8049015e006407e80bda65e003a057c04901fa112c00683fd017a4a3c00f4049809202bc06885970236047400c84d912020442068c0190e550126024801901834cbc35640498032165c095811d01a6045c1f283f707ea112c006803101a204d40248759019e051c99184b30181055600682270032398207ec5970285039e07e80c281c7197460040cb8cba032a070c65d01cd004e0718012800b038400240db81b60012043c087002501b6157806c802b197400a40ad815a0012057c65d015d054e47d80048087010c002406b855e01aa02ec05d0009016602c801280671974019414d8cba213a088c111002502ee05d800480bf017c002406380c600120a5c2af0351002e005800480eb01d40024147852e004a012c025000905161578166828719747ab414186ea004a09fc999002504f650a80048273197426341378cba3dea09ac8e3002504ce157903682630abc7ca412f8cba3dfa095c65d0af504a661e8012823f1ce4009411d8cba3e8a08dc65d17bd04664628004822f197480e4115a3220012086c2af07b5042e32e91fe821320ac00241078cba475a082c8730009040e135801281f722d400940f9a0ee004a079c2af058103c686c801281db425c00940eb855e3d6206bc2af1e99034e1da8012819b188400240c78cf60012059c64b00090236320800480e7191c00240698c860012033c65d0cb501363528004808b188c002403b8d160012018c12b002500ae121801280530adc00940118cba08aa006c0110a66050c0088019001a1d447a78b5e801b00c400c8011005600342a9813a801b00640088031005614cc06b80b3009a1b94273800d02c6007c01d80cc801b1b940188011003205bc014800c805700ac6f4403180321a4431180452642007a008c01907de019c0b392d1019e019c1f78019011a059c1f493f5003e07d404c804707be285c416803100e603b403480110eae057410980fb037901ce00c8072811b019c00c83ef001e4b4443d4011803200441f6897726ea1d7c981406783ea03c4095801907de011c1ef83ed01a61d6408181cd01d6019c0468005044e031c1158c5918ae25da063c12b0a82195c18191cd057a041445a40678256034c075806702e6193c06340678256034c07c847700ce08c463f40678256034c075810307be0fb43ac80f100320fbc0238067040e03cc7b3890f020b092417940eb896a03aa033c103039a0f7c1f680d3003e03c4991809900320fbc0238067033616dc00641038256034c1f78019142e03e6067897681a7007c04c801907de1cd406980ed105a01ce0468685260601ca069c01f01e21cd44e993210b4e034c84a40f5804607f2079c0050456089c30d8e8281e300641f7800e81db08ac41640eb897625da065c0fd013e032a073d27323fe1112071c301026228142d940e18d5249ec03a40298b2e00943138f570051024e1fe8f4f0125014e04f805281b7002c41540d98d4e001205cc12f017102ee33d80ba817f02fc00240d5852608a472d40d382120952068c18f0025032e002824b114d02de0e58012815f05ec2bd9270815b02dc05f80168153112c06040938d5625bc24c811a811f3124629866118a9022e1818012810b40fc009407d896213040614079887e112414d40718d520012037c2211b51019625286a30009016e05b800480a702bc06c404383ca02fc8ee401b8776014a009c01303ea006a016c45f0009)) (q (ReplayFast.packedGroup 5 0xa3c4e4400f8012000c7fc8fac801300140f38a0a800f00140fa8bfe800707d4001820f000e018c00782cf01d200440fa80630242460445188a91f62122c12b88a50fce176c37080ef0556002435d8255046a09b40c6814f22de027405182710002025410c80290429002600281f500c6048414d85230012292c1384011800a07d403181212302228c4548fb10916095c2ed80ef053645ec15580e504b600f435d8523029e02b40518270801f07d40018007091600140fa8003000e018c09087270536149c107825708da021409180f3001e003413880a30e1207c43dc8150801f001404281f504ae0a6c03c834909de4d82006c4e7017e003a001c00500060a9c0068011002e211c7e793610025005e0028493054d0046008800503861b8415384430422134461482e1002b00c400582d1023d004600282a70886122c0fb92ad108e20641eb8281068e0d2400482748017001400081f5001608c403a803f2536026c05b882c801b001400182a70886147c031821109a215244238fcf26524d84094816880070014008800103ea000c156806303c601bc15440038022110c249884710324ca41eb82810d760d1c987800300c609f413783490011000e00884430926211c40c93290d764c3c6af83b705020f5c001826f26560592001c6bb261e000400a8003001a093c1a48042802b01bc16340118a42474400884430926044c42380139032110c99483d705021aec1a3930f01f209cc12c83490d8200240ac4011800a14848e88011053e2254089809d0202109c22480a08023001400081f5055201bc04281e2801f001407b81e50a7e016c00480170dd20a9478a803d0d7e1f5a003c007041d003613a80030521002e00282e90462017a003c005000e0a6a004c09f01bd001e0488148800b006400680150016004400281a30012003400a800b00223de40168007001e0114066810d002603640a0823100a60162009c007001a00540058f79001e043401880cd008a002400285330412031c03980bb18b20f9407d400f800e00240068015001600440028041005a0194038913b0c16004c05982310036003a003c00d002a002c008800500820024299802d000e019403883f922761ab41de8013003602cc118401b8022003403e8f79013e030c25f80570f5a14d40c94013805a003403480530461001e00a800b00220034002804124f6005403a80070279002600680150016004400281a301060292002c015005a0034111800502f605fc02382b100ea24e406384490872013c15c4005802a002c008800d05f2088c1108015005a0acc002801b001a00540058f790011001600680150016) (q (ReplayFast.packedGroup 4 0xc008917b027e001c4dd82d903ea28e40438bc2802300140fa800f001a1cc4001822303de14ac00c8eaa801f002ca05800280170014293800303ea286c005854708e63184987853109b64f2435d800d200e224444e8fe910023d845638a1d139a03dc14e80ab17e6298c05c400d800a4c3c23980cf006206ac0f7400b83ea286c001847b099a1b04007800b270e03e4006400f800a07d450d86c100063bfc44e8801081626ea005c1f514361b042668003001603b4006c9cd27b24fcc4414009801a002400181e70fda001489a806301da2afc16c80010116088c72e400d800600340fa8182801b001400680090006122c0f380891e06214440086cf010a41cc560400d800600240f3800505b20034987848b0d763f54165400d800a03bc16c899d01110026006800900c6000c11181e7000a283444689c8801b00240318003010a003c0028001091628240b8822322fe3104267800d00b9003e00282d703ce2832004c00909a2003c008930f0d762a9c09480148023001400782d1001213440018a090a962144400801315e20a2c149801b0022000c11180f7047e005c24f401ba79e00040a24017800a09348bd80191d5626e2009c00f05a2004c07b829d027e03e411f91ec8027001400484d1000628242a58851100200460028af103ce) (ReplayFast.packedGroup 3 0x14000939705450006000801f000a058409d803922b24592000c00503ea000c004800100c6001c042800b140e28744e687271165002e0008007010a018c001800503ea0b3c111800b0e4e22345d48aba801700140fa82cf28061fe47e787f71e8e2e7456b942309f24412003c005091627141558063000607d4396800b05aa001c5d48b9c80170014396800300c607d45038a1d05ae2ea2003c90b0fe622446164001800a000c0fa800b140e2e6c00681230fca001c000829d01aa26ea006c00503ea002c5cd8a070006088c56d8b9d01da04a4003873105b21e82005c00503ea002c048800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35209 : (runProg 6 (evenMask 217) (s35209,get4 s35209 0) p35209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h30 h62 h64 h76 h78 h84 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1186 87),Z5284,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1994,(R Z6244 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2712 113),Z7448,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1408,(R Z5412 u84 84),Z1408,Z1408⟩,⟨Z2177,(R (R (R Z6599 u30 30) u64 64) u94 94),Z2177,Z2177⟩,⟨Z2871,Z7682,Z2871,Z2871⟩⟩,⟨⟨(R u107 Z558 107),Z4492,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1612 87),Z5728,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2315 109),(R (R Z7001 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4636,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1840,Z5811,Z1840,Z1840⟩,⟨(R u113 Z2521 113),(R (R Z7277 u64 64) u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5309,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2046,(R Z6348 u64 64),Z2046,Z2046⟩,⟨Z2763,Z7506,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z305 8),Z3881,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u76 Z1445 76),Z5667,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u43 Z2222 43),(R (R (R Z6755 u30 30) u74 74) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2888,(R Z7765 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u45 Z633 45),Z4524,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1658,Z5749,Z1658,Z1658⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7057 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3103⟩,⟨⟨Z991,Z4696,Z991,Z991⟩,⟨Z1879,Z5836,Z1879,Z1879⟩,⟨(R u113 Z2554 113),(R Z7317 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3738,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1286 90),(R Z5370 u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2063,(R (R Z6458 u30 30) u94 94),Z2063,Z2063⟩,⟨(R u87 Z2817 87),Z7553,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z363 8),Z4220,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1509,Z5686,Z1509,Z1509⟩,⟨(R u107 Z2239 107),Z6823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z2958 62),(R (R Z7785 u30 30) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4562,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5769,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7128 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z1007,(R Z5207 u84 84),Z1007,Z1007⟩,⟨(R u109 Z1930 109),Z5865,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3799,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1366,(R Z5390 u84 84),Z1366,Z1366⟩,⟨Z2092,Z6552,Z2092,Z2092⟩,⟨Z2843,(R (R Z7654 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R Z4304 u84 84),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨Z1585,Z5709,Z1585,Z1585⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6892 u30 30) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u43 Z3018 43),(R Z7822 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R u76 Z804 76) 78),Z4594,(R u78 (R u76 Z804 76) 78),(R u78 (R u76 Z804 76) 78)⟩,⟨Z1779,Z5791,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7179 u16 16) u30 30) u74 74) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3258⟩,⟨⟨(R u22 Z1111 22),Z5265,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1975,(R Z6105 u16 16),Z1975,Z1975⟩,⟨Z2662,(R Z7392 u16 16),Z2662,Z2662⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1190 87),Z5288,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2017,Z2017⟩,⟨(R u113 Z2719 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,Z5654,Z1412,Z1412⟩,⟨(R Z2203 u74 74),Z6638,(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨Z2876,(R (R Z7700 u30 30) u94 94),Z2876,Z2876⟩⟩,⟨⟨(R u76 Z608 76),Z4500,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u87 Z1616 87),Z5733,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2320 109),(R (R Z7005 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u90 Z929 90),Z4652,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1853,Z5818,Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R Z7295 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u8 Z1218 8),(R Z5355 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2050,(R (R Z6368 u30 30) u94 94),Z2050,Z2050⟩,⟨(R Z2783 u86 86),(R (R Z7522 u30 30) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z326 u23 23),Z3885,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1452 90),Z5672,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2226 107),Z6779,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,(R (R Z7772 u30 30) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4532,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1668,Z5755,Z1668,Z1668⟩,⟨(R u109 Z2356 109),(R Z7062 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u62 (R u45 Z3111 45) 62)⟩,⟨⟨Z995,Z4720,Z995,Z995⟩,⟨Z1883,Z5842,Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1335 90),(R Z5375 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2067 8),Z6470,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2821,(R (R Z7597 u30 30) u94 94),Z2821,Z2821⟩⟩,⟨⟨(R u8 Z372 8),Z4234,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1515 u94 94),Z5690,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2243 43),(R (R Z6830 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2982 90),(R (R Z7789 u30 30) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R Z746 u16 16),Z4569,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,Z5774,Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R (R Z7140 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z1068 u23 23),Z5250,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,Z5972,Z1949,Z1949⟩,⟨Z2645,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3821,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1383,(R Z5396 u84 84),Z1383,Z1383⟩,⟨(R Z2100 u72 72),(R (R Z6574 u30 30) u94 94),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,(R (R Z7658 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z512,Z4471,Z512,Z512⟩,⟨(R u87 Z1600 87),Z5713,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2299 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3035 107),(R Z7836 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u76 Z810 76),Z4602,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1784,Z5796,Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R (R (R Z7206 u30 30) u74 74) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3263⟩,⟨⟨(R (R u22 Z1121 22) u30 30),Z5270,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z1982,Z6122,Z1982,Z1982⟩,⟨Z2671,Z7399,Z2671,Z2671⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1195 87),Z5294,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2022,(R Z6284 u16 16),Z2022,Z2022⟩,⟨Z2731,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z251 8),Z3873,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1422,Z5658,Z1422,Z1422⟩,⟨(R u43 Z2210 43),(R Z6688 u64 64),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2880,(R (R Z7735 u30 30) u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4512,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1625,Z5738,Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z7026 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3089⟩,⟨⟨(R Z958 u23 23),Z4672,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1862,Z5823,Z1862,Z1862⟩,⟨(R u49 Z2530 49),(R Z7302 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1236 87),(R Z5359 u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2054,Z6412,Z2054,Z2054⟩,⟨Z2787,(R (R Z7532 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),(R Z4192 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1477,Z5676,Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R Z6792 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R Z7777 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4540,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1672 u94 94),Z5760,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7067 u16 16) u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z999,(R Z5197 u84 84),Z999,Z999⟩,⟨Z1887,Z5847,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R Z5379 u84 84),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨Z2077,Z6477,Z2077,Z2077⟩,⟨(R u87 Z2828 87),(R (R Z7601 u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4244,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1572,Z5697,Z1572,Z1572⟩,⟨(R u43 Z2248 43),(R (R Z6848 u30 30) u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z2993 u126 126),(R (R (R Z7793 u30 30) u64 64) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z750,Z4574,Z750,Z750⟩,⟨Z1755,Z5779,Z1755,Z1755⟩,⟨Z2478,(R (R (R Z7144 u30 30) u64 64) u94 94),Z2478,Z2478⟩,Z3237⟩,⟨⟨(R u22 Z1096 22),Z5255,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨Z2649,(R Z7373 u16 16),Z2649,Z2649⟩,Z3501⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3827,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1388,(R Z5402 u84 84),Z1388,Z1388⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6582 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,Z7668,Z2859,Z2859⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4475,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1604,Z5719,Z1604,Z1604⟩,⟨(R u45 Z2307 45),(R Z6958 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3044 107),Z7843,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u76 Z822 76),Z4612,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u107 Z1818 107),Z5801,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2513 113),(R (R (R Z7257 u30 30) u74 74) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3298⟩,⟨⟨(R u87 Z1178 87),Z5274,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1986,Z6154,Z1986,Z1986⟩,⟨(R Z2678 u84 84),(R Z7410 u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1199 87),Z5303,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2032,Z6312,Z2032,Z2032⟩,⟨(R u62 Z2748 62),(R Z7482 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 Z291 78),Z3877,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5663,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2216 43),(R Z6712 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2884,(R (R Z7739 u30 30) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z616 76),Z4516,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5743,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R (R (R Z7044 u30 30) u74 74) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3099⟩,⟨⟨(R u87 Z980 87),Z4684,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1870,Z5828,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1278 u26 26),(R Z5366 u84 84),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2058 8),Z6432,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),(R (R Z7536 u30 30) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z356 8),Z4212,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1504,Z5681,Z1504,Z1504⟩,⟨(R u107 Z2235 107),(R Z6805 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2942,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z712 78),Z4552,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1676,Z5764,Z1676,Z1676⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7098 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1003,(R Z5202 u84 84),Z1003,Z1003⟩,⟨(R u45 Z1892 45),Z5856,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2604 113),(R Z7357 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5385 u84 84),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨Z2083,(R Z6492 u64 64),Z2083,Z2083⟩,⟨(R u87 Z2833 87),(R (R Z7634 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4276 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1578,Z5702,Z1578,Z1578⟩,⟨(R u107 Z2271 107),(R (R Z6852 u30 30) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3007 43),(R Z7802 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z773,Z4586,Z773,Z773⟩,⟨Z1772,Z5785,Z1772,Z1772⟩,⟨Z2484,(R Z7162 u64 64),Z2484,Z2484⟩,Z3242⟩,⟨⟨(R u22 Z1102 22),Z5260,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1967,Z6014,Z1967,Z1967⟩,⟨Z2653,(R Z7384 u16 16),Z2653,Z2653⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1395,(R Z5407 u84 84),Z1395,Z1395⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6592 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2867,(R Z7677 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z551 107),Z4480,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,Z5724,Z1608,Z1608⟩,⟨(R u45 Z2311 45),Z6979,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3056,(R Z7848 u64 64),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4626,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1830 107),Z5806,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2517 113),(R (R (R Z7261 u30 30) u74 74) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3308⟩,⟨⟨(R u87 Z1182 87),Z5279,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1990,(R Z6218 u74 74),Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z7429,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z1187 87),Z5285,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1995,(R Z6246 u16 16),Z1995,Z1995⟩,⟨(R u113 Z2713 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1409,(R Z5414 u84 84),Z1409,Z1409⟩,⟨Z2178,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2178,Z2178⟩,⟨Z2873,(R Z7684 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u76 Z596 76),Z4494,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u87 Z1613 87),Z5729,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2316 109),(R (R Z7002 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z883,Z4640,Z883,Z883⟩,⟨Z1847,Z5813,Z1847,Z1847⟩,⟨Z2522,(R (R Z7282 u64 64) u74 74),Z2522,Z2522⟩,(R Z3313 u126 126)⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5352 u84 84),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2047,Z6352,Z2047,Z2047⟩,⟨Z2772,Z7507,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z309 8),Z3882,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1446,Z5668,Z1446,Z1446⟩,⟨(R u43 Z2223 43),(R Z6767 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R (R Z7769 u30 30) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u45 Z634 45),Z4526,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1659,Z5751,Z1659,Z1659⟩,⟨(R u45 Z2334 45),(R Z7058 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3104⟩,⟨⟨Z992,Z4700,Z992,Z992⟩,⟨Z1880,Z5838,Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1287 90),(R Z5372 u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2064 8),(R (R Z6460 u30 30) u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2818,(R (R Z7569 u30 30) u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u8 Z365 8),Z4224,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1510,Z5687,Z1510,Z1510⟩,⟨(R u107 Z2240 107),Z6824,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 Z2963 62),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R u78 (R Z722 u74 74) 78) u94 94),Z4564,(R (R u78 (R Z722 u74 74) 78) u94 94),(R (R u78 (R Z722 u74 74) 78) u94 94)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5770,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7129,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z1008,Z5247,Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z5867,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2626,Z2626⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3800,Z139,Z139⟩,⟨Z1371,(R Z5391 u84 84),Z1371,Z1371⟩,⟨(R Z2097 u72 72),Z6560,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2844,(R (R Z7655 u30 30) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4312 u84 84),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1588,Z5710,Z1588,Z1588⟩,⟨(R u107 Z2276 107),Z6897,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3028 107),(R Z7829 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z806 78),Z4596,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1780,Z5792,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R (R (R Z7187 u16 16) u64 64) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3260⟩,⟨⟨(R u22 Z1114 22),Z5267,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1976,(R Z6108 u16 16),Z1976,Z1976⟩,⟨Z2665,(R Z7393 u16 16),Z2665,Z2665⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1191 87),Z5289,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2018,Z2018⟩,⟨(R u113 Z2720 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,Z5655,Z1413,Z1413⟩,⟨(R Z2204 u74 74),Z6648,(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨Z2877,(R (R Z7701 u30 30) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z609 76),Z4502,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1617,Z5734,Z1617,Z1617⟩,⟨(R u109 Z2321 109),(R (R Z7006 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3079⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4656,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1856,Z5819,Z1856,Z1856⟩,⟨(R u49 Z2526 49),(R Z7297 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1219,(R Z5356 u84 84),Z1219,Z1219⟩,⟨Z2051,Z6384,Z2051,Z2051⟩,⟨(R (R Z2784 u86 86) u126 126),Z7525,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z340 87),Z3886,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 (R u76 Z1455 76) 90),Z5673,(R u90 (R u76 Z1455 76) 90),(R u90 (R u76 Z1455 76) 90)⟩,⟨(R u107 Z2227 107),Z6781,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R (R Z7774 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4533,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1669,Z5756,Z1669,Z1669⟩,⟨(R u109 Z2357 109),(R Z7063 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 (R u45 Z3113 45) 62)⟩,⟨⟨Z996,Z4726,Z996,Z996⟩,⟨Z1884,Z5843,Z1884,Z1884⟩,⟨Z2574,(R Z7335 u16 16),Z2574,Z2574⟩,Z3408⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1337 90),(R Z5376 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u8 Z2068 8),Z6472,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2822 87),(R (R Z7598 u30 30) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4236,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1516 u94 94),Z5692,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2244 43),(R (R Z6839 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2987 90),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z747 u16 16),Z4570,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1748,Z5775,Z1748,Z1748⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7141 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 Z1082 87),Z5251,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,Z5976,Z1955,Z1955⟩,⟨Z2646,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2646,Z2646⟩,Z3496⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3823,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1384,(R Z5398 u84 84),Z1384,Z1384⟩,⟨(R Z2101 u72 72),(R (R Z6576 u30 30) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2852,(R (R (R Z7659 u30 30) u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z525 43),Z4472,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z5714,Z1601,Z1601⟩,⟨(R u45 Z2300 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),Z7837,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 (R u76 Z815 76) 78),Z4603,(R u78 (R u76 Z815 76) 78),(R u78 (R u76 Z815 76) 78)⟩,⟨(R u43 Z1789 43),Z5797,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R (R (R Z7218 u30 30) u74 74) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3295⟩,⟨⟨(R u87 Z1175 87),Z5271,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1983,Z6132,Z1983,Z1983⟩,⟨Z2675,(R (R Z7402 u30 30) u94 94),Z2675,Z2675⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1196 87),Z5297,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2025,(R (R Z6292 u16 16) u64 64),Z2025,Z2025⟩,⟨Z2734,(R Z7473 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z260 8),Z3874,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1431,Z5659,Z1431,Z1431⟩,⟨(R u43 Z2212 43),Z6696,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2881,(R (R Z7736 u30 30) u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4513,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1630,Z5739,Z1630,Z1630⟩,⟨(R u109 Z2325 109),(R Z7030 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3091⟩,⟨⟨(R Z959 u23 23),Z4676,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,Z5824,Z1863,Z1863⟩,⟨(R u49 Z2531 49),(R Z7303 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5362 u84 84),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2055,(R (R Z6414 u30 30) u94 94),Z2055,Z2055⟩,⟨Z2789,(R (R Z7533 u30 30) u94 94),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z346 87),Z4206,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1489 u30 30),Z5677,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4542,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1673 u94 94),Z5761,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7073 u30 30) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1000,(R Z5198 u84 84),Z1000,Z1000⟩,⟨Z1888,Z5851,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5381 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2078,Z6478,Z2078,Z2078⟩,⟨(R u87 Z2829 87),(R (R Z7602 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1573,Z5698,Z1573,Z1573⟩,⟨(R u43 Z2250 43),(R (R Z6849 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2999,(R (R Z7794 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z752,Z4576,Z752,Z752⟩,⟨Z1756,Z5780,Z1756,Z1756⟩,⟨Z2481,(R Z7157 u64 64),Z2481,Z2481⟩,Z3238⟩,⟨⟨(R u22 Z1098 22),Z5257,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1964,(R (R Z5994 u30 30) u94 94),Z1964,Z1964⟩,⟨Z2650,(R Z7374 u16 16),Z2650,Z2650⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3828,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1391,(R Z5403 u84 84),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6584 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2864 u64 64),Z7673,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4476,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1605,Z5720,Z1605,Z1605⟩,⟨(R u45 Z2308 45),Z6961,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3045 107),Z7844,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4618,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z5802,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2514 113),(R (R (R Z7258 u30 30) u74 74) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3299⟩,⟨⟨(R u87 Z1179 87),Z5276,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1987,Z6160,Z1987,Z1987⟩,⟨(R Z2679 u84 84),(R (R Z7414 u30 30) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1200 87),Z5304,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2038,(R (R Z6314 u30 30) u94 94),Z2038,Z2038⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7487 u64 64),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3878,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1440 90),Z5664,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2217 43),(R (R Z6722 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2885,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4518,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5744,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2329,(R Z7053 u16 16),Z2329,Z2329⟩,Z3100⟩,⟨⟨(R u87 Z981 87),Z4690,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1873,Z5829,Z1873,Z1873⟩,⟨(R u113 Z2551 113),(R Z7314 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3721,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1281 90),(R Z5367 u84 84),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2059 8),Z6440,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2810 u23 23),(R (R Z7537 u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z357 8),Z4214,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1505,Z5682,Z1505,Z1505⟩,⟨(R u107 Z2236 107),(R (R Z6809 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2946,(R (R Z7782 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R u78 (R Z718 u74 74) 78) u94 94),Z4554,(R (R u78 (R Z718 u74 74) 78) u94 94),(R (R u78 (R Z718 u74 74) 78) u94 94)⟩,⟨(R Z1677 u94 94),Z5765,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7109 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3153 u126 126)⟩,⟨⟨Z1004,(R Z5203 u84 84),Z1004,Z1004⟩,⟨(R u109 Z1918 109),Z5857,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z7358 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5386 u84 84),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨Z2086,(R (R Z6498 u30 30) u94 94),Z2086,Z2086⟩,⟨Z2834,(R (R Z7643 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z449 65),(R Z4286 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1579,Z5704,Z1579,Z1579⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6853 u30 30) u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u43 Z3009 43),Z7805,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z774,Z4588,Z774,Z774⟩,⟨Z1774,Z5787,Z1774,Z1774⟩,⟨Z2485,(R Z7171 u64 64),Z2485,Z2485⟩,Z3244⟩,⟨⟨(R u22 Z1105 22),Z5262,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1969,(R Z6028 u64 64),Z1969,Z1969⟩,⟨Z2654,(R Z7385 u16 16),Z2654,Z2654⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3835,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1397,(R Z5408 u84 84),Z1397,Z1397⟩,⟨Z2155,(R (R Z6594 u30 30) u94 94),Z2155,Z2155⟩,⟨Z2868,Z7678,Z2868,Z2868⟩⟩,⟨⟨(R u107 Z554 107),Z4484,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1609 87),Z5725,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2312 45),(R Z6981 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3061,(R Z7851 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R (R (R Z7262 u30 30) u74 74) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3309⟩,⟨⟨(R u87 Z1183 87),Z5280,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1991,(R (R Z6230 u64 64) u74 74),Z1991,Z1991⟩,⟨(R u49 Z2688 49),Z7430,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1188 87),Z5286,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1996,(R Z6248 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2714 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3860,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1410,(R Z5416 u84 84),Z1410,Z1410⟩,⟨Z2198,(R Z6626 u64 64),Z2198,Z2198⟩,⟨Z2874,(R Z7686 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z597 76),Z4496,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1614,Z5731,Z1614,Z1614⟩,⟨(R u109 Z2317 109),(R (R Z7003 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3076⟩,⟨⟨(R u22 Z895 22),Z4646,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1849,Z5815,Z1849,Z1849⟩,⟨(R u49 Z2523 49),(R (R Z7289 u64 64) u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1216 22),(R Z5353 u84 84),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2048,Z6356,Z2048,Z2048⟩,⟨(R Z2781 u126 126),Z7508,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨(R u76 Z1449 76),Z5669,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u43 Z2224 43),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2890,(R (R Z7770 u30 30) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4528,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1660,Z5753,Z1660,Z1660⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3105⟩,⟨⟨Z993,Z4708,Z993,Z993⟩,⟨Z1881,Z5839,Z1881,Z1881⟩,⟨(R u113 Z2556 113),(R Z7332 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3758,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1293,(R Z5373 u84 84),Z1293,Z1293⟩,⟨(R u8 Z2065 8),Z6466,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2819,Z7573,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z366 8),Z4228,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R Z1513 u94 94),Z5688,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2241 107),Z6826,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2970 u26 26),(R (R Z7787 u30 30) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u78 (R Z723 u74 74) 78) u94 94),Z4566,(R (R u78 (R Z723 u74 74) 78) u94 94),(R (R u78 (R Z723 u74 74) 78) u94 94)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5771,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R (R Z7138 u30 30) u94 94),Z2435,Z2435⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z1009,Z5248,Z1009,Z1009⟩,⟨Z1939,Z5870,Z1939,Z1939⟩,⟨Z2628,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z1377,(R Z5392 u84 84),Z1377,Z1377⟩,⟨(R Z2098 u72 72),(R Z6568 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R (R Z7656 u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4469,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1591,Z5711,Z1591,Z1591⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6900 u64 64),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3031 107),Z7833,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u78 Z807 78),Z4600,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1781,Z5793,Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R (R (R Z7193 u30 30) u74 74) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3261⟩,⟨⟨(R (R u22 Z1116 22) u30 30),Z5268,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1979,Z6116,Z1979,Z1979⟩,⟨Z2666,(R (R Z7394 u16 16) u64 64),Z2666,Z2666⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1193 87),Z5291,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2020,(R Z6264 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2725 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1418,Z5656,Z1418,Z1418⟩,⟨(R Z2205 u74 74),(R Z6650 u64 64),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨Z2878,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z610 76),Z4504,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u87 Z1618 87),Z5735,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2322 109),(R (R Z7007 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3083⟩,⟨⟨Z936,Z4660,Z936,Z936⟩,⟨Z1858,Z5820,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1220 8),(R Z5357 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2052,Z6392,Z2052,Z2052⟩,⟨(R (R Z2785 u86 86) u126 126),Z7526,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z3954,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u76 Z1458 76),Z5674,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u107 Z2228 107),(R (R Z6784 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u109 Z657 109),Z4534,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1670,Z5757,Z1670,Z1670⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7064 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z997,Z4728,Z997,Z997⟩,⟨Z1885,Z5844,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R Z7338 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1342 90),(R Z5377 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2069 8),Z6474,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2823 87),(R (R Z7599 u30 30) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4238,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1517 u94 94),Z5693,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2245 43),Z6842,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2988 90),(R (R Z7791 u30 30) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z748 u16 16),Z4571,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7142 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u87 Z1083 87),Z5253,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,Z5980,Z1956,Z1956⟩,⟨Z2647,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3825,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1386,(R Z5399 u84 84),Z1386,Z1386⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6578 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,Z7661,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z530 43),Z4473,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1602,Z5716,Z1602,Z1602⟩,⟨(R u45 Z2301 45),(R Z6945 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3041 107),(R Z7839 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 (R u76 Z816 76) 78),Z4604,(R u78 (R u76 Z816 76) 78),(R u78 (R u76 Z816 76) 78)⟩,⟨(R u43 Z1801 43),Z5798,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2511 113),(R (R (R Z7229 u30 30) u74 74) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3296⟩,⟨⟨(R u87 Z1176 87),Z5272,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1984,(R (R Z6136 u30 30) u94 94),Z1984,Z1984⟩,⟨(R Z2676 u84 84),Z7405,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1197 87),Z5298,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2026,Z6296,Z2026,Z2026⟩,⟨(R u62 (R u22 Z2743 22) 62),Z7474,(R u62 (R u22 Z2743 22) 62),(R u62 (R u22 Z2743 22) 62)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z3875,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5660,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2213 43),(R Z6708 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,(R (R Z7737 u30 30) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4514,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5740,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u109 Z2326 109),Z7032,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3093⟩,⟨⟨(R Z962 u23 23),Z4680,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1867,Z5825,Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R Z7304 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R Z5363 u84 84),Z1254,Z1254⟩,⟨(R u8 Z2056 8),(R (R Z6416 u30 30) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2795,(R (R Z7534 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨(R Z348 u72 72),Z4208,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1490 u30 30),Z5679,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2233 107),(R (R Z6797 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2934 113),(R (R Z7779 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4544,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u94 94),Z5762,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7086 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1001,(R Z5199 u84 84),Z1001,Z1001⟩,⟨Z1889,Z5853,Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5382 u84 84),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨Z2080,Z6482,Z2080,Z2080⟩,⟨Z2830,(R (R Z7603 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),(R Z4268 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1575,Z5699,Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R (R Z6850 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z758,Z4578,Z758,Z758⟩,⟨Z1768,Z5782,Z1768,Z1768⟩,⟨Z2482,Z7159,Z2482,Z2482⟩,Z3239⟩,⟨⟨(R u22 Z1099 22),Z5258,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1965,(R (R Z5996 u30 30) u94 94),Z1965,Z1965⟩,⟨Z2651,(R Z7377 u16 16),Z2651,Z2651⟩,Z3506⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1393,(R Z5404 u84 84),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6586 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2865 u64 64),Z7674,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4477,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u87 Z1606 87),Z5721,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2309 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3047,(R Z7845 u64 64),Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4620,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z5803,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2515 113),(R (R (R Z7259 u30 30) u74 74) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3300⟩,⟨⟨(R u87 Z1180 87),Z5277,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1988,(R Z6168 u64 64),Z1988,Z1988⟩,⟨(R Z2680 u84 84),(R (R Z7425 u30 30) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1201,Z5306,Z1201,Z1201⟩,⟨Z2043,(R (R Z6316 u30 30) u94 94),Z2043,Z2043⟩,⟨(R u22 Z2750 22),(R (R Z7492 u30 30) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u90 (R u76 Z1442 76) 90),Z5665,(R u90 (R u76 Z1442 76) 90),(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u43 Z2218 43),(R Z6732 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2886,Z7754,Z2886,Z2886⟩⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5746,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),(R Z7054 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3101⟩,⟨⟨(R Z986 u84 84),Z4692,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1874,Z5831,Z1874,Z1874⟩,⟨(R u113 Z2552 113),(R Z7315 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),(R Z5368 u84 84),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2060,(R Z6448 u64 64),Z2060,Z2060⟩,⟨Z2815,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z359 8),Z4216,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1506,Z5683,Z1506,Z1506⟩,⟨(R u107 Z2237 107),(R (R Z6820 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2947 62),(R (R Z7783 u30 30) u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),Z4556,(R u78 (R Z719 u74 74) 78),(R u78 (R Z719 u74 74) 78)⟩,⟨Z1678,Z5767,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7112,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z1005,(R Z5204 u84 84),Z1005,Z1005⟩,⟨(R u109 Z1924 109),Z5859,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2614 113),(R Z7359 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R Z5387 u84 84),Z1360,Z1360⟩,⟨Z2087,Z6518,Z2087,Z2087⟩,⟨Z2840,(R (R Z7652 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z455 u74 74),(R Z4294 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1582,Z5706,Z1582,Z1582⟩,⟨(R u107 Z2273 107),(R (R Z6854 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),(R Z7816 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z775,Z4589,Z775,Z775⟩,⟨Z1775,Z5789,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z7172 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3246⟩,⟨⟨(R u22 Z1107 22),Z5263,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1972,(R (R Z6066 u30 30) u94 94),Z1972,Z1972⟩,⟨Z2659,(R (R Z7387 u16 16) u64 64),Z2659,Z2659⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R Z5409 u84 84),Z1401,Z1401⟩,⟨Z2175,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2175,Z2175⟩,⟨Z2869,Z7679,Z2869,Z2869⟩⟩,⟨⟨(R u107 Z556 107),Z4488,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1610,Z5726,Z1610,Z1610⟩,⟨(R u109 Z2313 109),(R (R Z6983 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4632,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z5808,Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7264 u30 30) u64 64) u74 74) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3310⟩,⟨⟨(R u87 Z1184 87),Z5281,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1992,(R Z6236 u16 16),Z1992,Z1992⟩,⟨(R u49 Z2694 49),(R Z7433 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1189 87),Z5287,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,(R Z6256 u16 16),Z2006,Z2006⟩,⟨(R u113 Z2718 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,Z5653,Z1411,Z1411⟩,⟨Z2202,(R Z6628 u64 64),Z2202,Z2202⟩,⟨Z2875,(R (R Z7699 u30 30) u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u76 Z599 76),Z4498,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u87 Z1615 87),Z5732,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2319 109),(R (R Z7004 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z907 u26 26),Z4648,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1850,Z5817,Z1850,Z1850⟩,⟨(R u49 Z2524 49),(R Z7293 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5354 u84 84),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2049,Z6364,Z2049,Z2049⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7511 u64 64),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z318,Z3884,Z318,Z318⟩,⟨(R u90 (R u76 Z1451 76) 90),Z5671,(R u90 (R u76 Z1451 76) 90),(R u90 (R u76 Z1451 76) 90)⟩,⟨(R u43 Z2225 43),(R Z6775 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2891,(R (R Z7771 u30 30) u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4530,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1661,Z5754,Z1661,Z1661⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7061 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z994,Z4712,Z994,Z994⟩,⟨Z1882,Z5840,Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R Z7333 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1306,(R Z5374 u84 84),Z1306,Z1306⟩,⟨Z2066,Z6468,Z2066,Z2066⟩,⟨(R u87 Z2820 87),(R (R Z7588 u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u8 Z369 8),Z4232,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1514 u94 94),Z5689,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2242,(R Z6828 u64 64),Z2242,Z2242⟩,⟨(R u90 Z2976 90),(R (R Z7788 u30 30) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨Z1731,Z5773,Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R Z7139 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3211⟩,⟨⟨Z1042,Z5249,Z1042,Z1042⟩,⟨Z1943,(R Z5968 u16 16),Z1943,Z1943⟩,⟨Z2643,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2643,Z2643⟩,Z3493⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3820,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1378,(R Z5393 u84 84),Z1378,Z1378⟩,⟨(R Z2099 u72 72),(R (R Z6572 u30 30) u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,(R (R Z7657 u30 30) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),Z4470,(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1599,Z5712,Z1599,Z1599⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R Z6908 u30 30) u74 74) u94 94),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3033 107),Z7834,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z809 76),Z4601,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1782,Z5795,Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R (R Z7201 u64 64) u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3262⟩,⟨⟨(R (R u22 Z1119 22) u30 30),Z5269,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1981,Z6120,Z1981,Z1981⟩,⟨Z2668,(R Z7395 u16 16),Z2668,Z2668⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1194 87),Z5293,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2021,(R Z6276 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2726 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1420,Z5657,Z1420,Z1420⟩,⟨(R Z2206 u74 74),Z6674,(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨Z2879,(R (R Z7734 u30 30) u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u76 Z611 76),Z4510,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1621,Z5737,Z1621,Z1621⟩,⟨(R u109 Z2323 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3087⟩,⟨⟨(R Z957 u23 23),Z4664,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1859,Z5822,Z1859,Z1859⟩,⟨(R u49 Z2529 49),(R Z7301 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1221 8),(R Z5358 u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2053 8),(R Z6400 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R Z2786 u86 86) u126 126),(R (R Z7531 u30 30) u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4190 u84 84),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1466,Z5675,Z1466,Z1466⟩,⟨(R u107 Z2229 107),Z6788,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7776 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4536,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1671,Z5758,Z1671,Z1671⟩,⟨(R u109 Z2360 109),(R Z7065 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z998,(R Z5196 u84 84),Z998,Z998⟩,⟨Z1886,Z5846,Z1886,Z1886⟩,⟨(R u49 Z2578 49),(R Z7341 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1348 90),(R Z5378 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2076,Z6476,Z2076,Z2076⟩,⟨Z2827,(R (R Z7600 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4240,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1518,Z5694,Z1518,Z1518⟩,⟨(R u43 Z2247 43),Z6843,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2992 90),(R (R Z7792 u30 30) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z749 u16 16),Z4572,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1754,Z5778,Z1754,Z1754⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7143 u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z1093 u86 86),Z5254,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1959,Z5984,Z1959,Z1959⟩,⟨Z2648,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2648,Z2648⟩,Z3500⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3826,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1387,(R Z5400 u84 84),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6580 u30 30) u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,Z7667,Z2856,Z2856⟩⟩,⟨⟨(R u43 Z531 43),Z4474,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),Z5718,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2306 45),(R (R Z6950 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),(R Z7841 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z819 78),Z4608,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1815 107),Z5799,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2512 113),(R (R (R Z7248 u30 30) u74 74) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3297⟩,⟨⟨(R u87 Z1177 87),Z5273,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1985,Z6148,Z1985,Z1985⟩,⟨(R Z2677 u84 84),Z7406,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1198 87),Z5299,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2029,Z6304,Z2029,Z2029⟩,⟨(R u62 Z2745 62),(R Z7478 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u78 Z282 78),Z3876,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1435 u26 26),Z5662,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2214 43),(R Z6710 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2883,(R (R Z7738 u30 30) u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4515,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5742,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R Z7033 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3096⟩,⟨⟨(R u87 Z979 87),Z4682,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1869,Z5827,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z7310 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1275 u26 26),(R Z5365 u84 84),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2057,Z6428,Z2057,Z2057⟩,⟨Z2808,(R (R Z7535 u30 30) u94 94),Z2808,Z2808⟩⟩,⟨⟨(R u8 Z354 8),Z4210,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1503,Z5680,Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6801,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2937 113),(R (R Z7780 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z699 78),Z4550,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1675 u94 94),Z5763,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7087,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1002,(R Z5201 u84 84),Z1002,Z1002⟩,⟨Z1890,Z5854,Z1890,Z1890⟩,⟨(R u113 Z2603 113),(R Z7354 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 (R Z1357 u74 74) 90),(R Z5383 u84 84),(R u90 (R Z1357 u74 74) 90),(R u90 (R Z1357 u74 74) 90)⟩,⟨Z2081,(R Z6490 u64 64),Z2081,Z2081⟩,⟨(R u87 Z2831 87),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z429,(R Z4274 u84 84),Z429,Z429⟩,⟨Z1576,Z5701,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R (R Z6851 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z772,Z4580,Z772,Z772⟩,⟨Z1769,Z5783,Z1769,Z1769⟩,⟨Z2483,Z7160,Z2483,Z2483⟩,Z3241⟩,⟨⟨(R u22 Z1101 22),Z5259,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1966,Z6012,Z1966,Z1966⟩,⟨Z2652,(R Z7379 u16 16),Z2652,Z2652⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1394,(R Z5405 u84 84),Z1394,Z1394⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6588 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2866 u64 64),Z7675,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z4479,(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u87 Z1607 87),Z5722,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2310 45),(R (R Z6973 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3052,(R Z7847 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4624,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z5804,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2516 113),(R (R (R Z7260 u30 30) u74 74) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3307⟩,⟨⟨(R u87 Z1181 87),Z5278,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1989,(R (R (R Z6198 u30 30) u74 74) u94 94),Z1989,Z1989⟩,⟨Z2681,Z7428,Z2681,Z2681⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1212 22),Z5307,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2044,Z6332,Z2044,Z2044⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R Z7503 u30 30) u94 94),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u8 Z302 8),Z3880,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1443 90),Z5666,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2221 43),(R (R Z6739 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2887,Z7755,Z2887,Z2887⟩⟩,⟨⟨(R u45 Z631 45),Z4522,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1656,Z5747,Z1656,Z1656⟩,⟨(R u45 Z2331 45),(R Z7056 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3102⟩,⟨⟨Z990,Z4694,Z990,Z990⟩,⟨Z1876,Z5834,Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R Z7316 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1284 90),(R Z5369 u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2062 8),Z6456,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2816,Z7552,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z360 8),Z4218,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1507,Z5684,Z1507,Z1507⟩,⟨(R u107 Z2238 107),Z6822,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2952 62),(R (R Z7784 u30 30) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R u78 (R Z720 u74 74) 78) u94 94),Z4560,(R (R u78 (R Z720 u74 74) 78) u94 94),(R (R u78 (R Z720 u74 74) 78) u94 94)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5768,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7117 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z1006,(R Z5205 u84 84),Z1006,Z1006⟩,⟨(R u109 Z1925 109),Z5863,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3797,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1365,(R Z5389 u84 84),Z1365,Z1365⟩,⟨Z2089,(R (R Z6536 u30 30) u94 94),Z2089,Z2089⟩,⟨Z2841,(R (R Z7653 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R Z4296 u84 84),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1584,Z5708,Z1584,Z1584⟩,⟨(R u107 Z2274 107),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),(R Z7817 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z776,Z4592,Z776,Z776⟩,⟨Z1778,Z5790,Z1778,Z1778⟩,⟨(R u49 Z2496 49),(R (R Z7176 u16 16) u74 74),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3252⟩,⟨⟨(R u22 Z1108 22),Z5264,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1973,(R (R Z6068 u30 30) u94 94),Z1973,Z1973⟩,⟨Z2660,(R Z7388 u16 16),Z2660,Z2660⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3854,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1407,(R Z5411 u84 84),Z1407,Z1407⟩,⟨Z2176,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2176,Z2176⟩,⟨Z2870,(R Z7681 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u107 Z557 107),Z4490,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1611,Z5727,Z1611,Z1611⟩,⟨(R u109 Z2314 109),(R (R Z6992 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4634,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1838,Z5810,Z1838,Z1838⟩,⟨(R u113 Z2520 113),(R (R Z7271 u64 64) u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3311 u126 126)⟩,⟨⟨(R u87 Z1185 87),Z5282,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1993,(R Z6240 u16 16),Z1993,Z1993⟩,⟨(R u113 Z2708 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35209 ok35209)
