import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310388927) (lf 140753461166140) (lf 57349)) (node (lf 125906229502117) (lf 878307492936286266) (lf 125906229502117) (lf 125906229502117)) (node (lf 1107986125593821334) (lf 7600842277067709333544) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728711) (lf 8560027915313891016712) (lf 1728711) (lf 1728711))) (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 819749693805658128) (lf 1400875) (lf 1400875)) (node (lf 35738356244535) (lf 7822257252446690033710) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 1044912086343680012) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637770711055) (lf 6420223625954293252120) (lf 34637770711055) (lf 34637770711055)) (node (lf 140750441922736) (lf 9372062987713613070400) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906726059) (lf 747687701855387684) (lf 15906726059) (lf 15906726059))) (node (node (lf 972861642219094152) (lf 927848735823216664) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816619602099) (lf 7822176178857304195102) (lf 102816619602099) (lf 102816619602099)) (node (lf 182524299526156) (lf 1098994318964588586) (lf 182524299526156) (lf 182524299526156)) (node (lf 1117027414004498612) (lf 801737494722134064) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 100616656707719) (lf 1144021520621748288) (lf 100616656707719) (lf 100616656707719)) (node (lf 66524279119913) (lf 9371783751342576058408) (lf 66524279119913) (lf 66524279119913)) (node (lf 16711885013) (lf 74770817679368) (lf 16711885013) (lf 16711885013))) (node (node (lf 1138699) (lf 3440955) (lf 1138699) (lf 1138699)) (node (lf 8633913991695816810658) (lf 1144009971319816208) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 34638307647519) (lf 7084369478396991160372) (lf 34638307647519) (lf 34638307647519)) (node (lf 16443580645) (lf 140753327194124) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 9371720692151699734552) (lf 96218744414351) (lf 96218744414351)) (node (lf 1026930679425286276) (lf 950350790235832332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927759) (lf 1153019372147982372) (lf 7449927759) (lf 7449927759))) (node (node (lf 221197) (lf 954870333990141982) (lf 221197) (lf 221197)) (node (lf 64325255864371) (lf 7084333437505344225310) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 1098994319501459506) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114783975) (lf 8781505959779352690736) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 837753097467133968) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576115755) (lf 9150395803058917769260) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 1153035862943596552) (lf 1810587) (lf 1810587))) (node (node (lf 139277) (lf 3424585) (lf 139277) (lf 139277)) (node (lf 97318390292621) (lf 864793387331960848) (lf 97318390292621) (lf 97318390292621)) (node (lf 106115691307167) (lf 9372062981116543303732) (lf 106115691307167) (lf 106115691307167)) (node (lf 15638257831) (lf 1044913185855340558) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516071190661) (lf 89620398407696) (lf 99516071190661) (lf 99516071190661)) (node (lf 3288719405) (lf 7084369463003828371480) (lf 3288719405) (lf 3288719405)) (node (lf 99135164195684672269221896) (lf 116008006647822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944113) (lf 765703200144965670) (lf 7449944113) (lf 7449944113))) (node (node (lf 104464276209806) (lf 837764099630121004) (lf 104464276209806) (lf 104464276209806)) (node (lf 64324987297813) (lf 7822239229252087496734) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 130849266360380) (lf 696403) (lf 696403)) (node (lf 1153058410315284712) (lf 127550328635448) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 954849988058529808) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222026805) (lf 6715425586424339398702) (lf 35738222026805) (lf 35738222026805)) (node (lf 17181671640) (lf 747674507984289804) (lf 17181671640) (lf 17181671640))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 1117005965339246608) (lf 26941189349415) (lf 26941189349415)) (node (lf 9371810785588751483038) (lf 7822284280641524072506) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 136904835899561) (lf 1062946279015186452) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282175639) (lf 107215269134352) (lf 12282175639) (lf 12282175639)) (node (lf 106114751783085) (lf 9371810764144247308312) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443769540) (lf 116009617260582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2007157) (lf 792726996932493354) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 1368227) (lf 1368227)) (node (lf 34638441930791) (lf 9371900839435329765406) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 5239505895649074839560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 208915397509180) (lf 1071961172301299772) (lf 208915397509180) (lf 208915397509180))))) (node (node (node (node (lf 155655) (lf 1153061708850118846) (lf 1099008064604766276) (lf 155655)) (node (lf 8412526037914533249156) (lf 1116999922454822970) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 31339772813353) (lf 6862999535715749363752) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 747672308692598792) (lf 1630359) (lf 1630359))) (node (node (lf 110511187370119) (lf 3506485) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884532267570048622626) (lf 927836086473162768) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356211759) (lf 7600923345159537033262) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 1044912086343712780) (lf 1990891) (lf 1990891))) (node (node (lf 44531361898505) (lf 3408241) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943849737030778894) (lf 7084306412609045069848) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 17181450416) (lf 950352988990685192) (lf 17181450416) (lf 17181450416)) (node (lf 16846250155) (lf 6567806592340562624548) (lf 16846250155) (lf 16846250155))) (node (node (lf 118757524668552) (lf 1144021517937393688) (lf 118757524668552) (lf 118757524668552)) (node (lf 133603213615283) (lf 6641602572536254922782) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465414) (lf 116010288382000) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1117027413064843444) (lf 1044931877552980016) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 1597587) (lf 3178761) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 954876383787122766) (lf 127005338427527) (lf 127005338427527)) (node (lf 66524816023577) (lf 9150449844055423057960) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777817) (lf 140746615619592) (lf 1777817) (lf 1777817))) (node (node (lf 9597722763) (lf 3244351) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 900818886352863248) (lf 1417261) (lf 1417261)) (node (lf 96111964126363120197550110) (lf 7379535397975390371892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906676933) (lf 1153011674090078222) (lf 15906676933) (lf 15906676933))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 131403384971407) (lf 7084333434206809341976) (lf 131403384971407) (lf 131403384971407)) (node (lf 5302198343) (lf 116007872430092) (lf 5302198343) (lf 5302198343)) (node (lf 69826438094895) (lf 1071946878650089508) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 499733) (lf 1144021518340046878) (lf 499733) (lf 499733)) (node (lf 29140480991253) (lf 9371729702649489375262) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465225) (lf 127557509644344) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 1153049059767681072) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 954846689523597328) (lf 57728185999399) (lf 57728185999399)) (node (lf 94905178115550791936065562) (lf 9371765739143089799212) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 2056395) (lf 7010402336126691033100) (lf 2056395) (lf 2056395))) (node (node (lf 9463480452) (lf 3391821) (lf 9463480452) (lf 9463480452)) (node (lf 130303739125901) (lf 1116994970222805008) (lf 130303739125901) (lf 130303739125901)) (node (lf 105015911309471) (lf 9371783759039157452854) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 140747018305550) (lf 16577781927) (lf 16577781927))) (node (node (lf 810731505810817156) (lf 92369915805712) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362477615) (lf 9150404799263056248856) (lf 4362477615) (lf 4362477615)) (node (lf 128106595147973) (lf 950356288330924052) (lf 128106595147973) (lf 128106595147973)) (node (lf 202317522337840) (lf 801731996895559718) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 253969) (lf 900814494413422636) (lf 253969) (lf 253969)) (node (lf 99517816152213) (lf 7379535385880762466334) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990867) (lf 134148203995196) (lf 1990867) (lf 1990867)) (node (lf 1153058410180968664) (lf 17180360760) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 13355835527) (lf 3195179) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 783718697226534928) (lf 128104984289447) (lf 128104984289447)) (node (lf 4094124085) (lf 9150395804158429397038) (lf 4094124085) (lf 4094124085)) (node (lf 876645) (lf 6567806579146423091212) (lf 876645) (lf 876645))) (node (node (lf 113811198697611) (lf 3424599) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994343) (lf 1144050653250650128) (lf 34637904994343) (lf 34637904994343)) (node (lf 35738356260921) (lf 7822347331036307374138) (lf 35738356260921) (lf 35738356260921)) (node (lf 1117020816129425576) (lf 81367887446036) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12282224791) (lf 116561319460880) (lf 12282224791) (lf 12282224791)) (node (lf 105564995961004) (lf 9371873814539030609944) (lf 105564995961004) (lf 105564995961004)) (node (lf 8560262142083443769480) (lf 1044951123167608870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8121131061) (lf 93462515351594) (lf 8121131061) (lf 8121131061))) (node (node (lf 55528894308389) (lf 878307492533633076) (lf 55528894308389) (lf 55528894308389)) (node (lf 93696104730989123407757334) (lf 6715389554328785485864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778329) (lf 7674476113383164837896) (lf 778329) (lf 778329)) (node (lf 2089087) (lf 129755525972028) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 17249067201) (lf 140753462198382) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 927847087293972544) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35737953558553) (lf 7084369471799921393704) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 8781397851398063046664) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261111941) (lf 3424567) (lf 110512261111941) (lf 110512261111941)) (node (lf 102816082665643) (lf 810743593928343568) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823350956079) (lf 7822320302841473335342) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 140746884087820) (lf 1990819) (lf 1990819))) (node (node (lf 1140957193) (lf 3506545) (lf 1140957193) (lf 1140957193)) (node (lf 131403519221931) (lf 6420241640352802766872) (lf 131403519221931) (lf 131403519221931)) (node (lf 1663171) (lf 116007604027400) (lf 1663171) (lf 1663171)) (node (lf 130307833233580) (lf 792723698397610020) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 3959676955) (lf 819744752982736926) (lf 3959676955) (lf 3959676955)) (node (lf 8929061901273753084066) (lf 7379472335485979164702) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858300559) (lf 1071972721602969648) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523800691) (lf 855780690384879664) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1144030866671910996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 94300641436780481776877592) (lf 9371873823335123632168) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 680011) (lf 1071931485487333384) (lf 680011) (lf 680011))) (node (node (lf 10403045515) (lf 3408193) (lf 10403045515) (lf 10403045515)) (node (lf 33538124898341) (lf 1144013269854748688) (lf 33538124898341) (lf 33538124898341)) (node (lf 96114251522628260181950494) (lf 7600923348458071916596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369543845) (lf 765690006005432334) (lf 15369543845) (lf 15369543845))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 9150368770466037219352) (lf 131404458745999) (lf 131404458745999)) (node (lf 15503843527) (lf 1044951121422778380) (lf 15503843527) (lf 15503843527)) (node (lf 140203773452463) (lf 1044925280483246116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 878301994170105896) (lf 1302559) (lf 1302559)) (node (lf 33538930286613) (lf 7600869293167915466782) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523123217) (lf 116011227922492) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872496543863466033208) (lf 140749434191922) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 774706000279355408) (lf 57727649128485) (lf 57727649128485)) (node (lf 102816351084699) (lf 9371783753541599313964) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810645) (lf 1062930885315297292) (lf 1810645) (lf 1810645))) (node (node (lf 11543879812) (lf 3359055) (lf 11543879812) (lf 11543879812)) (node (lf 130303739076749) (lf 954868679756480528) (lf 130303739076749) (lf 130303739076749)) (node (lf 140200551866527) (lf 9150449851752004452406) (lf 140200551866527) (lf 140200551866527)) (node (lf 8121032777) (lf 738671706776043540) (lf 8121032777) (lf 8121032777))) (node (node (lf 954862087049461892) (lf 107214061027344) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737416605713) (lf 7600896311467144855576) (lf 35737416605713) (lf 35737416605713)) (node (lf 128106595147913) (lf 129756533260308) (lf 128106595147913) (lf 128106595147913)) (node (lf 202317119488048) (lf 855775192826740774) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 532505) (lf 837765199141748782) (lf 532505) (lf 532505)) (node (lf 99517749035156) (lf 9371783745845017919518) (lf 99517749035156) (lf 99517749035156)) (node (lf 12544308436063486623812) (lf 129756533653572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523833403) (lf 129756331376696) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122313) (lf 3326251) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 864783491727163408) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1153014972490792972) (lf 843843) (lf 843843))) (node (node (lf 113811198828687) (lf 3473755) (lf 113811198828687) (lf 113811198828687)) (node (lf 61027123601455) (lf 6641539518842936737816) (lf 61027123601455) (lf 61027123601455)) (node (lf 4362592305) (lf 7600959383852160712768) (lf 4362592305) (lf 4362592305)) (node (lf 1117020815994978472) (lf 140747420925972) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 1677893641) (lf 139651063988240) (lf 1677893641) (lf 1677893641)) (node (lf 32439284441139) (lf 6346436652957855711262) (lf 32439284441139) (lf 32439284441139)) (node (lf 15772278987) (lf 116009885696042) (lf 15772278987) (lf 15772278987)) (node (lf 136905641320661) (lf 140748897353770) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414891845003001860) (lf 864791194952532022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 135802505322675) (lf 7822194198753371848744) (lf 135802505322675) (lf 135802505322675)) (node (lf 680007) (lf 7674485120582419595272) (lf 680007) (lf 680007)) (node (lf 14093884494345342271550) (lf 140751447654460) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 954870336271843392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 66524279136281) (lf 7084387486198430908456) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 7674638242969750470664) (lf 5973286937) (lf 5973286937))) (node (node (lf 900812293645844612) (lf 3277113) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129205167038635) (lf 900815587817930768) (lf 129205167038635) (lf 129205167038635)) (node (lf 69823216705591) (lf 9150539919346505515054) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852564549) (lf 1153035863212032012) (lf 7852564549) (lf 7852564549))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 7084324427007554584600) (lf 105015240155279) (lf 105015240155279)) (node (lf 117111478853765) (lf 1071972718918615048) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906668716) (lf 1153018272636338212) (lf 15906668716) (lf 15906668716))) (node (node (lf 12550627475) (lf 864777994370547742) (lf 12550627475) (lf 12550627475)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 116010422599730) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 1071953475719888944) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 774702701744422928) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531963) (lf 6715425585324827770924) (lf 1531963) (lf 1531963)) (node (lf 12765696389844098957338) (lf 8560226073697495678984) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 13624500363) (lf 3547567) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 927841584031383568) (lf 26941055082509) (lf 26941055082509)) (node (lf 140200686117051) (lf 9371846808334429126708) (lf 140200686117051) (lf 140200686117051)) (node (lf 7449927719) (lf 78069352562702) (lf 7449927719) (lf 7449927719))) (node (node (lf 5704687637) (lf 3441023) (lf 5704687637) (lf 5704687637)) (node (lf 8781505959783715651726) (lf 7084360455804573614104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729259986953) (lf 1098994316951322636) (lf 57729259986953) (lf 57729259986953)) (node (lf 1076488969238724782) (lf 8781695104366632828964) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 105014032031887) (lf 1116985077504344104) (lf 105014032031887) (lf 105014032031887)) (node (lf 64325255864341) (lf 6863008537417445982238) (lf 64325255864341) (lf 64325255864341)) (node (lf 663569) (lf 127557509644348) (lf 663569) (lf 663569)) (node (lf 136905775554793) (lf 1098976173398392882) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 2617319431) (lf 2617319431)) (node (lf 31339370061833) (lf 837756396002066448) (lf 31339370061833) (lf 31339370061833)) (node (lf 1126004372998078618) (lf 9150485875051465343020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 17248788689) (lf 738667308729532428) (lf 17248788689) (lf 17248788689))) (node (node (lf 43432789811215) (lf 3490127) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 954873077803057168) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 140200551768223) (lf 9371900852629469298742) (lf 140200551768223) (lf 140200551768223)) (node (lf 108807751456828358694338600) (lf 1153012774004375572) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3691241495) (lf 102265520603152) (lf 3691241495) (lf 3691241495)) (node (lf 3288670225) (lf 7379562404179991855128) (lf 3288670225) (lf 3288670225)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846332147) (lf 140748628918310) (lf 16846332147) (lf 16846332147))) (node (node (lf 319523) (lf 900827139535339566) (lf 319523) (lf 319523)) (node (lf 134152566636692) (lf 9150449838557864919070) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704738771141) (lf 130857723125870) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315707) (lf 140753461166136) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 1116985074618007568) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1062946278478315532) (lf 1925349) (lf 1925349))) (node (node (lf 927837191354310794) (lf 3514795) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 61026049810471) (lf 7822131139562495524888) (lf 61026049810471) (lf 61026049810471)) (node (lf 4362543153) (lf 7822347334334842257472) (lf 4362543153) (lf 4362543153)) (node (lf 7181262891) (lf 140747420958740) (lf 7181262891) (lf 7181262891))) (node (node (lf 84628054252196339615170568) (lf 878304192119652376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 92484965266054652776169490) (lf 6862945487022662680606) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5033730061) (lf 950373881993625642) (lf 5033730061) (lf 5033730061)) (node (lf 136905641205941) (lf 1071986465095663658) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 125905692598437) (lf 954870335600754742) (lf 125905692598437) (lf 125905692598437)) (node (lf 135802505322663) (lf 6715398561528040243240) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875)) (node (lf 141304358985919) (lf 140753058463804) (lf 141304358985919) (lf 141304358985919)))))) (node (node (node (node (node (lf 90117) (lf 1153061709118619886) (lf 140753863868476) (lf 90117)) (node (lf 6641602578041397330052) (lf 927848738104918074) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1107989974220062870) (lf 9150368779262130241576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023635) (lf 8781388844198808289288) (lf 2023635) (lf 2023635))) (node (node (lf 79791760605869320014209030) (lf 3326259) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 32438747504683) (lf 837764092583575568) (lf 32438747504683) (lf 32438747504683)) (node (lf 35738356244527) (lf 9150422825756193669166) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990887) (lf 129751767777292) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3342697) (lf 44531361898509) (lf 44531361898509)) (node (lf 61027123585063) (lf 6641584554839210524696) (lf 61027123585063) (lf 61027123585063)) (node (lf 17181450430) (lf 9372062998708729348180) (lf 17181450430) (lf 17181450430)) (node (lf 16846282987) (lf 747687702123823140) (lf 16846282987) (lf 16846282987))) (node (node (lf 118757524684948) (lf 954870333587488792) (lf 118757524684948) (lf 118757524684948)) (node (lf 100617462112403) (lf 9150341752166807830558) (lf 100617462112403) (lf 100617462112403)) (node (lf 182524299477004) (lf 140751649718314) (lf 182524299477004) (lf 182524299477004)) (node (lf 1117027414004367540) (lf 96761050234928) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 1335435) (lf 3293443) (lf 1335435) (lf 1335435)) (node (lf 127005875314855) (lf 954873085252239432) (lf 127005875314855) (lf 127005875314855)) (node (lf 66524279119897) (lf 7379562412976084877352) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368537) (lf 936823494652919816) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 3522875) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 819754091852234768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 69823216672815) (lf 9150404814656219037748) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638241477) (lf 1153052355886694412) (lf 15638241477) (lf 15638241477))) (node (node (lf 82209907429028706310520840) (lf 3219847) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971431) (lf 6641611576436974796824) (lf 131403384971431) (lf 131403384971431)) (node (lf 8412670170696942895236) (lf 950352989259120652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735119) (lf 90163980468260) (lf 8523735119) (lf 8523735119))) (node (node (lf 499739) (lf 1116999920575774750) (lf 499739) (lf 499739)) (node (lf 33538661834789) (lf 7600842271570151194654) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 14160461880) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 17114783927) (lf 1062957276010676272) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 864774695634010128) (lf 26940786663433) (lf 26940786663433)) (node (lf 67624193450027) (lf 9371756731943835041836) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728715) (lf 8781695088973470040072) (lf 1728715) (lf 1728715))) (node (node (lf 3020038157) (lf 3457353) (lf 3020038157) (lf 3020038157)) (node (lf 130304007577771) (lf 900822184887795728) (lf 130304007577771) (lf 130304007577771)) (node (lf 140200686117039) (lf 7084387493895012302902) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577847527) (lf 129751902027790) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108257235077) (lf 107212584452112) (lf 117108257235077) (lf 117108257235077)) (node (lf 26941189333009) (lf 7379517368183718068248) (lf 26941189333009) (lf 26941189333009)) (node (lf 99135754491495030974873608) (lf 116008006680590) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449747505) (lf 792724797640802342) (lf 7449747505) (lf 7449747505))) (node (node (lf 104464276177038) (lf 878304193461829676) (lf 104464276177038) (lf 104464276177038)) (node (lf 93091568025198314593337380) (lf 9150404802561591132190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 942163) (lf 130856044576828) (lf 942163) (lf 942163)) (node (lf 1153058410315284696) (lf 15838183480) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 1116979577059786768) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362575931) (lf 6862999539014284247086) (lf 4362575931) (lf 4362575931)) (node (lf 17181671632) (lf 8560036924712169029644) (lf 17181671632) (lf 17181671632))) (node (node (lf 81605370723245044522893318) (lf 3490133) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637904994347) (lf 1144027563506122768) (lf 34637904994347) (lf 34637904994347)) (node (lf 9371810785588483047582) (lf 9150449853951027707962) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 128108474212521) (lf 801722101290909716) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671546515) (lf 109964249595920) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 7822320290746845429784) (lf 106114751783081) (lf 106114751783081)) (node (lf 7969930299079227113608) (lf 116009617293350) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528306159669) (lf 1062946280491581482) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1400995) (lf 837768497676632116) (lf 1400995) (lf 1400995)) (node (lf 34638307680295) (lf 9372062969021915398174) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406036) (lf 5460866824533992112136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 25502367804) (lf 1098982770468175932) (lf 25502367804) (lf 25502367804))))) (node (node (node (node (lf 155659) (lf 1148555360443678910) (lf 1099008067020685416) (lf 155659)) (node (lf 8412526040113556504708) (lf 1144021520219095098) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 31339772813337) (lf 7084360464600666636328) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 747672308961034248) (lf 2023575) (lf 2023575))) (node (node (lf 110512261111943) (lf 3522869) (lf 110512261111943) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 954857684640038928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738356211743) (lf 7822284274044454305838) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 129751767810060) (lf 1925315) (lf 1925315))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510375) (lf 7822176175558769311768) (lf 97318524510375) (lf 97318524510375)) (node (lf 565315) (lf 950356287525617672) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 765702100633337892) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269787) (lf 878294296917508126) (lf 1269787) (lf 1269787)) (node (lf 102816619585683) (lf 6715389548831227346974) (lf 102816619585683) (lf 102816619585683)) (node (lf 100948774286038799349235726) (lf 950367285326413872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2023543) (lf 129754183696432) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1117005970372755534) (lf 127005875298439) (lf 127005875298439)) (node (lf 66524279021593) (lf 9371810772940340330536) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 936823494652952584) (lf 16711885001) (lf 16711885001))) (node (node (lf 10403029131) (lf 3277119) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131685) (lf 927840484519739408) (lf 26941055131685) (lf 26941055131685)) (node (lf 96114251527134608856891438) (lf 9150422829054728552500) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 15906676901) (lf 747675607495917582) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (node (lf 105015105872015) (lf 7379481339386699038744) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893181639) (lf 116007872462860) (lf 13893181639) (lf 13893181639)) (node (lf 140203773485263) (lf 1098968476816965668) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 499725) (lf 774711505823563816) (lf 499725) (lf 499725)) (node (lf 64324987412517) (lf 6715425577628246376478) (lf 64324987412517) (lf 64324987412517)) (node (lf 663631) (lf 15839420472) (lf 663631) (lf 663631)) (node (lf 66528306077753) (lf 1099008063262588976) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221601413) (lf 3277089) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1116976278524854288) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911276715) (lf 7379535393577343860780) (lf 105015911276715) (lf 105015911276715)) (node (lf 1663131) (lf 7674485122781442850828) (lf 1663131) (lf 1663131))) (node (node (lf 94567463469188) (lf 3440973) (lf 94567463469188) (lf 94567463469188)) (node (lf 97318390243469) (lf 1144016568389681168) (lf 97318390243469) (lf 97318390243469)) (node (lf 140200551866551) (lf 7379562420672666271798) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 8781505941087655018510) (lf 15503777959) (lf 15503777959))) (node (node (lf 954846693886673028) (lf 107213658325008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3288719377) (lf 9371765728147973521432) (lf 3288719377) (lf 3288719377)) (node (lf 110514274869385) (lf 116008409301012) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657385142991847472) (lf 91263492096038) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 532511) (lf 900827139401121836) (lf 532511) (lf 532511)) (node (lf 134702322573477) (lf 7600896314765679738910) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728659) (lf 17180549180) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 129755123269688) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 810740295393411088) (lf 128104447402121) (lf 128104447402121)) (node (lf 4094124077) (lf 9371756733043346669614) (lf 4094124077) (lf 4094124077)) (node (lf 942181) (lf 765688906493804556) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 3490135) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 6198817661073102192664) (lf 26941189316623) (lf 26941189316623)) (node (lf 4362592317) (lf 9371873833230728282170) (lf 4362592317) (lf 4362592317)) (node (lf 1049465172316979368) (lf 1044916484390191124) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12282159239) (lf 136350381572112) (lf 12282159239) (lf 12282159239)) (node (lf 105564995961000) (lf 9150539907251877609496) (lf 105564995961000) (lf 105564995961000)) (node (lf 8560262142083443753096) (lf 129756533407782) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528305913909) (lf 855777391849996330) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88253503491431971867082756) (lf 927848737702264884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 93696104730988573316399126) (lf 6862963506918730334248) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729159) (lf 8559919828922833928200) (lf 729159) (lf 729159)) (node (lf 14093884496544902529118) (lf 140750642249788) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 17249018049) (lf 140753864851572) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 927847081589628992) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 66524816023607) (lf 7822239234749645635624) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 7674611221371986198536) (lf 8120901717) (lf 8120901717))) (node (node (lf 110512261243017) (lf 3522871) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664843) (lf 819750793317302288) (lf 96218878664843) (lf 96218878664843)) (node (lf 69823350956063) (lf 9371846805035894243374) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 1062957273594757132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175837705) (lf 3359091) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015240155303) (lf 6641602569237720039448) (lf 105015240155303) (lf 105015240155303)) (node (lf 1613893) (lf 950363984107126792) (lf 1613893) (lf 1613893)) (node (lf 130307833233580) (lf 7674638258362913259556) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671579283) (lf 878301993499017246) (lf 10671579283) (lf 10671579283)) (node (lf 8929043885775664726162) (lf 7600833264370896437278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967751) (lf 1098994319367241776) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523800631) (lf 936845484885508144) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 1144050657881211000) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 94300641405253634983526424) (lf 9372062974519473537064) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1007691) (lf 140746615652360) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 837769590141796368) (lf 24741897609229) (lf 24741897609229)) (node (lf 106115691405495) (lf 7822284277342989189172) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 792711603769704462) (lf 1892455) (lf 1892455))) (node (node (lf 3556974613) (lf 3359103) (lf 3556974613) (lf 3556974613)) (node (lf 7010555477762724118670) (lf 9371729699350954491928) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893165191) (lf 129756533194764) (lf 13893165191) (lf 13893165191)) (node (lf 140203773255855) (lf 129753378422820) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 4228112399) (lf 878304193193394216) (lf 4228112399) (lf 4228112399)) (node (lf 64325524332597) (lf 7822230222052832739358) (lf 64325524332597) (lf 64325524332597)) (node (lf 5436465169) (lf 116011630624828) (lf 5436465169) (lf 5436465169)) (node (lf 113643491687329514818043960) (lf 855781789896507442) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 783713199668314128) (lf 31338833158153) (lf 31338833158153)) (node (lf 138001260109995) (lf 7379562415175108132908) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 6272631652368769122316) (lf 778319) (lf 778319))) (node (node (lf 1171471) (lf 3408207) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 1116998268757737488) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 105015642808479) (lf 9371810780636921724982) (lf 105015642808479) (lf 105015642808479)) (node (lf 8121032745) (lf 9002749779680795328532) (lf 8121032745) (lf 8121032745))) (node (node (lf 954862087250813060) (lf 98966985670672) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362477613) (lf 7822257240352062128152) (lf 4362477613) (lf 4362477613)) (node (lf 128107132035269) (lf 1098994317488193556) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852679219) (lf 1044926379994873894) (lf 7852679219) (lf 7852679219))) (node (node (lf 532497) (lf 864786796906020910) (lf 532497) (lf 532497)) (node (lf 134152566751396) (lf 7379562407478526738462) (lf 134152566751396) (lf 134152566751396)) (node (lf 12544182333624451366932) (lf 129756533751888) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114816755) (lf 129757942186040) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 22541666230281) (lf 3457327) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104984289417) (lf 900812289282998288) (lf 128104984289417) (lf 128104984289417)) (node (lf 4362575925) (lf 7600878309163263246382) (lf 4362575925) (lf 4362575925)) (node (lf 942187) (lf 792710504258076684) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3490139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060943) (lf 6715326495137909162008) (lf 61026184060943) (lf 61026184060943)) (node (lf 35738222010417) (lf 7822320312737077985344) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 855765297222090772) (lf 1925227) (lf 1925227))) (node (node (lf 3825410069) (lf 878288798956634136) (lf 3825410069) (lf 3825410069)) (node (lf 30240126951443) (lf 6420223629252828135454) (lf 30240126951443) (lf 30240126951443)) (node (lf 13893197963) (lf 116009885728810) (lf 13893197963) (lf 13893197963)) (node (lf 136905641320629) (lf 1062953977073090602) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88255274414894044026257412) (lf 878307492667850806) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100617327796375) (lf 9150359772062875484200) (lf 100617327796375) (lf 100617327796375)) (node (lf 974931) (lf 7674512142180183867400) (lf 974931) (lf 974931)) (node (lf 115457101795695841518534718) (lf 129757942186044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1116998271643877440) (lf 100617059377319) (lf 100617059377319)) (node (lf 35737953542185) (lf 7379535391378320605224) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120901657) (lf 8560081958509419560968) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379454317793297612932) (lf 3309881) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102816082649227) (lf 927837185984806928) (lf 102816082649227) (lf 102816082649227)) (node (lf 34638576082975) (lf 9371900848231422787630) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852564517) (lf 1062977064804352012) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288473609) (lf 3424633) (lf 3288473609) (lf 3288473609)) (node (lf 131404458762415) (lf 7379472332187444281368) (lf 131404458762415) (lf 131404458762415)) (node (lf 125907571875973) (lf 1098994316682887176) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 801730897383931940) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 878307491057238046) (lf 12550627467) (lf 12550627467)) (node (lf 33538930286643) (lf 6641611579735509680158) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 1044951123972915250) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130743) (lf 1098975073886765104) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 783709901133381648) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638710399027) (lf 6862999537914772619308) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810643) (lf 1062963870396186632) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350157) (lf 954863182198259728) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691372719) (lf 9371873829932193398836) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040927463) (lf 140747018272782) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959233624260750) (lf 9150395792063801491480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535120437257) (lf 950352989393338382) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144045712696787118) (lf 1153049058962374692) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 105014031999119) (lf 1116999921246863400) (lf 105014031999119) (lf 105014031999119)) (node (lf 33538661720085) (lf 7084369466302363254814) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 15838371900) (lf 5436416017) (lf 5436416017)) (node (lf 141303956300009) (lf 1062953977609961522) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 57728186064937) (lf 864777994168942608) (lf 57728186064937) (lf 57728186064937)) (node (lf 1126004372998013082) (lf 9371846803936382615596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 17248755921) (lf 7674584201973245181964) (lf 17248755921) (lf 17248755921))) (node (node (lf 43433863553039) (lf 3375445) (lf 43433863553039) (lf 43433863553039)) (node (lf 1062944631225090188) (lf 1117002666804314128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7084410014100092207262) (lf 9372062982216054931510) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136904835915977) (lf 6567833605142233874452) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268893331) (lf 107214866432016) (lf 10268893331) (lf 10268893331)) (node (lf 4362477585) (lf 7600923333064909127704) (lf 4362477585) (lf 4362477585)) (node (lf 128107668971721) (lf 950352991003951142) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443662515) (lf 1062953976804655142) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 927848737299611694) (lf 352291) (lf 352291)) (node (lf 1499191) (lf 9371810767442782191646) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 134156258009204) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250171) (lf 140753863868472) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79790579942186610048679940) (lf 3162419) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044928033423917192) (lf 1144006672784883728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 499765) (lf 7084387489496965791790) (lf 499765) (lf 499765)) (node (lf 1990885) (lf 8781442889593360089100) (lf 1990885) (lf 1990885))) (node (node (lf 927837191354310790) (lf 3162467) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637770743823) (lf 9150296712871999160344) (lf 34637770743823) (lf 34637770743823)) (node (lf 11806208975238779568176) (lf 9371873836529263165504) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040960235) (lf 9002866873271107174420) (lf 16040960235) (lf 16040960235))) (node (node (lf 84122774184073) (lf 864780748853870616) (lf 84122774184073) (lf 84122774184073)) (node (lf 92487031319406406334308386) (lf 7084306415907579953182) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436383245) (lf 1044951123436044330) (lf 5436383245) (lf 5436383245)) (node (lf 136905641074869) (lf 1099008062859935786) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99517145063557) (lf 1144021519950659638) (lf 99517145063557) (lf 99517145063557)) (node (lf 855784546461073558) (lf 6862972514117985091624) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777863) (lf 738665109437841416) (lf 1777863) (lf 1777863)) (node (lf 141304358953199) (lf 130857722298428) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 155653) (lf 1153061709118619838) (lf 1153055657777070142) (lf 155653)) (node (lf 8412526040113757855906) (lf 954865386523361338) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9076653868811560468630) (lf 9371729708147047514152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728663) (lf 1153011673687425032) (lf 1728663) (lf 1728663))) (node (node (lf 79791760605869320014209028) (lf 3391797) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 58827831877675) (lf 864785690750451728) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356244511) (lf 9371783754641110941742) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 882782497342455820) (lf 1892547) (lf 1892547))) (node (node (lf 1140973577) (lf 3285391) (lf 1140973577) (lf 1140973577)) (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 140750441922736) (lf 950336496316022792) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040943819) (lf 8560036937906308562980) (lf 16040943819) (lf 16040943819))) (node (node (lf 972861642219094152) (lf 1116999920173121560) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 133602945179827) (lf 9371702681051725103134) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 950357389721616432) (lf 1695823) (lf 1695823)) (node (lf 9150688575524852891828) (lf 855780690384846896) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 100617059360903) (lf 1117002671837872200) (lf 100617059360903) (lf 100617059360903)) (node (lf 35737953443865) (lf 7600923341861002149928) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777865) (lf 1044909887320424456) (lf 1777865) (lf 1777865))) (node (node (lf 2885787659) (lf 3162431) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 837768490630152208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 69823216672799) (lf 9371765743541136310324) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638241445) (lf 666610814203101198) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (node (lf 105015105904783) (lf 6715398552731947221016) (lf 105015105904783) (lf 105015105904783)) (node (lf 1026937276495052932) (lf 950356287794053132) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523735087) (lf 1044925280483213348) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093861901) (lf 1144001175226703902) (lf 4093861901) (lf 4093861901)) (node (lf 33538661834773) (lf 7822203200455068467230) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 116011630624824) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 8560226095687728234544) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 900803493189845008) (lf 57727649128487) (lf 57727649128487)) (node (lf 94905178124558541550665754) (lf 6863008545114027376684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056403) (lf 6493893502061884063756) (lf 2056403) (lf 2056403))) (node (node (lf 368653) (lf 3490121) (lf 368653) (lf 368653)) (node (lf 95119232770189) (lf 927843783054671888) (lf 95119232770189) (lf 95119232770189)) (node (lf 140200686117023) (lf 7822257256844736544822) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911047) (lf 1071934784022216718) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136316053) (lf 89620801110032) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719401) (lf 7600878297068635340824) (lf 3288719401) (lf 3288719401)) (node (lf 99135754527527676485877768) (lf 129756533211150) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047094321) (lf 792724797909237798) (lf 7047094321) (lf 7047094321))) (node (node (lf 855771350710796430) (lf 864785697394393132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 93091568025198314593337364) (lf 9371765731446508404766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1745107) (lf 134148203896892) (lf 1745107) (lf 1745107)) (node (lf 1121531563521933528) (lf 130849266171960) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 1144001175226662928) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575931) (lf 7084360467899201519662) (lf 4362575931) (lf 4362575931)) (node (lf 17181638864) (lf 1153012773467504652) (lf 17181638864) (lf 17181638864))) (node (node (lf 96217938911371) (lf 3539285) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349391) (lf 1117009263874179088) (lf 26941189349391) (lf 26941189349391)) (node (lf 9371806279240076607646) (lf 9371810782835944980538) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 136904835670185) (lf 801722101559345172) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12282159251) (lf 113262784528400) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766697) (lf 9371846792941266337816) (lf 106114751766697) (lf 106114751766697)) (node (lf 8560226109437932765320) (lf 950367284655325222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852679253) (lf 801734196187250730) (lf 7852679253) (lf 7852679253))) (node (node (lf 1466531) (lf 878304193998700596) (lf 1466531) (lf 1466531)) (node (lf 93696104730989123407855638) (lf 6420241649148895789096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 6493884492663606050824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 208915397509180) (lf 140750239547452) (lf 208915397509180) (lf 208915397509180))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067257) (lf 140753327947880) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 900825489529700416) (lf 1368103) (lf 1368103)) (node (lf 66524279136309) (lf 9371756729744811786280) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004269683425430) (lf 7674593206973476683784) (lf 1108004269683425430) (lf 1108004269683425430))) (node (node (lf 92919001325701) (lf 3359031) (lf 92919001325701) (lf 92919001325701)) (node (lf 90068884532266470469812234) (lf 1116987273641295888) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 69823350956087) (lf 9150449847353957941294) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 1071933684510588940) (lf 1925283) (lf 1925283))) (node (node (lf 5435957263) (lf 3457393) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155307) (lf 9150341748868272947224) (lf 105015240155307) (lf 105015240155307)) (node (lf 1614019) (lf 950357387037261832) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 1062942981553995812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 253979) (lf 878297595452440606) (lf 253979) (lf 253979)) (node (lf 133603213631667) (lf 6862963501421172195358) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929465358) (lf 1044951123838697520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523817079) (lf 1071953475719856176) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3227913) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1144027568137027662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 94298575369917379513745432) (lf 7822320299542938452008) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14564270233) (lf 1044909887320457224) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350187) (lf 954862082686615568) (lf 33538393350187) (lf 33538393350187)) (node (lf 96114251527134608856891422) (lf 9371783757939645825076) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 16443547845) (lf 1062940781054312462) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013707411) (lf 3473789) (lf 12013707411) (lf 12013707411)) (node (lf 131404458746023) (lf 7600842268271616311320) (lf 131404458746023) (lf 131404458746023)) (node (lf 15503794375) (lf 950363984375562252) (lf 15503794375) (lf 15503794375)) (node (lf 140203773485231) (lf 140748494667812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 4093812749) (lf 878296496611885096) (lf 4093812749) (lf 4093812749)) (node (lf 64324987412501) (lf 6862999530218191224862) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465169) (lf 130856044576824) (lf 5436465169) (lf 5436465169)) (node (lf 13872496543863466164312) (lf 97860561862706) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074183301) (lf 3293473) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 1143997876691730448) (lf 31339370061861) (lf 31339370061861)) (node (lf 105015911211163) (lf 7600896322462261133356) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056347) (lf 666609714423037964) (lf 2056347) (lf 2056347))) (node (node (lf 11543879818) (lf 3457357) (lf 11543879818) (lf 11543879818)) (node (lf 130304007577765) (lf 900825483422728208) (lf 130304007577765) (lf 130304007577765)) (node (lf 105015911243935) (lf 7600923349557583544374) (lf 105015911243935) (lf 105015911243935)) (node (lf 9076870068535266164902) (lf 6567779561946705330196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 954862087250813074) (lf 94568939094032) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 26941055115281) (lf 7084387477402337886232) (lf 26941055115281) (lf 26941055115281)) (node (lf 128107132035271) (lf 116008409333780) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317522141232) (lf 855775192826708006) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 2080579601) (lf 927848737165393964) (lf 2080579601) (lf 2080579601)) (node (lf 134702322573461) (lf 7822257243650597011486) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 17181597756) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 1071961172301299768) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3260715) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 819747494782369808) (lf 97318121808009) (lf 97318121808009)) (node (lf 4094124077) (lf 6863008546213539004462) (lf 4094124077) (lf 4094124077)) (node (lf 876647) (lf 8560054939110678544396) (lf 876647) (lf 876647))) (node (node (lf 113810124955783) (lf 3359067) (lf 113810124955783) (lf 113810124955783)) (node (lf 61026184060967) (lf 6346391613663047041048) (lf 61026184060967) (lf 61026184060967)) (node (lf 35738356228145) (lf 9371900854828492554298) (lf 35738356228145) (lf 35738356228145)) (node (lf 9150634525732254580904) (lf 129752304648212) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 6715326495144419672198) (lf 136352529055760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105564995944616) (lf 9371900836136794882072) (lf 105564995944616) (lf 105564995944616)) (node (lf 1663051) (lf 950356289807319082) (lf 1663051) (lf 1663051)) (node (lf 7852564565) (lf 129753781076010) (lf 7852564565) (lf 7852564565))) (node (node (lf 88255274414894044227608610) (lf 837769597188259894) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105015642841255) (lf 7084324435803647606824) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 6493893499862860808200) (lf 974937) (lf 974937)) (node (lf 14093884496544902398014) (lf 1044949469739221052) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335429) (lf 141304291852480) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 927848738507571264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 31339772715033) (lf 9150404808059149271080) (lf 31339772715033) (lf 31339772715033)) (node (lf 5973385241) (lf 792708304966385672) (lf 5973385241) (lf 5973385241))) (node (node (lf 756688309476966532) (lf 3178809) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 129204361732267) (lf 837765192095219728) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638576148527) (lf 7822347324439237607470) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1153029266142167052) (lf 1876069) (lf 1876069))) (node (node (lf 44531361882121) (lf 3252619) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524477583) (lf 6715389545532692463640) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704851525) (lf 950373879711924232) (lf 5704851525) (lf 5704851525)) (node (lf 15906717868) (lf 8560081973902582349860) (lf 15906717868) (lf 15906717868))) (node (node (lf 10671579275) (lf 878304192522305566) (lf 10671579275) (lf 10671579275)) (node (lf 8929061900174174208146) (lf 7822194193255813709854) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858267791) (lf 140751649767472) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 1044931877553012784) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2483134469) (lf 3211535) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 711652306021711888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 94300641436780481776779288) (lf 6641611587432091074604) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 614427) (lf 7674701293364533772296) (lf 614427) (lf 614427))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 33538124898317) (lf 864791188308672528) (lf 33538124898317) (lf 33538124898317)) (node (lf 106115691405487) (lf 9150449850652492824628) (lf 106115691405487) (lf 106115691405487)) (node (lf 7449944167) (lf 7674638246268285353998) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3383707) (lf 5704458261) (lf 5704458261)) (node (lf 8781505959783715651750) (lf 6715425574329711493144) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8486430125394151096454) (lf 1071933684510777356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144045712696983758) (lf 1098968476816998436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 31339638464533) (lf 9150395795362336374814) (lf 31339638464533) (lf 31339638464533)) (node (lf 663625) (lf 116012436029500) (lf 663625) (lf 663625)) (node (lf 13872496543862660726840) (lf 1044932977064640562) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1105927) (lf 3260709) (lf 1105927) (lf 1105927)) (node (lf 57728185999397) (lf 810734797835190288) (lf 57728185999397) (lf 57728185999397)) (node (lf 855786745484361882) (lf 7600923344060025405484) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 6493992581253686394892) (lf 1040479) (lf 1040479))) (node (node (lf 17043571204103) (lf 3440975) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062946280693907620) (lf 1144019866924613648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 140200551833775) (lf 9371846809433940754486) (lf 140200551833775) (lf 140200551833775)) (node (lf 7047028777) (lf 6494001592850987663380) (lf 7047028777) (lf 7047028777))) (node (node (lf 1237015) (lf 100066497314832) (lf 1237015) (lf 1237015)) (node (lf 3288702993) (lf 9150422813661565763608) (lf 3288702993) (lf 3288702993)) (node (lf 114912455598217) (lf 950352990869733412) (lf 114912455598217) (lf 114912455598217)) (node (lf 111830139851395719213236274) (lf 129753512640550) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1297071879068254224) (lf 864786790463569966) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 134152566751380) (lf 7600923336363444011038) (lf 134152566751380) (lf 134152566751380)) (node (lf 12544308436063486623764) (lf 129757943062632) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114816747) (lf 140753058463800) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 40133852274697) (lf 40133852274697)) (node (lf 792726454291169416) (lf 927833887449874448) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4362575917) (lf 7822239238048180518958) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 7674638245168773726220) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394254614662) (lf 3539291) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34637770743847) (lf 6862900447727854010392) (lf 34637770743847) (lf 34637770743847)) (node (lf 4362575929) (lf 9150485886046581620800) (lf 4362575929) (lf 4362575929)) (node (lf 7449960491) (lf 129752304680980) (lf 7449960491) (lf 7449960491))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 31337759285257) (lf 31337759285257)) (node (lf 63225610018867) (lf 6641584558137745408030) (lf 63225610018867) (lf 63225610018867)) (node (lf 1053955576127045770) (lf 950363986388828202) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 134706483601589) (lf 1062977066817617962) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99517413531813) (lf 900827140072210486) (lf 99517413531813) (lf 99517413531813)) (node (lf 135801968418983) (lf 9371720700947792756776) (lf 135801968418983) (lf 135801968418983)) (node (lf 974919) (lf 1062930885046861832) (lf 974919) (lf 974919)) (node (lf 141304358985975) (lf 1071984262045827132) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 1116999922857476160) (lf 96218610196615) (lf 96218610196615)) (node (lf 35737953542169) (lf 7822257249148155150376) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777877) (lf 1153018270757289992) (lf 1777877) (lf 1777877))) (node (node (lf 900812294652502150) (lf 3359035) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 129205167055019) (lf 954858784151683088) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216705583) (lf 9372062977818008420398) (lf 69823216705583) (lf 69823216705583)) (node (lf 6778560549) (lf 1153049057351761932) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 3449251) (lf 5435957257) (lf 5435957257)) (node (lf 131403519221903) (lf 7600833261072361553944) (lf 131403519221903) (lf 131403519221903)) (node (lf 1026937276696404162) (lf 950340894631034892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960527) (lf 801730897652367396) (lf 7449960527) (lf 7449960527))) (node (node (lf 837756402512576650) (lf 900827138461597726) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339638579237) (lf 6715398556030482104350) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 129756533506098) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17114783987) (lf 140749300006960) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 810731499300257808) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638710399019) (lf 7084360466799689891884) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 8781587002582412951560) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3342661) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 1116992771199516688) (lf 33538124849165) (lf 33538124849165)) (node (lf 106115691372703) (lf 9150539922645040398388) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 855761998687207438) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 9371756720948718764056) (lf 1450033) (lf 1450033)) (node (lf 57729259970569) (lf 950356287928270862) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712428351662) (lf 1099008062457282596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87421510402190) (lf 810742501865848876) (lf 87421510402190) (lf 87421510402190)) (node (lf 64325524299813) (lf 7379517371482252951582) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448521) (lf 15839420476) (lf 14027448521) (lf 14027448521)) (node (lf 141303956283625) (lf 104457765879864) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 9597689991) (lf 3211559) (lf 9597689991) (lf 9597689991)) (node (lf 57727649128457) (lf 900806791724777488) (lf 57727649128457) (lf 57727649128457)) (node (lf 1126002723126591642) (lf 9150539918246993887276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752254075088) (lf 1062939681408450572) (lf 140752254075088) (lf 140752254075088))) (node (node (lf 43433863667727) (lf 3391829) (lf 43433863667727) (lf 43433863667727)) (node (lf 1062946280693858444) (lf 1144024264971190288) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9371810785588751548590) (lf 7379562422871689527354) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 136904835915945) (lf 792714902036152340) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10671562903) (lf 105564055535632) (lf 10671562903) (lf 10671562903)) (node (lf 91880723694654925561987088) (lf 7822284261949826400280) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 128107132035209) (lf 950356289538883622) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846315699) (lf 8781695105466144456742) (lf 16846315699) (lf 16846315699))) (node (node (lf 417827) (lf 954870335063883822) (lf 417827) (lf 417827)) (node (lf 34638441930803) (lf 7822347315643144585246) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704470204565) (lf 17181802579) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144052310303654074) (lf 1044939574134423612) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 79791760533807327459983364) (lf 3195187) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881915957384) (lf 783720896249823248) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 499757) (lf 7379535394676855488558) (lf 499757) (lf 499757)) (node (lf 1876163) (lf 801717703512834060) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 61027123585067) (lf 9371657641756916432920) (lf 61027123585067) (lf 61027123585067)) (node (lf 141300197744817) (lf 9150539929242110165056) (lf 141300197744817) (lf 141300197744817)) (node (lf 16846266603) (lf 1153055654958497812) (lf 16846266603) (lf 16846266603))) (node (node (lf 119307280490633) (lf 878307490654584856) (lf 119307280490633) (lf 119307280490633)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 182524299526212) (lf 129756533440554) (lf 182524299526212) (lf 182524299526212)) (node (lf 134705544077493) (lf 140753327439914) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125906229469349) (lf 864793393975787578) (lf 125906229469349) (lf 125906229469349)) (node (lf 1107989974220161190) (lf 7084333443002902364200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023641) (lf 738665109706276872) (lf 2023641) (lf 2023641)) (node (lf 141304358953151) (lf 134156257230908) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 90119) (lf 1153061709118554302) (lf 1153049061109858372) (lf 90119)) (node (lf 8412490009117514285188) (lf 954870335869190202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35737953558581) (lf 6715425583125804515368) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 6494001586253917896712) (lf 2023623) (lf 2023623))) (node (node (lf 92919001325703) (lf 3424565) (lf 92919001325703) (lf 92919001325703)) (node (lf 90067113590792198824411146) (lf 900814488306286608) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 69823350956091) (lf 7379562416274619760686) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 936825693676208140) (lf 1892515) (lf 1892515))) (node (node (lf 26939175854089) (lf 3375473) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122137102) (lf 6862945483724127797272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 140750441922736) (lf 950350789967396872) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040943787) (lf 6494019616045590200356) (lf 16040943787) (lf 16040943787))) (node (node (lf 118757524684936) (lf 1144003925751349272) (lf 118757524684936) (lf 118757524684936)) (node (lf 102816485367955) (lf 6420241643651337650206) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028331806735) (lf 116010288349232) (lf 61028331806735) (lf 61028331806735)) (node (lf 1103514964915290292) (lf 936845484885475376) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524816023593) (lf 7822284270745919422504) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040025) (lf 129751499341832) (lf 2040025) (lf 2040025))) (node (node (lf 2885804043) (lf 3211583) (lf 2885804043) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 864790088797028368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 69823216607263) (lf 7084387492795500675124) (lf 69823216607263) (lf 69823216607263)) (node (lf 16443613413) (lf 7010429358823966933006) (lf 16443613413) (lf 16443613413))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 131404458746027) (lf 6862972505321892069400) (lf 131404458746027) (lf 131404458746027)) (node (lf 1630279) (lf 950357387305697292) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 129753378390052) (lf 7449731119) (lf 7449731119))) (node (node (lf 172045) (lf 1144001175226966046) (lf 172045) (lf 172045)) (node (lf 64325524299827) (lf 9150368773764572102686) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 116012436029496) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968363702) (lf 1062963873080541232) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 927825091356721168) (lf 31338833174537) (lf 31338833174537)) (node (lf 94905178124558541550600218) (lf 9150404810258172526636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728667) (lf 639588116927201292) (lf 1728667) (lf 1728667))) (node (node (lf 94567463469188) (lf 3375437) (lf 94567463469188) (lf 94567463469188)) (node (lf 130303739125925) (lf 954865381221548048) (lf 130303739125925) (lf 130303739125925)) (node (lf 105015911309487) (lf 9150422830154240180278) (lf 105015911309487) (lf 105015911309487)) (node (lf 16040911015) (lf 1098956382189092878) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136283269) (lf 107212987154448) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622097) (lf 7822239225953552613400) (lf 35737416622097) (lf 35737416622097)) (node (lf 99135754527527676485861384) (lf 950352989795991572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 202317522337872) (lf 8560081975002093977638) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 253977) (lf 878307491996762156) (lf 253977) (lf 253977)) (node (lf 93091568025198314593222676) (lf 7084387480700872769566) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728707) (lf 134154579509308) (lf 1728707) (lf 1728707)) (node (lf 1153058410315186392) (lf 134148203708472) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 774711497837576208) (lf 97318121824393) (lf 97318121824393)) (node (lf 4094124085) (lf 7822230230848925761582) (lf 4094124085) (lf 4094124085)) (node (lf 843877) (lf 6494019602851450667020) (lf 843877) (lf 843877))) (node (node (lf 113810124955787) (lf 3408215) (lf 113810124955787) (lf 113810124955787)) (node (lf 61026184060971) (lf 1144030862041055248) (lf 61026184060971) (lf 61026184060971)) (node (lf 1581121) (lf 9371846811632964010042) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425608) (lf 9002812830075578630164) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671546503) (lf 116559171977232) (lf 10671546503) (lf 10671546503)) (node (lf 97318457409704) (lf 7822347312344609701912) (lf 97318457409704) (lf 97318457409704)) (node (lf 8560262138234951729288) (lf 950373881725190182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8121131093) (lf 1062947380003225642) (lf 8121131093) (lf 8121131093))) (node (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 93696104703966975552176150) (lf 6641602578033813061672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 729171) (lf 630578718649188360) (lf 729171) (lf 729171)) (node (lf 25502318652) (lf 936856480001851452) (lf 25502318652) (lf 25502318652))))) (node (node (node (node (lf 1106053) (lf 141304358969537) (lf 1153052362060709992) (lf 1106053)) (node (lf 30239724216359) (lf 900827140743299136) (lf 30239724216359) (lf 30239724216359)) (node (lf 35737953558569) (lf 6863008542915004121128) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 8560036922513145774088) (lf 1777753) (lf 1777753))) (node (node (lf 110511187370117) (lf 3408183) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 1144008871808172048) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 35738356146207) (lf 9371810776238875213870) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 1098955282677465100) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524510351) (lf 9371702677753190219800) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630403) (lf 116007603994632) (lf 1630403) (lf 1630403)) (node (lf 15906717924) (lf 792723698129174564) (lf 15906717924) (lf 15906717924))) (node (node (lf 483355) (lf 878300893987373086) (lf 483355) (lf 483355)) (node (lf 6863008549520194945170) (lf 7084324430306089467934) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 129756533489712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 140749299974192) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 1117009268907638868) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 94300641436780481776877608) (lf 9150512894450206359592) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 16711884953) (lf 129751499374600) (lf 16711884953) (lf 16711884953))) (node (node (lf 13624254603) (lf 3375425) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 1116991671687872528) (lf 26941055131661) (lf 26941055131661)) (node (lf 96114251527134608588390430) (lf 7379562419573154644020) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16443547813) (lf 1153012773601722382) (lf 16443547813) (lf 16443547813))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 7822203197156533583896) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512007) (lf 950367282910494732) (lf 13490512007) (lf 13490512007)) (node (lf 140203773452495) (lf 855774093315112996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1279055281267048460) (lf 878297596123529256) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 33538930286629) (lf 7084360459103108497438) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465225) (lf 134154579509304) (lf 5436465225) (lf 5436465225)) (node (lf 13872496543863466164280) (lf 1098976173398360114) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 756691601501437968) (lf 26940786647049) (lf 26940786647049)) (node (lf 138001528610987) (lf 9150422824656682041388) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126020867216195738) (lf 8559955859918876213260) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 94567463469188) (lf 3490125) (lf 94567463469188) (lf 94567463469188)) (node (lf 130304007577741) (lf 927847081589604368) (lf 130304007577741) (lf 130304007577741)) (node (lf 140200551866543) (lf 7822284278442500816950) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 738671706507608084) (lf 1908841) (lf 1908841))) (node (node (lf 7822230218758660702340) (lf 107213926793232) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703017) (lf 7379535382582227583000) (lf 3288703017) (lf 3288703017)) (node (lf 114912455614601) (lf 950373880517230612) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657385142991847472) (lf 1044926379994841126) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 204817) (lf 819750800632234030) (lf 204817) (lf 204817)) (node (lf 134702322458773) (lf 9150422816960100646942) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 129756533604414) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007675) (lf 140750642249784) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7305658333200028598407) (lf 3309867) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104984289445) (lf 837761893560287248) (lf 128104984289445) (lf 128104984289445)) (node (lf 499771) (lf 7084369475098456277038) (lf 499771) (lf 499771)) (node (lf 942183) (lf 1062942979943383052) (lf 942183) (lf 942183))) (node (node (lf 113811198697607) (lf 3391835) (lf 113811198697607) (lf 113811198697607)) (node (lf 34637904994319) (lf 6420178589958019465240) (lf 34637904994319) (lf 34637904994319)) (node (lf 4362592313) (lf 9372062984415078187066) (lf 4362592313) (lf 4362592313)) (node (lf 1117020816129196200) (lf 1098959680723943444) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1253401) (lf 139648916504592) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 9372062965723380514840) (lf 1466419) (lf 1466419)) (node (lf 647243) (lf 950357389318963242) (lf 647243) (lf 647243)) (node (lf 7852433461) (lf 1071950177185005610) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 878304194132918326) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015642841239) (lf 7379472340983537303592) (lf 105015642841239) (lf 105015642841239)) (node (lf 729111) (lf 639585917903945736) (lf 729111) (lf 729111)) (node (lf 14093884496544365527102) (lf 129756331376700) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 954868685058244672) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 66524279136297) (lf 9371765736944066543656) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 792708305234821128) (lf 8120901705) (lf 8120901705))) (node (node (lf 900803497552822404) (lf 3211577) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102815948431499) (lf 864786790262095888) (lf 102815948431499) (lf 102815948431499)) (node (lf 34638576148511) (lf 9371873826633658515502) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258149) (lf 1062963870664622092) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 6862963498122637312024) (lf 131403519221927) (lf 131403519221927)) (node (lf 97926681115941660810297348) (lf 129756533161992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307833233580) (lf 1062946280088928292) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12550660251) (lf 864780749256523806) (lf 12550660251) (lf 12550660251)) (node (lf 8929061901273685835922) (lf 9150359766565317345310) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 116010422566962) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114800375) (lf 129754183729200) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 756688302966505488) (lf 1384489) (lf 1384489)) (node (lf 94300641436780481642561560) (lf 6862972516317008347180) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1007643) (lf 7674728314962298044424) (lf 1007643) (lf 1007643))) (node (node (lf 11476885643) (lf 3522881) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350181) (lf 900819985864507408) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115691405471) (lf 9371810779537410097204) (lf 106115691405471) (lf 106115691405471)) (node (lf 7047274535) (lf 8781442890692871716878) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781442908838841073806) (lf 6862999526919656341528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1646665) (lf 1071972719187050508) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983726) (lf 140748494700580) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 105014032031895) (lf 927848736896958504) (lf 105014032031895) (lf 105014032031895)) (node (lf 64325255864357) (lf 9371756724247253647390) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 127550328823868) (lf 5436416017) (lf 5436416017)) (node (lf 13872496542763149099064) (lf 129754317946930) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1006706695) (lf 1006706695)) (node (lf 57727112224777) (lf 819741997224149008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1126004372998078634) (lf 7822284272944942678060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 778271) (lf 6567779557548658819084) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 3457359) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 927851479636181008) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 140200551833759) (lf 9150539923744552026166) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500509225) (lf 747678905762365460) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3691192343) (lf 107214597963792) (lf 3691192343) (lf 3691192343)) (node (lf 4362477609) (lf 9371783742546483036184) (lf 4362477609) (lf 4362477609)) (node (lf 128107668906181) (lf 950356289404665892) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577896691) (lf 1071947978161750054) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 878307492130979886) (lf 303139) (lf 303139)) (node (lf 1098977826827436180) (lf 7822284265248361283614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12544308434414017740820) (lf 1099005866588143720) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114816699) (lf 134156257230904) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044931881915957412) (lf 954855485616750608) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 532541) (lf 9150404811357684154414) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 8560081960708442816524) (lf 1892581) (lf 1892581))) (node (node (lf 927837190347636870) (lf 3318163) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 25841409253391) (lf 7084261376612771282968) (lf 25841409253391) (lf 25841409253391)) (node (lf 4362575921) (lf 9371846814931498893376) (lf 4362575921) (lf 4362575921)) (node (lf 8255266859) (lf 1098959680723976212) (lf 8255266859) (lf 8255266859))) (node (node (lf 3825410057) (lf 878301993096364056) (lf 3825410057) (lf 3825410057)) (node (lf 63225878470707) (lf 6715371534432717832222) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436432397) (lf 950367284923760682) (lf 5436432397) (lf 5436432397)) (node (lf 136905641205973) (lf 8781695107665167712298) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 95119098552453) (lf 927848737836482614) (lf 95119098552453) (lf 95119098552453)) (node (lf 105015642742935) (lf 6641611585233067819048) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 6125057697579801018376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358985967) (lf 1099005860212703292) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 127005338443943) (lf 1144019869408149568) (lf 127005338443943) (lf 127005338443943)) (node (lf 66524816023605) (lf 9150422822457658785832) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564368585) (lf 7674647250169005228040) (lf 14564368585) (lf 14564368585))) (node (node (lf 900812294652502148) (lf 3391803) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6862972516324592599178) (lf 1116988373152940048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 69823216705567) (lf 6863008549512073887796) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906709733) (lf 1099008060846669836) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398537) (lf 3473785) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105904807) (lf 9150359763266782461976) (lf 105015105904807) (lf 105015105904807)) (node (lf 954873085387358340) (lf 950349690724188172) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960495) (lf 9002812838871671652388) (lf 7449960495) (lf 7449960495))) (node (node (lf 221205) (lf 927848736225869854) (lf 221205) (lf 221205)) (node (lf 31339638579221) (lf 6862972508620426952734) (lf 31339638579221) (lf 31339638579221)) (node (lf 936862535504150670) (lf 1071972721737187378) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577880247) (lf 1062953977475743792) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 819738698689216528) (lf 57727112241189) (lf 57727112241189)) (node (lf 33539064487979) (lf 7822230229749414133804) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 9002947931467330224136) (lf 2056413) (lf 2056413))) (node (node (lf 3020038157) (lf 3408201) (lf 3020038157) (lf 3020038157)) (node (lf 97318390292645) (lf 1144014369366392848) (lf 97318390292645) (lf 97318390292645)) (node (lf 140200686117047) (lf 9371900851529957670964) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638257863) (lf 936826793187835918) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136283283) (lf 3539327) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189365777) (lf 6863008534118911098904) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877828) (lf 950357387439915022) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944145) (lf 140753327390756) (lf 7449944145) (lf 7449944145))) (node (node (lf 104464276209814) (lf 819749701120606252) (lf 104464276209814) (lf 104464276209814)) (node (lf 64325524299797) (lf 7600878300367170224158) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027440328) (lf 15838470204) (lf 14027440328) (lf 14027440328)) (node (lf 9445854497302812360920) (lf 107756703416376) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 10134560903) (lf 3227943) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 927828389891653648) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224227823600260169882) (lf 9372062976718496792620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14765719760) (lf 747674507715854348) (lf 14765719760) (lf 14765719760))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 954876376337989648) (lf 1433647) (lf 1433647)) (node (lf 9371810785588751548574) (lf 7600923351756606799930) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 128108608430249) (lf 792714902304587796) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10268893319) (lf 105557613084688) (lf 10268893319) (lf 10268893319)) (node (lf 97318524526761) (lf 9150449835259330035736) (lf 97318524526761) (lf 97318524526761)) (node (lf 128107668906121) (lf 950357389050527782) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224480056519836713138) (lf 140753327407142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 1116999921649516590) (lf 1351843) (lf 1351843)) (node (lf 31339772796967) (lf 9150539910550412492830) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 140753863868499) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25502367860) (lf 129755123269692) (lf 25502367860) (lf 25502367860)))) (node (node (node (lf 79791760605864921497911300) (lf 3227955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915941000) (lf 810742494416699408) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1564735) (lf 7600896323561772761134) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 76969840934924) (lf 1876131) (lf 1876131))) (node (node (lf 1140973581) (lf 3228003) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810447) (lf 6346436649659320827928) (lf 61026049810447) (lf 61026049810447)) (node (lf 12953567408) (lf 9371900858127027437632) (lf 12953567408) (lf 12953567408)) (node (lf 15906726091) (lf 6494001601647080685604) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122707067016) (lf 900827138058944536) (lf 84122707067016) (lf 84122707067016)) (node (lf 92487031319405306755432466) (lf 7600815249972386922526) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1495239061718728716) (lf 1071972721200316458) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 1117027414004498644) (lf 801737494453698608) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 99517413499013) (lf 864793387533336634) (lf 99517413499013) (lf 99517413499013)) (node (lf 1107989974220161174) (lf 7379481348182792060968) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777815) (lf 7674584199774221926408) (lf 1777815) (lf 1777815)) (node (lf 141304358887615) (lf 17181802556) (lf 141304358887615) (lf 141304358887615)))))))
set_option maxRecDepth 524288 in
private def p36260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7d40fc80a10042240483c86f11c1a384c0ed8719046e077c21c828710d2207442e8213108a0f6c6f8839301521a2438782d8a1eb426482881f503f2240483c86f11c1a1acc35c8e3d21c238aa879d01d0859438601089011c2610d483c8e1903be13cc63290e118c60e3c1ca843d0d1238d425f8736a1c30094010819b2092116c25990cb89720e4c832c6890e6d41460508025120241e43788e0d1c26076c38c9099086a077c61a81fd20a210e4143886b103e21fc832866f0d661ae471e8e2321da387c1c490a10d25419605089011c26076c38c90790de2414421c828710d2207442e8435186a383484c8237042621146f880a920ca41fc6f95065879241bc70f5051a0f2240437890511be21c6483c8e19021629f240bc817001941464808e130e3210d461a90791c3202a46f48e2b20a2387c1e49064a12b0c8403382a30d0208d2849c10106b9240671d9099120207f486590849203432c48086a521292406480909920f2386471c827d06464382480d0cb03be424c8658900a1e3066422c50ef8d764342876c1d907be0dea872c2df21c6016c71a90e5042943ae42d892110ea0d72480c0111201206e40d800ca1d31aac38850e79bd210d483c8e191be204041758a90837706ec079506783b20b7c109821507c6016c71a83251be11c668338718a1cb1ae41938e3ca1c70b7c0ec83e10426084435c805b1c7a0ca46f850e18e8238f238cc7191c75437e384864e8e330aa438c50dd821637c286dc2a90e2d4366490887aa13338ac84c81ab1bd1435e034860ca1ab1bcc38750d380da1832868c7ff0e6d433e35d86eaa14b1aec37450998092429484c50cd8a1a149284cc1df2131432e1638e3aa193019c11850c7924621da856ce3d1be202cc39e50a98d8238e283fce2b20d706b46f45065835a37ca2edc1df20c9114621f8e2a886b38ac8608435025a42a221ac451086a10e41cc81df2159114e490885a88a30e640ef81db03ba384c70f90c71c4641ac0fc8e2b07620ecc6f98e3f025a41d43ad82970532112c22984510bb541ae711839903be41ac6f9804d04161abc83f50c783b6384c1cc81df1c761aac1638204886b0e6421a81df1c761aac104804d1c5642a68548df2a18b077c02886b10411430e35d87bd0dd141a640f885e9203077c83448258cea20944804435886a430670f90bfa17e388a425c905109542fe1cd8e2aa17b143c034859b0d8a14d221ac39903be41ac6f9804d20d210d471150bb8e6e42be3ff8e40886b41ac6f9839903be10d480c875b20ff38fc1d98e2a886b41fc8578e1303f241ac6f9812d009a08dc1cc90791c320f6c1c690b12146219c40c88951c560ecc2798e3f0f021ea421a816f029142e638790b78dfa1bfc32750b58a2e38da851d07921463862859c8a709561d043f48e3b1c7a1bec39b50b19c2642c470c507fa0d637cc1cc907ea1631bc417183ed1c6941fe09681df071e013483f50afa0d637cc096839903be38ac85790ada0ea42b2857ce2b03f2112c2298451052e0a64857875b215942be71583990bb642b671f83b31c45176e0ef9019025a013468a822b0a22193c2ed815084571a4c015822b0d2600ac3d290ab82d6100a854c3b11c45428e85190a79bd242961688e3aa14702941578286a1431bec71d509f90ba42764918868a0f709840ef830b213a081c33b867920f54276007801104621a04151509b887a38aa84cd067040d425e37987111c7542568428e3a904320844405093854642463808e3aa11f143402886b10a41423628680510d62148a845c50d00a21ac42925079a0f2422638a8e3aa10f248443350858e021c4a841c85d2103248c43e507f82a205240b08623030d41f6004837ca0f708c400c82a2a0f30b3471d50778ca2178a83ac75b072941ce16590718092031a837c3df1c4541b648a8852a0d7388c1d88e2aa0d3082c833c6ab1c7523fe40f88ff0ce941961c78391002619ec10550638ca2187432f47158e2a19e438c484583b6016c17b821481f724d442240f981f2006407d4ad78b6a16e42d58ad6a0c3109c20984291609417e20b842b16814176557876f15c9416e02c86b7042941665f986d518b1415e13e82750d4a1b9a82ac75b0d421dfa829c0b30e020a9a459c91b123a22ca828c2ad087e30da461c90f11851bc67068e1905c2384a377c6f10cee1bba2abc5c50c3a18322a4c5570a921832827c7070e7134b6696860ca09b112c1cb8689054d3f4e38482a28e8b3e2c3a28fd2a0971174824c7db0fb21a4a823d02d038a15ae0ca802a8acb15ac2fd85648e0b14342ee86ad0a491c0e38287030c9d41163168184a08718b40c350419252237281fc56f0afd23662b985a4904f209c46c503d828a061281dc5bd207314ac2d150378a5616f42cf50358fae201a819c4b509722ea2818ce071c2a092470d473d8e0e0a9a39dc73d0d021cea817c62f030d115e42488f9127906260c78467088905fe0c485ff02fd115622b864d08a940b60b18193038940ae1978234a0531a843735027832e06fa812c4070902408e1b883e4a043181c2fe80930acd407e30d84190f61328e39f8ff2883b328c20e8cd1081632d2651cb5f1692101c59d441d883a1044651501d9be605cc71140af815602bc327501b83b60bf421e8288a03304b41c9501783ae07ba80ac0470191) (ReplayFast.packedGroup 6 0x21fc2288e0d10d2207442e884f029e37fc01a8e35029e37fc0eb8901202e199c10983e11c4524060a78dff10eb08ec71147c98c3e1832228c8bb109e053c6ff80351c6a114471c86c10f92387c40c839910ea405c4808e3b1a2a38dc11b875b20fd425e70c824d1c4541fe34f850b0dd614dc28b85cd0f0d41f635086ea92030e640a78dff120238fc71183b51be641e6096906b809e17740a84901829e24046ff4d159c7e24061db8e2290eb0e640a78dff0d2a1a6c34e8e3f1c6e1d6c3c385dd1c460ed46f948198d8207840a78dff03ae34540f981eb0d2a1a6c34e82371c7e38dc37486eb0f7215241f9806b04651f26427814f1bfe00d40eb8441217e07cc33587c186f61c661ee8e228ce30e747114451909e053c6ff80350d2e405c12a8e22885f01b4119414f83be41e470c9099046e1c644808e1303b6053c1328e231c7210bc2288e2b09e619c471a843d2146219c4348819103a21d41ae87411c7a38ec36382d11bd204046f88067065e40ac1ed90b28ce310bc85390791c3242640a7842f04ca38e448080bd05b21d0471e86c7065a1bec85d44519202384c83c84511c31176e3e085fd0f9111461718e35029e240470990791c320b9c71e86c705be428485d443583360664015442fa0f2386484c814f04ca38e43a08e3d1c761aac87a414f920241e43788e0d1c26076c38c9099046e10d4711814f085e387c1ef821310ba2074434887d1c5610fc8768673051110be0a78e23120241e43788e0d1c26076c84c8237085e38d41f0821310ba207443484512136428a228d099046e240470981db1c1a41e4378814f1c4610bc71a83e10426217440e886904fa1a9438c909b212e0a22217c42f2132388c2288719086a19c42ed906b1879176e83c89010de242642178719086a11442ed906b83f60f246f980c720fd30d60ed885b10ce0854453c0070515176e61a84bb096a176a338d07920fa3862217c14f1c46240483c86f11c1a384c0ed8719213208dc70c86711c7a1bd42178215000e0a2c433881910ea13e4480909920f21bc438c82371c320d7471d82d1022e37a2217c9011c2638f437a81db0e32217440e8869085d19c684c81f5029e41e413e8e2312021bc47068e1303b608dc21a8e190d7619c41ed821310ba207443490a30872229c6f88e3b05a238ac6f490e709e6040425d8aa6914f0f6c84c81f5120241e437884351c32077c19890f309f2319400d84bf20ca0e52338c1df213207d448090790de2384c0ed8671214610e41c7812d1be638ec168907e8ce3426483c827d0d7607d40a78e2308a224043788e0d1c2608dc21a8e1903be21a440e885d108a37c471584f30ce1053e83c8e2312021bc470c866d114e41ac433881910ea053c83ec4f31c5541ae4808e1303b61c64217c42f0515053e7118e0d029e0f8471a83df1c3e0f6c84c88a703ea1ae471e86b308a2240483c86f10e3208dc21a8e1903be0d7486e867186623194338801b01e6131425b87370d120e42338d0cb071d053e45389011c26053c217c0a5214d053e84c88a703ea07dc70686b91c7a1acc338866d0cce388c228890120f21bc470981db0e3208dc21a8e1903be41f41458e1f10ce21a440c881d112a22ec42e82110002015402d8df121e638d4276906b085e10b46f987a902de04b40a790570056173429b850d216943ce228890120f21bc421a8e190662318427c8c65097a03ca835c131120241e43788e1303b6426411b87190cda0a2c4338819112a388c21a8e1909da43ca828c1cd0859229e83c909904fa1a9470686b91c7a43d471d445188a2387c4538011120241e43788719213208dc70c81df1c4609f4352820b079237cc71584f320a2219c40c887506ba41ac6f8810101a237a287ac6fb0e2141be3448710a0d702a48355051a0de4144050890120f21bc47068e1303b61c6484c8237050e0a2c84d866d0dea38d442290e99c7a0cc46f8506f914e028448090790de2384c0ed871910ba2074434828b0de643a471d44518142240483c86f11c26076c38c906f10ba20744348451050d41be050907d120241e4378906ea0fb240483c86f11c1a384c0ed8719213208dc21a866d0cde0a2c434886b103a207c711885d10fe41f2453c90120f21bc47068e1303b6426411b8435114e387c87a886910d6207440f885d10fe43ec3378e2320fb0f7c83e8210a1f7240483c86f1114e387c87a8869103a2174837ce0d1c26076c84c823720de084a87bc935122d43d64808e1303b6114485148a7914e38ea849c86b20d22112453c8a71c5642640fa81f920a20284010890120f21bc47068e1303b608dc0ef82d11bd2424c10983db07264386344870ea12742644808e1303b61c6411b90791c32216c42e8819103a21d443490a3051610f437a8e351c7a0cc47118df109e6424a453ce2b20a2028448090790de2383470981db0e32426411b8e190cda1acc35c828b1c7a219c4348819103a388c43a88a709e60d7471d82d10df637a40808df101d20cc439a8e350fd210f41f084aaa0a3388c84c905103ea240483c86f11c1a384c21a8e1921c2387c1ef8c611c5610fc2798c6318ca12cc22a50e1a13241440fa81f90142008448090790de2383470981db0e3208dc0ef90f51c5643dc1c7839507b61a0c109885d103a21a4870828b21f31bd471e50f7a132)) (q (ReplayFast.packedGroup 6 0x2404427892110ce229440f82870512383405080a70de61b1c6f8832f00ce1cdc81580f30fd20f6c0d884b0a1971a9c38b50b18b0a38d40718e1905c6053c6ff82ab0872075c71e86f5051221ac48a88531a2b38ac480ce23029e37fc0718e19049a0ebc48045858872388c0a78dff01c6386412681d70896384c71582ab075e2404427892110ce161471e82e70dea0a222c2ce23029e37fc0718e19049a38ac1d78e1305562404427892103ae161416f832d103e38322c2ce23029e37fc71583af01c6386470982ab049a2404427892110ce16140718e19029e37fc70982ab03ca075c1468289014e1bc485890ca816f02dc32740d183ca3452066c0cd0022034287dc4e721f5440616f830b21fe384a844c62b0c19038e0719088a0a7414c71d50f3839e29aa865c6c71be242be0338234a0df19ec83750a98d3e1b0413486e8a03b388c0a78dff076a0edc6f98c351c7d038e07191091c2530d60f2911885fb1ab43c040e39c46053c6ff8e2b075e0aa417e8e0d04762404427892108a238f40718e4088a31bd461a40e388a20d941548e2b1c46053c6ff83af05fa383411d890110a2248c44b901d01c605bc27a87ff086e1ea440a445185fa1144706507f8df60b6a228c2a91c56388c0a78dff075e08ec80e86691be20c648878e4085fb388c0a78dff1c560aa40f281d705fa41fc12a8e390d8242ec8868df11c6a029c17d8450a0ff388c0a78dff075e038c0b782a91202213c42889211246219c44b827b21360c4c18b907ea13707940a78dff03ae43cc117801b00ce1a0c36383971be238f421c80a70dea0bfc14742fd9c46053c6ff8e2b075e0aa40eb823706be2404427892110ce0bf43639101106738f46f884ad8dea0bfc053828a85fb038c0b78e2b046e0aa4711814f1bfe0ebc48088511246225c13d884f124220cc433835f06ca07940eb823500aa019c6f880a705fa38d425682ff1c7a426c21c828d0b0b1bcc2c2509ba15e1372256c0a7029e37fc0eb8287051610e437986f509b6426c71e42fd814e11fc17d90ca84f7388c0a78dff075e0f6c1f6842d09d238d2071c2a903ca4424709827b1c1a038c03383151c5643cc1b282fd220208d217ec2fd04f6383407183152212384c711814f1bfe0fb471a8e2b075e13a421e8c65070231ea17ec1e504f638340718067062a42a488591091c260aa4711814f1bfe38ac1d78901109e21444908923114a225c880823507b60fb471a84e9087a0bf42168e3d0e6e1fa40e384aca203019c87990a91c46053c6ff83af1202213c49088670d061a1411186c71c7a1bd488981e5029e37fc0eb839708720a3405080a5005637a40239110a1e742a4711814f1bfe0ebc480884f1242219c0f28231045a1b1c1f6907ea1770c543608269219142a671181e5029e37fc11b8255215208c2071d10b2212384c6f880e305be0bec17f8e351c7a161685d8e3a81c7442470980a704f6383488582a91c4607940a78dff03ae38ac1d790f321960c4c1f68901109e2484433883305160a1c37a84391c7a1b1c39c910d046a16141b2805501c606c426d4901829e37fc0eb8900a1970aa40a78dff03ae432a879ce23029e37fc715827b1c1a442470982a903ae08dc12a8e390d824434865ce3508a310f414388671242114488b427ba212384c1548e23029e37fc11d901d04f637c4865866980b60bdc0eb8669042a199c33681ed21e64452334c1d710b621744908923109e21a40f68669222940760a78dff04760aa40eb8e3507c238ac1d791011242213c480c90103d638fc2928e3a90332fe45fb838117f509ee0a7820d22164424709901d103238f4720831904f52066711814f1bfe08ec15481d70dea0be435c8c350426248442e884f124621a414580031032432e1d78e2aa03b0c6488e820d2216053c720901d1c7a09ee877827b221d4076711814f1bfe08ec8848e1305521bd417c8c351242213c80e8b2909ea38aa80ece23029e37fc0eb840b082240740f68c65079a432a88ec4fd1c81446e0e78a78a23304b41e69074a217442c88bcde9059e38ea88ac0a705ee0a2a61ac2f91869444e0969110986b1ae461a5111835237ca887c4fd06d5428e1f090a2a21b079418983ed045d442e37991091c260aa4711814f1bfe075c01a80a51c761bec7158e3d075e2064427892110ce0a34145901b08720b7c17c8e351c1a0fb484c48198552388c0a78dff03ae07cc0f58697047638e440c8e0ca2130b0c71d510780da08c2882c1d704760c0c1095103801e0522873c0b321cd440642d8867214543fe0a78dff0562075c80d82871c7a029c18e8df0a1fb19b410c50fb836612a2879d087109d439e18782a2a1771c3c33b90baa1971a6c71f50bf88a6213a85ac1a9035637cc6f4812d2167011c0a450a780b60862851c2f5087a0a24143866d000e0862850c2c10549145e28585cf0a2d426e39c81b10b0a038a84cc1e50d021a2411a801b072d41fe71e8e3520371bd480d481d83ca0b7c40e8d158032008411a8683072d207616f81e51a2a08d400d8067072e37c434482e51039345616f86810d8e0a9c71e82e71c251496353814f1bfe00b401e80391c6e37cc28685dd0a4924060eb869b077a07b240fc86710b60a24143866d000e085240ec2a71c251146052814f1bfe38d40eb845121360a1a228c86b103e) (q (ReplayFast.packedGroup 6 0x21ac48a887f0f810a1e1088e130142387c0f48e3f0ea6053c6ff83ab04f638d416f81d707c60dec440890510c221b41438df1063a38f437a86b905910a1e053805b21fa0a3a108c0a11c3e07a471f8753029e37fc1d5827b1c6a0b7c0eb830f06160c446f88e0d1c7a0f8c02d86b906f6420c10c41e9850e084434a8e3b03d20cee161908483d30a1c108827b1c6a0b7c0508e1f029e37fc7098441067637c418a8e0d08a20f8c435891503d1114613d8e350142387c22082df21fe38aa0f4c66b0cce075c42f887f042607a41bd433b84f611440a78dff050e084434b8e391c76034c19d90a90f7a3902228c2870422199c13d8e3505be028470f814f1bfe075c1888317063a384c7068df108820f8c02d80a70432427c147428784f638d416f80a11c3e053c6ff81d70de619b41718e0d07c6114471e8311063a384c6f88e3b0882016c05386a704322174491886921b60a1a228c6f30dea384c71d82c321950b8e185831721f2384a108c27b1c6a028470f82e30e3209ec71a82df0142387c0a78dff03ae114471e8311062e0c747098e0d1be2110402d80a7051e21ac48a885f10ea0842228c66f04f638d416f80a11c3e053c6ff81d70d72383418583151c2637c422080a7051e21ac48a887f0ce20dea171ce3b0a4a09ec71a82df0142387c0a78dff03ae38ac21d83a305c60ac4709830f061637c4706805b07c6086442d885f1242245442788a9055207c487d823706d90b8e0508e1f029e37fc1d1827b1c6a10ec16f81d703e6213c490885b10ce0a248808e131c1a0c3c1f190a71be10b2610c8007051d09ee13d814f1bfe425c13d814f1bfe0c4c43a8e0c84f7028470f814f1bfe075c1648e0d06260c7c196832b1c32384c71e8df1055612b4435891510a609ea164ce2b0592384c0508e1f029e37fc1d182b10592384c0a78dff01c619a44278df112420cc42288e3c8593028470f814f1bfe0c341938e191c7a1ae4833885b1242213c40c80a11c3e053c6ff827b8ce2038e0a78dff03ae07ac0f6802d007a00e434d8e371be61c1471f40a1829e37fc0eb8e2301c6386412689011a2a213c490885b0592383413d82e31c6a0284709832521ca37c2050c2e31c6a09ec1648e0d014240744808d15109e2484711814f1bfe038c70c824d08a219a487442e384f60b7c1648e0d12023454427892110ce216c711814f1bfe038c70c824d03ae0f8487182130422384c33688a684f7053c1648e0d12023454427892110ce216c7118dff03ae0b8c709827b1c6a428c715427b859238344808d15109e2484711814f1bfe038c70c824d05c6384c2288e3d04ea1bc44d78be510b607940eb82d50df609ec10a86b30d6e1cdc71c87ff10021a7c34986e90dd61d6c31587c284f709ec6f88e23029e37fc0718e19049a0b2413a890105c61bc45f282d3015238ac4d781e500aa4444096804700550b8e13d85851be109ee1648e0d014240744808d15109e248442d8e23029e37fc0718e19049a075c175866900b6384c10a827b0d721adc71a8e3d1c721c1c8778e40859302844808d15109e248443380e303ca053c6ff81d7059238d41f682e32132034481582a71be2384c2568e3d0d8e38ec11790af04fd0b8e1648e3512023454427892110ce053c6ff81d7063e0cb419588331c250b2605089011a2a21444918877109e24844338e23029e37fc0718e19049a07940eb84ed05c60f6c40e835d059237a40808df120560cbc1908e3d1c261bd4052828aa057019c258827f04590b2648082c91c5609ec70980e31c32028417183db103a240468a884f1242219c0f2814f1bfe075c21e909b050e09fc05384b11be124060718e19029e37fc40cc2b71c550b260718e1901420b8c1ed881d1c4613b40a78dff049a345442788511242248c433887706ba0b2470989011be20cbc40c490181c6042c70c42c98142079416442e39c46038c70c84ed0142079417182df2056384c1908df1120237a4164c2c91c752406711814f1bfe038c70c824d12010b2638080ad05920a92815c2e305be388c0718e1909da053c6ff824d0556345442788511242248c433887706ba206419790dc903338640a78dff05562062171c0e31c32053c6ff827b1c260aac68a884f1242219c17188199c7a406c71542e39c761b1c0718e1904f6384c1718e2309da053c6ff82ab049a028480e8d1510a2248c43b889706ba10b44278921114a1bec39b87e9039a12ba13dce2301c63864276814f1bfe093413d85851be220640568de912030ae40808d1509560d7240cc0a103ca424415345858142079482944aba18e214213dc0a101c638640f282f105de42b2050ce23029e37fc0718e19049a07942c28e351c560adc48088511246225c05082e905e20bbc7068e3d1be21b1c033902b070209ec0b790b48143053c6ff80e31c3202847098e2b056e2404427892110b6388c1d785851c6a10e412684ab1c1a09d41f090e3103112ae0508e1321621c1c711814f1bfe038c70c824d1c560adc4808851124621dc2c28e3509da0d7421c884f124222940f286c706461cdc3f484ab07b608d4007801900ce37c408080c91bd142c60718e190142384c71e8e3b0e821c0471c90af8d3e1c3a40fc3e10d724412258c6c1215d028671180e31c32161471a8439029e37fc12681e503ae0aac17190b11c56) (ReplayFast.packedGroup 6 0x184c09c876b0ba92436487890ca26317fc30587c2a25f0e04378512d8f2e2012895c4d10ce140c67a3825f206144a610783e8a24f24ec439c90f10e5178e2e285e2a24b1ec41fec3fd124d448e6f988b0a243186c2e081350ece175488fc9010f6143de2e0813521ed44760a3813f005544660b49117832e0712889c6090c0e0ffa888c54f0c190dfe259881106fd0ff6494891887f70fec30583fca21f210447c892ea21b1f344d6c5c10c261d9c4d6510b8f9e1da4884c4690fc1441e0b091058c46060a880c63f0c82116287cc5c121ef1d9c2ea50e389960dfa854c59701f14216320889697db132c71b49ad8baa26ae47188f9125e1f7a480d0411231038e48090e301c605a44d589ad0c5242145f681870306010486d50238f1a219a806c62d0305223e222888f17eb24a444f4bf38b8214542e84bf18f9a387a5f7c03f0195223649a888c97d743dc4464be99c7a245a57fc79d0f421a4a45bc8b9116d299e49d88d7921e235a071c0e3120123a63c7840d204520ee30985398b821d9c3f081a90ba905e6368900c81c72fa4533860f0bfe17f48548bed21822fac31286290c3a2fbc57f8bf10b8204d40718bf51022426a071c0e317e610640ab878f0caa1f4424c87ed126624e449a891d122e20ec47487b502f214e42fb50a983a218a457f4a6797d242a45338bf5098a2044330863f0c8220145f3c60b037d299e0718bf30f1e19543e68a67039e2bfc0ae90c117d6126423787ed126624dc49a8929124a227c3f081890ec21d9c87c8be683130dc40c450ff8da23fca87ec7431f2d43ee2689026a1f32fc42e286510bc705142f150ef8c2e1b443da502b8caa129c81550e9815e00aa872c79b0f85038e07190e395fe073c53350dd8d4a081286dc4bd218e01740e140e3a152204c07150c7897a39042b990a3832600aa071c90101c618bc3e190a9218e2fac8518bf501c618bc3e1879b17d212643e8878b0caa11bc85687eca18f182c860c4b7204d41de2e29076a16b00ac858c195037942b64998935124a1f8a854d08517d9224648e8890a14f1e643ca86928e0b1c1449950a381c61e5c8428bed101e189c3e1509b898a201432681bea12f1f543e98692a12317243e9875e9f330bfc7cc4b718fae134440549af8b8a178a2efc5c50bbd027e096838e813b0274007809e8e5b1cb4398869291531dcc3bc869281c7038c5fa87970ec2189c40686610c7e19444028bf1210a2fb442984c511522fac5b881910f9e11bc32b89aea10b074c533508387021152833c7cf08ca1f82829c3711f6541463178182a0571c943f7501d88160f92720c4bd112f05a40df48758c5e1f02071c0e3112e2fb2071c0e303a22bfa071c87517d61d847208be708ce225c5f6848701c62fc42e081391c76219c49785ed11f2238c2ea40e390ea2fac24384670c5e1f443b089ab0b8a38ec7068867124a2fa43c5893502c222740c4836f07fe10040e58b7109a6038a44bc89717ca2fc244bc87517d639045f38467031e1f443b088969c8321d45f5818f0fa21d843bd8bf108de225e4808655112e26be4d785c11082238c47981af0bae15e431c48939172224a71fc85b11b921d643a890192022dc271ec935126538ee23b86b29c731e6c0b48e3787020ffa71ac6550f2612343f648759c6a11fc26484b717d22fb423b88749c6b19c457f81d117da388e40985029c3f19543c984a50fd92f96310865117c9386649989351c2724943594e0d8f2612344334dff8a5615a26f9c929124d37c6495887d0ba937a646f87e1123a24aa68ac37107892f964098660935f23e449787e09203072453348bf91c623e449786b29153204c31385c1026204d457f818302fe199430580710b4e1f1c367855d17de184428a85d1114f151c46e88a5925222fa44bc131026a2bfc440c62f103921f648e88de90f713240b4902690eb1d84434c79310cf19543e686b30fda217e493885b925224da429c7d70f2e203c25c88049093189c40288338c7e198240ec15d0305206635d88028f8305840c1471991f22122382c935115d1bc60b087a307fd1ace3e687e08ce3057481345858c421f0a2b9c195037d07be01e81ee8a4b15cc81b44ed90b6248441444ab8d961b24306442f8e0e1cda1bfc7d704231e8c40241e983c21b2c21740e38c1a1b2c88340058142387c0a78dff03ae001470c81e901c60aa415582b91c2638ec6f48701015a0b246f980390752049c10884ab03e2213c490887b06fe1d4c8658e3e8957001470c814f1bfe038c71d82ab1c260aa438086950e2108460028e19029e37fc0718e3b0556384c154870104a20842164c047019d09ee14a869281c712ac16481e9000a386413d8e3505be028470f814f1bfe388c1ee824d09da038c42788511242248c452889720a212a2255c0a12181114605680c68593001470c827b1c6a13c41648e2285c71a7c37442c9800a386416f80a11c3e053c6ff839d049a0d7425580e2850f1a8437442119c721a7c38941e98142387c13d8e35087638aa002c27b1c6a0b7c0508e1f029e37fc0eb81e91c7e0eac34d875304221104709830f06160c446f88e0d1c7a016c1f186b90432216c42e89211246213c43e837d000a21d40f842118142387c0f48e3f0ea6053c6ff83ab04f638d416f81d70422384c1438e0d062a0b8c6f880a7051e)))) (q (q (ReplayFast.packedGroup 6 0x1ec2453c515114e455288fd11f0ba917de32a81570f2617dc49e87eaa417162453387eaa41340f413f52078b0218cc3ef520582d21e8c26b83fea407011404b52018f46135c40551ff8dca1b8429051fd8f9a47a63c691e8a3f713448fa51f9812e47de00d8148a3eb1f5c40251f3819a47c60608ea0a3df235c42351478ec2451a8f6c7250fdd47ae3e687eaa3d31c8c3f551e78c0e1f1a8f2c4d32355478e3cf83850ebd478614d845a9253187449451df926e37cc8d651dd8c36108c8b551db91ae16328ecc7cd23af1e343f548e79c3e2fa480f45658b8215a42b285270a26239c82085d0a3ab010404b51d3804205228e8c6a1205246e6341877e8e0705948dc45998e0616642ba51578832455a8e7c0450a3d033e05480ce924705ac49151cd919223ac0d085809c4f2334470417182e2389a8e5c88d11d14726477893c904f209c48848a58a7e22942be51c782c600aa8e2c78d23871f343f651c18c9616928dfc1bd032e13728dec78b23771b3c3e251b9870604ba3c4c6ad0a411e0e3c4867b0f05162e2b7858aa36f1a5c80b51b582c604ba8d9c7030e7146c63e887eca35f1a8c29051ad8f9e11bc3f051ab8436100a855c2212155469e8d387aca3530144358820aa34f17d429f515b8ade162289dc3c904ca100288ac38107f5436e2ef89af028e1482863c04f0a41428639284a30fe1425610d83faa0bf1c8c2c4505b8f9a40aa826c79b0f8940f602080450bc140ce0b5893580c61832494c6510cb9248e0b2802a924316ac2be858911a2231a48ec169218d246e0b490da922b1e4c89d491383ca4132487c3bf22b507be34e81ee920b078c84a490383c6428247ec1d9222923ee213905e91f3092c82d48f78c4640f245cc4b720650df60ee837c86f707741bd437983ba0de210ac1d9042908660ec821884270764109428b83b60a2a146c1db05190a260ed8288851f076c14741ed83ae07b20f9c1d703e5162e329858a8bab17042ea45d18b8217422ebc5c10bad1fb632a87ec836b195c0da47ef8caa1fba3f5c6550fd51fce32a87f28b1f194c2c745898ca616222c6c6530b1907c60eb81f083d7075c0f548a39172228a445c8b9111523be47c88ee8bef23e42fb483991f220e2420c8f91081231647c88c4905b245441648f3924623ca40dc923103521464918850919b243c46648f5923a246a443c91d110d23ae49488ea919324a44644885925222123aac9350ea923b649a88ec913b24d444e48ad915a240a45ec8ad1179213647b884c906f23dc41b482f91ee20ba455c9051155226648288988ceb248433a48179242205a3aac9130ea919d647d867491e723f433a463991ea18e2478c8f10c7123be479863891db23b431c48eb91de18e22fbc8eb0bed239e47385f6a34b1adc10bc1d9042d468e22582a10d120a7c0108394a34305740df47f18caa1fc280fc78f203d457e317915e813f079404f44b183c212c2256c1db0959439e0f190e6a1930784864507583ca41d27e9c1e31fa51cf60f1873c8417077c105420983be082228ec50d0a39148e28685228ebf17243af412f8b9604ba102c1df0409081e0ef82068407077c101423383c208ca11ac1e104690a7e0f1829e84630784118422f83c208ba116c1e1045917862e285e08bcb17142f245758a2215d228fc50d0a3d467e05590148a43143429045358a1e14d2153c1e3054d0a860f182a0854b078c15242a383c60a8a1cac1e507290e5e0f28396872707941c9438f83ca0e3a1c8c1e5072140660f29018a33b0584817511989924462848c79d212142ee0f090baa0f70afc83d519b8c4e19828ccc52d0c19465e0cb84cd038146565f487b0a32700fc04a519189ae42128c7c6a10efe463634186e890331e8440c518b8c16060a8c4c52b0c19461e3b087c4a2b70ee41e08f229633456c58c51858aa218328c1c4c902d20ffa6f8c76f1be146062ce88e38c7a197a46fc5b50f9a174e30885c10a2a46042e988e311be23e448e892f11961f8c0d58582a30306a40d387e322ff160c8bec92f119f23e44674bf38c222fca6f8c5c108f637c28bdd13f125d45e62c1857d035618cc3f245418a5240fc2a088a5914a23228bbc161030937c63f081391be145d61078f588f67186c3b390f712021eca87bc61b21ed45ce0718a8506da0d645428715019a030473c5171882e1e3c3d8516f902a19828b6c7ad1232249e49489270fbd45ae3c687cd08f61da489287e091bb24643d645398f1a1f3430987670f62246449488dd124e14e2883c145220d22ce45984faa1bb077c86e51698262060a8b3c70509f545961ab84faa2c7083c7a148c1923a2302421c8b9108545860e981d1147124ce3da8917126a195449987ec90ff245443f489f8fa2195424c87930fd9216e42d889ea2bf1e6c3e3515d8fa212640c4515b839e2a128acc41722af1e3c3da503981e240e28aac5c10ba5454e2948544a2a30724542514f8ea2246c48e890aa29b16f4377514b83be0f4a8a4c7c70d7e18328a2c7970f85208e1e9914507a9003600688f7104544be265912ea28f170409885d4a28b013410351438ac645063048180a27f23e4471513d8c521982708c06901ed380e7218e03047e3842468c93511a144e632a878d227144ee2519128a2731c943a787f1226f38f448351358bde17b41f451338b82) (ReplayFast.packedGroup 6 0x105c1078f4e8a0b0d842824f099e1208ec1298e0e9e13389411e8f4e9c0f14dc3734df79c0e0944122825d1bed381e7848257047e381a784d32f1bf139f600980c89cd3038c36990589caf395c73e8f65057a39a273ec2b1056639f272bcf091e3a0ad472b534387b204b41cb53419d163ccc1598f6ca67f4cfc15a82bd1e194cfe73782b11cb94cf6008802102954cee007801b029527b64f689ef15fd4ce60608a82937b1aac103488b911626f24dfc323045d222e4df8371138108163578204878f1dac899813911ca222c1e3533786224cd638382a0a6670234998c08700554cbe1258efe840709b410152e1976a4b845e1532d80420542995c5df02a14ca6994932b1e3e0ee4766532b876e0ed477353299f5e3b8c1e08f1aa64f011c0a85325818a06ba991c6510c3a1982990c6bd0f4d4ad63f492a325694c7e3b48b54a3631e348d8531d81da039c015531b80964c6605480c8a62f02b40644051809a01442f053158d0a1a2c39c53138cfe005434881490f0226ba988c2350f421b1c40549e383ca078c22a89e28b1318cc2c4530f8386192c30485a4a6171f3430e865120c6169c2b791fd126e23246f9930b0af94c3649d88d711d14c2e90887dea49315bc391858124921faa981c61d0ca24c043ad901926054c263ad93078d4e1e02982c61d0ca24bfe2ef92ff135d4c0e3c086ad0bc14c064d785df025a4bfe0278148a5fb18fc320845aa5f71f343d88be90fd54be600780c8a5ef12ac11a52f5819239d62dc80c11ce94bce023804b0bc115ae97281c30382059c2b552ab80924aaa978c7cf0fc14bbe05480f6a5db16e42c052eb8cf60e42974c19703814b9e2ff86090acd4b960c98163037d4b8e1d383e4a5c30dc45e751b5832646d2447c19108d21f3c44752df896e070296ec16321814b6e3d892d987fa1f9a72cd1330272396296bd15d10b6227a96ac03f01914b4e2b7858ca5a304e477b52cf85221152966c1990725471e3ae8392a0bf059c8e348e98b6a15bc294905e8ba716d42e9488f86e2125c44788e897cf20445f386610bfa17fc84d4be78c8218fc2628be7098a2012965c6550ca62b8a3d9c78f0f654b263688cb8a58f1f3c3f1524d81e20702474c15911d144962348fb29e17145492648e9892e23a2783c8ef125d39ae3c7929a9ccf1f54405488991120f1272cc8891a2939563b491249ca7394c72c8e551ec20af47334e5985560ae415b8e6a9cab0ac41598e729ca7394c7888e55056a3c1a729ce591ca60aec78552c585560adc7b652c385623e5a72cc2af055a39620b6c12902d94b0602692bf8d5e082a95ed2bd094e12745dc52bd973a127c63652bba56e12642528b9ea5734ae46638cdb093a31da95cd2b71906125c5d352b7894212542518bd0a56b1e4c5a452b397d21ed22adc55b0a9a1832958c6bf0d7a1832957c5b5114d4ab62c08e270ba94aae35582d104154aa63c6878f157d4a9e28a9154a32b1f348ca87eca54b1e343c78cd8a5471e343c78b4a9fa711647e98454a54312d494fc29108b54a761b282dc9127224c49f529b8c261d9c88f4889a27e222268ac4691a294a665f4889ea52f38f444f5125a24a442a94ad09d10ed4a4e0498161208549d693a8560a2031f3424f91ad10be1fb20a9c4b3070244020a6c15300260532948c7670f614a3e3608234a51b189c872528b9be61f82944c7250fe14a1e1a587250e9d4a16059802aa507022c015490581662412940c33d0e99446625e819722320e041fd845508b20c840598fd2a4ff1f346f8527d8c7a197293dc7d1093a1fb293cc8f5203d49de05682a2a32701848c95275808a4332939c5110c9d48363b4920ca4e31abc3bf526f8ede4422936c4c30e662022935c79b101e451425f87c7100a20243bc92698d76425a933c7c70faa1f4c35d86a10d25499624e91eca4c717fc2fe84b31c6d498610d8276a4bf1b7c3718692a4bb1bec349525b898620128a2c80f228949661b18500a2131f3c88452578fae116292ac42b0da61eda928c6e50f8d490e14e845aa2e712fc84b8804987b093c7c74b198e5e1cac3494a85805627160ca80e7037916de38a8b190b6e27140a28c3d08f62a140668c54a2a31c8c3e68e3d242a1fbc069847f0385315e81e817e98ab03047454c538a6a18325c7c1391df1271658c862922a2490a2dbcc57163218a48a88b8f02ba45cc92a81310b6e30f4928861118a6024c0c345b7a2e62c640ae8c570c5227140c3819500e2024c54281bd18a603042db80e70c2214542a08c54a4ab2c64929c6290305494623d876f0baa493e43e892b0fcd49362e88e270b05492e81f8e270ba14926467893ca48f1744922c9010f59271e3e788ec938b2c6431489c5138e04ec0a0802b22e6021c0c35243903a2e3a920c7830ede04e423d8ef6a47f1a84814923d8d061e0291dc6ad0a3948e638a91f0914711144518930a46f20348a25235881a1ec2919c7d7101548c6295859ca45f05840c3522d8c661602915c8f51182469a914c329209d489e049817ea44b0714911c0e501d600aa36bc6d722b148863cb8802a28317ec8a0521f8f26470a90ec6e10d2541561e8905507b1486e3058186a43305740c3521786460a6c13a81fb0055485671e88d10f9a1c8c3f585f50b1d484e0308276a423144c3b085dea41f135c0df520d8846)) (q (ReplayFast.packedGroup 6 0x1112042c5c111d5020e041800101091ebe3d785ed0f6d50de2da86d1114d50d63c687f18e461fc453392d2938f06444e351ab89aa1e8c0b091aa932703a446c49919322264c0155433a26e1d32a18c723179550a62669026a8471e343b38866a72318942de865ea71b05a426981c2a2f745ec2e853638d0e07840f1868d0e6a0cd29afc481090e2f127e8c1e1272127b63d189ec8e8b1d147e85339818a4ce297dc78d25f54abe30892aea4ab186c92a48a78c22229a961c48d2719430e35090c2a57b09549af50ed874243b2850c7932141058e0b181bc87730ee49b152bb85564b0a8abd2bd0fd24aea3aac61b22ad170e2e187548a471ab42914e358f9a38d28c9c2672325508635d82e2937f1b1c4df416d80be05b2838c0ad20e1080e0218202a83f204c94652378c4e48da907c169241d07be0eb81eea837057486053f38c3a4fca960c3cf258150663e88487249142461c49090a81f058492952498f1a1fb23e4c90d0ea116662e287c8816b193c05a859897db1e8c5f649218ade2482809c3d907a21d6c3bf500b832e06f27ebc5c70a1e18bc3cb860c9e7b11949634f279e7a3f5c1d983bd1e4d3f5e7e18ffd076e3cca79ecfd71e7a0ebc7fe4f298d0a19f43744de98ede37a42ea4927924e24da4b1c5ab24910736286868f0cfa3ca40e6877f0f02187432894210bc107367949429039a0724a1189630a1a50ac4b2900b283e2044809500ba83247f40d48e18a01337cc35941cd9e524024794942312c60732804c50d0a1e1a1433e86250b7a15842b186e90126503a4b1c50d28561d9c0e48968839b3ca433e86850dce1434a1594292026402c80488110da24fe44b1941b0f9a073409887df12fe494c49281611c7a2fc44fa542b8c3a19442ef4f299026189c330863f1e521c6c910942aa85b1454749542b8e3650a4288850f004a007c0d8941f0e4a1c8ca16942b0a120d8407985a513b550b6012801701923d760628ea09e53204c313940f0cc218fc3329429002e1a2c01286850cfa390c79485bd01923d74a0f8853284e1ccc153942d0dd550be0628f0aa85b14241b2826f267e50ae0e4894e9ebb1a2c34287e90e6e142418d85029e531a2c3428f5d0e69390e40994292021380e7018e4304be095c79454298d1619f438754278f2e203c9b254258a1a1a3c33e86230bc2177c0a28780a84707244b65421828a503aa0fc1c912e150763ee864ea837288c513910d144950664b6910d12d13d763428797101e3d72a0bc62f228950560bd860ca81b024ca065413a6523bbc1ce8ed2a8231cdc2d2525b84da081a7aed25b10053ce64c286d112fd390e7218f5d047a3ce2a07c1c70392250aa06c50d0a1e18b42b3534183ce4cfe99f9340889b1134327540ba6920b52a04c5c70a1e500e3d19402904709bc411540784de4f5aa02c62f0b8e143c3cd940382c21832a00c16908054ffe0fa836504fd4ff6105836504114fee28a8a18a7f3289c28a8a30920702b448153f783ea0f4a9fad3550e1e1bf440149ab93561752784c5b90e9937de6fb8f0927ea3c9412c8e00a7eb3c2478a53f38ca217829f8c21b098e100a291c5dd0a454fbe26791f4a43b1b7490e52678c4e20343cb92371012499c402535981661c1c9ac52998c364a648ab53ed8c361e3c0ab91570832245c44683e6a7d7003c00c80caa7d3012c9f3c6a921994f96270821b08014f8e6148767184d4f865658497157d4f7e24d8b98a7bb07940f1845c8e1b1c3434948f983b223e29edc06101294f660f182a50d1600aa4dec04913794f5e35293d58092081a9e9c6c1045d4f4612882b901c54f3e416886aa79b1a9413893cb8086081a9d9c26b27654f2642b882f00f54f1e03f93c5905e215a9e1c6810e254e3e139836c84530a541498229271e08ca9e0c6c105c54efe2ae8098a77b12ec27f53bb838e25f2114c685045200aa9dcc6c104654ede030805d066d4ed60e48ad4a70f4e1c5ed466b893e330a1bec66b06f94ece36093b180c208ca9d7c3c908b94eb6363822ea75704ec38153a980ce08b206ccc8901b22a5a9d3c04101314e960308230a747018411653a18d8208c29cfc7250e4630029cec36509fd4e6e07e805700f51be606d80d716fd1bde37b86f91e0e1f929ccc36109fd4e5e3de877ea72b42fc9be5393892612342438bb8a72308c49c7c01f0d254e362528499178d4e2e0d980dea71301649ba5387892e33929c2c6c704614e0e1f08212a703016410b537f8dea0a2a9bec05b060a4dd29bdc06100554de65fd8c05093e2dca9bbc17700f54dd635c8214a6e707245ed5371839229e29b7ca43038e296a9b6c46f18314a5605382e5252a0d729b5c6c721914da601a81eaa6cf1b4c1a284171f114d9631787c6a6c70ec41da8f34a6c312742538b8ca6bf094412b8e14813718ac317809aa6bb07245cb416d82f605b29adc031202d4a5694a828aa6b30ca41514ee3a6b23b8c1dd8f1aa6b30e941d18ece8e531ca43f753158eb60e4a92dc68b262a496c39a5357807e4c629aac6fb0e1d4d4e2ac86a3008a148a785c6111e154d4634f86a70f7d4d3e09580b1005549963e89264a69b019c988534b8c2e1b44915534985420a9c05682dca1db1d4c8765347808a1a8c2ac8520a68b1c0435582c70e2541c61629070a65f083c2518f4ca0b30d8439b4f658da6) (q (ReplayFast.packedGroup 6 0x1d9c8335563899e558a9f2d3e507fd561e2478c6cab0b18240c35583852e11720f9c69d03e5560626392ceaaff019c079557da5e60322a98c57d2a621f7a916c519207a4bcc0288052907f20fc42188cd126248b2abdc72d2a6d55e610d87a309aa100aabbc35b069228eaabac815227955ce45987aeaae318a432f48278e9e209c2c7556f8f460584919956d8b26183217ec5e105fa26baab5d5310fcd18ce3f186330af955a6486892caacf42f4306453f8da2185c47a853f0bea43baab2c1310301469e2da91a6a28704c42899142aac70a4497e55618826107c2148b34aabf1084aa2555d890a122c64f466b894a19aaaadc6d30da2308a90bc515242d556666584171845555e553840d1569469e28a86d1234d55562399456a42f184c2e848e18fae133c919845b0622485a2bfc8db11c238f4466857f0fd946663d29198aaa7105c8a755518f46132c919554f8d5214728d3c617234d448e89184faaa9b1e3c96d554b82c255260499044a48f184c923547581a651d2aa3c6250b7a19728d3c5d111c241044618919234d551636987ae8aeb1c2c2ba503f8b5a40fa8bdd17b0fcd550e1a58b28aa83418c5ae50778c3a41daa9fc6250a5616f42b1553d8ece29da65fc769197d481e4648df3240d54ee2dc834b28c954e62898582a87f50fc0258562a8ab086ca2a52758b7a14ac31292751bfd4846354869f0ac11ede3688cae8a7f23d446087b7242214faa9bc7a309aa202a4c9c52b132554d610d8274a4c30d7c9304f6786be3d9aa99c5f111d554c62898761285554be09b8de8aa5b2054991552b8f9a1f3c67247b18f1e104c3d855298d3e1b9aa93c56f01093d9e10d8f66aa4b0f643539012aa471d9c3f0400d801a218a8e4c7d123925062a90c5ab01ba518a8f7c5ab01ba06d48f79462aa3f15bc46888ed0be2456aa8ec67f0d221e02a8dc049293148f633b923caa333f1c1dd8f2a9dc73b8c7918fad07523ba2884c8a32211545e33e868f0f014b9e9738180aa2b183477687a7298319dca6055138d0a1a3c3d3944ca83b1a3c34585112839544633e86850dcd543e95886e6aa1b1a141184cbf8ece32faa08c6850a1e1a2c28894108d0f19fc34381e103be1b9c13b511f8c26447a2bfc6330afd542e13694acaa130c7c13b550780ba03caa82c40307f61e7c1ca5503961601dc52455018e020a9aa7fc04d041153f62ae86eea9f70134a4e54f983ea0f629a1d34307a553de05480f2a9eb04b41ca54f38cfe1a34389408ba426022c13f54db8da2536aa78d42b0eae1e0433b87a6a9df08b4117806b095553b68d7908f242553ae30e90770f124fcaa74c23100d60ffaa73c555207a1482a72c9171c7a4282a71c0b9054d538629785989beb077c0f182d282e337d40b854df83ea0b4a7bfcf83074a3dfaa6ec27f04ea1b04814548990225222a6dc34b2271536636987508f931f24496529d83ea4a728d7c553235d535e1b184fea1f3184c87c54d5825a0ffaa69c7cf1359534634f94c105c5533e2c8864ea99b2cac9c88b2ca997106465254c98d560822a63c3650a115316380870ea9871a7c37394c18d021c3a9dec361277952fe2fe85ff07fd52f6297808b0acd52ee33c86890f0152e67769306a7c34f8424f84a5156552de02e8094a9531f34a544211902212fc10854b585a21c52a59c78f0f1a305aa58c6790d121dfaa57c7cf0f9a3082a56c6af05964f526fac17302ee37d2a55c1731de94336166871482cb0fec201816507293f6611284028d5b1ab402590cc9fab3bb4a4a4f8f9f1e3f643a08fd4a953249c8e254a7859e1c52870c75b28f53bb633d90e082e305c477649c78cae271aa52d49717e1528e2068e54a9431c04150549f88463952a4ec6ab0415526e14b845aa9331abc1045497a8fa24da93cd27912555256353877ea92714cc2d254918a561662a47c2910669264e4c985a301df03bc0155035897240d2a46c2d50195484e909827ea90b1f3ca42548ba7fe07d4909d213012d522625c8502a90f127c8d8548588da1f8a930c1f524c1520e25c91f4a46b1e3c91a548184ce51fe0308098a8fb37cc3b387dea8f71abc3c0547983be0f42a3bc09103f609d2a3ac56d0b3d51ce1418446a8e340f40c0546f87fa1eba45ac34909061c9c27d874f121a22d2a36c34906a62c42a35c6d10da629ca9c9c48b090a33229afd39326be2f42a34c4730ed21f82a33c4fb22461f9aa32c72728c6209c3a654638e4e4b4aa30c00f002203ca6ffc6250b7a37faa2fc35706b628da8a7d14f0f6951761ab835301c548b691687e2a8b7241c4848e3d119248b43f654598f4a14c42ab525fa4be4a0e31285bd0a5615842b480452505515e3b487e6a8ab131c88a54538ea251464678910a89f3c5c95d8f629f771e3c3c68cd29ee71da43b38cb29ecf07d413a443d887a3dcc7dd843f1fbd10f621e8f6d08763d9a21ec441087a3edaa26c50f0b8e1832a25c3170626202aa24c30d0616100aa23c387288551162fc86050301510e0ad812ea88317e43028182a31717f48c54fcf82be01ba7c8c1e503c210027c2cf8509ea13e47ce4f859f1e13dc7e444eb89d613d427784f91f2113ae2758f8509ee3ef2275c4f109d63e0a778cfdb1de2173c7e7535f890a4d7aa1fc5690ac650f635190cca87700fc04c4d419a821832a1cc93717ea) (ReplayFast.packedGroup 6 0x259ca13880f282e1a849338abb24d645ccb34c6830f0d499e84d8a6110a62b1c0c89427282e1a843b0880f12d2259c0ac84970f9e44f4933863f098611bc9108a9d23de1f9456f8925163222743b981891559599e3e788a391461f82884c7cf06e211a4884566582be022482147058e0a227ab31cdf32bc55986328903d29d5597e3bc869f0bb50a9615184b50549571623195c4a127424c47e564580c21574377809d274e41440b093b2aa071e5c4044c2d86421b04864470d8b8e172432186450e192d8e5b18c2d00f201cc56c4b63aa062d8a9cac6290cc946660b0862d233146fe9ca81f09e6b46fc2714f1f8b4a16fa1e0c019002202621ddc2c727990e961d283bb07820ef41d18ee6874b59141d28f35075a3c721d2c3a5077e3c7ab22cecd1da20e9c76943c187763b941d58ef687770f041dd83a91f71025600c80110129519634d83c1007207c2019c0332c8a01fa9b8c69703e14d3e11d81f0a49b21944388007842a001c145511ba6364d5c2b149b99372446c58649bb89824932394ca670e5126e64dd89b926e22e0a619c131281d300e49b8df3258d26ee3208a7903a607246148b831c82598460a49b982ba18a44dd89b91806065c60f934f186629e40e18c1503a612f46144c2f86925192601c15d037a034c0df913d0c52061c0c1805d14f24e9c9c88c2f2a76300c26084d9102930ceb2f965b186559860e981cf039230a45868b8317ce506c6198c1f2cb71264b2d565f94f2074c0e48c2917ce2e0ab2ec9370fd9596e3e7846f215a487ab2cc0f102d21e8c90084030e5e4322b2bc68307294736078938c91d315bc39187cd0caa14a4474920b11a617cc8e6565582fe539c83147f18b561fc2b29c025002e032a80cc3cd20311ee635087b90f0159462b885a4ac9f0d641ab8a96ac9b006c01080f6a86b16aca1a5501aa020b72b25c12b0339592625a9398a5a31dbc9685647a58e15bc2e08f06ac8b4f140f7564388f656b2b20d0c504121a942b355ad8ed256b2b1fc0b3054d58f613f827700c208d2b1dc78d0f1e3292b1cd34f037d426e0ae880f0f2e426ab1bc62f269f061c0c1805d00824d3ab1ac0430d4a0822b19c0b3053d58c62e585c502a158863478017072a05448c583fea8e3188c0a19470a9ff0f3ca7f561f80ae00bc07e807ea69b447483b5311802203da916d6212c3d2c46988934d02ce07122f1c6230bc5187e30f922c94fb29f4588538384824e0ab17d62f1e3e3ee41d78faeac5f58bc79a839d1f8d58be1cd83a31e5558b625e8502ac5720449915629841e0c1a2d0c59d0b4214cc07956278c5e1f0a9fec04327f9589602d82eb0429588e7878f25048a3c02b10d621056e0ae474556219cf20af47cb561f9e2e397415d8f3298a712ac629561d89ce558420e43e98f260fa2384c7090541586e0958148ac3317142e48786ac2f1244944561582ba46fcb0556138dca58460498dfeac1f1e3c20b9128ac1b1e8c405560b82ba070ab04c7d71005581e225873c9d9f3ba477783bd1d9d29f60e78a7cac0b074c53e56038c4e203433048678bda219a385c70b054558061fd95ff87fe1e94afe5271a4e20f52afec18709fe01841338230abf70584821808f123557e64088502986f051483b4b878e2a29f406080cd03922e1ca0d8c372bef11bc74554e987f61a0c3cf94e8aaf70584a71c79b1f21518e84b957aa72716aca31535fa7264d7a953c611254d058e0c98162a1331c2ca7140d187da0c7c22580d121320a9a114c1e104514c4e0139312a457185c91551738f4645ca2a0c5a90a8157d610d8164abe70f2caf8c75b0f0d479e2fd91e6891f123c54955ef84d20daaaf6c4c727e2100c1128098abd7133c91951bb8ec246eaaf4c2d929920b4a616ca7700ea30b2af3c6a70f0d57963ef83b30fc5578e3e687e2abc3172c2e48392abbf105448a55dd994a129c63052e781264b9aaedc6c30f4d4b9e31692e6abb3126c66155d7894e4712939c5c724e557562139544a4e349c41e855d38da21d1aae8c16127c9573e33e868f0f0951e60f29478a46b1dac91a4fcf88522cfa10ec21d1f9d573624d8497152503be10f827681d303a407755cb8ece1eb2480c76b226624043d75245a48a1752874c60502be43a2ae4c345227111e623c932488af115c0da55c79962119c66f51e1886a478401555c588d616da8acc6d322b1570e0ad813b0301570609a85d4ab7f04b4adec04d02a1148e0278522ab0f169c831448b8916561a90dc5fd243544ee13e913b04e956ee2f08789135d24ce3c68932a39315bc2e091c8a88f04eca23433385220ccaadcc62d028648b2adbc1e503c21012adac31d2a6d4e4e2499392ab030e04ac055b38ec241daad8c243271156be0f281e308a956b6aaf89191be6515aad5c42122d552963e694a498af194430e814518ae53aaad4c067046544a60ac84a12251569e23d94568d531aa435385de904f1c9c41355a5808e052a8a9c07122a545b63e6878d22d9568e24d8c8eab4305640da559f927223d43d64e3fa38a38fc87c559d97e24a2e9458936a3c71dd48f1559b80ba00aaaccc65122dd4a463099290ab2f1d9c8d35595a9ce05faac9c6130ece1ec4833c3fd20cd1b5e30b86d6ab23184c3b39170851f0bfc147558f806207c2a23c199288d5636046814102fd562e31e9036ab13))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc3e68f09120e29264688e3d11cf456c2fa87ea88f31e6c1ff433387ca2ab4199815308f22b923dac16107fd11e63c1876908f6400a1f2c7ed239a2b4423c84b915ce054c57287b5149212cc55d841902ae12dc53092a5096a2a7423f83330f9a575c47389390ec22244aef83e514ee0dbc9fb8fc908fa2a2a3dad1cd15a20ccc28187b514ee473456887ed283629840a98ae508fe12d425984b9153a2aec573960f15b3224449c91c48f6b473456887ed06660dfc54e8479096612e455d8ae70a120cf439290a112762434199926b272911e68e68ad10666140a1bfc4b524b10cce1848abb239a2b443f6837f283629844088ae717e224f438c8939112224dc6f987cd094a05640a98ae50f1e06340da80d30e8a2a2c23c8a77082e44a41f48a9d041a12d41b0833288f34734568881115ce1f341848abb0fda0dfca0d8a6117e224dc6f9874515160564252893d0e3206340da893b121a24e4448815315ca11e42068aad2c922a7439294a90f1e1d843d593f706de0fac17587488e8b11f43f14479a39a2b441848abb0fda0dfca0d8a6110222b9c5f88939112224dc6f987cd094a05640a98ae50f1e0f941b794a90fc61d843b4847d155a4fdc545437f94920dfc367815315ca1b4456c91cd15a2204457387cd02a62b941848abb149210643c7847915be47f44b189371be606ac3f144798c4a14ac9c892750b7a18f433b8679242240dc2ce8745063a1cda1bfd1cd15a2204457387cd02a62b941848abb0832186c3c787ed0f6a24cc48b84a5094638f45308a9d23fa065c4dd8ade86130c248b98a488613054c572967715ce0dfc1848aad0ed2473456887ed2836298423d818d0d6624bca0788410262592423c8a8aacef47344088ad086ff0c245568a9d02a62b943b491cd15a21fb4a0d8a6108f60dfc57391b99c32575a184d1cd15a21fb425992630702445422a830902c20ffc3d284ff061657f2184c7ed239a2b44259838108aa4454184918387a641ec27f430982a60c24726c67723710c2652491830f461d843f68e4d02a62b9430d87ed239a2b442599115041a0e0422a83090fda4734568948589660e0422a9115061613fa8c1c76102a62b94524861b0fda473456884b3222a08341c08455230629841bf830928aa56041858a77231e2a2c1a7842b0da63e22184c15315ca2b9c3c68281153a10bc253905b0e4a24e449d88f510e61eb418486d101a6037456c903b15bd51ce43a919d286701040a853998cee1b043c387c4a64b102489451738fda071c726c87b14c1054e0a98aad239a2b4431388130fda214c57386610c7e190423d917314c212dc43d8671157629240a6840b02664c9454580cd018a3932992c7ed239a2b449508ef309462a728b9d1cd15a2204c0a98aad0fda214c573847b0f9a1fb48e68ad10a0612d454e905b1f92217caf241538c4e473456888130fda214c57387cd0cc21994284850302a6169c19e84b5096e2aec54e8a611c3e1c94a194ac7818a25a623e8e8a8fdb1fb449b8df312d22b9c56389678fa211bc3f147ed92d22b9c8b98ae50f1a2b1c3e891cd15a2259c3f6927b08fe4e6454e517392d22b9c8e68ad112ce2b1c409850906c211bc54e8c0324c925a68e68ad112ce2044a6391cd15a220444b4863f158e11bc5f38a6104222aec24b932514ee45cc9d6822f0f42200a8b9d1cd15a225a431f821115762044563846f17ce298424b9325153a083c8b98f4aa64b473456884c31fc925a68e68ad117ce2984408913d2ced259e54591cd15a2259c5728813019a03144b4496792ce29845638a8b239a2b44a4280cd124a031471e948715ce20444b4c7151d41259e5458ac708da4734568896912ce2f9c573818f28e60334a4280c5124a24bc71e8841113e4c9455d81692cf659ac0b98a48acf71c547415473a39a2b4423f84c1238a2a7449b8bf528e559e631781610f36507c409940f227a4e549b2919d186a18ec2ad86a12562100413586ea9013203c4049145100a1f1c39886a1212d59de0e38a48a8730dc4a1c889eaceb487c42d915ca2e747345688417082a2b948b98a48a8e71f3c2369472ace71f3c237818f088947b63e691eca39b47340e58a60a4d7169c3a6526783ea487413b51cdacea473457296731576104c573848d24ce2a748508349127e22dc23b84faa4cf59cc9338ac7099a49aab3ad67324ce2b1c268926b8ce249aa05ac0b5101559ce935816912d2259cb398a9d09a659aab39d1cd15ca49ac43d8ac708c60b7c8c88ae72cc65062b35c6292c7358e4b0551918c5205a43d184d7241e4644b0585730c8e197c30685951c2147368e68ac72cd621ec55d4e378f3638dab35c4772cd62b9c2469671a43e598eb318936a82f01b411851cdacd62b9ca0b84872cde1f443f792650e462a748e68adeacd720343cb96030c7e464440284d1282e2b1a933d66b1576505c57284130902119479e8931116e13ec1ab8349039629dc54e8a6109b249ac972896912ce582c911958d24cd59ae55d84812cd559be49b966d9be63cf2a0bcabb0902505cb35cae7243e24dc6f98ae708ca578aa0bc6270f2e2034a0b88d3039629840e896030cca292431d863f0c82169c0ae860d244206f4293859b0e36034c2c78adea82f37cc8d68761246d49ae0e88a48a4cf2ab457287830ed23f8a8b9c62f12d2) (ReplayFast.packedGroup 6 0x38a5c6c5ab0f9a578c3918a4912492706a0d8b8d14a2506c5c685b9019a48e44e088111726271c5cc4b8d8cae07240c68b8d102620445468a8f0f9a272c54485bd2722418c31e8333246251f438d893723b1272e3e6878d0b5615bc8fe87231396482a5c6c0cd0e2a3a840d58ffe93831c542de852b27224e5474b863d022e167c9188fa726b213f497e4577939206844e08576938f1f342dc856f0e46298452481171387231c2c049c1938e2e4406687150392316462889c313824ce45c687cd0b7257ec74b8c450b7a1e4c4b18c4c98b31c5406095f6989703042dc8e9697232a0c5c885bd2722418c9ca863d102648c45478333151a1c6c3e8949723b12e465c88be5151a2a3c9858a889723063c5478a8925960ccc3e8846f2c8d2a1e78392c6938f1c544088be7272a03342de923915062a24528856f08de37744e388ef924a4b1a2bbc9c90b6e074c541818f2b8a2a0c0668715258e1f3c6df8dbb1d1624bc477856f0aee2a242de8fee939754cc49b49c9939255342db49c983422a1c62c89c913965b3c5c88be702ba506c62d8c4b23e6249471e91c508fe59aa8f9c46f258d2a1eaa685b710261c548f98a86aa9b074c54351f1a2a224928b0c0f1232d06860d091610b6d2c6e20985f18c261d9caa641a183422c6a1f2c56f0f1a1f3432a91d9241624dc49d85f111d6235c0c596a925a5068638a96f917ce06841f28b210f9a1e340668a39018216e44b18e970b7a2c721f2cbe7039e2a3c8ee8a7f2dee0f94328930b27222a220d0c7152df22f9c8f881a12da947c658f8813019a47c451c41a18342073c5468a890b7a5a820d0c7150ade1f3432a80cd039e2a344098ea11bba06ac0d096fb9e0e1f8a8edd1fd0ade1c8c4b18a61127604048ed56f9adf25b3457656f9839e071c52856f7826a443258dd6f7163540463919010adef073c54356d782d21e6c8f251cfadae473c0bf56f580a24afab79c1cf15195bc60e38a38addf2e5c3688b90a1a707840ef827698a7434c62956ed8182443c3f256eb925250ac35185530dd54576187963290b71e4c3e8915d10b61fca80cc75b20313d2610784091e023d241d18f4aadd3057c0c356e789764e92b72c4bb0a0d577e0ab95de9047208c1e956e38d061e941ca83fea3f301048fc56e18152405272cc76b081a3962444d13308ce04e444442519e9e09447a155038c221752705cadf1c1549a63cb950324d22012b6fc63f2c055b7626a8848adb73d1475982f71ec1150628a8540adb30cb49d656d7809e147ab6ac1cf151d49ce11793a9045a1a14007856a833b0094014819d24e55b4e0e78332ada3072419956cf83922a1ab66c1c914715b2e2409052ad930bdc02d88452d8f037c41b8862ad8b06e405885a18b4203e29c2c31727095b0e31185de8a2f00ec28b525b8086496ab60d223208d1d8eac6802a8b870574ac6967b030e060c2df808702762a121bac78f0ec60dd42e153f182c24fc2b5fc6d31f815af61af82d2ad770c54abf527d8c4a16f493e9230ad73483c3269200ad6f1e8c201458f8a5216c42c756b590be1fba89ac891226946563b3878d23295ace6c38d8507be357240ec62910395ac62668670ad5f04d48aa56ad903620d406f56ab901a1e5c8fa40b5a1f613443eb860b016a07028bed17d0fc55aa606981c0ad4f065c32751fb8f2e47eab52c6512721187e0a3861ead47006406456a18c4e204c332569fa676475281fc0c1207d5a763cb880d23f5466e409919aa23b44744d7569b82fe462c2ae9364abaf176cb1386cf2bad443e88781aead3302340c256978c761832b4ac733100d4fbe40693ee8f7f1a8c3df56938cee1aec3c387bead2318ac8c4568f8b2e1ceab46d68d093612745c2568d96f2129c610568b82ba59aaa7fc6af29fd5a263068551030d21263cb8848ad0f07940f083faad0b065c3eb84d108b519be3378216800f1ae437a82f9000d23f62299087108a19b447e56838c4e1992b40d0011ee20be47ac567f89b203c440586490c9a169430481c4acfb1dac88f55f18f3618bc8af87c30d4257c2b3dc093208559de0ad813b20a1581672982d30b6d575e8c5921b026201c44535183870212cc88a918308a9563e05580c8aaaf007401180f697674aec5d9551982ba06f2413c0db104d533e569834b1919526e0e58a56a3971f3c20f878f28d2395449285ef239551763b79108869f51742db834f06aa29c29fdd2bb17694f0e20f840715794aee3b4876f17bd122e24592bb1772120c5ce52bb890212245cf526ba7f6283a6f2c10501fe37925d9c767176549660af8934891712142455211aaae2b4a8e6c6772785432ea5890caa0bb41743b38332a2e73dcc67e876f196944a62a780630a69391634d958e9bdb37b40888e44a1d31d9c3b48bb2a17b31ec5d0849718dd42260b0815d09b538e60ad90e8970f06e4a6744c9899238e253eca7d170e58142db4f378dd61ba43cd90889e373fec651cca31fdd3b3e79992c525763d82573cfc91e6e08ec7ac4ae5a0061eac7fc4adf84a6091c781490f9d9e243ca8c4ad184da05fa1d6cfc7075a3ba21dec3bd1e350e9e1d3962e87570eac1d083b71e390eae79183ab1f592aee13790dc955b00ac21a949a953b166c07c4a8b8c5e1e5c0ae880d227a18ec31f86410c1a488485e81bc94ef05748054a618e46)) (q (ReplayFast.packedGroup 6 0x1f3c4c48977010a12643c9965c992325f40e7896098eb27ac0e693ba93ef1c8c2c649eb93d6072c4fb4a2d8ede3832501c1d3128527ae0e8819d0ca627ac4db8983031e17042b787cf140527ae4f5819c9453103c8b249eb93d6501451489fb08ca2e32514ca29145759bc44f4a2993d6074c4b84a159e7a103c1ab912293ef06740e889730052005c00f8025280a264424086530f9e27dc4d085c1031e15bc501cf071e7927de28693f3285605143b0818f2212263a4edc48713b527ae0ae8fd693b71f4439187ee936f143400b802927e650ac3bd814892cb1e6c648419d833a28540e98964933f24dc4c0cdf3107b11dcaf147dda5221d9c83343a98ef60f1a1cac6230bc106760ce8981039e25920cecc95033906de3289424833b20f45158a03072a27ac0db899f038e26040ce8131028a0ea20cec19d107a0e544f580290d1e0e5c28693f324e106de41e8a2b072a27ac50181b71302057488295cb145106de501846f107a28ac0ce89f70f1e171c20c912114522f9c328861d145a5074a898499036e3ef21e3c6231b7506761ca89eb140620f4515819d281e441c09883a9a9a628a20cec981140606745148c75107a534c515419d940620f4515850d0d161a3c32893f3285630d43b09323102246b451687dd124a24ac3c6819d1c7a23d425e927b24aa0fec4ed821b136d0e5641e868f0cfa0e641ca8a290f021434a15439580521a3c1cc8395140620f451585cd0ed6573c1d489f7081a0dc47d743a98b9a00a43478399072a280c00b846902a220f41cc85cd2b9e28ac3b583a903ce20f451583c70846503c4c043a9a652504c1cf83a91e553246313944c939b09c4b1a483d992625947228c91140625944098f5b08de27dc0c7909b110228b40989059139a02fc0d792971079416651689f70d161a1400f94c70a12140c4db823320b201d410787251ead3d6e4b294051c8b073c4c04c99841e3d6a648cc91192b506c649c1cd133d32464c08813038e140c25b899e98fb1e6c0b4944c98eb1434098813527e628a2639c6450c1931c631d92b09803030474d49ab99f61c9c647492184d6061a3aac1c915d1174618a90c88b330edc722458d8a52145449043e98ade16ac1f4858d11a6234446489070b02045c3a643e981fe042c78494510b01055e35795f282a70134103407580ea054c3d484bd0982131423f85d1264613f42cc81571666073c5504157a0c616f41f48157261631ca2ccd0630c4a057490c91050a9e1554a78859887d34c2c5964157a38a24e444888f50b7a055c30d8419203e1d548ac83e90ec21b3c106942b0aaa09f453489c71801174663e87cf00ea054c25e84c1098a31c463c8c9b0f1e184c3b389ab0fbe04c4497892b227e23d42e891590f5a407c2898c050d9e4b9c5994c7182a631f423f8c6880eb054c03a8c7d0982131423f8c9318d357148d8415380ea31f425e84c1098a57dc3e88c7102a631a464c415397ca204cb41815318ea32442de87930182258c64a4c718b8231c2b3ac131110131c626284c118fa01d4afb8c7d00ea12f4260847f0fa219540c7846f258e249471e88ed113e1fbc2b78c7118ee1c6c639881324f957de55095f7192632742e088132d061f3c2dc85bd031e030464b917f8ca615bc47689c280eb1304262807522fe2a842dd9675193a204c0e780c11e162ccc3b095d6aceb565c03a55cba9da534a8bfc07518fa12f426095cb152616ec23792c70a2a03048bf55cb98fa227cae28c7ca9db04c492954a38c221b44ae5407580ea31f425e84c1098a31d4b2d8c9a80eb31f426084c517ca01d45508c9d0c2e528c0e78b32a94712f426084c518f21e3c0ae9253028a528c635407598fa1f4499184fd17ca12f4260847f00ea31a625e84c108fe31dca768b3102ba494c0a2967518d153b626081cf153d01d683185a70c3a14dc8e286170f1a1b4449c893311ea23043d68761285641dc289804f0a8e01c490c94ed164a01d454954ed882e1064a768b0098fb12dc25e84c1098a11fc6368c850f265aa44098c83238624e447a96cf18fa1b4487786170eaa10343d68b2718c61d9c0ae910519015b3ea5487671902418c98585bd18fd5aa625b84bd098231b42628c850f262a5423f932319025aa433285a70f9a470c49b80c11192258c2c18c7f0a2a16f463e56a98c52073c5934bff97fe29a2b35ce172c8f042c6f752f981524be4977531182a2003c9885613883246525ffc1cf16012cae5958b0100ea2ffa595c07300ee2caa8efd1c50ece477a882c145220957ee0a28880abef32745f28c9aab8b24dc6f991f2a2d710348b5554d83b21ae441252eba5d608227e9cfd305461a241c95533912224e490f547d97ca1e1a947c275251e09fa99cc23520ad393e0d581a91c9d4b2e3918a489bbb12643c98ddd113d48e601592232161162629485af0e4616248eb501d84763e227d3c4d32d153a862c9873a9bbb224c0ab8371203936fe3cf838d07fd36ee0a285e498b751cc1c5847898b31dec83b49c9a476147435185da9383204c2834577812640ba183c31d06d106864e481a10aee27042db81d3060d31368508b918e4a21ce49d87f1921a3c22183c9c10b6e072c4e08a51225619c453b887b2d6211fc0698a7d0b6e0d245478a810f261c94b0b87f112762a2443985bd060e4e5410788152c26) (q (ReplayFast.packedGroup 6 0x6740e681cb1c890f1e3b08767078e0cca1f2c1f520a907360e6819d87ca118c31c85010be213c45058979033a5bdc503419d88c60f940ce86390a0217c42788a0b12f247744f2861b0a1a50ac3b085e10a1a118c1f293f328560f342f889790a0218e4012801f0852106450089eb13dd178639192fa89e325e45f381d114010f96280887b033a18e428085f1131a17fc0cb87a9004a007c2788be7096e4b7c07b85e112ee26241f2894292ef25dc4fd96f713f125de20c878f224228c419983e58e4616b41f245e18a1a50ac2f085e489e313c42f88c9089e318e42f8897709e2139c3d488150a1a005c34780290cfa4c8c0a589830efe3bc2278c501131a182c0cb868b0d0a19f4268923303821ce4387831d09e213bc27c8f9e89e33e2c2788fca931b140487d898c92ef10a42098976931b14042f886390f52544c307861d131a4304813897d13e62864510847f2c25263631c87a90a02544c30e860f0be2409c23f898d13f225dc4fd84292329263623f84e7131a104c8ca898383a2260a2f8c5010c721ea40ae85f1132218a44c749918a0244ac2f8c50102ba18e43d484630d1619f4314944d132228044ca89ed036e104c23b85f1140d26562318a0b0c7226445008a230339235646a89390b1126460ae8629289a1ea4347868517ce282c3d381b7281e281c098910c8bc314344ca85e1079a264422a4995a5fa264618784fe8bcb143400b80290292545c2f2498f90f6544a4c6ca031441262e5b889858c1643ea4b9c38124e11406280899b0c721ea44c281b703a225ca4c2c6390a02266c2318995002e171c014850f004a007c4d0847703a225cc31489850826109c20f89911316263ca019455135226342489422930b14044cd89a10c7207444b9862908ee005c0148025003e0ff44d494090be226421fec7670f1a0ff471d45018a1a32544d0942b27e61a3c33e86390f521e041e68463132a06742808c75135114063458685097220444c284550a020c4439c4c958b9a18e43d480170d161a3c012867d128e0324060870f0efe1d9c74f4c75938e251a4c2c811206918e664a8639130a31d4231899510a626a40ce868b0d0a1cd43918e4298eb18e42318c95132a067463a89a91446266a6e0c4771c1932560e58c951b82073463a8a209b8307340ce85ab039637043288a19031a067432987cd0ade021449b88d30e46456c2fa91ea9b83072c722919b130932560e58463039a280263ac9850d161a143cb880d2c124fbc39c4a33899e5aaa516c473145926d60618e968c7328cc0e9846312b618e44da4a33930a067434586850cfa28cc5f388130e6a1c3c63a901112e131d65198be708c631d450581cf2836262263ac9c7033928ce4b08463140218e463a4a2388ee2e32504c25b04aa37e24cec7230f261faa4c2c96d133a073c4c249a3832e4b7a4cec96d133a07244d1499d88c6282431cc025003e29dcb5880f688c7288c237818f133a118c31c819d0d161a14b158a330e6a1c8c6e089f4944718e44ce846f031e06745118a2e950f1f448f449eb897a05a40e183fb09fe0c5407b499d833a118c4ce8639150e27ac64a8be72c56071c4d04c958f9e063c4f5850d192a50ac3b091ad124a38f48f481cf12e132563298c94950f194c0db818f150e32564e58a30950f2f9c64a49eb8a1a260ca158761235a1f3c4928e3d23d258ac4c4499d833a17040c7846f13e920ee3b388dc88c720ec231899d033a27ac0c781d30c4a3c1c54389b49e0f194c8e48970950f5024ac9895687fb0ff494849eb933a27ac513c1d3066527ae4ce8639036e27aa4dac1d1128520ee31c89b513391fb60b4957888c718e4a88899d033a20ec3f681d1031e118c79c8db713e91fb60db87ed145e118c0c78a238b8227d63e786530ade2a1a3f6c50f0b8e18a4a0187ed13ea564c51147ed8a1e171c31494030872185c3688a2703a61fb2513c629002e00a4012801f0f9e11943b388dd0f161e3c0e5944d02ba264241dc99d0c72067441d8a2514664c344ed483b933a1a2c34287350c7254440ce850d102a1f3c41d8a270da2401c99193f8907750643918937201e41046f986d1264620ec5114a0383a226224f5c1d1140526d60e9896c933b3c1c4f589b50c7228742e3850f133a32440ae8629289a500c3c581b713e6286420b8f2b8ece4a441fe91ac933b26744b04f07933639160e489609b771d9c50c49eb93d6258269ac13529a5324e9f992c1285527ae31c899d13d631d60e7897c93d728742e3850f0c52500c4f9878f13d606dc3e7846f14321d9c30988dd8fc237cc46e49eb8d9e1b44a068a0e933b067431c8a1d14421c8c3e891d7126e1a2c34287350ca6005c012818f019215bc0608d3511d523c619780f68a0b130c28243bdac5e23c41de83aa91e358bc1d983aa8c7327ac0ce865318ea501431c89f30ade1f3c286818f08de23c450c942b0ca21decb0189e925ae2882478c5c12df518e60ce8c7510264e5489e8641192636ec2e0856f0ca607344a3818f08de1f3c060863911e2210c46681af207e04c428a969b133936ee4099323192b07344d04c93804a007c8d0815d098231f607b81bc98eb27ac0ce8c75192226dc63e96d3033a27ac63a8c9118fa005c4db802902961a2c33e870f026a11bc77a4c7d8ade26dc3138653130625cc0c78be718fa) (ReplayFast.packedGroup 6 0x46ad86050bf20dac27a82671a12061c0bb8725165113a62748d750bf218ec27e866089d31c6c23686470c8a181423f845b037e13a424e8f070e462e8a783cd730002356c32186010b4a3916b5d80a9172706ac69144e98e4a2e7a236c0011ab6191c32286430c02180c302831728960c5418985a51a7635d40e2845b08da06cc5e58e4517a111b60008d5b06260c546ba8d3b036600046ad85c90c8e1914189845b0b9635cc6ba843b1ade0e5c11284e906c2181418a81c50c02190c18b85a51e0e11b45c94f0789d20d8c1b086050002356c18a86470626071469d83171afe180c322944b1ae6161c6bc8e45170a2e6412a8253057a35ec6848d231e0b1574a1d4e458002356c18b87231afd13a66b980011ab60c4c6ba84e90c8e19143028315038a34ec3008643062e16946bf8603289606cc5ea872317b5381e0bb8a229a8f1eac4dc46679ada348c15c8117049a13e4004936910a221dc1ae82df10ae20bc42a8899006a00046ad8d0902ee199c216807b0d820f6c02a8234810734246b6824d03ce09fc6be80011ab61b0401880090b8a4fa434f8d770d3a07c442a8857113220bc21b80830f52381a43cc031001209340f58857105e00046ad87410cde35fc1978d3a8cdf015c083807e8ccf35ec6b68d2303ce1714684827f02264f4404182d70a6e14f4aa78d768a3f011cb184001800200261d78d72800308ec2e2866710ae20bc000869d0d361a5c6bb8d7d1b0235ec9f493531a46342401a8059022201fc03d853702ea148c6a340018cce215c4178855113208ec0f385c90b9618142fc80091aee00f43378d230a3e0f6c1ef8d6f03ca0e4c6b980011de2342402c818709ea05dc04084370a7a1ea46bd85c50b96569482a40018476199c0048d77007a34ec8df8d7f0002147c1ed8d7309ea39146b682b705d621e2722c6050c7617e4330831b09fa1ffc79a451f9ae619bc691866710aa226411d85c50b9613d428f842d1a8e05bcad2466f835635ca31cc6fb21a1147e27a8638801321644568857105e08ec2e285cb0cde348c01a8f050a3e342402c81111c8a01ec0048d468a3f17242e293531af61adc28f85370db21ea43d58d7d292a360228fc5c50a3d3c16022804f1a12351c02c81111c8919be2e2866e8ccf1714333934f007a00d46bb8d230cdf4fa46be4667847617147824001847608342e286030c0a100c337800110ba21443338f058d3a35dc6be93e91a464da4780c2a90e29199e00088611132217442886030c0a0834201866f1aea0f8411d85c50b964d3c01680391a8e13bc216800982de052a000c6030c0a0834201866f1aea0f8411d85c5001243644278001234a085c6bd8667269e00f40188d7726a63422000c23b0b8a000402c934f26e2342434e8d7b26a635da337c399073a57846b740099ae635d41f086030c0a0834201823b0c8e19142e485cb075e116c1cb8d6f08760de41bd80090cdd3bfe3ff88149de300fc2e385cb0152566a769cd4d02ea344272ecd4902ea342a722c23d00620ed40ba93c9269d390e2c3937d10c620dc0704e15855a3a2a707ce791ec60ad47cb42ab85560ae41578f0c855739741558e6e9c1b1c947844e098cee19e439b4df9803e00940794c958c7a16724eec6a705b5243e321859c877302cc07943ab921e27741dc8ed1076e3bda1d3c3a7075658ba648c1610801312e55781c917690ef600d802101e50e9e1d383bc93bf1cdc217907e93bb243c1dc83af07663b4a4ecc03103d64f14040444f8dea0be49c4909f05151136227844c931f099c4c749d7825a052a3dfc19724ad147628e923b0f7d25d63b3921692a325d44ef867d0d161c3c0ce8017004a1a1462585bd12a203244ec86e701821b4474d49758cfa1a2c3878975033a143400b8025101a4c8cb4189dd0b7a03244a889d9018250b24bac95113ae073c4ba49d7803e00944f780f31922275c03a819d0a1e144434586850e6e16742de89d9234219048cd942513be565c4ee4c9183a62542625c19d0a1e14442ce867d26aa005c01289510192312a63acc7513ae0d2c4b04c7586920d6c4a848f18152165c03388f09463122c85e4a23805e4e6a280c2ad0a01216e24c885a843b021c10e4a0b82c25ada501c6152d5d280630e96608b33094c2cc4849901a21224fdc6152b81145e34c85168f731d5c3dc49f9864e581a4f7d411033926f616594068aeb0b444de40b9817215d2385c0b90e1527b61b2948a84575a1c11549eb8c2649124f2c4cb2add26a6329951e8117003c04549a18c3648324cdc0db2a7519ae30992348927124c335458f8fd6299c2c749958d8209acb7393b2844f089c2014991807e033a4c7c0612709263626e807509c90cbe197936a8497092c4c6903104b60964707498d849638247a1825d1e9d092e4c6824b04860914712424b931a38541258f88931b090412482471c350946128898d2c4609041248f1484a3263c128824d04aa3d1a4c7cf011dfe096c782498d847208fc80e49838c9e18140df497983c6004401280b30ad50c2651b8a6f1a6a0c224bbc62d011e060243cc23902160d7443c906d20d2405c3339624928705a4a82463982e610b229ac5370a6917c65eb876717b1178633d918c8a030b9c37a843f051113c624891ec88c71cccb3f41cd8e66057426c80f12cfe071430391c0833b)))) (q (q (ReplayFast.packedGroup 6 0x18fc6ad847b0fae1f2c69d87690fc224bc89f91331ae62f9cb158bcc9ae71f5c0e3962b16a534ee3eb8b5517ce071c5e74beb97d6583a205c40b1a7535c640787d3283e13aca3e4d6f904a493209bc423026e1dac77744738bfe11cc8984d5b902244f2378c6a30d42177a20ec78322e63bda0e0c013013100b60e0802d0c9a18fc0e581d3227a1fe48d08a5483831bc43eb802d08ee356cab0841d038212040e88b3683831f5c01686f108ee356cab087a9083a55743e983910faa19340e08c9e9ab718fcb01802d03a22cea378c64d241e00b40e581d314a913ae3cb8627246e11ce35087c6883b35bc7de402d805a5b7c37887d70fa61934907839108e618fc2758d5b09ce10747d681d116aa0dc45a444eb88e61f2c20f9469126222dc27d833d09d635be3fc8fc88de300b423981cb0de2107c0e881d3146a18fc89e87f91f791bc6b6f83738396074c531402d83961934016920f06e607440e98a34890b187417e4373839611fc0168373090a193490781610f461f4c3eb87cb0c7e2f3ca34892f227e44cc5e68d6929ea0ffa242c64d005a483c23987d70fa618fc24286f129ea21d46b48783257613bc7e34d698c460bf2378c02d0c1f11fc37845dd831e443c8d643ada18a177a016c47f08e61f5c3e987d50c9a0e440e5802d2d965b7c0e091a103a6295a0e0c47f2c3a13ac7d684411ed20eb40e0830f2c7d0eb60e88af2805b18fcb0183ad0c1e35a420381cb0fae1f4c1c884730c8a18fc17e802d0bbe14342ee931325fe35bc1d381290d6212ac84b45dd8c7e177c286840708fe11cc3eb8d6f1f8e07843b4968b179d00b631f87d3075a183c17e8d6903961f5c1c884730c9a48f43c0947b0d4200b40e98a58805b11fc8d0840708fe35bc9728149005a003c0208233046a0c5413f402d880e3eb40ee81310bba00b42858fbe9adf3eb41f18f4a875b072c3eb83ad179a1f5c3e5863f2c062f3c3098df0875b35a420387d70fa60e4423f84730c9a18fc0df815d029a580c3c183ad1f59183e23f864d0bfe06fc3eb84730396187430787cb179a04e46f44d69839611fc3eb8bb91ad2074459f4d6d8ed23f1a6b4c64d23410dce3eb87d30c5e058437894f5030500b62038fbd1d723eb4774848906e605240168047008239fc71080a301fa015cb564d5b82ba44f43fc81be915f22744574d55891a267c90f4465880e119469dc3711f592e3e0a68b8e93ab27546e94c51a6c24f7c6284d23864a58ca684c6030c0a0ffa109c2ed0425003602d800c98bb31746ea4c3f987e354262ecddb0f5636aa61fcddb0b9e37422e3c1e30b92171c38086ab0d2510b6122842c9727090412d8d6885d30ba49c14a13ab2e2b4a4eac57b1ba121de0d5887690f3098c9d242138d72084a43bc1a71a991c7e2e485c50d424e5a38ec1ad1a911a566a881ad1b7919d6b6c8d6a8ccf0b9c9bf44e98b8a422a000c4e900023554a5a8d7c89630bbc176824321d511b612083df182110de30285f9030d10b635b962486ef01149f3435d8a6e0272177c2ed2b61079e35d84b0800300046b840838ede1da462e400998821d9c61f400183ce00046ad81e1001235cc1bb8d6d09e60adc12684370d8211b442a8851113221dc33a835d05be10b469d82f305de35fc6ba84b105aa16dc07189951a12199c0bb8082896317242e3869f24b910b63608d731ada13cc25890c907b609ac21681771a1119d66b681e10cea34ec08d81171a123bc469146758202041c0878d231a1235e431cc03f00c209ac9df446d86ee35b41268d73056e00240f5846d1af910de6be83771ada09340048d73056e35ec34b81ed10a221dc27980011ab6078421b8d0909d23bc469d810b06ba1d0416f82ef1afe360c6ba86c70c7113a65c98d7288db171401e80351aee4fa469144379af60ddc6b6824d1ae60adc0f385c500e209fc071887905a614f49f48d7686ef00240008d5b03c217242e383771afe1b1c4c78d090062094c23684e71afa1bec34986950d3e1a9c0f88d7b1b0221543d5889902ee10da1bbc37708db11b46b98d7d06d20b3c5c943779b060ddc0d88d730002356c27e8d750366391469d43779b0600046ad86010c861c6c1bb85a5217635ec12a84e908da35cc32286030c0a17e433a82671a1235f438e880b09fa0da40c382cf09ea05dc691811114851c760008d5b08da180432185a5217635ec12a867504ce34246b9871d06d20b3c691811109ea2b5238ecd090c8e191432186050c7617e427e8187130605dc57e46758c8e191430193a906d613f4720880b17090dde274846d0cea1c7c68482530e3a1c7c68482530cea360c38d846d0002356c3228603101613f41bb8d7b27a648045b9872716fd0dde38f8d0904a600c4274846d1ae600240eb869726e2213c27a83768e3f13a433a8d830e3611b46b980011ab6191430193a527461b046bd82550e3a202c90084fd09ea2dea38ecc310e4e301233acd830002356c1348d7b046e00241338d0900624dc4427869709d21c6c2368d7303ae191c32286430c06181431d85f9030e13d40bb837709fa202c4c18afc86ef1ad438d86450b92172c30189ab10161c7c64489d517421c7433a84d72d0a31bc1cb837718f51c7e38d86030c8a202c2e485cb0e3e1c9c5098bd50cea135cb428ccd072e337c1bbc3771add13a6274846d1ae6) (ReplayFast.packedGroup 6 0x3c221d5c68320c905961b28165075626c45ba867121e62c0a4d8c3650756072453543ab82ca140c1b083650756204ca4489b9136207245b98b8508f62fe63b487cd0e4a38648eb49b1949e29a453d847b0c1f1da48dc43ab82ca0d841b292e50ce2065c43d90c10bfe26c45fb82bf0756183c328814c97ef11548e3845a936321ec33892e5262a1efc22a82bf136211ec7d949b197fe3f5c0e7900e9113030452741658a060d841b2833d17ee2fe44d88f6902ca18a4444922f07f64ff433b88789113204c444416597f605fc8c5804327fa4bac33b867b274a05925fdc04d29ea19ec10449b186ca0cf41b0850317ee2fe40ef92e5204e0e3c1b0836513622ffc4a8968a93630d944d88a6f17f629b24d8c9b313622fee24a8bfa936326c40e7968b160926ce4d981cf2d162c1a5fdc37122492fde5358bf717f620446038c0d0e4a428489b8f0914d52fee813903497f30d941b085031de62fec80e9027102240446028bf897f72fec8309027203b204480e506190224042779c47b076f3ef47978fb3076e0ed47f18c351de53ece7de8f2f073a3eca82cca6b206b07245ba4889911226e27edcfdb081a26e2818c18f2ccd409e97281690386250cb7190c8a03b5a349bc4c0589323012808d011093a125460b5011981e128c610500f94da128c53d5007a342190489e50058f2e0e444024f69a00a3da4575500583923da451b4fd796022c142518b0e9ed3071c0e78a4e9e4b073c53d4f1586c651da3afc3890ebd252e4a5825304b23c524a5cf89049e3c92331c65f0cc6189c40a49498ca211bc3e8818f0fd2252c53c89490c361e348ee8a6b1ed229b47208169097a06540e18fd728d623743b0934d01d603b4534873b273e12747f04fd78caa4e444e58a749f971f347e581c90666174c5394fcb8f9a2df42e98b8098272fd4b3948898f5222246098b74982342b45f848899112303c6088b78982707247df4c118396306423d840d0f1e1da4608962b183a04e488f4c11a95e5674610488991122ddc0e38b05221624944978e3d227e521c8998c17182619446ad81cb18212226447840d0ed20dc44448b810ca2063c3c784691caa4b5cb33861b170a12045758d5b16f53efe5378a6d14d629e44478a4e88af16742cf871b01a6115c3f94fafac9a4c427cfc53f12553da6601889e9ec718a490c4f5b8b7218d27a3d33302fd3ce60ae81809e6b01d48d04747a3d644dc3a342b38fae117a155c2ab1e2e3d8c1598e789e0f05344eb83d294630a8c38582a10336193a245c48b14623c1c24a84a1178d3c1eaec8bba9dfb10448308425081e2d2277dd42b218e41da3dfc4d10f7d3bbe194805d0b2e2c3605980f6882310445849061161910462088c11083230a2208c41120c23052276c07b09da4e22773c69704ae405a75cc6a504de1baa6e2c60d037701940dd4d839ffe3a44a538d831f3918d631a863722fa16026c1c10b02363b249ab8e329a7711bc3d480c126463ffc7488fd50e2a529c80194c71f3a1d9c1ac8b8090671df44d7460fa5fe05321c8c63f2c0600b430783912c5605321c8cd83005a2f9c4088eb90722130c3078d3b0fa61f5c31f8485106637143b493fb038e2daa6e2c63f090a1e0c2378dc502663bda6e2cb6b15f2442c447892b1b8a23d4aaf95f5161537160e38b469b073ae43078d3b08de17343b78139029a5b7c3c18ef6906717f44194d718f0e0e921c8c60f1b8a053475c802d1a7618fc1c88d71038e360c5a3888f2c062daa6c1c63f0272360c8cd94d31691360e3b787cb092d35c60e384bf102235c43c18d8302722cbc5b5849b0ed240126c1cd83165e2dac24d87691df5360e3b78efc8723183c6e28eb9005a34ec1c88d8317ce35c457c8afb0272534a6c1c02d0722183c6e2814d1d7204cc4088be71ae24aec3c18efc8723183c6e2814d1d7200b469d87d70fa60e445f396df1b053ae60168be70c1e35fc3078e599af22bc272bd3ad1f99391636988a29ba7187497f4dc9819e003c9774dc5ac5600b26c1c7832576360c57d8af91cb22bca6c1c1331dce3bbc21192e09b03003c8fb4d7f838e072451e4d79839e29526bbc1cf14c5228ea3791ac8c1f18fc6ad802c892f11bc0c78371092e228a205c223080500b6b6f802d0c1e102c3fccb39083b073c553440b8816183c69d846f005a1f4c3eb863f29ea1072205c60f1a7611bc01687f906e2102c7d6840d16bd1fe6307802d0c9a1fe220ec485083a35a609c813316b9277600891d28ff31fd49078b41039e2ad23fad36f039e072457b460f8fae34ec237818f005a1f4c32687cb0c7e35dc6bc8d69026253d499187f50ff246846be87692216177449280bd13ba2274223844906e235fc0e4860f177535fe3da8ab493bb0a044ee84411fc61e04a3d86a71e5e0b6c9a085b693bb3ee43c0947b1cae27742db4d7d97b235ee0e48ad29af335dc69d846f005a45cc3c18dc91b8a11bc0c7864d0f9618fc89e87f925e24684492892f11da44fc6bc8cfd0272175c2bc85dc9af344ccb688bd69aef00b4326863f227a1fe48d08d75975e35ce0e48aa69a775b7c01687d70f9634ec6718ca70ed211ec3f0892f125644fc47a913319c235cc5e387d719c618743eb864d0c7e198490787f91986468480f8b4c9ae707245604d3b9a761f5c31f8be71ab62eb40e38b369a77)) (q (ReplayFast.packedGroup 6 0x1d2a403c2e70ea10fa619989cb0c522db4330863f221e130c40390fb0e360fa45b5510fa06a0cca87dc4c32d292db6408903496cf16d47f64b478c824e42597c78d0b721f348ed46498c92192c9504af9801e5a8a4e5c3330182272c57c887b032e2f9c2dc96d316da2d1c3e6879312c62d9c4dd8b2f21e70d2c39290f1894643aea2d874c91cf204447350e58b7a19925eec63d08ad23a62d588e891cf12e428348d391d6234c49b88e696d707245ee4b538f2e49b24e5caf917ce5b4c5a98b6d031e11bcb2d8655258e2d1c4928169097a38f40e1908524ca466c5978b6b01e2272c5b34af9ada65b4457c50d18f2e4d449fa50bd831a063c5e6509f808e275a84dc6490c96116283fd287226e4762539d48514e5419e23d876911b929ce2598a72a0cb12f427f506183922f7a82cc0752c15410e25e96871235163e391858ea06b07245f048278696209a813c5bb29b522be409850888c31204230837109f622bc222501da5ca488c0e1476382ba15cc3b1501190ea5354a39500f811a09d27edc72517493f5e2638c5a9f9b1a9435787c49f9716940ce4fbf8966316e0b08e3718b53ece078819c88d30a44b424191893e06443e8846928713ebe0b09448923718a4917891b0082503a7c0c32b21913dfe16e82d30d5253127b7c0b908993ce625984fe9e4b01449044e1f8ca2187491f86f11df51f7e3e6879302b2129470f8937127237cc44887df0fc657949714631a0c6169c52445f7a41618c42fb4a498e461f342b78a49118e2494a984f198172193a78bc67f2a3a3bea786c61d29721aa477d4edd8c523ce2714c4771c511d761c9838f2bc21d74b53408387260e92004c08300113b6e11f8f4a9c5311bc65347a78eae1e9a70ecf6f05e63ac2702c2650d8256a261ecc3d1e5a3c6412c8e04987b30f4714824d1c3930f61298c3c9d9f143c288859d033939be7678e6f1e2e0ab47864e6fa58a513a1c3c38721e1194e32995269c2b39bc70a8edc9cdf3dfc70ace1507620e7c7c04e159dbe0e6c76d4e0f9c1e39bc1578e149cdf3db415d8e6e9de70bac7a04995932a1002746c17d2c625052099c13902662d4a742d2230ad539f610d89429bbb058484a821b2a0a100c096918a9b0716d428a858298cf10549974c31839e2ac2604cc67026a2c8a5ffc499094a2eb25bfcb7f18c612646304b7f893a128c64f4b7d826a2cda5bbc79b08052dce008932c961718bc8724b0382ca13fa3d0c6a50dd11cc639887a12bd5288e36093a51445282e25f8a0a94eb154c2914a73a4c6058488a83812bfd288e0b0919d20861bba4d9c82f144525263d1816908065ae419781c2911305140bf485b80ba03e407b81952342025237cc4ab27490c2639d8e0924e905960b28be706c20d9419e83090df20574a0d862924a6486442d863b0c82468479a81bd26ae13f402e9395274e169cb47927d0a9e18344448c3114f63084393846f01823a32444c78b0e4a222449d91ea911324343a6485b8c5248640ae9253227a197c27e960b0cd62c0caab46f997ce0cf437c84b710b62c14587965b160d216e0e78a6d14f6596c53746f997ce140c40989b90df252cc5ff8a371fae2c3c3f9cb9125111be67928bff039e1f3430d8a6d0e4a106425196f712663f34199946b2d4a1cea184cbe7097a421443d962d2d0e466c4dc866b17fe1be453d8a370612252453746f9897a42148cd89b902d2070cb43887b17ce26cc37c90632d1e073c5878725093a11bc7f046f9839e2c3c585849d23bd19aeb458629003e005c0ce921910b6197a0b2c16506ca19ac3b58f69281e441c09887f30a06204c37c47f39ed2503c09884b32cf21be64dc86f903920ccc8868a7a8df31be45c2476b897e57e237cd10d170119ae1b083650df219ac19e876b03922ddc6268b848df319ac0b2836106ca5224408962b180e1be47b491cf03922de45be8515111211bc74282cf1fd11be631286650b7a03e43b586f903922de45bf8d3b08de3b0c39389b91d8a597c9aa476b83922dca335c16506c20d945348a6d0cd6293c0ac84a129122044b158a6f066606448f78a750ed618fc7b4939508de16f453991cf0a2a565c7f489b92cbe4d54910476b9ab63da2335c365149e05641b08a6909420cf453d90a10e4a24ec49e88d7121a1c64527952114ea3da4314818d036a1d3406985a70b6a197cac58a72892f008473e416582ca125c25c84b30fe613f423f836106ca4c8c82c866b2d061dac5278a6914da29ec0ac8fcb031a47bc2de8a748ed711ec0608d828cd726e482c93230cd61dac603c1c917011dae4dc90590ed652cc60391c320b24c8c60b87831fb5301e49b9041226519ae5348a6d14f60ccca72866a892f1fcc0b284fd06c20d9482c8c0714d229bc9918333092e12fc53d9265126e37cc9374497949e29bc2728a6d1f7e48dc3b087cf092d301e1b2816509fa1fcc82c932303922de45c0847b0f9e1dbc0c781392dd9301699181508fe7059427e836106ca4c8c3f99395227a0574314864124a606f40c38faf160701044d8c05d10b716f404c47f38fe6059426284bd096e0d944d8885b039e2c1a42dc36502ca12dc25e84c50fe626c403a81cf161e2c14392885a936329bc53d8a6d1bba28da3f9c36502ca131460684b7097a01d4535872518121f4423f8c070f261fcc49d890d067a) (q (ReplayFast.packedGroup 6 0x29343e7818f08ee189c2e6815d12de2ac43b78df1180e599c3088abf06de2b743cd9473080215dc2e58a1492df2b2c0e88a4d02ba1f3c0c7897112de11dc2e088812cee05044fa85d315c62b744e2966500553f6e01683311d062b2c0e88a4d0f9e25c44b78fdb156249bc6f889250bde17b444690251f4e2afa7edc15d12e225bc31384e7110259dc90c8131028201c491181bd0c820654331802b0b4e59940438add14f61b544534fd78f364fc27ccd58b2a8d38de8a383d0881f0d7ca6f43319f32103c0e98e371fb63f5c802849110ce0cc27ebd0350b9a3f5a81ac1cb14ae28b452a4fdbad6221ec4cf4e378f9a189c7ed879b02c221ec1c08e370802131c80284f1126e072c6f98e3b0e8a1d8452887c527ee288a802c1cb14a53f6e7ed81cb1aaa295a7edd6b1133f267c7dfce3509e22a4a207c1d3081d285630684ab282d103e207887b005a3a0a207cf99005a074c207458d83ea0a44b5e440f88ee2afc2078ab103962994b588a151541103e55f8e83288e25c44b7862709ce5ac453b815d11022a840c381410692285c571873b0e4e163456e809314f60dac2078f8c9f333e640e8887b17c13e667cc81d31aaa074451f4f99805a3dc60e981d114993b260cb84cd253d3a0e0e58a648e0b1c145144e79980613c244bc4d3112d38463e1907d0f8d219e23b876f10ce49fa69dc99f09e1340e21a81610702511c200802b274a0a5c3658c7308b922fe45f85d499f3088c13b4a158692301a2ebc79b02c257c41ff45a98af2175a2c5c5290b5223442c54931831e5172016c1d3005a24c450a8c0919db18a4a0481610f463e4426b968a99d347bc5704a1588ee074c0168abd0396074c6748931005a2a7c531848922562b243e78a1502ba59ec2e98ada8a8f1b542a34ce9805a072c0e9893119d2298a50aca15137133a626c896b12da5a2a604c1cb14c52fb60a0969894670d241ad8a9e928f1e0c9684931805a24860e881d3149521260b48bec906b04e4604466d8f46135ca0044eb89b2118c972819d1d09118e26c846301e2182c0e144719d663e647b0445f89b20ce21a9c4d1032e117a198c1cb14a90cb601f83c101910a2e16a951b05b100b60e98849039628cc3cb880d09ce24c40168803200a33a4238828b09b62c2c275876112410a2e16f832706620cb418d8f9d1eb23b247b8835306ae016c05396c901be19b441a909d0515251640684ea9263074c498472d8e6606743964931946633a491b87730ec21e5c406862f0f8e13ac49881cb124311dc3cb862f0f8e139c4a3894514b2294c934818f0906599c26d908906de10044908a22926311dc40696dd0396251c4a28a5914ae1cb49788481244224c43ea88b7243a28a45274a3399d2074c3cb880d2c121c6c519862f0f8e1b3c91b876103964e5452985a708ee0d243a795690fcd33a6406862f0f2e05745459395227a18ec306855b23cd336684b922099af0a0419a4cc589b24072238c4e708e238a265ec6470379326e32081bc980f1dbc244840728cd21260e8884917c3074c5ef484983a22124abb969d101a074cb019683148218fc2d392210e363cf4ab4874c909313644244bdf839628d2319c4771be623243f385cf0c652f3626c9006974b19048d04a17938a03b401545b18b6233e2503c3e9140e289c67e4a07944e281c1f496d117ae057450b8cff102a44f49ca8641234206f423f80d3286a33e407885bd0666322c8138cf2942f281c1f496d117ae44ac670818f08de1f3c50b8c8b06660d2c8c88ccf092a16e406091f3174a2494497892d0262227441c890d1dba111c784807105fe048a5e0c5971c2126a639389a8942f0fa450396d117ae286450b84d92d152ece2d592d297031c9c8f985ab135326a44924a0787d2289cb698b5c904f14a44134a058f3e0ffa4e5c6d32b91246ea9282d487d30fa448d8853140a204cb5085030a1211fc25a833d0b4e0fa44e5941b066603040e48be11fb62f043c990ea940b246c4e58fbf07d1246e48d8a05140e2e0419989cb07d2506c5e684ff08fe07245f08bb329512f366818bdf19ae1f7c65e4a07923628145038b818666272c1f4941b17022f340b290610b724a9436981c917c23f6c3a34bcd8666030438a80cd03923a2c23e8b9497030ccc06089cb07d2506cb2483630e2a03340e48e8317be2f0420b8b80940f0ccc1f489cb283613fc23f84b5179a326c60390610b720d645034c9bab1a07d464094c12c7a530cb328093251d32060fa929d18274c5c16a4bcd8666030438a80cd039239e41aa8b94940f4a9406086d30ea2241ca2d888d17c23364b078c9a940b52241f4491b93960fa40b084b314e618a4a07922f00820544b18838b07f612acafe89cb07d229cc3c1940f0c5248bc020833301822dcc064941b2c921c540e48e9f17662f7a3f2cc13126d0fa63f28a07140a0fa44e58be7123633b466287cd0f260ccc06085b912c633a48798bcc9867516c7844bcd990203c482c47e58666272c3f283e8974b063c2378b6d907e06ba3f2c5b90182063c0ae846f107e53b40d743e986661f9419983e9217a272cb6885b9018211bcb2d883f178230cc0d74b6b8fc61d2e42f926487d30fa44e583330e961f960e48bcc8e9740d42dc846f0f9e356c408863f039234ec5d28bdf069648dca1392210ec21b3c38d87e52ad2) (ReplayFast.packedGroup 6 0x2d440a4a2b8ca2187416e82d5015a55f2057c0af2af90d1e56583471909288e3ec91e2933f27747d0910301ed25ae2408489152924fe35991ad17a1123e24781cb0912294a247c48f14ad2486209841f1545143e5558a4915610dce8d48c92805b00b404f8a0706e6418c0e581d30ca2187404f8a630a1e05742f1814503021df4a7393f28a1f027c490446582ba4412230cb5516764b5c5b7437383a6027c557809f127e0dcc28781d112d61194328815d28e21182232cb5516764c0c232493f89ce4c8c04f881503a619442e280b5127d25ae0e9850f013e2af2230c09f0a1e074c9e189210396298c0ae896b157a25b499184e7102a44ac6628ac9146611824c0c13129d502d60cb80b4927f027c604450f805a143c51347058de21b9a287c6510a1e027c1b9816909a6074c490938d25ca51c44b5896d24450dce04f83728a1f027c0168a070ca21874330865f0396074c04f84e70a1e05a440a87a3241e5ae426b8557032a2f040e1450f813e298a278d2f300a20b5a246c50f0a223f2a20dd3230665027e0e581d303a200b4313841b1302171432890632c06027c23b870514ca294c24684f114ae24dc3cd816110ea46746f985572066153c35993a70ec24092382c09f0ca2580c5f090630b8a189c0e581d309ce123452b879b02c221d48ce855728e240cc2a793a72bda5744a7a8c350cf6431ca15448d8ca2580c6aa8a64880f23246f9956b0af9027e38286512c062f8483181d309ce027c2038c5308ee1374b0a848d2d1e3f843928a93152a4b5c548440790f6074c382899f013f1944b018be120c617145588477080e314c04f4407a06a2a842d3887b0ce229dc55f8c0301a6101c27d88b11be630bc3f18ae30f962e1a382cbe12d62074c23b86512c063efc0ae947120c6169c313809f0e0a1f345118ab314923cf455c89250b7a03c471e95bb037a1fbc09e864b0e36524c49f4a238ca2580cb588be11f7e11dc6aa809f95622afc5658407031e12041b891090ec241dc04f8fac930300b4513441b866628d483185a70ca2580c313898108ee288c3cd841b148255dc51d8a4d0e4a499449b893b1be6243435991bb0e9d106e3289603136e5b5c269883d1482293451b8a3d090e106c7de4a2393021944b018a41147e596c52649819302370443d86512c0611dc51f8a3b149a28ac51e49819b82418c2d386512c06189c3bd8a3b149a26045114dc190f61944b0189b7099a50a48cb8941147e2934972816701ca370473c87611ba511860c787cf08c140d61ad8349154140b63cd86272ba230d48bb954b1401152e32893f3030a40f42a58098a04b41dca15804f0f36189c8ff87c4a00b0d24a334be18c5e1dec0a283a902fe462c5f043c582620f127edc455259a116a7e8c72d2bd5314e0ae865128e2418cafd85c50c4e1e6c4b2957b10ea46742ab813d1452153c62991292cae10027dfc15d12ca55ec7d3483d8f3605a426995b70ef620f40a390769f4359348164e798c421dec88e4be1a68e1f125c6c77b21b61bc482648978b8a1aa485c4867805604f4a21483d82d21e6c4ab4491a16e1c42198c1d117c100b60168e79066220f444b849110cd225e41e8896805b074c1988aaf107a072c0e9833114c60cc473c88971f4211dc0e9802d17193d0e64d865e971b057431484e7102a44f432091a1037a13749d587c1028225ac4b68a17171a2b8244bc3310396074c5318fa103a639e4198802d09ce205489e8641112e2af4b2d8ac8907b3d0c0e581d30662298c0e98e7910f63efc492883c9f7f38f47df483d907a39e27d0c1d303a20cc45254f438396074c0e8833114965ac45314e839c7a470a248c491090e320a73cc331005a074c5744e379c6e0f4a71dc38121060feca5f8d09053212ac7e84e35828207fc1e84d3b9a7633242418c789a7712242408c84891b12442468a92945305744e28a17145200aa603c6470389300e55f848915412a16308927e906b173441a4a2d9b0e53bc7a14a2b89220d24850840722cd1ed63cd87b494471c941a48909126e1d3c8de961693b728542004993ab4a011c01080c892e30104947496f82621f024abc4d307fe100c1c182252d811c16246848715650cc60e9896f0f9a0cc4313870512ae25c424388670396264c0b0957b280a21d48ce8041144624dc4ed92650fde2a6c548871b2cee174c54c8a53142e40ea511d19d02c21e6c2438bf51be659cc71d836f0ec210043e2826b1445264e23b8c031f7d25c669d8a9492af11dc4b881d11cf228ea382c96f0f9a0cc460387052af650147d38957090e219c0e5887514aa050409d966d126e276c3f78a5f0e36174c52e85bd1325255eabd94051f4e22de0e58a588e0b301c4b78331116e072c382965b14ad1c1645b848710ce11dc4ab8a2b15461c145354a2b82ba121c3138881027648640a0966d126e470c49f878b01d628a665e925892af22dc2438867110205748178087011a255c5158aa292af057409d8981126e24fe71a89db12aa255c5428ab8916f11dc559895912b628b42468e35154a24fc45b81cb14522964537815d2b1a40bcb3b80872471301e4b78331180e1e6c4b8848703a22f849c6816909a65b5c078840328be291c19783150e463e82603c97103a2596c51f497183a229024b7c1d3066200b47ed8e8315962a84241834903a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10240b244e789ce1ec43b187dd0e522e6a3eec78d09461c945d591eb10be515a3d8c47f0ec71f3485691c489cf139c5e28ba914ca2edc1a5840d0dd21ca6ad68b028dd313f47c144e78f524c8c874878320050cc62f1833109ce2bec578881317ca17ae5c783e8866312dc0cb89a321824b74ad78bf7052e059c58683310bd61ba4b50881317ca5a3c80083e9029a3be439288348dd3292c5988b49256a18ce2dc80c121e517ae5998a4d16de0d2c40980c11d223e74a538ffe866317ac95187cd06620fa4309876709fe23743698164866317fc2f587a902ce194483185e525fe55f444b93912d1e417c3b0923d20520cc402886b3046a0b74495816511ea380c392955f164517ae3d48b33167a29343b4834b2b5a05947cb94b91f35178e01685eb17762e842f18bda8bd717ac0ae86330ce211fc01687cd215a1f3490f87ef0e4a31ba319c02d191e32dc56a85b90182266c31a883f19f606bc098813919fe1944a38939129d517ae0168b2916822d842f1c79309461f3485691c28b2710342c945898e524e4a273caf315fa2bc45778769094621a2205c7a5081513563b087670bc6281a247c78d25122fa48ac44898b6a14fa241c14112ed11de09d83832369109e4d98856883f1bc437444139b620ff6a778f5086931f343a243478b5e074e368841e83a3104c7e741cdac163eccb4541cbaa9a219204fd0852ae901a63098767117d00b601681cb00d2027c23b8a0707fa13bca1141cb839600b42f5876703a6241c1a3834903a207348d58483005a2954527912f084e1b4c4518a5889071e8c26a81612b6e18a4a048fa6839b11dc0168907039a2c6c52b41cd85be1d9c30984d922560734b0592e5033a03ac2419589125623d43d895d512aa2a8c3b18a6c890718a48d086410cbe05745528589028225dc2df41d186920d1c23b85eb03a200b43b381d3120e120c0168a35091e1fb45208a37084e3912241cb1b147d0d261a3802d0bd6074c7b88349129225621a4ca65157e4aa4b5884130fba2b2a1a3c5eb03a60d1c244834909064644314802d11662962241c5eb03a60d1c24483490f4611dc0e8802d0ece28d451d8a4102d2135c241903106de0ffa1a4c4e7005a0d2445b959314ad0d263148477005a05741a48ab322d2534a1a4c7670c261e3c209896b0c661f741a48a9489cf07440168a3f2b262902244c3470bd607440e989070912123c895912f14a9123e51e88491469122601681d108ee122489587670c26294c52b848f09cd12263b386130911139e1a48632891328fc51d84892aee18ca1a3c02d03a617ac27383471ee225663148acb116725bca69434788ee00b43b386131a762afc3c784130c661f741a34633882622ca273c02d0bd61d9c0e98613013e139c4a488151ee22afc3c784130f62447c48c93950b4e18ca4a4c1d310f62992459c8b30f61209e2d986d1104d241e016809f00d2281c899887d12565552468cc9b227917ae0348a268b2704e4b3e458992b6256480e8a94883f1c8c3a7890711a238f42c444078e4a43aa198d1f9140101a6991840703a600b404f84e7039601a420f8331220e20546768a5480d3101c2f581d30ca20cc4034802d0396300c52c88a30da21b4c52e9293149d0cc61988069880e05a499190630c3a171404f84e7102a483c26b87a32d7206540e1860d0b2601a407b957912912f7e02580c8946728cca6747b38fa21eca5e0c87b18a52e1e3cd8fae9293135c4a44b5389ce3bf21fec3fd00590d4e3eb83529587203c5a94ab787922fea3ecc0311dcd1d7e3ec875e88e7182c2394a49879643824d4c04b235d027e3d4809e92a70c74854494180525882490c62d2d1122d63419398916356bc8f048098f2e20223fec26b2c891ece24c94388d8b135cb2c461f88321eca27dc1e124e5120632596c488531854a974407880e17ac0e990630ca21874016949b0396296424091cb03a229545ef85e3028a1df4aca93f2880f101c0ae81d3005a10a488289208853101c01687a909ce4c8c40a84650bd6074c23b865102ba51c483185a708524e4427d8ab315722a8c0c789f50ed2179c2f992da89f700b427d818f0f9e12048e58953155613ac96389a9152113ee4ac8aa509d61da44b59005152910a6203802d0f5206dc2739323102a11942f581d308ee19440ae947120c6169c30e84fb08522714add8f17027a285c015856b0a661ff42ab44fb95662adc55187690da2228a214c42915862aa424091ca88531e3c30b84291caa254c55584eb0da222d4548442992b22a9427586d10ed225ac54a83492ae5101e0e9802d080e104c2148a3e880f1b142f581d308ee4c8c83185a70ca2187401687a909ce20540e88a41147e25042408a490a7e29149c8861f148e13ac2b79577080e22c427d4a498f9e279649587e28d8b17ac0e98477005a1ea49818fad03a2290451f8371147917ae2f58bc102c24c8c831861d0b8a00b43d484e7102a2794aa894030d8a44a40c345eb83a600b42f5841329361ea427393230ca2171452445eb805a074c23b8b871782139c99187a9102a072c83185a70ca2526c3c78c030fce4b6c492892f125617ac30b88d1119e23d452e95d50f5e4e4452786cf14be15bc8ad857d0e361c9c2898a53204257aa601c7610ed2178c52a4bc186622e1e99186510b8a00b43d484e71493) (ReplayFast.packedGroup 6 0x27cc4f88e3d22a2470c666878b01e2271430681bd0a66428a0c4c02d196e287c6698ce506e2062467f876f206211fc0e64189805a334c65b8ce52a56288450f815d0ca251c480e847f0312227447745e3805a178a1dbc3b72c925ac40168baf17762f6c3c987cd2cc61fac38d875d17ae49fc3088bd3133a2f549c8852b0b7a32523aec7cd005a418c2d38a5b01823d6c3f1883f035e24bc09888cf2a724fca324d59917ad0ede14883b70c9212d497e84550eba2bcc57e879323362bc45798afb2606164c1f4475da5ba1d721dbc02d16822ce45b08af70f9a13348cb92e501a603c45ad84e716ba1dbc1db86b289cf19448318dd30b4e1d84359921512490ede42f899c866354b45ae41938662139c0c983b70f7211e4b3c8bad17362edc5da849d0ec51ee60168ca7175e32dc632849d116a32d4811952d22e51ece0608aa6876f0edca07813108f259e43d996790f722e9c4328bce8f73503c0988769127e249471e91d90e4a2e7c52980c10bb91ece5e88be30ed217740608a6488f3058425e904312ca06dc4a043b782c218a401687b3178e2e845ed84e1093a36c44348bd908f21e6c1b78403076e40c450a8265230d1ece45a87b30f721fc245ac1610c5200b43cd8bc1233a21d4a39804116e6172c096840113b622d4133887901925404b0247f1805a3234671849d0fba54b467e47dda4fe49bc2f68e8312491ee63d4886908fe027a3d9c1610c5200b4672952b0f6634043cd8bc110ea33fca398df10b9604b430889db252633da3d9c02d0f52442c497913f226654b467f419389ce00b43d98b3915e22c8c59b8b3d1c821274320819323362cec3ee890720451ece27387b30f722bf45778af517f22beca0f87610e9624fa3dcce4102d212f432081950326070c3dc919b0fe22d545989265126e37cc359926f120f1d846e983e88fe3466c3b486b3124a24bc4958e3d227e23d48ec913307d218742f28dd3262652ec1538725164e557c5438165165a285c9c88f0d09e11ee67208641233605a425e81c3032626244c38b5716de1da4885892f125644fc47a913307d218746e990752abe0594587894307fe019c3dc8f2512391ece0168b4d165221945b044e7805a139c43d87b317362edc5d784b3281e13fc281813102ca204c52a8725176a476403486d312760fa448690630b4e4a1a3d9c87b02c21ecc259940f09fe0d940b286290a06204c3f884ff067a1f343d78a63174e1c9478495690fc51ebe3b484210d663f1c495923d29fe23d4afe8f231db61eba3f8d64317c51ece43d802d17422f6c5fc8bd914b61c943cd87cd10f60584314802d030e21d40208e8d0f662f5c62d876f08fe5ad435947b380c60d2c39290630a9e4e9c81287610d661ca63f8892c89cf139c43d8af089cf139c259887b15fa2bbc5fc8e2315f5139e016887b15ed0cc619884e70f66241c272872912a2256c7118bc292b7241c394895122ae25bc4acd65b175925468ab87628e532f145d48bb717a24adc0c791090ed21dbc3948be2920f241c4ac895112b631844328c9e92b71f344ad888110262f94098900707d237a423f80750ede17b470c928892b7331c4328c7692a32564483895b25ae25444b7d2d712de487c1f4893712ef1dbc804495182ba11fc25191a12c16320c4a889d12c6d25be5f28ac90c66320a4acc90702ba18a43d4878d2a2625644b58c61193e571493d496b8ed2408c359847f124a38f48ec8725139e5a2a4acc95912b72dfcb3849598f1a05742c983e90ca2418ca3885a712ab4b5c0ae876920461acc23f84a3124a582c97289d122a2285c63f49078c6a33246528c79120e336c4408be502620fa455f80c10ede1772483cca502ba1ea43b4910b125623d4aaf8165182e59ec55f8cd506961b447ca923f1f3518d631a8cad18d6063c4838cc12d4222042d38131156203045b649078f9e063c0ae878f120e0fa465f861329a6237409892c90da63b740498c0c920f194483194711562169c4cd80c1107e32ec0d785bd130118d6483815d12920fa409c876f0c6a063c1b8966708fe12548d0960b12a232744f096368c6b33bcb5085a71596030431a8b6c92932f946778c9d0f9e12540c4889d124a47ca483c15d0c521ea43c785932a2612241f448358dd23ef2244c15d0ca251c4831840d0f1e18a43b48489031e1f3c8858e55221224942f485e708fe1254476960b25ca27842b78a17192d12263288acb190a266ca2b8ceb125616f42448ce68f670cc43d984e68fdb2bcc57e8af125ae2bd23d9c7b3106a1fb445bcb3f164a2196ae292648fdb1ecc23096a117ca0fa443292d70fda2c9c2de8a4113362d4241ac835167e2c9459a88b3893a21a63b49022906b20d4432d65b166d20d63d492d7263e2c9c25190228fdb4b5c5428b4e8fbb477c59b47b396662d2c5ab8b3d031e125488487690ede1184394cbe507d1139e016840909ce178e5dd8bc717b64b5c5d744e78c521374016960b234219040c5864b0326197c3ae968f09ce178c3928fe1093a128c66145e398de31ec3d98c6489cf13746478cb719a6339424a9052881300b45a68b3916824b5c5b043318bc60cc4a0d87b109ce1ca420447b18c52204c7e485091b9a531c0b294ef15ce3d6412482471ff22734719472997862e9c53186338f2618ca204cbe3178a2edc4098fc90a12)) (q (ReplayFast.packedGroup 6 0x73c5324137826e05bc0e985370342089443d818b07d2185409a8375117e073c82e4225844a0fa40e78aaf026a58ec03494cb2241089632890632722169c0e7850e83a704dc0b781d310f6073c11283e90c2a04d41ba905d117d0dd666094d31959089625e92e5210a21ec6e98aaf14fe2ac455287612046089424e8a9083a704dc61881cf03a60fa409a8069155d074e3e686510c3a418c5578aa31552169c20c853f13c9062e25e9085272205a42b981c310f6089407b899f29c21e7c2424137826e073c1ba81d3097a21ec720908503164e445748acb15c6186c2118e550be627d21bac7cd23ba10a41f48651272218c45704137839e04dc54791dd151904de0b78375097a21ec84292e5026e1f348ee842907d208946e98ac9153e1d843a592f0826f05bc09b861d20c62ba456e8acb0b4e108c7cf910a86eb074c3e691dd08520fa4328906315b62af42d392d7159208340cb89a315c226ec2cb8f0d153e1c947fd41d383a60dd209bc3e9029a1e0c21481370f9e33ba1bacae925522b2c30d949e83a705bc96e81d306630fa40a6894683a705bc3288dd315d24aa43b0861b08464b6a0e6c09f039a00b40e981cf14b5074e01681d30839083630c87930419074e19881d30f9a10a4b69433183a600b419881690f36073c1ba94910c622b3a1bac1d302d21e6c2ab802d10f6418c2df859515824e348f9874b152d0cc60e987cd005a073c1988ab50f2618c43f18acf124a16f471e87eb21421c6c81c8a9686631f340168331156a4b5c56087e3124a38f490f90a108fe2a5c07892e8866316fc831420d8e4614a42fb41d3805a073c56a41cd813e00b40b7952d140e05348b98783026a3bda0c9c3452c51062636886170b761e342c788d50a52074c46081070a89038e30b90ef0da20e843d6409f813e00b42db819305be038c4098331264644f432081a11e6a0ffa071c0e3034214dc0c48b97171208345cc4189805a16dc0d085372d6211e4260837525ca0d8c1c78e690dde07344458fb481c700b42db8b1f16422bb458984c103424b9430b95ab22d6038c58a887b0311064e04f802d0b6e29f40c988130e2a3ffa1ffcb8917322a145ca4331805a16dc5908b1317ca068454283e88327064c19883ff172e2e245cc8c5110d10ffe01685b7034211e41ff83e90c22102493f8c4116fe477c61d4409805a16dc23c863518910ffe01685b708f206841ff8c41188629fc5bf902687ff00b42db84790c520574a8983ff08124b5c4b58c468813418c2d3865102ba51c4627895518890ffe01685b7189212244a44331963e2c5c59088b31625064e01685b70326506c0d08b9717122e6429b820d8c2e1e343e696ef20cd064e58f8b2115da2c4c434887b09462c5204fc09f032506262608e7c813f0624106809f06620d8440996e486631e6c016833115ee2f1c5d78bdb02c20ffc5eb87dd08fe40421ffc161005a2f1c3cd86270b8a155c293919d10ea418c03892590a9e169c5e993a71bba4f9423f836f186a59cca1587c51142144c36788c10a850cc63cd802d02d2134c7df8b4d16722d84521833116ba05346b4876f0bba045c07f84031dbe0c547524331805a3efc269938d25ca034c07884e716b5027e9de809e844b4e34078819d09764b94842847902d20d8430e93131ba6407483a83ff2a0a1e7c190930709e1027e016809f15ee2f1c5d78bd90c52442c497913f2266192204fc4d3013e00b45a68b3916be442c497913f22660cc2106c189098e08341128361138108963cd84c7005a21ec57b81611fae100c1128c5b02c21e6c01686270aae152c52d83c3818204c41dbc5b91eb62db2106c1892c92131c016887b175e2f6c5ec87cd0f1a1da43598925125638f447a87eb0e360edca47821b04190ede1af820daabe2dea0c4c2df076e06241b0820d06ea204c5f2850707d211fc03a83c3081225645d5440988121f745dc44098f9a1dbc945921e87872f445e28931176d0dd61ba840907862eac5da8bff0ec50f0e1e18bc317721f343c6910b124a24bc71e913f22660fa432891fd177e4e445de83e78c2e1b4483343c38f264b5c5e787cd0ed2164c8b587e107d2185c4928651179238f49c894310fd50dd616f840917a22f144d289a7176e2f8c0c787cf06e2442c206878f0ed224944958e551146223444e8375110e17a42f785e708920f0c1f386f70d2e08fc35b8d6e88130b7c82c84c101e24d8c0e6420d8fda13044e08461041a1f3420483e90c26548c93f8925166a4a5c59b446188c22d22204c4c125ca19446e98761256a1f3435989251c7a1fac38d85e30e6a227c2048b368e6b2d248fe8b448bc713044dd80f1261d102623092d722d6185c8fe8b4f27222d42106c4c125ca2d2c5ab8b3d16de063c3e783712546164c206910b1caa0fa449285ef0c2e19446e9888d113a0f9c5b2923d2976112410693910e6a335a0c4c3b7005a102431485e302ba06243ae87b908fe582c8d080f10c82197c2d387f11942126465347f1805a1fc496b8ccf199a47c493747f1805a338466f876f22a2384a3dcc7f1005a1ee465047f1805a1fc466187dd199d1fc6016921f25ae24dc4bb8ce08ebb1fc40ae86510eba51c423f960b1f6640723f8c02d13fa27c496b89e68ebb59c43ae47b9acb6329a3aed0630b4e057432894710b8a18a40168cc311de) (q (ReplayFast.packedGroup 6 0x4146f34441a4b64f342204835848e3f0a402c79724420c6c40248039ad22ce2220c6af0bb50f761ee844119851fc60358f368fdb1b1c4df82310032438c39e47098f2e1c223f1ced31b451f8611d8fc28fbf1f7c7058f4a8fbf1f7c11e8adf1e451f7e6fe823b1c411bb60338b0c847f1bb411f8fc104763cc203ccb2b00f228ea17dc06725dd0bd63ef82fb1d560bd475842fb86020bec7a0439f873a3c741cf8ed0873b0e741da8ee48fbf3af47a882f71ed508fe11f86ec8ee304140868004847f092411f8f228e7303fc0888dee8e13200cb0487088ddb3d4c78182551e95161638386bb0d4a161439c410982123aca2c2c733033a078c193926881731dc42c240b781723dbc05b42e58d065a4a150c2a905410b861728eb105c23aaa172c2e51de5047e35d86a50dd9043e08f8e2b021e37ba1d0c3a104fd1f7602193da8f73248c20040f5813a38b2032c0f500ca435a3d8c6030c8a200a3d7c02f00fd17ae05985ea8edf1d9c1f4476390ee34aa0ddc0b3064a06ea3aed08b0aa624a22c8c5911bce04046f74591820e044c723444d864a1644226963e8e97026404e862f24b11cd631387c680cb019407a46ff9b8e36cc2e78d4c8def421c00346b38d6638b412c8fc08d67097412d8e208c93046cb2346379c3a0b9c1728ec48c6b14dc2df461585da4dd2307c6b50d723d4a2fbc1b314b517d629b85208bd70c84abf411f823e041c75f45e983de3fa2262c31d0b2e254cb47836b098a216a2f3c03126b6215c41780590bc704749bb45dd86221c1c2eb40e180ae042407045d7858249da2d4c2730d820c2c9d2426b84d630b22cac05d0131163e2a9908e8af31aac166925a8aef08fc2a5c8fd109e07ba2a1ca5b06962e8229fc59724510db6154836c8a1f1894872450782ba234203cca9900f229a206cca3b01ba291a06bc50701b2035c06e8ace8a0f296c5ea80db174102de05b82a689e3426486f44e783922bea25dc78d0f9a20ea0d7d0f911ca21f4421892b035e18dca91449ba15a227a248c56f0e4616ac22443b781820eda244c1350b82063c9638925125e23b4420913f035e15e45014479913e12643f2446199c21d9c67144498caa234a214d3f30c3a1944b2a43ff805a030452d43a1807e484a1c7c6a909210cc657481c917c5089e41a8fc8839b188c8d496f52d8506463d2822683171bfc91841399e660e747db406980d20aa438a80cd013f03147454069813e071c03440e38f2642844499324815f17140574069813e073407183310c5201a440996a117ca10a42d383e902720684308927f1872575c5f887611c3104e65f28629102610a40e483ff17ca0fa40c587cd0b82063432b81390ede0e843594069813e06441f480690342002430886b324fe22fc49281311c7a503c5f88c3880d30fa4314838f281e48bc098804102a204b40e483e700d22abc93f876f0bda440456443e782c218a4b2484b32c010e3e0e483e9071e0f9c82e8aaf27c2408a1f3c3e903920e3c55787672046592425295dc871f04e43b780690d66249471e8bf11579064604f87cd032206840e48a8d14fe1e341f341918f9a06440e4838f277a11842248aa516d62a42230ca9f10ca2b22224c78d10d21da488084a715290e3e314922f281e058483185a72c9212cc79c836502ca53f41c787af1522102625389ca871f2a7c39284a71fc23ef47ee898f04923d420c8c1c9071e59249f081910317062c551419190d22af40c88ac8871f1f346088abd1546183c5494331839a0cc45f28813039217ac51e43319afe0734b6681c90662194430e8a4b10d211fc24f84a7094a290451d8a3f06c20a4422a838d2602292498382d481c7027c07181c91561038e04f81cd01c6189c409838f264607242148409151d10a60b0879b245e175caf8899522bd10261ff881326460fa40c6876f157e2b2c9f0910887ff59243d840e3813e07341c783ff01c60fa409c87830c521024a07922f00820544096842915d2534c565442989660e9c27f845520f60fea204c40907d110763e785d288132ba455f92a90b25038e314818d20c62ba454785a70ed210249178071083a2b2c9de910b154224bc495849b118a23d4818955f14f64a4c56e86170da215142fa80e2883b12cc27f836502ca53f421096be8813418c2d3865115d218a455f8159081a223c565964915421284a2b91ef12562b8c29f85bd15b90ffe0e4809e871f072452641cd839a00b46b941cd805a16dc1c781cd07fe10243e681610f36189c20e81c910ea4674a398b7300823a342e5812d2226100421489db063e0c4c06495e88853058401685770666108e2e98acc883b05843cd81b1005a19442ab8423039218c45678875233a4e4429993a7205a1072211c79b02c2155c32885c50f9a55eca028627005a072431887e3159e2494a4894590a6638f420e905b0eee1dc454b90490d263f5c2b8854b0c9e050c21a441d8ca2189c77d86f10f89102601681c914850ffe0e688150f9a063432b802d264645cc3c18a070d66377c09c83a1924a24bc4768841227e16a40d7438f839a072401687df15690dd63918bb2839b00b49da41378e4a1c8c644409f813e04dc0e641d39272224448a413783a604da112c5bd0a563e6488d8e9883a705bc5f283e9029a04d44098ef88317596c5524137826e35e409b8d7723ba) (ReplayFast.packedGroup 6 0xd642dc86130f1e554a125d64915f208b4a0d94f709fe11fc1f486b318fe3244641817f202a1494377824b137132460c681c9157a0564642cce9153d320e196852525a931fe27f847f17d11ace27f84b90eaa13fc25c83e90d6604c41178c798c261d9c87c9041123245c44b546b3ac922be4a0d94f709fe12e40bf92d5052e07243598a7b157e105c73546b3835207243598aa08bf717ecac24c778f1a1d9cacf91c496fb2a7c6088ae8826704cc5be4a6b839229aa233c46700d12a1e5438a4c98df35fc72c4c6b954a11bc0344c6783fe004430e8651180531860e48bce954b30345524a87838e299248ad2b722ae32122f7c237149a28ec48a85ef150d2b665208ab315962b2456c8a9498b7072457a4c5394b2071c5204c518aa61bba623c1a91da930e665c9597198130c61f4814d248128f651e806895e3072423d8af0947b11ec51e4c2f838e29945298c1114ad074e52681d3147d08be0e48a7a83d3023c2a79515175101ae117822d03d21b2499d806b0aad305e65d899b18d5304e9c88f1894d730345354915947e293451d84a32a6624520e9ca3b03a628d2253ca93094e295a608d5df094654ca0e9c15903a62fc256cd5df09462b62606c47b00d100660128019002200845114beb97d64562604c34506b22a4a601d57d1efd27be6fc89ee941705843d18a1514152ffeac7889697f70e34a744aada3163f42511d5af1559248e16982dd05321c3a115c38107f608ac00f950c8457420c14c82970702288c49183d107a6051c09f877d0455248e84182972b5e07fc10089231c7509ee16e82d9040209ea0e0c01b03812bf657a8aef24ca2bf25fcc78f29452fa63b38be897df05040bf804300820f625f4ce3f0352408a420d4ff108205fa374c6e91f9123de31188f717da4cc25e4c35906962ff2589c14116252f0615480cc8e6f1a1434587371d9d151e03b85468327064c8504bbd90f62ad2400c36f08f114ce299860d100216925d9c1e522952eae3dd91849753304c16e4b95957a477c55f4b8f959238fc5654b8d998e38fc66449218dde178499089209703272c55f4b7f88f611bc5524b6da75232f4a774b6ba9fe4314026932a96cb079433f81df0d221dfc1e94b518d0639349a14b45954600ac50b80b301521cecb4081ab1d4639c417c8e64967f128c24a8b56967b3f4c5fb4b3b805a11bc5a64b37805a11bc6714b35805a11bc6704b2b805a4db258dc02d08de330a4a8c4d112a11ace35982e0940b0e145024b1794f22af46338a9e95cb2b947e44b1383f60f62586c9371be6259a542c36f07a9262e1a58a8492a3262c4a8968496072b2444f8abc932b16ac96548c184ca230247dc16923c9109621288fa873b0ebc1ce475d8eba423a3eec3e913291bb619086ec85f70c5417d479584c61f7205cc79501712c06ac08d0295c73e444ab4ae18ca23c3256fc0411d192b763cc91489013130c4044aa988de40c2310c621171912163288484954703c40ce9222953307fc1ec804705a51f6e3ed9242950f292c51f8a37091f128c2474a8586b22c020c9d1270325059e9d4822d02ce445a536c15d2cee42d2534c15d2c7129766c68d5704aa361a4acc02d17b5121e2438958949f3b847d185cf1f550d4e0f281e306a627f2523c1e3250a411a513c18f0f9e2e02510d27923592806098814529a60fa24fbc6fb2c19164e3c785928f6f1edc65a49f3839e2ce22c5c7cf22fd150628a86110182150481f81050b16231a4f2c5db0f86157490d49e1962a596c58b49db83922eba4e8c981139f073c5ac47f5805a1fd24e0c8771a09200e2e6802d026a200a4dfc79b1921124e9af849283131f340c449bb97b62f4c5ea89f717ad1ee67c8937b0f71017e02f809680c70c641b4405f80be018c2ab49b58b8a194405a49478ece251a4d9d1ab156926ae55a915914e125be4b794d2934f072453849a592de0eda4cfc02d0b6d26560168bd6931300b45604987805a296a4c0c02d159925deacb81a092df04c440e44298c5219440a28833085125ae0e48abe91f705bc47d841519a125965a6889f168113563d484d492b7072457e4117822e37946f641178236042c08b8de092b3127c24e8ba092ab04dc4d5493f969a12645a0449389264e1c669438f8b8a0e3a249c493127d254e408806892a34d649744949839e2d324a3d24f21ed250e5679391159925069728e84927f4b0c5dd49358caa1222498c629245d24763cd86270b8a19445c6877b20c6156c82642b3899e0aca483c5b9136912ae25585d08fdb23ec20845e3839e2d7a25dc6130975020e41785e28027004c023808286471b1c19187ec91df00b453848eda8f222a2472c0ad17dd0ae66ac8d89057234aa46ac2d1019d234e11d8f2e91a3071c06f48c18d4a01b603693d28eaf1d5ca3d46b3a75a11c231bc6c7064610ba238c63708e1043e3598f951f06097c70b4109821e042470b47f184ca1574021947e80db1b049d0806d0fe11fb63f6842e912322447e148b5808601843ee9199013122ce12f8fc2914309547e1489380ea294a448c1751de91926324966a821304247c946498c920414759488fa4364d92445c82f1c0d21d608e8fee90d300b454b485f863a165c6e4485b820e4a52421c05f12690b8617096da9083010ca4c483f848a09047e0483b80b21eba39cc7391c8e)))) (q (q (ReplayFast.packedGroup 6 0x298a1d6c1c910ca2a7a0f4d40f126218a40b095f903d209442378331075a127c24e8ba6875b3ef46d886f907f63d4455b88d284a33184564422f803a503c9de80e3045e12fc12883e9094e08bc25f84bd08fe503c0988e3f0bc22f42128c01d277a24c431481610b8a4c8c29286f909fa0942117d40f2bf2129c0f495f9281e04c41178bd1221a0fa483181450b4e1022117c5e103922a94883910d07d107a6b4390850cd5007600e89b9003a0594284881109fe11fc11780e3059e207425380e3045e00740b284ff08fe142440882cf103a04c403a8f6302ba18a45378c211c7e409c1f48c1b0b8a11948318651027a2dac0f442cf96f231a45c2401d845e038c1d682cf103a04c400e8cc7157a0f9e23783b6803b038c11783ad059e05743148be72a2600742608b6d00ea11fc10783e708de358c7a589211ea6096c12a8f451e060b347aa43e7959233bc1ac87930fe50b3e5e78a6317860f9c16784c32cb62f8a167c3e7179e11bc5e18629045a13945d38d5b041e18eca7780c11cc20b3c7aa43e7979e11bc5e186292bf213fc5f1836122ae11e47de8db107be0ff21d6c62901c60f9c40e815d17ce04c4a89801d08fe130403a8b6d075a1b4c6048407094f11bc5008068880f33245c684fa875b057420b820f1ac224841d6401d903a3d8c020815d23425a2c27f960b0ae6190400e836101ee4e4404c43e7845e038c1f38bb914ae1b4c1ac91f30b721f221f3c0e3045e177c3c7841707ce101c2378f2b094e01a2203c0e3045e177c1f3962b07d2105c3c78f2a87cf105c23f8a5906b21ba423d8bad07ce2f4420384a687cf58ac1f383e88bbf57e427f83610bbe2ee45e2846f0da6455c8ef8fdd0a4a0fa22efd5f9082e1acc20b878f0c5211bc7958da307d253bc29285de8d672e7c5e889150e4a395c99744fb87d2561c89c424b89f63d32117c24b1372092c0b280e3036208b427f84c302ca13fc23f8a6b085208ba209c1c914dd092e071824b0e32104c1b084ff09860724311cac915d22c3458144138c5206c431184e5257207245648a9f08de083c20946238c52356c408863b29de07245648a9f08de45d2125c0e304960d8427f847f0986188c35983e9080e25aa311c24b06c213fc261847f01c6188c1f486b3885201a40e48b7e8c47105c3c78f2b080e17860e48aca894f10a41f4424b81c61784125862320c6169c253462383620fa431181c92b9a2e52311ccc922ae101a125c1b10bc21394314862307d2171432894ef0495188e20b878f1e5606c427289151f7a07240d48b8e8bc306c4116833d2bf22044b1583e90bc21b4c3b3862308de400c8c78ff88c47072455945e1882e1ba41f3c1a91cd508b627f850910221392071d649283608b42e2862301c6441c79c8a0b02ca418c2d383e7081230345da440980d21024359847b0bc22e6a359c47b14a9102623d8bb687cf0f9c03481c908f62aba1f3c06903920f9c204847b15210f9e23d8ab0868726c407c40e3a91208b4a0d80e3068610a46068b748687506ca4480e32c920f9c5f18bc314c62e9c8508725068621ca1f3d41b2912038c11686230b8a5924831852529de169c1f385df173a2f142f0c6d30e4a41fa2efc4171eca1b4c7e081a908f63bac0a28b9a875b1b4c7a742518ca2188c214825110820eb2071d489045a038c2148a6a89730d2c5c840e3a91208b4b2484b90392038c55e45258ca2418c311852481c72ba454f80e308522aba25cd649045a522425c86230b8a418c991865129de169c27e824b094f072425345258bc21bbca7e85530de222243c085de894f2a4c2048abe8497092c0e484a68973188c2e284ff20c61944a7784b90e3207245748a9f01c60d141078aaf1e8a051462344b98b4e11fc0e484b917022a4a25cc417094e083c1a28a2c894f105c5508bf1127223d4aa2876909aa2a421f3ca571eca294a116c22d14e624c41f3940f071650ca116d41b2c9208b42538b8314c62f0c5d38343291231345f144a7845a0fa4a0d96490c26129c0b294890f961492253c22d09fe12e423f83e92836129c5f48b84894f0fa42038524845b0fa4a0d9649045a52243aa84a70eaa1acc38cc1c915791ace3e6818d0cae17040ac921f126e24f40e488eb0e3232142b681b50ba6034c81b8ada845b506c11683e92c921acca44816518ee101c253c1c9094d31de4b5878f082e4a6c0d381a91cfd1ace1f484ff08fe12e4359822f845e0724a9e94a88d671acc203c613080d1ace0e48abf15424d9c20b834529a23e2a203c6d318ed092e20b820f09423d32116c3e92836592405e824b067a059411684070d66149463c8a6317862e9c2dc87250f2643c263cd41b0c261f2e3e58c79173a105c29c4c798f1a1b4c39285b90e8d1f2e52b848f14a50bd63eb843508b508b612582cf2836592457c822d080e0bd4b2486b30eaa05943e584fd03922af454f8ae7841e3d7a3e5c1c9157a2a7c2538c9885eb5924a0d824b05962be4116840729ee0b041f486b302ca506cb2482f508fe13f457381a91c7e31e217ac0190f960bd40e484a7292e4922253c4a5094d0bd663c81a903920bd45504c7f9d763abc11d8ea88d6712e43eb8018880f405496a817e849713fc25c847f017a0fa4a0d9649049614945f48b8314c62f0c5d385b906b21e4c2034525970a2f8c5e28a650da6) (ReplayFast.packedGroup 6 0x5a48428e4109fe140c0e185732336191c32580e30bfa1e2c3d2865f0956169cb4783fb06de03dc0aa81cf0cbe169c8cd8193164e2cc423786d3097605ec1f48723083e2cb4a6685bd00ee03d20c9c19316aa1b4c0dac725250e44dc8f54155ad1e073c5998b5716de11bc369817b0e4e05545b4914d1fb905ee7ab8fc51fea091ca7e8e3082ab0c0c3938f53229a2da207bc15501ee05ec54a8a9f08de10ac3698d351f82107c1f4417b82f6064e24e87e524f505ee56487250da61d1a07bca41147603dc5254155954229345658ae908de10ac7a58fbd06063f1206cc06b277a01e400e815501b205ec0e7898b03922bf45c88aee82f7073c4ad40d9803a01e403593bd02aa2a1c32a87cd02f6071c52c80d908de2f9424483e882f74ef45438a41146a28ec237966320b5055603593bd00f200742598503102605540b3c06908f631ba0aac4b317f608ac8c1911512e6393499d823081b3298c529878d0856186c06c40f7893a272a071c403065e019c8648a1501ee14c432d859c81b31b4c392815480f31dac035c01d00d60594457850909fe204423f807901b2073c5378a7b18d229e206cc01d00d6059427f84b71ed101e623f8a37160a2c3c90f89371be6072457584b712ce2c1a035c01d00d601e406c8361115e13fc23f84c102ce064c071416781b20d8427f84c108fe22bc03c806b003a038c0e786230c36059c48b915882cf38f40e3921f14c9038e0718c5b12b631a427340e394822934634862281b301e403580d901c6073c5498ab310ca2afa071c0d900f201ac00e81cf01c610545be8ad91a6a2884369846f07d21d847e0906318a250aa06cc07900d6007406c88b71695036603c806b003a0364071cbe51026466c31385030c7653bc4c6820f1eb206ac0d48e6513263b6206cc0d9131608bc0718167082e596c5aa416781c6059c593898d093211bc7de416781c62cfc10781e9049605ec37440e396ae2dbc599846f082e2cfc11340d981c6204c52584170bdd01e6035801d2c9201e406c81cf15262afc3928c2f096e140c4098abd08561e340da4079803a01acb2480d900f2204c28184b7039e30ba03cc01d00d6592406c81cf003a01acb2480d9082a30bc25b816709fe074c58b932f0c361b4c8ac861f00f21f3448b83e91c7a418c8f485bd1535074e20a8aa115d2083c36993ed1e960dbc0d584550582397a06cc0d9169628fc592835903921c9457984b70a06204c5a4887323b103660e98be5102622bc1f48503067a11fc25b80d912b6487c49d890d0392383457740d9949a28d412887cd01a603642e98f991489074e0e984b71346059c06982c301ba2cc420b86d300f214dc167853907d10b3e3288631299901e604e80790dde3892161cb6f1666105c1078f4b035606a472f96e11dad094652680dd1475074e0e9822f89ce105c4ad81e903922bba0f4c20f2142128c24791351271074e0e98417149506d630d86d302ab4acc8ec406b803a2f9ca4488112c5614140aa806b0327073c0e38a5680d70fa409a8503082a071c0e78c53112611bc1078f4b00d63ba20aacbe702aa2bcc0e48a3e82ab2f9ca44881101c607240aa417b88de2d520aacaf515de11bc1078fc91eb2373420b94ef0c4e2bea071ca41147611bc1078fc91eb2373420b94ef0c4e292a06ec4a30e4a064a00ec01d01ba059445740dd803a204c28180dd096659e206ec01d102614241b0850317ca0fa42e0919b0c7618bca7781b501ba13944c6881d02ba3d8c283804100ba0264287819d2aae59345a240dd803a2f941f485c1036a466c31d88130a120d8428186410c7e18f4b50941b13de07a40aa88130a1e506c0da850906c20cf428196a101ba038c45c8a5314c22e8a071c50906c2169c0c681c915422a6c3e687230ade112206ec8130a12466c320863f2d425a6c0bd901908ba0b0c071850f06c2506c4f781e90c7618bca7780dd18fe08bc06d8ae7177d08be5738a5682f718bc4f241558b7e05ec0aa41e9a8c207a41a1822e82f74f74317817b2032117414c82510c12182c23985a5219e1f1a128c62f030e2b7402081c1115230120bdc7c30bb6181c3cc86eb1c1216920aac62f231605fc82896271c220944239966881bb204c28483612336190431f863b0c5e53bcb50850f2d36038c0c681c901b9038e15f93af01c50376a0d850906c203e4b4d89ef27ba18bc0aa855d02f6176c56e901908ba0a6445482cf01ba31fa0aac50906c2506c4f7850308fe18bc90d8187045e589c0aa815b262a47bc167caab1e922ae20dad19b0c76204c28483610c5e53bc281847f2d42169c31f894517ce214c8a28797284e488486888190dd642a4287969b0ab6413ca7f815505b602f40da82cf173e0cb45d142cf831a072454a858b153506d60da8331059e036c756820f065a2ee2167cbbf059e2f2a198ca5914be0cb60c7858a836b07240c6832d036a3ab4423820f11ae548455c432d81ba2ae456282cf841e11bc7aa4251acee18bc8c5969b0e960f041968e111c6a07fc48994c105b508beb3b93dd0c5e05fc90d81870282589c0af802b2032560a0f4c3bd28c20d0c602817e81c718bc42085db0f86273490d401d83d226e40f48165003a038c27f847f097a12fca0782cf094e104a0f4c01d01c6503c9de8131045e07a425e84bf04a211bc19883ad076e)) (q (ReplayFast.packedGroup 6 0x30346208c43031206a488640098422089c01685b72c5600b42db88110f06002480181c908f629fa108c227042201a4606822b08de2e2443d8c3a842308b4113802d0b6e0e441178211171508be0168be70b6d08b6113802d0b6e0f6c115822f005a16dc11383db045608b42c98188845b2f9c5c4422b805a16dc0348c0d08de30ec6208b89283608b2113c227045508b601685b7045a2c54622824b0f161e3462488112905092e0c490f720822464a5181a0845b06240d08bf90312068448c904112e908ae115820f034208b420e8c4e845f2f9c5cb422d841e068401685b72912237c62f422b951a5bcc58f846526b9089e4bb8188841b0574a384189841e08ac4cf818917ce08346068a7e841b06245f38a8f0f1a1f340d086d1129e253483185a70c2e089c51c820d150611bc94c88dd15021d8425e816920ca50ac83b92e503860cf40278a17068e2a22106cbe7151e1f3436886172232268c5408419041a24cc54484a301e229f2115c20f0312068401686170b6e58ac5288a8f0da21f343c6906714fe5bc4113c1a10a6e315a0c4c22703120724328802d0b6e356c5cc81a10f9a1e3436885370c2e419c62b8b88844f062432882271ab6267a113c18902ba00b42db941b220a01a42378c0d187506260d081892c56267a0c4c1c90da216ec0e78aed164206243c681b514fa267c07889a3271a27820c4cb2103122c72107c02d07d216da0fbcfff1e7e0ac47be41e98f460584adb84d7005a265c0e4895c832700b4671417b805a279a0b2c9a716f5055691684511cdd04ce1c786a90c9a27dc388412986220c3c24640f7831a5682071c46f126902de23d8d6c811b3b8c1ce83b107363b32045c38307f501e625c926480d716e4251834b0e4a1e4c619401d803a01ac0fa836501ee0232035c08d264600741b2806b20ca4ef4409808d0ca218742e2801d06ca01e404580e3016e2774b259015112e0b6406cc4f1054d02de83180f703ee02dc2de94ea811701e4409808d00d60074498940f02c24a4c04581f904c63bec61a87570801022e046808b0039023600e83650a1201ac9de88130252007404681f500f201ac1b284ff01b20f641e98f0707e20fbc1f68041227504a60468813003a07d403c806b06ca5634949812902ca09da094c4ff10260fb41e980d9a9623f54a05408d803a0d94284881100f201ac00e836509fe11fc25e80d9011a073c63540d9902620441f4940f252604c4606815480f301e4035408d80d22bc451e406b811a00740fa806b01170d9407b406b803a0d94284801d011a07d4045836510262d4409484ff098258f41f2806b01b104a6046808b025200740fa881316a20d9411684ff02664cec99e817b23aa415ca6e831f15323c1a0bdc01d06ca204c27f813301b2405478a831f081d04ce0fa891b07ca5422094c813003a563406cc01d03ea0d946408eed012f3f549a1408d803a0d94284808d05be00741b284ff00ea204404580971022303204bc06908de2dfc0e48bac811b204c408808b003a0d94046822d09fe036483180f703ee04a42de8e1f012d04a6328861d2626179405b89dd1b02586c82f8c7c816f194430e85c5090a41dc34487591dda02dc05782d881ef194430e817b0022300a06cc4ff08fe0fa4618806908de04cc6558e3f195902364098811011600741b2822d09fe3d8c23f807501263034034846f16fe32ac65690271951022e00e8365115e023407b801d03ea0d94094808b0c3a194463389ed0e0a1af4360805f04e9022e00e81f506ca03649ff808b07424754a92929c81b307d41f291d1267603648ea95a50b1a4a3a094c01d03ea0d94312812918ce05ee3288a2b17fe3dfa094c01d03ea0d94094837f03264ffcb1e809102f5064e0fa83e50dc64cf480a8922825307d41b2812927fe02440bd963d096a0a4496789d7123505ee33b8e4d1e0e404a094c1f506ca239c1f2933b02524a3c25a92cf213e1632094c6df0c4a15440488f0702961c7c3d381290c19059e083905c812f059c91e80971b0253aa04bc0972671059e30e85c5260a41dc00d812923f24bdc13e4165a9862ea207bc01d06ca239c27f84b702ce023600e836511ce18a4a0d964909fe11fc4f781d303d201a423d80f721a602340fc81f702f60594b088c4b0326471449d88d7041e07245978bb0841f295454895211555064e60b8ab082f748f40c9878282cb00741b280f70c52074c473941b2c9227bc0f4808d03f201a423d84ff08fe059483b83e9035205520b2c8e7283613fc23f813102f605566258e3f187102361b290d30c52074cb24928f04ee58f404686c90d962b7c929815b00560a5ca6082d481ef00741b2964911ce506c4f7862903a607a407b81df03f207dc138843502fe061c0ad802b02a20a5c0b2923d262a412a07bc01d06ca239c31480f72c92506c4f781d303d24a3c0aa809302b605b43438f47052e530c16a41e983ea511cac6928f01261a1c015829705aa530ca60963c832729240c941d3810e5ba20c9c43520960a5c433417b9df60fa20b2d0630b1e50aa0aac62906ca494cb3d818700822b7c35f9529175103de3058603264259ec33d950e81eb14c446c40e3a73a007206cc3d9025a0f4a03cc01d06ca3ce2035c00f12e10076035807902ca007427f84bd1ed101e603c806b003a4ef406c887b097a) (q (ReplayFast.packedGroup 6 0x6720a9c2a902a504ce154813282ab0aa40aa4009a59e002200cc01900110fc61f88008803b0074004461f9532002230dc2a91679018e1548062871f0aa41c745fd85524faa2f7c2a90e11179615488e48bc30aa49e545df85524f522edc2a910bd170e154906e839b0aa40e6437385520dca2dbce350011163ea7c80088b1b28ac004437f86fe0022207c40f0011162e764800885170a2c004446988d200222b9c2a9146115ae15489908ab70aa48ae453993be0022298c2a91a450d3e154834e87cb0f94004452585524372288c2a921e91436154925a8a130aa4411430785520c1a282c2a91575081615482048a070aa4865432f865e002227fc2a92c6513f6154870a89f70aa495f44f9855251b2278d5630011139eac0800889cb3d9c00444dda4c20022261c2a92939130615494fa897f0aa4a5044bd855253ca228c2a908a112e615493cc896f0aa49c744b585524f5a114c229001112ce154933689570aa499a40cf8552033a101c2a90405129e15492c0893f0aa48d1449d8552241224cc2a921cd0b2615482c885a30b4400442cd859a00220ffc1ff0011082e154820a858b0b1400442cb85960022163c2c700110afe15f800885830b040044295852a002214cc29900110a4e149800883eb07d400442078552081a1b3c2a906cd0da6154836885bb0b7400442d785ae00220fcc1f900110806100800885a70b4c004435f86be0022148c29100110a5e14b8008891f00240fa8e36891b5a5c32e44879196160a13dc27b001111e601f8047112238ba239c4c71fb111962aa8edc8893110426e83a8888305745f6818303a604ec5518435a16200aa215c6c10f4110262048a4f05763a4c74f85cf1ca1107e96086af279605fa20cc4530ded104e123938888133bd47f485cf1ff9101e9e381f0880b1c1c1284017802e202213dc01704f503a600b80e88807005c98e43fd802e518a1fdc01711ed0fc600b8a2287df005c4ab43bd802e291a1d6c01714d90ea600b8a68874f005c3dc43a1802e25021cfc01711d90e7600b8a2886ff005c5804371802e20f21b2c01715c50d8e00b8fa686c3005c8534353802e48921a3c0170b850d0e00b968a8663005c71c432f802e499a196c01711610ca600b88e085eb005c94142db802e497a16cc01724390b5600b8434859f005c2b542c3802e2c62159c01711510ac600b8afe854b005c84b42a3802e412214fc017208d09de00b904a84a3005c349402b802e00aa125c1771f8508c67cb8ffb045f1d047f941539f9a054a116c01705e908ae18f8230844f007438a41f7890e568c5ed41e98c5e1f120dbc2cb04c24f520cec017239a1c4434686fb19b105ce0b981771bc5031e0f181e50565030e3d181e103ca135c0b48404804f00b406380c313ce25740ce80270186279c0f2880d1436547423d87691f7207240f4899713e20dc41a9419d818625740e7897a804f4c8c01340cb81920332013c1df004e00540f2815101960e92046c08d073d031e60680c682f7078c0ef8df51ca60022094c2d51cde0022065c6910cfe1e1a063c17b01871a440ef8027002a19fc0f280c3018e4c8c6028d70818f030c34881df0cfe07944098781074d030e06189e3003a1a340f1867f03ca1c4421e40c3803a002434681e303be19fc3888e6f09fa07da014c01703c64a12012c02d18c9007e00e800908fa01a200bc0c3003e06dc00b80290455005e00e80c30a1a005c34580250cfa324c063822c818700b40658129003a1a2c33e87110012007c0ce96530ede25b406189070b7a2892094c0cb003e36ec50e40cb8d1e007c33e877f002e1a2c38780cb045e089c00e80091ffa594c74f81290576081c1b18faa845f19f4345870f003e067428680170a220094a9f85bd206e49d4767831d06523ca410882712919032e33e868b0e1e1a3c00f877f033a143406582272a7e49d463a8f2904e63eaa065c67d0d161c3c347801f0efe005c012801d00120a8c7fe8f7b056a032c74f4227803e287450c9597141d030e00f850d145e25b4061942c8343068427b84f91f8506867cb84f51f15007e00f81a1044e08ae016897c844f007c014c1cf005a258200fc1a1136e19f400e8017044e081c0d0802902960fa4115801f0e6e169c34580250546031c004819d0e220844137925b1026143c2ed876102e250bc4bf42278d1600740128017018e19f4116401f803a005c012819d0052007c11380f1098208bc97493d8845f1a2c33e801d0e22007400b8025018e19f41088363045d089e115801d002e0094063867d049609441088227045d094600e868b0cfa1c4a125c01d0d1619f412887110495094600e8025002e1a2c152867d29ae081a125c017004a031c094422f840e04a2116c717025108ae012801d10a60674561829f101e1e5c00b80c70d1619f4388821102520d9c1378734844f0d8c4f741a18342089c00e819d0d161a1433e8813115e1c5c287812908823ae44474227805a089c0d0868b0cfa258423d870f18a9089e0d0850d005a25844f483a9033a1434345867d0e1e03042dc8e971d2616f4935412980121a2c01280cd245a04a415142119c1e083e16c80088343005c01280c88313338428a8cdc819b0b6c99f8009801200b42db8be5005a16dc0048813034214dc4e4820f019a14547f581ab1d290026113800900d2) (ReplayFast.packedGroup 6 0x340d686af024e14346c7412782ce06b400681f5076252b46c7400d82ce06b41e581f90416000409a800d1b7a059c00083cb024e10fc6ce412782ce000419e870b03ea007432286470796117409384f31b55049e60c8359158100ee279825b183100360ef8ef103b60b442ba82ad0972098c6a68db31b7236646a18d630076142c09380a7001a10b209ac6450c8e059c0d683cb0416117400081f9008621dc19e86430b8a172c30186051a4e34a43b18d1d04220abc21f84f3044e07d46708c19026a0ecc12d8b4d074e34242008d31011202ec19593a0841707e443b81ad0d5e180430190711a66171c16383bb0bc2098c104c5110d9907e643b81f920e24d1469941f9835a181482285f90c02159c43b833d0d5e077c0fc8d2b0fc6082438885df044e079c16b826508e20cdc27c8b28841321dc69582d11b7907e6322864702ce06b41e5845d0002181482288770c8618ec15681f503f2349c6948d1d0bde10fc12c8175160d07e60b38001055a07fc0fa801d0c8a191c0d683cb08ba181482285cb05a207e43278d17041209642798b0902ea3542104c2ad003a35846cb8243087e082453741f98c0a411400082ad003a191c30281f884130d6c60c41ad841608240d690710002364c6e382ad05a2376a105c1ad17820b2a104c1ad04122f041688d8e841306b48388001041236cc15682d11ba108260d685370416353437f8517007622f441885c5066641c402485370c0a082438880cf06a20cfc1a686ab044e15d42888d43191619bcaa483370f2a3442104c1670b8a00740fa8208841706b48388001055a0b4461f816703ea00742e2833304130d641ad8c26835b14dc0ef85c90b96180430186050bf2082c2b3820913821d8c0d688771a3a34bc6928d330a2e079c9a288bb1a6e0004229908705ce1bd41778501055e0a246908d27203610e41cb83ed1a5908262fc86010416159c13782090f550cee19d82cd056a0002105c167076215e43b182270c8e19142e2802d035a082c10481f5058e309c59a845d07020ecc1dfc71d1a490ece43b8d2904b6090469893b31a41082e43b820a87631a54699420b9a3a173c6974209818a11f469541678b8a180c2fc81670a0a1e041df8043041213ec261820b0765082610486af2c3108260b38781003a0efc4e680430b8a180c2fc82092992024c3e2802d140e1bfc1d888030f663472104c1670f0200742fc83bf0086171430184090126082401681ad1f9a45ca0d6cd531a7206b46e34409877e191c00e80430c0a147c28281670422191c00e85f9077e273402185cb0c0a52f401481f8877f0efc00e85f90c02159c35296190f02059ca2285c50f720ec40168787196604d40d58d1c877f17e430085670d4a1e0428281670b92171429282af0dca00043c293450767102450343b18766354c1d88dae87670ecc1df8d4a8f73171437f87e30f411e9e0d68d248a0b17142e595bd0c0217e43d385670a0a09bc3d5c63b0c8e007432286430c0a51143fa8983037a0c641b547a78c8e1814021820304da0074a20851fa96e07e60de87f482cf18042fc851f02ce26f416582030acd059e3ac92ab009218042fc81f90ace590435286e5263217142e487851b1e17146ed8d4502ce345a0fcd2ab139a2f043d381f92c32171430185f91b1e1f146ed917306b641723d3c0490192510404a47a58c0618142008d391a5234946938d211a620f7c3d5835515790abe1578d2b055a3492157c2b5055e36223d0c3e9005a2d723ccc26f0f8d1e1e0168b388f030134b1842b7856e0ae23bfc04100550ade69282b71a3d10be188842e872b05141ca425f84be2822167d2e508060b3a3bacda31a8e371a3b7cdab049235aa3b5cfc304923d5236fc6050c02172c36f475b9fe622cc7174759978200723abc6ab009a081a3aacf75056a3a6a3a0c01d0e4f2f0439347379782033239acbc1018a34aa04fcbc1013d1c9e7808ac68e330fa4659461b807e011c0bf446b9c5201a2012c025152101d69538e271b05009603a801d004901d6012807518c611ac4a981cf164644f43208f350c3501d603a861b83922e6a03ac197004a01d443d92dd0c3625e45fb4717901a48820e5c1cb0431151e2dd8546802701240094715a69204a2239c6dd19f105ae0b5847283e700f40f9464f83c2193a202c1e308090b5e02488d485570aac16b42d39ca60b4a361d479004d0a8e26395af054611643ed838d04a10ca60f2875b04a1031e0638328891311bc24440138732004a111c22311690b9636182e48a132ecc284436582d20d9216ed22d05b91c4e314815d0ce211fc3494425805a33c2208c7ed16a61094208471180021c2e6de82ad1b1d1c26279936c884b10945af46b3805a1aca37bc02d19e91ba61cc8c0c8dc700b46068cb68b6316c467946df80de00aa365c02d13e51b265b280268d7b1ac4a1546b3981a2eba349d1691c7d1a460ae8f428d1f1dd461b467384e60daa005d08721b20de41bd800b0ce60a32147c6f5014e0a3a327c0a900ce00aa16ac2d508b917be682864e880b1aec20244ab895617ba345c79b03d11a1e199851515991a161268e1a8cfb550c521466b929619ac12b8f0e8cef0ce41f683368cd709744a5420b80863f34105465d827a00aa191c6370ffe0c8a20fc02d194d0aa6154841e8c470aa44a8419d8552))))) (q (q (q (ReplayFast.packedGroup 6 0x191c32285cb0c02181422e803b20f602b433c802b0a1a033c037407d859601f425386030bf226f43e280a500020b2c2e28d9d1b7a376c21f84750e82118203ec0a5000226f42e2800b211a044ca228dd11b5635446ce8dd51a2e14f40ba807d087e2d3a089c2cb2a160f5410140a5859601240ef907b015a240c2ad86790a1a1b7a03ec9bd0b8a002c84686030c0a368c37f8db31b3236e4357950b036e511468887e30802358c29e83df168500ee323864508ba116418685d6806f0fa4670400d841636f2005c4e9026a049c0058001058e363c0b3800d1b5636f427983cf1bb6180c30283c9006e100468481f5003a17141918dd900764f8c12d842b1ba900ee09a8127001600041638d8f02ce00346d58dbd09e60f2401b8d090c061814200831f03ea00741e785f90f8a1b6c61688791a8a345c179825917f9002e0b3800d079200dc1ed8135024e080400e83cf0732077c32386450502117401d800b1b4636bc6d58d970ea610fc0e8837b03ce20846d6886d0a0100ee6c98d891b0a363c3a9843f05a20dec6928821014a21b486a828c801719143238167001a0f24140845d0c0600dc09381f5079e01341cc853703be17e40058dbd05a200ec3e28db904b61dd201dc2810c0618142008d090c8e190c2e581e70d823e0405d83a703b5002e301860508020f6c00e804d03be17142fc84f3001636846ce82d100761f146cd825b27c500ee14086030c0a100468486470c86172c0f386c11b3e3e0437a80bb074e07e2005c4f3003a17142e5843f007633840058895029605bc21887a90ece375c9e08dda806f04d40b38127040207d400e800d07920f3c0ef86470c8a171403e800108ba00dc1688dbd1bb6363c6d58d9d09e610fc1ee803b08c2330c6e78dd50db60f7c33a870c80fb04d40b38127040207d400e800d079201341638dbd1b1e36ac6ce84f300fa11b46b5407d8b92172c30085f904524f4c9d18566806f04d40b3812703ea007400683c9079e14dc0ef86470c8a180430186050bf20a04107845d022606b46d18d291b0e36946cb80a5006e10fc0e881e71c0a4f4c9dc93b31b5a350416f80551a1e199c080886b10de20b441b88d100f907466d785c50c0617e43e284f708c106b60ef8167001a0f3c1e4812703ea04d40898281041e080429b86010bf206b40e8856729824ec20e8c6450c8e0a0422e801d03be17240f386c11c0a4f4c9dc93b304a20b7c02a86f303b613cc0fc843f03a2306412c8d1a83f3343469f825910b5076e6d98d2b1a22370c6a18037014a096433393cf0cdd074632186010b4a076c144886b105a07446958d110b2209643d741d1803a17142798cdf19c230644ff876d0eca096447f87211a3106b60ef8167001a0f3c1e4812703ea04d40898281041e0e6429b8d931b1636246c28d250ea600dc21f81ad03ce38149dc93b31b2234f402a8d0b01fa0a3c435887f105a0dec3d7841500f906b60b381351b1200341e48d85087e0f3c6c981270c8a191c140845d003a171430185f90f8a00b423041138c8a191c140845d003a180c2fc81130f8a06b401681d1040e36220e8cb930b8a1c249f18dc6835b180c2fc87c50c8a191c140845d0b8a368c6c38daf1b52365c6b0843f048a30743b38c1e82270a04107801d03ce044c2ae81ad1a52361c6d28daf1b2e35846d680a50a161a643a986f52a9a21c433341ad835a1914323828108ba081c0e881f91a41081e322864705021174b598b1a83f31914323828108ba07446b2857b1acd07461208708835b36246e187431b69044e0e881131b1234ac6b18d11035a370a0e8cd291b0e35846878dad035b0294121844e822700740d681131a4d06b632286470502117421f802d1832330cb5983df04b2341a089cd851a1a357c6cf811309e612c209ac167024e08040fa800d079201340ef86470c8a180c30282cb057e0b34000845d026a06b42008dbd1b5636746998d6b087e0f7c60789d5048e157468b41ad8b8a172c2fc86c10e1a0c5c4c793d3245e052a09ac127059a04d430085f90ace059c00681270c8e0afc16581f5003a01340ef86430b96018401580bb062a0daa093c167001a0f241e786010bf2049c0d685670af2059c00683cf0792049c0d68bc11b7a04d4105907b000106b63528508826b059c0068dab079236746b583df0c06181420083cf0c0217e42b387c518ba3754136876f1829049e5e0800d024e1d5c09a8d32824f180c2fc8167001a0f3c09387c50c02159c5e082af00020f240fe82630f4a04d410485c6826b36f415d8d8e824f003402685c50b96181435282072cf6052a006c1670c8e191430086030c0a17e40d686af079600340938567208a04d40fc82ad20e226f42ef800108ba1c446c38d8504ca1b941138e5d087e10045aa81d116990ab609a800d055a0abc00093451b1d0ab609a81270bf218042b3826f04ef1d041b6420b856a34ca0fcc735026b059c093800d03ea04d43d58d88826b059c0fa801d035a18140939045001a0f2c3238645026a41c4a56800108ba361c6c28e5d087e00b45a6413582ce07d4093800d0f560efa093c00d024e15e46a48d89026a0b443d3413582ce06b41e5800d024e15e46c28d890d5e077c32386010c0618142f084b904c6357420096b30a22364436685c704ee0004157843f05f23bc419b8c6c824f) (ReplayFast.packedGroup 6 0x47d454b847f23dd049e3c7841717d64b6c54b847d09e1044e00b8a128213184c04985650d9e27ac8a1924681731fa42338aa6816b10e43d4895d00c6063c8f9892f125624b446788f5121a02e401d8d350666418c9918109102a1fd405a85bd159e27d451385f3152e26842758147154d02d63d49323102a418c2d38acd0b7e1b44ae980b508c61d441788a96817310e48f9892b11ea221c49788cf00c61f3c3d4862901720ccc83181090262051455387692c8629c40899293159a2b8470f90fe82272a9c55a92111a2904262d3907727e61d84289934b0afa26042b785bd159d02e630989ad2b2e04c44c087c1244e26aa05ac463152e005c569865120c64e442d38acd0da22b043e78063031e47cc492892d113a243422388072ba5013632885c5017232c402695b9154e07245d78631016a32da026c0b9196232bc29485af0ade23a465b8017196a1edc70f8617114a144c02640b9954e276c013861d0ca217140ae939128e22714add82cf027a100c0158a772a32192c299846a809b4fcc991861d285619442e28815297202e40268113021232c2089cd75016b009c05a84eb083e289c01240b9a8564c8c40a94b90ff24fcc098861d0ca202e4084d391026a2a9c3db8c008173418c2df86510b8a0e443148135154e03341db81c9182638a40cb8bae812b05740de8319234102360ca80e5037901f618780cc8047089c00e8bc11eba007200bc6270f2e2034011807d011a0074429801706ce12ac3cc8945033a1cda046c80d2d061e5c4068627004601f40a7836b02121c5c0898945058602e43e386e50a3a48dc395872f0566049c1948799012a1d842d38597011a00b45538caf19660304785408d811a2dcc80a81510e7205c20a8c1511f620e8c796415187360ebc790408d811a3b8a0a7c07d101a5b7c4024113901a01f41b587970c4e199492885be82131e5c3e987d505b21f1a04ac2730f8d01f691b8023101a1e5c3138113024e580c31d863f0c821944896871702121dcc3bc872d0586053c0ab83cf00fa1f1c2c288c1042211740248bc125f203240fa81511102025432481cf1675053e16e8129015a27e480a83d080fb1e5c0ab87c70b0a2304108845d25f201f2084d6030c7e1c5c406912d0ca218ec0938113246e1e5c31382e5029e422c0b98109040a546c1458327209e054ca9f81888213189c3cb880d029e05ccb0186512116049c31f871705ca44b431d811302120844193904f02a63e640c4c11702e105ce4e687c682e300b4553868708f63fa20a9c3270b3602cc6e241098c4e20343cb87c72c06053c02480c9015248dc32881570c7e1904838845d21161c5c08989cd04ca1b940a987330b7e2b5c016816502121a1c7f3416588f638a20a9d6030ca2053c02480c916e602a491b81570c7e1904838845d101a44b408981511516054c70a802d0ff1054e016867d039e01f603e898882a3136c4df87f4829f049cb01863f0e2e1944313880d05ca44b4089923705ba04a405d80ad0d5a4b5457c83270e2a413c8fd90e32a7e08d40a786a104ea433a0a7cdf704f200b40b24135872202ba093c80d0c4e434208fc2b705720aec15e8d56822720343cb8627003a044c9a8819c8227203400e88530046189c00b84ab1782084205dc7070df604a203ec86908de0b82011c627101a078c0ef801500464344065406388de262201dc741005a290a006c05d0055002e3a0802d12bd00062e2800d07d2002c01d800104da0f048394001886e00ec2e285cb2b4a000400684370b8a01f201dc001001a171401d8063288a01f60b887a080c700ec005826d2882027201dc0630b8a002c84680010c8618ec01d86010c0617e4026807d04da165404e94ff06d616fc2d281e90e6645ba052c261062e0daa031c5c500164234000803b00c616fa03ec04d023d018e32285c500160034352826f219e1bbc38b8eb90c86077c32385cb0c0218142d2836b061e0c6407880e908b60644021804d092651145b18d128077275469940018c7617e400081270cbd00063018605059a04d43ab826109820f24200804d0af2077c322807d014a000401d8063060e02ec4058112826b15e435581350fc6053c0a8833b1a5105462e2800d024e369c2dc8332829f15e416681df0c86172c30081510092049c1b4814f02a6059e074859e82a700342e28333001600b42d8414f9a9e05d40a741518af21f8c2bc86ab067605ca09ac579288a00342e287a0824f0b34355800b0c86180416b85111e3d0036866800c823f17142e584370295044e32385cb0c0a0da41a984928177180430186050bf236c415a8d2c8077191c321803a814b098413782cd0c02180c2e384b30d9901f616684c10792191c322934508b900ee05d86de801b00342e2800b211a00ec0ab8c3e807717142e5804d07920542006cd9d007636f40068001076241ec6b581131b560f7c15f81dd0b8a002c8468dd10a16129c6ed86990ea601f421c90ed110620844308825014a1bcc24c8d448227172435c86b71bb237543528404814b35ac02d800b0c0617e410c8217060a08dc3b78dd902a6047c6ea407d8ea60f7c259855b1bb2351435c830500b608640e5885d0de6420415090ed061a10ec6e7400d9b7a36746d585c5001642346e886470c8a0a04006843f08ba007427a8188807701f4165804903be)) (q (ReplayFast.packedGroup 6 0x20d47aa420b8e863fba0fec4b5058907ee3508328839b090c02c82ed09d9068e3b3917a833715ec7f4419984b23f0a0bdc25b1f85057e1208fc2823f14dc29e85211fd10426121825d1eaa30b47f940bf817e027e04f801c818b0da40628a97191a322c1aa87671f2e140c7cd40c585060d047b084bf1f2d02fe00b8001005a0d540a840018fae005c5e0800108fa066405f815f05ba047c38085730ca203142818e8f021239ca0afc0bf1782000423e8199268a3e5c1078e8a8213005c5038767146502fe23e80011782005c0168f0105ba02fc1b9815e817f00045e08f0105ba082c23e8199053a1cc4267817b0c52005c3eb80bf04a2424408482a8817f00b40fe86b10d5e0d3c7cd8e73017e0f1c56941999e020842000c20b0c520db4000819906d2511c3eb84cf06220c3caf5860b0c0e2fb410e832c833311f40168f010002078c1b6801704160da414d8311061e57ac303879d043a057c0a1c6290286194417e415fa2e61e0c7fe400186da2f0410586290fae0004328815f019a1aa41b484bd0b860e3c26791ab1fa206640cd8fdb0c160fea0afc651039a05140fd400186da2f041058629002e00b478080cd0002057c23e81a322e63ff20d1c36d17823c040668017041618a4000815f03be1f5c58981fb0346074c16a41fb95a20db20afc1df0fae52c43c186af1492129c0fd82b102be0b52107c0bf068221a2105c6230fe9043e0388237021e08263ac836c830b00b4ae3415f82be210c0c241718cd605c2103c5370f11081629b90c6801b00fc054800c8407005c034420185660e141e941f98cfe1a3438780c683bb012c22841db805a018a011c0bf12d1007e011801e83a31874328829100124c0c1c6838b2602121498490b3024d072e3af8250836f19ec34186ea835b44443a5406780ce53da0d1c3c92b7d06760bb803a83130a9c39e8e6682e71fecab341719c4a4af46fd40239022008a0b5c35f050d050e0a1865c805f00bc03d4157818229c20a9d5710fe9053e2e081a5092104f6013802b262a1e6c0b54137816602a41554127819a0844253835f29fd044e4318837271503a6060807481c7073c02f40dd86ae0d6403140c783be078c09440b980c6005c56986510666031c0898acc816f018c00b83992422018c00b8ad308f60e6405b94b91f85018e02f8062810b03a4a49802a80c71fd43748aa700c60ccc5f0952c80c72b5402f8a5b00c62b4ca5280e31569018e3748aa70c52021455a922f0f82058403881310172018c34586cf01ba198c31d8bab255e2b3206ec6cf0c521f04098922f00e2169c2ae88a71599018e0428ab50c521ba455387c102622b543e6805f14b61d841e687b508fe037449b902b23862a5c2f684c700c622fa06ec6290dd22a9c0428ab5245e1f041e689bf00c21d840a081310f362b544ae90411be6540c1a491ad13022b04949837e817318a43e0922f1616457c9ca83cd0ffa26fa042cad50f9a017c52d818d07b62fc409e8937272a194c56785bd0845017e4ae80850666049c56a814f158202e402f813707b6227c49b8df301ba02d409e91ad15a6141c3b0967717de2a8a06ec95d024e053c56a8ac10172017c09b83db02a629c454b961501a603720a9c629089104de02f812715aa053c56080b90c522ad43e08141245e11dc4ae836302de0e640d88063016a2b4c3cd839d0e7604dc7e2843103aa213444d405f829e2b04093805f0075053e0938ad5010a0ccc3748aa702a62b4c264814f1569054e38996f70075049e0428333002e2b4c0a98767225600ec87b90411232407c5de4085810a049c56a4085810a055c43d8ac0810b2ad43f4865102e202145f0957482e31fa46068aa682af1fa405c805f220e00ea093c9b502a5017e0b7805f024d053e3f4814e82a7005c0a8c0b515a5053e56a965b15821ba4553814f010b00ec56a965b15821f340a88084829f2b543e69447029d021656a8793152e428449b8153159e1ba45538c1114e21f346f9874503ea24ec48687252cb62b040cb8171010a194430e9063112e169c940858c810b410456a87cd0caa0cccb7b8a03010a2b4c343856d0b7a055a0b8cad5152e428449b8df30346578a0abd2310dca0c220a9cdf32bc61f3432a86310ade258c19981a50109054643d8ab515aa465c8b080d3159e0dd4533899c827b2ad440a86e9154e59dc2e08ad50f261f34b2d8ac1027a198c31e814f14b606340ac84a50922174c56789810a56115a0a7c62915aa25747b183a9103a0574b58900b008211fc54b80d308061624567413d8dd22a9c40a8be1066618a456a895d0cb204f452d815d2d62402c1a38a9701a60374538413d8b822b543e6818d0922174c4a140e38c521ba45538ad50f9a441c3e08333026226b202fc0e3066610e4031806915aa20540e38a5b00be596c55a405f8ef650ac62c814720c618742e2816f15aa05a43cd904d06e2155c2a4805f152e3a843928fc502ee38c2071cad50fa2038a093cad50fa210e4031812709362ad2093c03b0872018c6e68127251a2b4c0e38d3515ca296c19981690c3a24a4a1592b10aa61b9c32886f0824f1d848d6892f227e27ec20d40b5816a2b02084d44703a6563419640c78c4a1d9c309878f02b2195c320818d038e00ec05a89890b262a9ca23812714e2042404986590b7a599490d8acf018e) (q (ReplayFast.packedGroup 6 0x3e5c79980351fd200f40138321003d009e799800b05ba00d47f4803d02523e5c27f85fd29ee21ec24e801f819e17947aa84791c5e046c0e6401d801600c400f80390039007e35c86b5003d00760228e8b000e002c799801d1fe642ec7aa8fc3004e2174428936903de3c9c1da8fe914ea3bd2013cfc30016011406680b31d1600c40138e2f1e664e0440f83db07be3f7c7db8913025a04440bb817f007500760138e2f1e661a5c3ec8859115a01b436c8fff0a6e009c7178f330fb2213c229801d0016011406680b31d1600c40038dbd0cb204442df808128c20ee4b5d811f00aa3d5433c9375060611347ef4081805a017a036c0271c5e3ccc3ec8857105e002c02280cd0166001c0408f552d761bb4368806c81033a2c08886d11075011601880271c5e001c0058f33007201fc160884f1eda10647aa90bb05f6019c7f9804500db3f0c00e8e2f0b7a3d8c0bb802d16b1011629e931b1fd100e604f836880633ccc0138e2f0062001c00582df062a0c3c7aa80cd271202a442e885100fe027401ac04b019d009e04f800b00ba001c0138ff304e63c1403e8672804f002c04f8fff004e0da4187856b0199009e799869700163f0c013809f00ba001c0f6884f08a6436401a836b04ce3d5420c881f1eda3f7c16083b903723a2c10e80b300ba36f40208029024a04b47db83df06f210e432c80d8806b0c541878f5508323db2003c00b1e663f0c003824d04aa08ec019cf97003f3fcc85d8f54800f002c00f8e2f1f86009c02e8f33006a3bd43618039000e328c019946503e23ff434e8fe90ab24d4c02292030bb200a402bc15b030500ce00f8e2f001609ac7aa80b31e663bd47f7871b109e2154229884b103e3f7c19284812956541c019800d044d00ce0d881bb1dea04bc225802d034e14c40ea8e8b02420b047cb40079e6600d477a8039003e38bc38d8f1b0252027c0038273109e0db401940359f86002c00f8e2f00ba3ccc02080571fe601b442780350252027c139809906da15642f44035803e38bc020800b004e017413580291eaa04940968fb707be02047cb821310ba00d4840837c8103027c187867280db015c7f9801f1c5e002c7e18fef1e66114c003826b1eaa207c7ef83250e863e5c04f8672800f421c229800b1eda04a404f90bb04e63d541b6800680af1cfc7f740359e6607b40f880350ad63a2a013c05d1e660e6409c83b5004e3bd4020812d0052003406640339f863ccc0f791b703d63fa47f98f27076a1564081401f9fde002c79980710062082c7cb801f194642ec7aa8fc30fbe179c34e869b1fd23ff401981eb073204e41da90791de900ce02c8f330062020c42b401f84163e5c7f7800b0e36328c00f80b3061e13f42d080331d1604547e180711ec60672019cfef04163e5c651801f00160c3c85d8f5500b23ccc11e803126363fa434e853b1f8605dc04088291056114c428881f03e23f7c1cc849f0271007e799800b21763d5411e80311eda092c17c938910c620bc02c80810b7601ea005c0331f2e082c76180331f2e01b471781071e66093c0188057001604a4056801f02de01ec415885100fe077404ecfe91f861a740f883b505923bd200fcec300663e5c0368e2f020e007a03fc7d903de3fcc4d48fe880db00cc7cb820b001600fc0198129015a3e5c7618f3300da3d5402d82390c2a2174428807f03de2f7c7f4407f80660552036c00b00661c6c31c82308067002c7618f33006638bc01f806d05823db4256886b20da41a404e8fef00fe3d5431c94811fe615547e186971fd2095401e9016813b00cc717800b00da0b047b68ec3095a1cfc7f9827310d641a4836803f1e6636f47ff809d0d824ecca40919302c2157c2ac8bab1fd20a1c79381f2813b3b0c7aa807f8fc24df2036cbc1001500ce0058ec31e662f041608f6d014e0bfc256886b10de41b441b87d91fe6090c0f78fe913523fbc2c380e0803f06747e1400b9d863ccc74582dd019a01b4005801f1c5e027c07e80332bde3d5418288688067015c07e80a305be0c341858fdf02263d5200fc2dd00160334799855d04e616a404e81c129fa06dc04f8f5502de1ea425b836b00b60c1435c8291061a2e1c7ef83971f6e0f8c10c886111323f0c09c823b0865002e7998ff31142002c7f48ff31e661a5c7458035019a0b7403f8e2f01fa015c29e961f080e00cc414839908a6007c9be8f5506160da203fc0cd05ba01fc133830b013e0daa03fc00b1fd2142c7998ff30d2e3a2c01a80a3019a0b740eb871b1eaa016c9be91bf10ba0e64428881b236e049400f8fc31e4e0ed409c8ef5262a41d402095511ffe0da414d813d1029002e7998ff30d2e3a2c01a80a305ba3f0c12a82291c5e03f402b800b02ea3bd4131807f0a6e08d42918ffc84c73ccc7e182551d1600d40eb88291056205c428812526e20e648358f2682eb095401a83b502ea109c9b842359fe63f0c12a85991116215a114cfc31e6601142aa94811eaa46fc1da8f270207148c77a406d8e363c6c0368e2f1d863a2c7f78103014616a411a8f5480db3b0c7f78e8b0206028c39f8ff300da3a2c0cd8fee80db3fbc35182431d8636f41148f5504d20c2c036425d80ae0c040d996c711f1090e1298fc2846b1f841144113847a044c9c4422980b60c147214227834e3a2a10ec1a71de9085e3b58ff2841f) (ReplayFast.packedGroup 6 0xd8c4e740458e82321c3a08acd00b22f4c0228cdd2d62273a022c741159a01645e980451996134c80389ce808b1d042378dcb00b22f4c3a0846f031e596c4fa8cf708c6011202dc74100b22f4c50686292d6211041b184d519ba556caac88a280b31d040e4898080ab1d044e840498c8e05ca022c741084900e63a0802d14e2073c3a0802d161201243a080450c5200b4538803906d62f2402a81c91cea14ac5bd911b0d2100e63a0802d008a18a401c8c2500b22dec0ae80f11e8501663a0802d134d01163a0802d0b7a309401cc045007101563a08039005a3094391815714e21fa45fe836b17921cec06d8e7b25f23ada024c741005a00e4584804918521d040168c230fd21f343748c0b17c2174c61340498e821ea4377802d1846185caad803900923fe423d9597181645b4613865109a901263a087a900721fa440a40458e821f34016856f0b56265431888c7124a309c2c0814f2bc500f62da839509aa144c9a5848680731d040168c2b14e207240e78b7b161244ac4d28741165500d6a608fd50d4e194415280ae8067196432d88970c9a02ba018c7410fe900be0cb84cd08b5009e2658dbe803b27ac503400d82c60c649724007805a286a001c007013e000c00b81da8007027c00380031ff6009c7ef8fff102a1fdc3fd801d15a60034399809f000e017c4c38fdf1b7a06cc3fa8ec30c5202d403280010031003604f800700be261c7ff80031ff636f443484a1156a06cc3fa8ec302c2003200ec01d004f027c00180271ff500a63a08814804f3bfc7ff401d9fbe13bc7e1400d8ff62a74314860c801726cc0314007800e3e5c005800d003a4d5c761401d800e042c7cb400d803a001c7cb80031ff63a2c10881011dde3b0a005c11b1c5d001e04f8007001638ba003c00702223a2a005c00b1d86001c0018ffb001a3bbc262826d019900360038e8b02323fba005c00701fe3a2a003c0031ff617747b680071eaa076419e800b06da08dc0068ec3021a041417b8e2f096e00fc13683691fe63f0c799831b0d6e1a5c7ef8845036613bc1f0885d10c222ac25484af050a10f422181e50742266447987910e9a44dc3f5400d8016000c7fd85db1fde04742b58e2e8017001c7aa800b1c5e003400ec5b91fdd00361658f3300063fec2ee8f6d001a3b0c00e802707822f7c7f487e10a95009e2ae85551fe615dc7f4401d9e6608dc47e86691f86213c79383b503de3bd47f485550a45003602e831d0b2e4bba005c0031ff604740828fef1d860c742cb92f8800f000c7fd898f1c5e027c00380a500160414761400b8d8e23c429f80cc800f000c7fd898f10ea38ba001c0071fde000c87e4007801a38bc0018f9702361d0400580071f8606840bb8a7100c600ec00b8931242202fc0fa400d813e001c001871b005e003402e8003003a084438d8f0504610036001801d000e3e5c0068f550fe208ba006cec31eda1bd400580070e361ae40069092803b001c01382c51d16000c7cb871b00523b0c080801d005f09c411840298006001c021871b00ba08c413893be804f001c001871b001b12e41184003800e003415f80031c5e09b40134003813e001c006907b1eaa016415f800b06da09bc7e18ff302ee00a416f830f061a104c7618fdf10c6041412e882f000601ea014c369057d00360068f6c803b002c477400d801a38bc0058007003a09bc1308fc30c1e3d540bb805905f20854431882f005204140888ec31d1602a48394029813e00bc4348e8b17820d7a00ec09f0016001c1b682cb1d160444477400d8016001c136809f001a3a2c0168156801708dc00e809f06da002c7618007057e3db417f800d1d1603fc434802900b63d54016831300be17dc7ef4029846e007404f800b1d86001c0068e8b01fe0db415f8f6d05fe21a4256886f106e028c06f81b31fbe00b40318017099e0542013c09f06d9007e10482ca803b3f0c003801d00923e5c00582370e3636f412d825904823fcc7178f5503fa1e549d986c128fe4e9419c862d02c215441fc860c803b3e5c11b800703be084400e8e2f1f86096c1208ff31eaa273425c80610f2a4ecc360822b274a0584502827a803b06647cb400b846e001c0058e2f003a007c7cb81090421007e0058e2f003e42ec107401f80161d6a00ec1991f2e26f408782ca801708dc003805d00860264005800d1f2e05ec7f9855d000e08dc005800d1f2e05ec7f98007008652dc02e80990c5a154488d400d813e0db4165400b846e001c6de801d001a3a2c003800b046e3fbc021805d01321dac7f985590335007611b8043296e017404c862d1b7a3e5c108802902b600740af8f54803b0c8437c400b846e001c021805d013215747f9800b02f63e5a005c237000e36f4005800d862a174411193a88017001c11b805d008602642ae8216800f3ccc0058007001a08dc00e8e2f00ba007c16e80cd013e0c3c1b5401f846e3c144508ff2803b095c127823d0065003600e82dd02523e5c063800b004e007c7aa8067006200343278e2f008e11e408d8edd007500c603392e501a25b848da401f803e00d40188e2e806b007416e8f97000e3ccc17790bf00fd00c600e800b05ba04dc96a4027803e007416e8129000e002c799871b06420c947aa8fdf004e217442881ef1fd226a411840279f2e1ae41748fc2803f002c00e82dd0252)))) (q (q (ReplayFast.packedGroup 6 0x36246da81e70e86370a070c1c7017d034e08b8000817302e40698e1704a63c42069c259049a37f205cce211e46093c7c1403b82ba00ea05bc83f1ea502d612d82491e89018e7e08f83048a3d2a02fd063287d00ee0b18434804f0724000400b801637ac2bc8e9a8017009c736907b0016398a013c0271d120a043aa87571c9d009e16582cd1d35002e7408247007100262958044800300b4031805f0272005c00380b707b602e4084847b038e1da401d80b50002132c013800b001204dc1b7838d0da61084aaf890112320ccc44283c50909009e05b802d00c6005c00380b9021202d4aa890e30ed211ec013813702aa1b4c0bd8f9521863e6a013c02d00c602e41c88017000e017c09c8109038e00ec05a8001016e132c00c81610ed211ec3d1815f2156009c07981430f063b1c0d98fe2817300b405c80b7005a018c00b8007225e02d205bc02d016e02e602f8030816f18a401680b7021204f40318017000e017c09c815f016a02e400087d7288e198410981a9042a00e4ac681d307e200ac23f84cf0ffe0a5c07082d506de034c46d90f908520cca069c78f02b203ec44680f707d6034c06b830505ee03d49c882111ef254a47bb4215805a084c0d48063027a005c00380b5016e042402f8139017213543c7815f0da6105caa2801d122e30dc0a2868f111a1df4b078aad01c1084e01680b70212018c00b8007027a017c09c80b909aa084c09b841725b25512109c02d016e042409e8063002e001c31480b5288e1f5c000805f027202e426a878f02b2057cac681d307e200ac23f84cf052e038416a836f0fce249449680fb111a243407b83eb01ae0c14175874904231b3c36896110089083e014932284171894022417b868a05ea104c02d023907de016812c83e7281c00381f70ece1e340f941fd9dba570c0a0802a83ef073c08841f38a2a491a062c7410189002e3a0800a83e31d0436540018e8200020c2c741030907be3a0846a83db1d045e440dd8e8203720f5c7410f0d02de3a080b6816b1d0405a40b98e8202e202fc74100bd018e3a08062809b1d0402641e58e8210420eec7410d65076e3a086e283b31d049b941d78e82107a0eac74103ed07363a08b1a83871d0459d41c18e8225620dfc741137506ee3a0880283731d0449f41b78e8225920d8c74112a9069e3a0854283431d041ff40d78e82035a0cec7410be105963a0816483371d0433141998e82122a0c9c74122e506263a0961482f71d04b2741778e8254aa0bac7411ee505ce3a08fba82df1d04508415f8e8225720adc74113a5055e3a0899682ab1d041b541538e8225ea0a8c74119a5053e3a089f0827b1d0455a41398e82296a09bc74114e104be3a08cb0825b1d0467d41258e823222090c74116b5047e3a08c24823b1d045ea41198e82333208ac74116b9044e3a08b4082231d045b0410f8e82330a086c7411699042e3a089fc82131d0455341078e823282082c7411671040e3a08a1e82031d0427040fd8e8231ea071c741191503863a08a9681bf1d0459440db8e822eea06cc74117ad03463a08bc6819f1d045d040c78e822f6a05fc741175d02ce3a08af6815b1d0427140a78e82136a052c74109bd028e3a08cb6813f1d04647409d8e823392041c5ff0cc902063e6892723d501fe159904c80f71d040168cde80db1e8c0b4918880d7024c0224007805a1d040038ad280cf1d040d88152800f1d040e48bd9039e2d7c03380070e8244ac59b40078e82019c6808b370e82001c6468067035607245ec887b00d63342033c74103922f640e789a516bd001e3a0800700da00b40338ad300f62f6401e81cf09d62d7c04783c31db901ee3a0802d1af5019e3a08067166d01b63a0806d005a019c0c980070e823404b2d8cd106c62d7c0e7806280db1d040168d7c80cf1d040168ad303922f643a0802d099a19c40334049802e565c503403d808a005c0248a07083a00f2024c03d08de005c024865102ba51c4a75814515c2000a024d3230c3a01243a0803d08de1f3c0168017008a017c0e7874116be2d041db86170da21e3c09895b311b901260b484d70091019e2f1805e80930124b5c405d83ea09fa024c1c3009206fa01ec74100ba262400b8193005a25243a080450c2e005c2dd86d100ce337c2318c7b23220d2c66180c12b2e1e3c503914f0ca2103401e8ca680cf1d0402286d10b76057431489fd0c2e005c4138c7b09b22f3427591a12c161904323864d02e651c4405846119c21e2c3d689eb123e04c446191531db9017601687412256005c02f85e30e8201144c2805d05be2dc438d805f22565a1426880670cfa16ec36888270e9e2d6c485872f11ea21ec9748b410a7e2fe4aa040678e82038a02ec74100be44acb4280010522073c594405b877a00440c44045805a011202cc7bd1b2901561008250808b1d044c0874100aa33dc0e48bd3008a03043a0807900d6337443d8cca80ab1d040e48bd3139e1d0400b86f7008a0b7c8c8912b1996337424a818f12de33cc40e8145195e1da488440458e82321c566804500aa273c3a0801719ee0174665805917a65ac4b2d8cdc80ab1d0402e8ccb00ce01645e986f7102a015426c8ba500b5019e3a0872700b22f4c5068caf181a005c26c83910dee162c3b4859319ba28841d08cf316b21944106405d8e8201645e98acd141a) (ReplayFast.packedGroup 6 0x2d1c02280930c521f04883922f0262050403880b50f3655ec02f8843075902d60039437140d024e5a38045012604c405a800101d202ba05acb47007a06543208063003205a4a2c861d008a000480a8621000e1c14368802901823a72049cb47007a01140cb800100c600b40bb85d301263164057c1cf0f41018e00c8063015e02d400086e903e102d60b4802d002e1e8c01e8007292218945038175029a1e0c03681bb1aa502be016809700c602ae052812080c7006443d82df23220594034401d8b5615bc3e68491132a06944e14019803200c4055801d00c6006400081c9005a00040038a070c261e3c0ce81a10b72266c1049207123256443d680ad842200e2055c01900c6009c00b81c1214224ec486872505be00b400081a71e11026e00b81c111be1f7200ec01d003200c200ec01d0ca2018c01680a7000e026ca158395009a001c02286170f1e1b443b087ad123237ccad340a7805a005c5f0806908f6013204dc001003a144c02285b90da2020491588cb125645e2041c1c904110206328802d09aa1da4026401d8102006416f8083014e1f5c00081c90039020e040801900c60b7c041819909421f5c00ec61d0ca200040d0801d133616e410485bd1d2e1aa49aa818b0e1d020e00c82df010619440169391006203e406b81451d7a06a4753408381021874328801905be00b49c880f901ae04d472481ab1d790206328801900c60b7c01680ad01024e440d8873b01f2035c7654081894612840e040198002073c0008019010200f400b8a0701061944016899b27220482041c0190102005c503803d00020574895808302ca0f0c80640838ca255c40a284650729020600c80010696018c16f808303120204049c20f140d020e01680928033006400380170002018c0168083012718cc0884083802e00041a5806305be0624040cc4d005a040c0ed805f133604b200cc7670032469c02240198ece1ea4000806305be0064014808313360202041c6250b7a551c93e863b0106024a040c02d0362020200cc0630b2600041a582df012e00640ae912b12de075c03d967b090616f44e2815525e9006604b876700c6164c309878f0f52173416f802d0242054c0f58019021a070c24a91ad018a2aa4795892f06de079489f848e803300041a5806305be065c31184d10f7e5a143eb8b1100320e1c1c4829905b600e40aa81e522c5025e4cd8000810307dc3c9808081270eacaed918880c7024c01680010136001c04b85b9014a044c0318045007a1b440a881730369018e314815d000203042de852b00c63d0c014911b2256073474340a5839e000204bc001005a025a04dc001012600b400b86e9020e026c0e781128137005c000814f05be22040c496770282100c04bc99b0231024e013811680cb181460340638c4a089202fc15d2cee40bc82880410805016610d835f03ea001419784730401011e2de8044800b0a540024035a15e04a2019c063016a02dc7ca402f8c5a0112009c2b306c2072a002c05902521bf405d868905a6125c002802f072e004c00e8033008e5b840a5919f2a3100ce09483d12bce0e940f7401d8c3a0192009c4970d121bf401783970d1a000400b845f007a4d5cb708aa30c4a3b7401a83d5002607c2002c2d3092e02ec00283350672193c169861b00610016169812900b2026c05d800505a61a0457c805926ae0cdc11993b3007e11fc24b8689000219e40198397099e007401882d302521bf4313806526ae000405d8093012e0f340c1860900bd025e000812905a61bf43138065017607a4303805faca200b40e481be803b001c01493231f0a404c0a5816d02fa281c34981d8800b0b4c24b81290d12000402c809b00660e5c267800500524c8c01480071e0204dc05583e51f0a1b3c0988173003a07240ce4005806604a416980590136125c78086fd0c4e0194002805f079a05fc018405f8c3e0f64898902f02950016313809705a604a437e8065092e1a3478080010176187c1ec96e10296061c2fd83312ca2196402f8004812f1ef409b403382520b4c02c809b15f21bf43468033002e029416a804707a100ce09482d300b2026c57c868d0d121bf401980a500520b549918047292a0f5a019c12905a6133c04b93230066418a04bc6890252016404b409b892e1a2400086fd0726026c24b80310c520194af393270749026e01681c9017d019632880ae800b00143b8811b1d69017e56b862500bd016634486810cf21a341fe80bb05a6019401f93b726ae0cdc19c821b07ee0fb41fc8039027a131c04d805901ea06b406e8a5c81eb1a2434086790d1a0ff403280bb276e0b4c9ab833704360ce41fb83ed07f204f426380590072000406e85b902723e9412a8f1280b31a04169803f013600e433c86390dd61544306868d025203d40b280dd00b20f4a09ec1290157001c01c80bb0d020b8c01486d31e763e3c1268fa880cb1a0409b953500ca04f4143406581760b4c03283d307b25b8433b4065aa6a00e405c813702521bf405d86810cf20b4c0b282a3098e00bc32380ab066a115419c83f307ea1bac171862b2d22019209ec13700721ef461e41399f123e3439f8f8680ab1b040f082d305ba1c0434f8054826f09fc01c817104be252c3428e00824b1afc35d85a2822f00b406d4109805a049207dc767140d03de2b3804481eb)) (q (ReplayFast.packedGroup 6 0x1954030803d01bd013e01480170e4e132401b816929c6018400c802d00b2037c04f8655007b247401e403b80521c9c0b494e300c20064016803b00b2025c000403d80be038a01dc02902d205542698b77032217449c6402980c205a4003803d000200ec027872709ca139c01c80370da60d6402d80291f3a37347198ff900e601dc041820b09764ac4503816b2dd5016e00380390da600040b487a308c6019404580d700da082c02d408b831e36dc716807313ea0242036c09d05c6000a032c03906b2001c3698f951b12385c06b80730416024430685b3015e3e4a027c03d00760004003806102d2013c03280292af21e8c01c835d0da60d641058f951b1201b2032c03d00760004032810f1f3900ee23e846f0075019601e84d3000201840b4945511f6086c2059095006e1e7cb43808b08de3e741aa81f509ba001412881fb0d461a7c2c7942b2b4a0b72027c03d009e1c9c1af404f807a00040038061007209dc1ae86d309ce082c01b846f009e00a402d80bb016a16e47f6405b8f46134c0b4860d18e656d4032404f80023fe405685b91fe100f60038061005a006406f803d01c634d443d8036807b194430e85c50032018c0038169041e1e8c42484d7006e11bc07e803d20ee50ac336804f027e2854110829f00b600ac0fa80b10152225c066403d909200dc0b487a30aae135c30e85c5007a1944030802d0032037c03187610efa46b449588f524aa00e4855840b240a14d4152838300a6480401581952365025e0e780de80c305a4314800110f600dc0c1813107cd00be0ae808d005e0184ae181810282032455180d280c30574046802f011e0224020c057005500ee273803680670294048401facb600da005c0810016005c03481852d62025a005c097010205bc7b180931102010401d80890c5e02040b78141012e5ac47b180932a32110401b80990a0e191c08f846f00c2210c3dd86d5006608fc760801f01fe002a04bc1c90239024e31380eb01ca3d8c44080570efd020600c810880f7006401240578276015a036c0b50c1900de01b800080a74bcc0a3903d00a2030c0294037839e026c04b8081002e001c08180370ece184c0368629000200640e480fb0126118c275815d021601ec2d3856f0a82030404795652559040e04d8097010201b400086510032072407d8093041a13aa04bc09b021a001c04b80a7006d025e46f8001012e271c03d4097813618a40008047001255c431d863d0206167438d809723d61d1c49d86cf121a01143a6806b021f0d6401c4097813618a43c587930c1a058404b410d81361fa400087a900524e5499180370ece469c4e3804700f5042eab884d91749040e2dc800082031b3c36886d30072086c1af806b04f903f60998002806f00b401b40fb805a03f207cc0090b4503d6022943d018903a630981a280631e6c01840e7ab5e08b206ec35b03d9007e136801e813314dc04c40d78a6e1bba022c569008903462b08044818b158c02240c38a32011205dc54f008902de28d8044816b154402240af8a9a0112056c55d008902260448044811f023c02240ab8a5e011204ec52d0089026e016810c812f00b40874093805a0342048c02d0241020e0168110810300b404e406d805a042a031c02d02b5017e3e78488806305a41f740198062020c0038063003201b421c82df00be020408080a70f36058401681d508de36c4b488045004e026a041c06d08de1ea4040806d08720b7c02f8101005a07540148fe48103017c04b8081004e0822040c0810063017c0184081802e001c036846f00321e8c0b0862900f2020c04880450c2e024c6dc94030a4e02048d6892f118a00042dd854500e217ea040c007010203ea049c0190f46058431480830122005c003806d08de024ca87869f0005024e016863b0b8a1ec438f8dc709aa05d2048c52b0b7a243c8c440838c5200640b08017000e01b423787a30106024429585bd292246242468a070e3e1d9c6e3409180da00643d1846f002e0584041872f2a52000a041c017000e01e43148db9231255b45b3804480f31b4c056406d8002017c016806d03920342036c06d00020724000805f00320b7c01681a7017e11ec03480172aa2001c38d872928ad01b6031800100be00b40e4803101a2006402f802d05be069c000912f038201b43e6872508fe21cc3f7406d8702420c8899115213617ac31b85a480c7000402f80970105017e04b801900be018c43d807a80c7025c016805f0156006404b805f00020b7c8c8807903ed017e00c809100be018c2e2861d007a05a4a2c8651112e01b400380292a8e0114382817880db194405a8620807b01b401e40918122005c000801900c602d4022802d099205dc02f80930ba602ba05ac1690f36005c31385bd231218ec0cd40918032018c02f809302d20b7c04880b500021c9c01480b7008a18946ff953f2a8e3e6493e875d263631c429c40b582d21e8c061803d0c4a14ac6ff953f00da31cc35185c905864802048c05f00c6006405a8703012605a416f86c301221e8c01e84d70cda189429581c50f2a31cc073905505ea1b12048c001005202dc0228f9924fa100c70483090122429205bc007005a1b440f940b58032018c02f80932d3e01044eb92050052143a049c1690c5211dc3e09107037a0504201957b0d91017e03180190c8e) (q (ReplayFast.packedGroup 6 0x5941488013002a007400d8021003e028c01180070bea4fcca1580c9024d001e00386bc8047002430e8651002a032a003c7610eee001c368916c803b0024328861d000a4bfc0a4820727e5005602892f30199004e0028009005a0034026801102ca0414328861d112e065c07040118012194430e80050406000ca5c889720ee04ac982400d80160024328861d000a0032007c00b0012194430e800500f6003623d8003040652e43549077040a50aa005c009008e418a004c00b005a00140068165001e1c642e080a3003a04bc0088009014a0412004c005005a028c3e6871900320094b5881dd0ba6189c00c8005004a1c9c148802d0012004c0838161098e1e6c639860d0c8e116a009c009008e06343e6879302b212945ee80668023001401680070326184c886916d00f206ea007c019000a002c0128727005a00340b282912d0a009c05f400d805a001438c8019004a01a41018003000e064c3c18613234e03a44a387e70416144c082892f125644fc47a85d50262003408391590f1e00e43d6806b0d9e450407b400d800e00141c88727235654dc08094211fed002e002847b0406001c503913310fa24acad340058e4e00bc000800b03f2004c105800d003200b40e48057019e003c008803903ea56340e9800500560a4c01a40118026082c006802d000207240178019019e015c00581f906b200dc08e80470012197c73a863d0c36059a007c013041600340168001039200bc005800f00720d6401b811d008e002432f8e75008a18f49ab859e801f01ac02e400b802200bc007833d0002003401680170016009c53080c68023001c00780310a2600a4000800d005a030401380d9023a067430985ad2495003e0098047006200a40528001001a0e6400c802d2116005406780df02aa03042dc823700d6008c2db800f0022012c05080f31c96396c06a89d8802b00c4014908b00260024023820b0076008c0228015009602dc01e859f01f204942b88733085e094477680cc807b0c748c0403ba1160ddc01d935700f900ee00480470416238c2cf4031867a003400c802d004e033c1af80390062047401bc56f000216e4060800d14c24bb40e088c9002e2424a6c800680630cf4009820b008e002406280d100e21b3c00085b901821d444848911119220e49769475024500be0528001001a00b40174029814a0004006802d0ca200a41ca802e80530294000800d005a00a4017c1c9016500a6289833d00022f84003802f06be00e436980c10b7200a2017c001001a006401681c9019d00a6a298582802700040e480130ca218740528001001a006401680cf0166055c5f083950d1e051461b80070a2620cc3b08617005e00e42dd85472696230c495891f235a1b5c014402f83ea0d7c0028251043e403c2fa4013801a02940168027016603640ab8019019e00c401c81f506be00140178007002e016406380db00761b8416c86dd00261dcc01b880107a500ee0ab803b028204ec098835f03ea09fc043802b0526103c05e807480770d7c0fa80050b1e1dcc1cf82d901dd00c6000802d001a009c06c86110062244446285150a8d00c600083590daa16ec3a8402f805a0034013959701b100a601b800d003200b406784e7022d008e105800901e9007e26780e6801b00040068f011782008a006c01f001a00a401681cf005e044a00fc031003e082c0068017140e19440298019005a073c06f815309d500c6016800d039e03040148113006200bc016801901be005c2348007038606ba018c029005a00340e781130032037c2e081a9033e00bc2318469024227d401b402f805a00640e780df0106596c4e3803722c2024200fc00d005200b42dd801f0ec200bc01d8031039e044c0418115018214543c986110a8202448b08037037206dc0c787d10afe24dc8aa8bf5026206a45428444806300bc014801708d2001c50380370da200c2017c01f0ec250ac328861d135e051c2fa86b10cf600340148019005a073c83180df0c6a45849a1401f801a00a400c802d039e037c089802f022a418c31a846322c2007c041402f805a00640e780df0a822fcc09088db08c6458471e802e80631d9c2e68617005a11bc3e7804902e62372017c1b701050036016800d003203042dc815d005e02042b792ed118e23348a8892d013e47cc8958036805f0064006806302ba18a44e2802f2b1a074c020402f82ba2714016800d0032030401c815501ba00f402386d500ee00bc01880e3014e035a01ec00d01ba05540ae89c50032018c3148f431cea03b49ab81fc805f565c03a9675000d00360068507272a401c078831903f218d4017400d82ba0234006867f002a077c0f1868d01921c3c066400d82ba0234314803d005e0034007808f03f90036006815d011a0e840158aa306260224055806e807b18a4220803906b2057404686d500ee00f4440902f2cee024c1a181412a323d0c01586470c9618d442180850f760c6c018403d8c52110401c80770daa0d640ae808d01ae00c400680950c82192cab8863501e2582c18d808502822072018cf951c3606ac96a8e7680530004018802902d2538c3cd862700c200ec26996d706ca4e345bb8191008600fc2e8805500fe1c9c002403b803200b404b4031805a00a400b801902d2538c393803b099200dc237804f007202e40ff8031013e) (ReplayFast.packedGroup 2 0x1200140168007001a002c026847b00063bb42428131076e0002006c005005a005c05380330dd218c4051400b800e00243938005003200b4008847b02ca009409781d10c62133c0ed4007801e002c00486510c3a1c9c002802d001a013408286190022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36260 : (runProg 6 (evenMask 217) (s36260,get4 s36260 0) p36260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h38 h56 h62 h64 h72 h78 h92 h94 h102 h112 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s36260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3255,(R (R Z7795 u64 64) u94 94),(R u1 Z3 1)⟩,⟨Z927,Z4516,Z927,Z927⟩,⟨(R Z1410 u92 92),Z5333,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2232 107),Z6788,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z165,Z3559,Z165,Z165⟩,⟨Z1042,(R Z4801 u72 72),Z1042,Z1042⟩,⟨Z1573,Z5536,Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R Z6996 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨Z1165,Z4938,Z1165,Z1165⟩,⟨(R (R Z1673 u92 92) u94 94),Z5787,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2714 113),(R Z7401 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4096,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1281,Z5202,Z1281,Z1281⟩,⟨(R (R (R u38 Z1967 38) u46 46) u54 54),Z6442,(R (R (R u38 Z1967 38) u46 46) u54 54),(R (R (R u38 Z1967 38) u46 46) u54 54)⟩,⟨(R Z2994 u126 126),(R Z7634 u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z4588,Z970,Z970⟩,⟨Z1428,Z5372,Z1428,Z1428⟩,⟨(R u107 Z2271 107),(R (R Z6839 u92 92) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z194,Z3593,Z194,Z194⟩,⟨Z1090,(R Z4825 u72 72),Z1090,Z1090⟩,⟨Z1589,Z5588,Z1589,Z1589⟩,⟨(R u113 Z2550 113),(R (R Z7033 u54 54) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3866,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1186,Z4965,Z1186,Z1186⟩,⟨(R Z1780 u102 102),Z6046,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u56 Z2793 56),(R Z7443 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z4232,(R u16 (R u14 Z673 14) 16),(R u16 (R u14 Z673 14) 16)⟩,⟨Z1311,Z5225,Z1311,Z1311⟩,⟨(R Z2046 u111 111),Z6526,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3042 107),Z7664,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,(R Z4740 u72 72),Z994,Z994⟩,⟨Z1477,Z5440,Z1477,Z1477⟩,⟨(R u109 Z2317 109),(R Z6873 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3654,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1124,(R Z4849 u72 72),Z1124,Z1124⟩,⟨Z1606,Z5651,Z1606,Z1606⟩,⟨(R u113 Z2605 113),(R Z7140 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z499,(R Z3974 u72 72),Z499,Z499⟩,⟨(R u56 Z1205 56),Z4992,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1859,(R Z6130 u92 92),Z1859,Z1859⟩,⟨(R u56 Z2847 56),(R Z7492 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4326,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1327,Z5252,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6589 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3100 u92 92),(R (R Z7736 u92 92) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z4778 u72 72),Z1016,Z1016⟩,⟨Z1520,Z5509,Z1520,Z1520⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R Z6950 u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z323,Z3712,Z323,Z323⟩,⟨Z1149,(R Z4886 u72 72),Z1149,Z1149⟩,⟨Z1622,Z5711,Z1622,Z1622⟩,⟨Z2669,(R Z7234 u54 54),Z2669,Z2669⟩⟩,⟨⟨(R u107 Z548 107),(R Z4012 u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1229,Z5020,Z1229,Z1229⟩,⟨Z1884,(R Z6362 u92 92),Z1884,Z1884⟩,⟨Z2946,(R Z7569 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1365,Z5302,Z1365,Z1365⟩,⟨Z2203,Z6713,Z2203,Z2203⟩,⟨(R (R u62 (R Z3181 u46 46) 62) u64 64),(R Z7773 u94 94),(R (R u62 (R Z3181 u46 46) 62) u64 64),(R (R u62 (R Z3181 u46 46) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3262 u111 111),(R Z7828 u54 54),(R u1 Z9 1)⟩,⟨Z933,Z4544,Z933,Z933⟩,⟨Z1415,Z5341,Z1415,Z1415⟩,⟨(R u107 Z2239 107),(R Z6796 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z176,Z3569,Z176,Z176⟩,⟨Z1064,(R Z4806 u72 72),Z1064,Z1064⟩,⟨Z1577,Z5544,Z1577,Z1577⟩,⟨(R u113 Z2515 113),(R Z7004 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z360,Z3827,Z360,Z360⟩,⟨Z1174,Z4942,Z1174,Z1174⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5978,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2725 113),Z7412,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4120,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1287,Z5209,Z1287,Z1287⟩,⟨Z2017,(R Z6458 u94 94),Z2017,Z2017⟩,⟨(R Z2998 u126 126),(R Z7647 u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,Z4652,Z981,Z981⟩,⟨Z1432,Z5379,Z1432,Z1432⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z6847 u64 64) u92 92),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩⟩,⟨⟨(R u65 Z221 65),Z3609,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R Z4829 u72 72),Z1095,Z1095⟩,⟨Z1593,Z5599,Z1593,Z1593⟩,⟨(R u113 Z2554 113),(R Z7081 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1190,Z4969,Z1190,Z1190⟩,⟨(R u43 Z1789 43),(R Z6062 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2807,(R Z7450 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),Z4252,(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1315,Z5234,Z1315,Z1315⟩,⟨(R u38 Z2050 38),(R Z6550 u92 92),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z3052,(R Z7681 u64 64),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R Z4745 u72 72),Z998,Z998⟩,⟨Z1491,Z5453,Z1491,Z1491⟩,⟨(R u109 Z2325 109),Z6893,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3672,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1131,(R Z4856 u72 72),Z1131,Z1131⟩,⟨Z1610,Z5662,Z1610,Z1610⟩,⟨(R u113 Z2616 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z3986 u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1210 56),Z4999,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1866,Z6186,Z1866,Z1866⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R Z7512 u92 92),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),Z4334,(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6595 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3104 u92 92),(R (R (R Z7740 u64 64) u92 92) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,(R Z4785 u72 72),Z1022,Z1022⟩,⟨(R u62 Z1526 62),Z5518,(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u49 Z2491 49),Z6960,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z342,Z3719,Z342,Z342⟩,⟨Z1153,(R Z4902 u72 72),Z1153,Z1153⟩,⟨Z1626,Z5732,Z1626,Z1626⟩,⟨(R Z2676 u120 120),(R (R Z7248 u92 92) u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4028 u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5041,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1888,Z6382,Z1888,Z1888⟩,⟨(R u62 Z2959 62),(R (R Z7588 u92 92) u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z898,Z4432,Z898,Z898⟩,⟨Z1385,Z5315,Z1385,Z1385⟩,⟨(R u43 Z2211 43),Z6725,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3211,(R (R Z7778 u54 54) u94 94),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u112 Z3300 112),(R (R Z7850 u54 54) u64 64),(R u65 Z20 65)⟩,⟨Z957,Z4562,Z957,Z957⟩,⟨Z1419,Z5353,Z1419,Z1419⟩,⟨(R u43 Z2244 43),Z6803,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z183,Z3575,Z183,Z183⟩,⟨Z1070,(R Z4813 u72 72),Z1070,Z1070⟩,⟨Z1581,Z5553,Z1581,Z1581⟩,⟨(R u113 Z2519 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3831,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1178,Z4952,Z1178,Z1178⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5994 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7425 u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4206,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1302,Z5213,Z1302,Z1302⟩,⟨Z2026,Z6482,Z2026,Z2026⟩,⟨(R u43 Z3011 43),(R Z7652 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z985,Z4692,Z985,Z985⟩,⟨Z1436,Z5402,Z1436,Z1436⟩,⟨(R u45 Z2306 45),(R Z6853 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3615,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1100,(R Z4837 u72 72),Z1100,Z1100⟩,⟨Z1598,Z5610,Z1598,Z1598⟩,⟨(R u113 Z2558 113),(R Z7098 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1194,Z4976,Z1194,Z1194⟩,⟨(R u107 Z1827 107),Z6082,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2831,(R Z7456 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z724,Z4268,Z724,Z724⟩,⟨Z1319,Z5240,Z1319,Z1319⟩,⟨Z2056,(R Z6570 u94 94),Z2056,Z2056⟩,⟨(R Z3075 u64 64),(R (R Z7696 u64 64) u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z4769 u72 72),Z1002,Z1002⟩,⟨Z1509,Z5463,Z1509,Z1509⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z6913 u54 54),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3680,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1140,(R Z4862 u72 72),Z1140,Z1140⟩,⟨Z1614,Z5669,Z1614,Z1614⟩,⟨(R u56 Z2645 56),(R Z7193 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z3996 u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1215,Z5005,Z1215,Z1215⟩,⟨Z1873,(R Z6218 u54 54),Z1873,Z1873⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R Z7531 u94 94),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4378,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5267,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R Z2176 u46 46),(R Z6638 u54 54),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u45 Z3121 45),(R (R Z7755 u54 54) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z141,Z141⟩,⟨Z1031,(R Z4789 u72 72),Z1031,Z1031⟩,⟨(R u14 Z1531 14),Z5523,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u49 Z2497 49),(R Z6970 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z346,Z3738,Z346,Z346⟩,⟨Z1157,Z4924,Z1157,Z1157⟩,⟨(R u16 Z1633 16),Z5754,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2680 u120 120),(R (R Z7256 u64 64) u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4048 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1255,Z5193,Z1255,Z1255⟩,⟨(R u109 Z1930 109),(R Z6410 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2975,(R (R Z7604 u64 64) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z907,Z4474,Z907,Z907⟩,⟨Z1399,Z5321,Z1399,Z1399⟩,⟨(R u43 Z2216 43),Z6742,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3236 u64 64),(R (R Z7786 u64 64) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,Z4568,Z962,Z962⟩,⟨Z1423,Z5363,Z1423,Z1423⟩,⟨(R u43 Z2251 43),Z6823,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z190 u72 72),Z3585,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1077,(R Z4817 u72 72),Z1077,Z1077⟩,⟨Z1585,Z5574,Z1585,Z1585⟩,⟨(R u49 Z2530 49),(R Z7026 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3859,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1182,Z4956,Z1182,Z1182⟩,⟨Z1772,Z6018,Z1772,Z1772⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7433 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4215,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨Z2038,(R Z6498 u94 94),Z2038,Z2038⟩,⟨(R u107 Z3033 107),(R Z7657 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z4736 u72 72),Z990,Z990⟩,⟨Z1466,Z5431,Z1466,Z1466⟩,⟨(R (R u45 Z2312 45) u46 46),Z6869,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R Z4842 u72 72),Z1107,Z1107⟩,⟨Z1602,Z5624,Z1602,Z1602⟩,⟨(R u49 Z2588 49),(R (R Z7128 u92 92) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3883,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1198,Z4981,Z1198,Z1198⟩,⟨Z1847,Z6094,Z1847,Z1847⟩,⟨(R Z2836 u120 120),Z7480,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z764,Z4302,Z764,Z764⟩,⟨Z1323,Z5247,Z1323,Z1323⟩,⟨(R u56 (R u38 Z2065 38) 56),(R Z6582 u94 94),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨Z3080,(R Z7703 u94 94),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1006,(R Z4773 u72 72),Z1006,Z1006⟩,⟨(R Z1515 u94 94),Z5478,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u112 Z2475 112),(R Z6937 u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3686,Z309,Z309⟩,⟨(R Z1145 u94 94),(R Z4870 u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1618,Z5697,Z1618,Z1618⟩,⟨Z2652,(R Z7214 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u43 Z531 43),(R Z4006 u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u56 Z1220 56),Z5012,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2924 113),(R (R Z7538 u64 64) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5274,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2195,(R Z6690 u54 54),Z2195,Z2195⟩,⟨(R u109 Z3150 109),(R (R Z7767 u64 64) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z161,Z3547,Z161,Z161⟩,⟨Z1038,(R Z4796 u72 72),Z1038,Z1038⟩,⟨(R u14 Z1536 14),Z5531,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u113 Z2507 113),(R Z6978 u54 54),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3763,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1161,Z4931,Z1161,Z1161⟩,⟨(R u16 Z1642 16),Z5768,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2700 49),(R (R Z7264 u64 64) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z589,Z4080,Z589,Z589⟩,⟨Z1275,Z5197,Z1275,Z1275⟩,⟨(R u38 Z1950 38),Z6426,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2987,(R Z7627 u54 54),Z2987,Z2987⟩⟩,⟨⟨Z922,Z4492,Z922,Z922⟩,⟨Z1404,Z5328,Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z6781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3241,(R (R Z7790 u64 64) u94 94),Z3241,Z3241⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3258 u111 111),(R (R Z7796 u64 64) u94 94),(R u1 Z4 1)⟩,⟨Z930,Z4528,Z930,Z930⟩,⟨(R Z1411 u92 92),Z5337,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2233 107),Z6790,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z166,Z3561,Z166,Z166⟩,⟨Z1044,(R Z4802 u72 72),Z1044,Z1044⟩,⟨Z1574,Z5539,Z1574,Z1574⟩,⟨(R u113 Z2512 113),(R (R Z6997 u54 54) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3800,Z357,Z357⟩,⟨Z1166,Z4939,Z1166,Z1166⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5861,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2718 113),(R Z7402 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4100,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1283,Z5205,Z1283,Z1283⟩,⟨(R (R (R u38 Z1969 38) u46 46) u54 54),(R Z6446 u64 64),(R (R (R u38 Z1969 38) u46 46) u54 54),(R (R (R u38 Z1969 38) u46 46) u54 54)⟩,⟨(R Z2995 u126 126),(R (R Z7643 u92 92) u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z4600,Z971,Z971⟩,⟨Z1429,Z5373,Z1429,Z1429⟩,⟨(R u107 Z2272 107),(R Z6842 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,(R Z4826 u72 72),Z1091,Z1091⟩,⟨Z1590,Z5595,Z1590,Z1590⟩,⟨(R u113 Z2551 113),(R Z7035 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z376,Z3868,Z376,Z376⟩,⟨Z1187,Z4966,Z1187,Z1187⟩,⟨Z1781,Z6050,Z1781,Z1781⟩,⟨(R u56 Z2795 56),(R (R Z7444 u92 92) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u16 (R u14 Z674 14) 16),Z4244,(R u16 (R u14 Z674 14) 16),(R u16 (R u14 Z674 14) 16)⟩,⟨Z1312,Z5228,Z1312,Z1312⟩,⟨(R Z2047 u111 111),(R (R Z6534 u92 92) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 Z3044 107),(R Z7669 u54 54),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,(R Z4741 u72 72),Z995,Z995⟩,⟨Z1481,Z5442,Z1481,Z1481⟩,⟨(R u109 Z2322 109),Z6875,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u38 Z263 38),Z3656,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1125,(R Z4850 u72 72),Z1125,Z1125⟩,⟨Z1607,Z5653,Z1607,Z1607⟩,⟨(R u113 Z2612 113),(R (R Z7141 u54 54) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z500,(R Z3976 u72 72),Z500,Z500⟩,⟨Z1207,Z4993,Z1207,Z1207⟩,⟨Z1860,(R Z6134 u94 94),Z1860,Z1860⟩,⟨(R u56 Z2850 56),(R Z7502 u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4328,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1329,Z5255,Z1329,Z1329⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6590 u94 94),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z3101 u92 92),(R (R (R Z7737 u54 54) u92 92) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,(R Z4781 u72 72),Z1018,Z1018⟩,⟨(R u14 Z1522 14),Z5510,(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z6954,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z326,Z3713,Z326,Z326⟩,⟨Z1150,(R Z4888 u72 72),Z1150,Z1150⟩,⟨Z1623,Z5714,Z1623,Z1623⟩,⟨Z2670,(R Z7238 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z551 107),(R Z4016 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1232,Z5023,Z1232,Z1232⟩,⟨Z1885,(R Z6366 u94 94),Z1885,Z1885⟩,⟨Z2950,(R Z7574 u54 54),Z2950,Z2950⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1371,Z5311,Z1371,Z1371⟩,⟨Z2204,Z6714,Z2204,Z2204⟩,⟨(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64),(R Z7774 u94 94),(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3263 u111 111),(R Z7844 u54 54),(R u1 Z12 1)⟩,⟨Z934,Z4552,Z934,Z934⟩,⟨Z1416,Z5342,Z1416,Z1416⟩,⟨(R u107 Z2240 107),(R Z6797 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z177,Z3570,Z177,Z177⟩,⟨Z1065,(R Z4807 u72 72),Z1065,Z1065⟩,⟨Z1578,Z5545,Z1578,Z1578⟩,⟨(R u113 Z2516 113),(R (R Z7005 u54 54) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3828,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1175,Z4946,Z1175,Z1175⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5982,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2726 113),(R Z7414 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z618,Z4192,Z618,Z618⟩,⟨Z1292,Z5210,Z1292,Z1292⟩,⟨Z2018,Z6466,Z2018,Z2018⟩,⟨Z2999,(R (R Z7648 u54 54) u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,Z4664,Z982,Z982⟩,⟨Z1433,Z5381,Z1433,Z1433⟩,⟨(R u107 Z2276 107),(R Z6850 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3610,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R Z4831 u72 72),Z1096,Z1096⟩,⟨Z1594,Z5605,Z1594,Z1594⟩,⟨(R u113 Z2555 113),(R Z7086 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1191,Z4970,Z1191,Z1191⟩,⟨(R u107 Z1815 107),(R Z6066 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2827,(R Z7451 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4254,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1316,Z5235,Z1316,Z1316⟩,⟨(R u56 (R u38 Z2052 38) 56),(R (R Z6554 u54 54) u92 92),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨Z3067,(R Z7683 u54 54),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3472,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z4748 u72 72),Z999,Z999⟩,⟨Z1503,Z5455,Z1503,Z1503⟩,⟨(R u109 Z2326 109),Z6895,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3674,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1133,(R Z4858 u72 72),Z1133,Z1133⟩,⟨Z1611,Z5663,Z1611,Z1611⟩,⟨(R u113 Z2617 113),Z7149,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3988 u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1211 56),Z5001,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1867,(R Z6194 u92 92),Z1867,Z1867⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R Z7522 u92 92) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4336,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1342,Z5261,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6597 u64 64) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3105,(R (R Z7744 u54 54) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R Z4786 u72 72),Z1025,Z1025⟩,⟨(R u14 Z1527 14),Z5520,(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u49 Z2492 49),(R Z6962 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3722,Z343,Z343⟩,⟨Z1154,Z4921,Z1154,Z1154⟩,⟨(R u16 Z1628 16),Z5737,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2677 u120 120),(R Z7252 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4038 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5044,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1889,(R Z6386 u54 54),Z1889,Z1889⟩,⟨Z2962,(R Z7597 u94 94),Z2962,Z2962⟩⟩,⟨⟨Z904,Z4444,Z904,Z904⟩,⟨Z1386,Z5316,Z1386,Z1386⟩,⟨(R u43 Z2212 43),Z6726,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3232 u64 64),(R (R Z7781 u64 64) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u112 Z3309 112),(R (R Z7851 u54 54) u64 64),(R u65 Z21 65)⟩,⟨Z958,Z4563,Z958,Z958⟩,⟨Z1420,Z5357,Z1420,Z1420⟩,⟨(R u43 Z2245 43),Z6812,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z187,Z3579,Z187,Z187⟩,⟨Z1071,(R Z4814 u72 72),Z1071,Z1071⟩,⟨Z1582,Z5558,Z1582,Z1582⟩,⟨(R u113 Z2521 113),(R Z7018 u54 54),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z365,Z3833,Z365,Z365⟩,⟨Z1179,Z4953,Z1179,Z1179⟩,⟨Z1731,Z5998,Z1731,Z1731⟩,⟨(R (R Z2783 u102 102) u120 120),Z7428,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4208,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1304,Z5215,Z1304,Z1304⟩,⟨Z2028,Z6486,Z2028,Z2028⟩,⟨(R u43 Z3018 43),(R Z7654 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z4728,Z986,Z986⟩,⟨Z1437,Z5416,Z1437,Z1437⟩,⟨(R u45 Z2309 45),(R (R Z6855 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,(R Z4838 u72 72),Z1101,Z1101⟩,⟨Z1599,Z5611,Z1599,Z1599⟩,⟨Z2575,(R Z7109 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z471 14),Z3880,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1195,Z4978,Z1195,Z1195⟩,⟨(R u107 Z1828 107),(R Z6086 u54 54),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2833,(R (R Z7457 u54 54) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z732 16),Z4272,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1320,Z5241,Z1320,Z1320⟩,⟨(R u56 Z2059 56),(R Z6574 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3076,(R Z7697 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,⟨Z1003,(R Z4770 u72 72),Z1003,Z1003⟩,⟨Z1510,Z5464,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6933,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z300,Z3682,Z300,Z300⟩,⟨(R Z1142 u94 94),(R Z4865 u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1615,Z5671,Z1615,Z1615⟩,⟨(R u56 Z2646 56),Z7200,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z3998 u72 72),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u56 Z1216 56),Z5006,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1875,Z6226,Z1875,Z1875⟩,⟨(R u49 Z2902 49),(R Z7534 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4382,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5268,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R Z2177 u46 46),(R Z6658 u54 54),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u109 Z3143 109),(R (R Z7759 u54 54) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z158,Z3540,Z158,Z158⟩,⟨Z1034,(R Z4790 u72 72),Z1034,Z1034⟩,⟨(R u62 Z1532 62),Z5525,(R u62 Z1532 62),(R u62 Z1532 62)⟩,⟨(R u49 Z2499 49),(R Z6973 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3739,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1158,Z4925,Z1158,Z1158⟩,⟨Z1636,Z5755,Z1636,Z1636⟩,⟨Z2681,(R Z7257 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z577 16),Z4056,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1257,Z5194,Z1257,Z1257⟩,⟨(R u109 Z1931 109),(R Z6414 u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2976,(R Z7608 u54 54),Z2976,Z2976⟩⟩,⟨⟨Z908,Z4476,Z908,Z908⟩,⟨Z1400,Z5324,Z1400,Z1400⟩,⟨(R u43 Z2217 43),Z6758,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3237,(R (R Z7787 u54 54) u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z4578,Z967,Z967⟩,⟨Z1424,Z5364,Z1424,Z1424⟩,⟨(R u43 Z2252 43),Z6824,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z191,Z3586,Z191,Z191⟩,⟨Z1082,(R Z4819 u72 72),Z1082,Z1082⟩,⟨Z1586,Z5576,Z1586,Z1586⟩,⟨(R u49 Z2531 49),(R Z7027 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3860,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1183,Z4957,Z1183,Z1183⟩,⟨Z1773,Z6022,Z1773,Z1773⟩,⟨Z2787,(R Z7434 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u109 Z664 109),Z4216,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1308,Z5222,Z1308,Z1308⟩,⟨Z2041,Z6514,Z2041,Z2041⟩,⟨(R u107 Z3035 107),(R Z7658 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R Z4737 u72 72),Z991,Z991⟩,⟨Z1467,Z5432,Z1467,Z1467⟩,⟨(R u109 Z2314 109),(R Z6870 u54 54),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨Z1109,(R Z4843 u72 72),Z1109,Z1109⟩,⟨Z1603,Z5637,Z1603,Z1603⟩,⟨(R u113 Z2602 113),(R (R Z7136 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨Z1200,Z4988,Z1200,Z1200⟩,⟨Z1850,Z6118,Z1850,Z1850⟩,⟨(R Z2837 u120 120),(R Z7482 u64 64),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z767,Z4304,Z767,Z767⟩,⟨Z1324,Z5248,Z1324,Z1324⟩,⟨(R u56 Z2068 56),(R (R Z6585 u54 54) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3083,(R Z7708 u54 54),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1007,(R Z4774 u72 72),Z1007,Z1007⟩,⟨(R Z1516 u94 94),Z5480,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u112 Z2478 112),Z6940,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z310,Z3707,Z310,Z310⟩,⟨(R Z1146 u94 94),(R Z4873 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1619,Z5706,Z1619,Z1619⟩,⟨Z2662,Z7227,Z2662,Z2662⟩⟩,⟨⟨(R u107 Z542 107),(R Z4008 u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u56 Z1221 56),Z5014,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1880,Z6350,Z1880,Z1880⟩,⟨(R u113 Z2928 113),(R Z7542 u54 54),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4396,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨Z2200,(R Z6694 u54 54),Z2200,Z2200⟩,⟨(R u109 Z3151 109),(R (R Z7768 u64 64) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z162,Z3553,Z162,Z162⟩,⟨(R Z1039 u92 92),(R Z4798 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u62 (R u14 Z1538 14) 62),Z5532,(R u62 (R u14 Z1538 14) 62),(R u62 (R u14 Z1538 14) 62)⟩,⟨(R u113 Z2508 113),Z6979,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3765,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1162,Z4934,Z1162,Z1162⟩,⟨(R Z1647 u64 64),Z5773,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2708 113),Z7270,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,⟨Z1276,Z5198,Z1276,Z1276⟩,⟨(R u38 Z1956 38),Z6430,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2988,(R Z7628 u54 54),Z2988,Z2988⟩⟩,⟨⟨Z923,Z4512,Z923,Z923⟩,⟨(R Z1407 u92 92),Z5329,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2228 107),(R Z6783 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3242,(R (R Z7791 u54 54) u94 94),Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3260 u111 111),(R Z7817 u64 64),(R u1 Z5 1)⟩,⟨Z931,Z4530,Z931,Z931⟩,⟨Z1412,Z5339,Z1412,Z1412⟩,⟨(R u107 Z2234 107),(R Z6792 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z167,Z3564,Z167,Z167⟩,⟨Z1051,(R Z4803 u72 72),Z1051,Z1051⟩,⟨Z1575,Z5541,Z1575,Z1575⟩,⟨(R u113 Z2513 113),(R Z7002 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3823,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1167,Z4940,Z1167,Z1167⟩,⟨(R (R Z1675 u80 80) u94 94),Z5954,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2719 113),Z7406,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z615 u92 92),Z4112,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1284,Z5207,Z1284,Z1284⟩,⟨Z1996,Z6450,Z1996,Z1996⟩,⟨Z2996,(R Z7644 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,Z4612,Z979,Z979⟩,⟨Z1430,Z5375,Z1430,Z1430⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6843 u92 92),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3606,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,(R Z4827 u72 72),Z1093,Z1093⟩,⟨Z1591,Z5597,Z1591,Z1591⟩,⟨(R u113 Z2552 113),(R Z7044 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,Z3873,Z406,Z406⟩,⟨Z1188,Z4967,Z1188,Z1188⟩,⟨(R Z1782 u102 102),Z6054,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2796 56),(R Z7448 u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u14 Z679 14),Z4249,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1313,Z5229,Z1313,Z1313⟩,⟨(R Z2048 u111 111),(R Z6542 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3045 107),Z7673,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,(R Z4742 u72 72),Z996,Z996⟩,⟨Z1489,Z5443,Z1489,Z1489⟩,⟨(R u109 Z2323 109),Z6889,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3658,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨Z1127,(R Z4852 u72 72),Z1127,Z1127⟩,⟨Z1608,Z5657,Z1608,Z1608⟩,⟨(R u113 Z2613 113),(R Z7142 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z501,(R Z3982 u72 72),Z501,Z501⟩,⟨(R u56 Z1208 56),Z4995,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1862,(R Z6154 u54 54),Z1862,Z1862⟩,⟨(R u56 Z2859 56),(R Z7503 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z776 u111 111),Z4330,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1330,Z5257,Z1330,Z1330⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6593 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z3102 u92 92),(R (R Z7738 u92 92) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z4783 u72 72),Z1019,Z1019⟩,⟨(R u62 Z1523 62),Z5511,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z6958 u64 64),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z340,Z3715,Z340,Z340⟩,⟨Z1151,(R Z4891 u72 72),Z1151,Z1151⟩,⟨Z1624,Z5716,Z1624,Z1624⟩,⟨Z2674,(R Z7239 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u107 Z554 107),(R Z4024 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1238,Z5028,Z1238,Z1238⟩,⟨Z1886,Z6374,Z1886,Z1886⟩,⟨(R u62 Z2952 62),(R Z7579 u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4428,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1383,Z5313,Z1383,Z1383⟩,⟨Z2205,Z6719,Z2205,Z2205⟩,⟨(R u62 (R (R Z3183 u46 46) u54 54) 62),(R (R Z7775 u64 64) u94 94),(R u62 (R (R Z3183 u46 46) u54 54) 62),(R u62 (R (R Z3183 u46 46) u54 54) 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u112 Z3296 112),(R (R Z7845 u54 54) u64 64),(R u1 Z18 1)⟩,⟨Z936,Z4554,Z936,Z936⟩,⟨Z1417,Z5351,Z1417,Z1417⟩,⟨(R (R u107 Z2241 107) u111 111),Z6800,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨Z181,Z3572,Z181,Z181⟩,⟨Z1067,(R Z4810 u72 72),Z1067,Z1067⟩,⟨Z1579,Z5548,Z1579,Z1579⟩,⟨(R u113 Z2517 113),(R Z7006 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3829,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1176,Z4949,Z1176,Z1176⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5986,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2731,(R Z7419 u54 54),Z2731,Z2731⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4200,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1293,Z5211,Z1293,Z1293⟩,⟨Z2020,Z6474,Z2020,Z2020⟩,⟨(R u43 Z3005 43),(R Z7649 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨Z35,Z3353,Z35,Z35⟩,⟨Z983,Z4672,Z983,Z983⟩,⟨Z1434,Z5384,Z1434,Z1434⟩,⟨(R u107 Z2277 107),(R Z6851 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1097,(R Z4832 u72 72),Z1097,Z1097⟩,⟨Z1595,Z5607,Z1595,Z1595⟩,⟨(R u113 Z2556 113),(R Z7091 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1192,Z4972,Z1192,Z1192⟩,⟨(R u107 Z1818 107),Z6070,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2828,(R (R Z7452 u64 64) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u14 Z688 14),Z4256,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨(R u38 Z2053 38),(R Z6558 u92 92),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z3073 u64 64),(R (R Z7688 u92 92) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3473,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,(R Z4750 u72 72),Z1000,Z1000⟩,⟨Z1506,Z5457,Z1506,Z1506⟩,⟨(R u109 Z2327 109),(R Z6907 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3675,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1134,(R Z4859 u72 72),Z1134,Z1134⟩,⟨Z1612,Z5665,Z1612,Z1612⟩,⟨Z2626,Z7191,Z2626,Z2626⟩⟩,⟨⟨(R Z508 u78 78),(R Z3990 u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1213,Z5002,Z1213,Z1213⟩,⟨Z1869,(R Z6198 u94 94),Z1869,Z1869⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z7523 u92 92),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 Z782 16),Z4344,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨Z2155,(R (R Z6598 u64 64) u94 94),Z2155,Z2155⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7745 u92 92),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3522,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,(R Z4787 u72 72),Z1027,Z1027⟩,⟨(R u62 Z1528 62),Z5521,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u49 Z2495 49),Z6966,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z344,Z3733,Z344,Z344⟩,⟨Z1155,Z4922,Z1155,Z1155⟩,⟨Z1630,Z5742,Z1630,Z1630⟩,⟨Z2678,(R (R Z7253 u54 54) u92 92),Z2678,Z2678⟩⟩,⟨⟨Z559,(R Z4040 u72 72),Z559,Z559⟩,⟨(R (R Z1253 u72 72) u120 120),Z5046,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1890,Z6402,Z1890,Z1890⟩,⟨(R u62 Z2963 62),(R (R Z7601 u54 54) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z905,Z4470,Z905,Z905⟩,⟨Z1397,Z5317,Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z6736,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3234 u64 64),(R Z7782 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3312 u120 120) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,Z4564,Z959,Z959⟩,⟨Z1421,Z5360,Z1421,Z1421⟩,⟨(R u43 Z2246 43),(R Z6819 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R Z188 u72 72),Z3581,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1072,(R Z4815 u72 72),Z1072,Z1072⟩,⟨Z1583,Z5566,Z1583,Z1583⟩,⟨Z2522,(R Z7021 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z366,Z3854,Z366,Z366⟩,⟨Z1180,Z4954,Z1180,Z1180⟩,⟨(R u38 Z1742 38),Z6006,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7429,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4212,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1305,Z5216,Z1305,Z1305⟩,⟨Z2029,(R Z6490 u64 64),Z2029,Z2029⟩,⟨(R u107 Z3028 107),(R Z7655 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3384,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,(R Z4734 u72 72),Z988,Z988⟩,⟨Z1438,Z5418,Z1438,Z1438⟩,⟨(R u45 Z2310 45),Z6857,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1103,(R Z4839 u72 72),Z1103,Z1103⟩,⟨Z1600,Z5614,Z1600,Z1600⟩,⟨(R u49 Z2576 49),Z7112,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3881,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1196,Z4979,Z1196,Z1196⟩,⟨Z1833,Z6089,Z1833,Z1833⟩,⟨(R Z2834 u120 120),(R Z7459 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z750,Z4276,Z750,Z750⟩,⟨Z1321,Z5244,Z1321,Z1321⟩,⟨(R u56 (R u38 Z2061 38) 56),(R Z6578 u94 94),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨(R Z3077 u64 64),(R Z7700 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z88,Z88⟩,⟨Z1004,(R Z4771 u72 72),Z1004,Z1004⟩,⟨(R Z1513 u94 94),Z5466,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6934,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z305,Z3683,Z305,Z305⟩,⟨(R Z1143 u94 94),(R Z4867 u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1616,Z5679,Z1616,Z1616⟩,⟨(R u56 Z2647 56),Z7203,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z512,(R Z4002 u72 72),Z512,Z512⟩,⟨(R u56 Z1217 56),Z5009,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1876,Z6298,Z1876,Z1876⟩,⟨Z2916,(R (R Z7535 u54 54) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z4383,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5270,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2178 u46 46),(R Z6674 u54 54),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u109 Z3145 109),(R (R Z7762 u64 64) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z159,Z3545,Z159,Z159⟩,⟨(R Z1036 u92 92),(R Z4792 u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u62 Z1534 62),Z5526,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u49 Z2505 49),Z6976,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3741,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1159,Z4926,Z1159,Z1159⟩,⟨(R u16 Z1637 16),Z5758,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2694 49),(R (R Z7261 u54 54) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,⟨Z1258,Z5195,Z1258,Z1258⟩,⟨(R Z1939 u102 102),Z6418,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2982,(R Z7623 u54 54),Z2982,Z2982⟩⟩,⟨⟨Z920,Z4480,Z920,Z920⟩,⟨Z1401,Z5326,Z1401,Z1401⟩,⟨(R u43 Z2222 43),(R Z6760 u54 54),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3238,(R Z7788 u94 94),Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z968,Z4580,Z968,Z968⟩,⟨Z1425,Z5367,Z1425,Z1425⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6828 u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩⟩,⟨⟨(R Z192 u72 72),Z3589,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1083,(R Z4820 u72 72),Z1083,Z1083⟩,⟨Z1587,Z5585,Z1587,Z1587⟩,⟨(R u49 Z2532 49),(R Z7030 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3861,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1184,Z4959,Z1184,Z1184⟩,⟨(R Z1778 u102 102),Z6034,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u56 Z2790 56),(R Z7435 u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z665 u78 78),Z4220,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1309,Z5223,Z1309,Z1309⟩,⟨(R Z2043 u111 111),(R Z6518 u54 54),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u107 Z3037 107),(R (R Z7659 u64 64) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R Z4738 u72 72),Z992,Z992⟩,⟨Z1468,Z5433,Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z6871,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3641,Z247,Z247⟩,⟨Z1112,(R Z4846 u72 72),Z1112,Z1112⟩,⟨Z1604,Z5640,Z1604,Z1604⟩,⟨(R u113 Z2603 113),(R Z7137 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z489,Z3885,Z489,Z489⟩,⟨Z1201,Z4990,Z1201,Z1201⟩,⟨Z1853,Z6122,Z1853,Z1853⟩,⟨(R Z2838 u120 120),(R Z7484 u54 54),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4318,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1325,Z5249,Z1325,Z1325⟩,⟨(R u112 Z2080 112),(R (R Z6586 u54 54) u94 94),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨Z3089,(R (R Z7733 u92 92) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3500,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1008,(R Z4775 u72 72),Z1008,Z1008⟩,⟨(R Z1517 u94 94),Z5496,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z6942 u54 54),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨Z320,Z3708,Z320,Z320⟩,⟨(R Z1147 u94 94),(R Z4875 u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1620,Z5708,Z1620,Z1620⟩,⟨Z2663,(R Z7228 u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u107 Z545 107),(R Z4010 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1222,Z5015,Z1222,Z1222⟩,⟨Z1882,Z6354,Z1882,Z1882⟩,⟨(R u113 Z2937 113),Z7558,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1361,Z5292,Z1361,Z1361⟩,⟨Z2201,(R (R Z6697 u54 54) u64 64),Z2201,Z2201⟩,⟨(R Z3153 u126 126),(R Z7771 u94 94),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z163,Z3555,Z163,Z163⟩,⟨(R Z1040 u92 92),(R Z4799 u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u62 (R u14 Z1539 14) 62),Z5533,(R u62 (R u14 Z1539 14) 62),(R u62 (R u14 Z1539 14) 62)⟩,⟨(R u113 Z2509 113),(R Z6983 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1163,Z4936,Z1163,Z1163⟩,⟨Z1660,Z5776,Z1660,Z1660⟩,⟨(R u113 Z2712 113),(R Z7292 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,⟨Z1278,Z5199,Z1278,Z1278⟩,⟨(R (R (R u38 Z1964 38) u46 46) u54 54),(R Z6434 u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54),(R (R (R u38 Z1964 38) u46 46) u54 54)⟩,⟨Z2992,(R (R Z7629 u54 54) u64 64),Z2992,Z2992⟩⟩,⟨⟨Z924,Z4514,Z924,Z924⟩,⟨(R Z1408 u92 92),Z5330,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2229 107),(R Z6784 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3244,(R (R Z7792 u54 54) u94 94),Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u111 111),(R Z7826 u64 64),(R u1 Z8 1)⟩,⟨Z932,Z4532,Z932,Z932⟩,⟨Z1414,Z5340,Z1414,Z1414⟩,⟨(R u107 Z2238 107),Z6794,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z175,Z3566,Z175,Z175⟩,⟨Z1063,(R Z4804 u72 72),Z1063,Z1063⟩,⟨Z1576,Z5542,Z1576,Z1576⟩,⟨(R u113 Z2514 113),(R Z7003 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z359,Z3826,Z359,Z359⟩,⟨Z1173,Z4941,Z1173,Z1173⟩,⟨(R (R Z1676 u80 80) u92 92),Z5974,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2720 113),Z7411,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4118,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1286,Z5208,Z1286,Z1286⟩,⟨Z2006,(R Z6454 u92 92),Z2006,Z2006⟩,⟨(R Z2997 u126 126),(R Z7646 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4620,Z980,Z980⟩,⟨Z1431,Z5376,Z1431,Z1431⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z6844 u54 54) u92 92),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3608,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1094,(R Z4828 u72 72),Z1094,Z1094⟩,⟨Z1592,Z5598,Z1592,Z1592⟩,⟨(R u113 Z2553 113),Z7045,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1189,Z4968,Z1189,Z1189⟩,⟨Z1784,Z6058,Z1784,Z1784⟩,⟨(R u56 Z2797 56),(R (R Z7449 u54 54) u92 92),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4251,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1314,Z5232,Z1314,Z1314⟩,⟨Z2049,(R Z6546 u92 92),Z2049,Z2049⟩,⟨Z3047,(R Z7674 u54 54),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z4744 u72 72),Z997,Z997⟩,⟨Z1490,Z5451,Z1490,Z1490⟩,⟨(R u109 Z2324 109),(R Z6892 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3671,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1128,(R Z4853 u72 72),Z1128,Z1128⟩,⟨Z1609,Z5660,Z1609,Z1609⟩,⟨(R u113 Z2614 113),(R Z7143 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z505,(R Z3984 u72 72),Z505,Z505⟩,⟨Z1209,Z4996,Z1209,Z1209⟩,⟨Z1863,Z6182,Z1863,Z1863⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),Z7507,(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4332,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6594 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3103 u92 92),(R (R Z7739 u92 92) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,(R Z4784 u72 72),Z1021,Z1021⟩,⟨(R u14 Z1525 14),Z5515,(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u49 Z2490 49),Z6959,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z341,Z3718,Z341,Z341⟩,⟨Z1152,(R Z4893 u72 72),Z1152,Z1152⟩,⟨Z1625,Z5724,Z1625,Z1625⟩,⟨(R Z2675 u120 120),Z7246,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4026 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5036,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1887,Z6378,Z1887,Z1887⟩,⟨(R u62 Z2958 62),(R Z7584 u54 54),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨Z883,Z4430,Z883,Z883⟩,⟨Z1384,Z5314,Z1384,Z1384⟩,⟨(R u43 Z2210 43),(R Z6722 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64),(R Z7776 u94 94),(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3184 u46 46) u54 54) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3297,(R Z7847 u64 64),(R u65 Z19 65)⟩,⟨Z941,Z4556,Z941,Z941⟩,⟨Z1418,Z5352,Z1418,Z1418⟩,⟨Z2242,Z6801,Z2242,Z2242⟩⟩,⟨⟨Z182,Z3574,Z182,Z182⟩,⟨Z1068,(R Z4812 u72 72),Z1068,Z1068⟩,⟨Z1580,Z5550,Z1580,Z1580⟩,⟨(R u113 Z2518 113),(R Z7007 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨Z1177,Z4951,Z1177,Z1177⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5990 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7424 u92 92),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4204,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1301,Z5212,Z1301,Z1301⟩,⟨Z2021,(R Z6478 u54 54),Z2021,Z2021⟩,⟨(R u43 Z3009 43),(R (R Z7651 u64 64) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z4684,Z984,Z984⟩,⟨Z1435,Z5400,Z1435,Z1435⟩,⟨(R u107 Z2278 107),(R (R Z6852 u54 54) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R Z4835 u72 72),Z1098,Z1098⟩,⟨Z1597,Z5608,Z1597,Z1597⟩,⟨(R u113 Z2557 113),(R Z7094 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨Z1193,Z4973,Z1193,Z1193⟩,⟨(R u107 Z1819 107),Z6074,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2830,(R Z7453 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),Z4260,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,⟨Z1318,Z5237,Z1318,Z1318⟩,⟨(R u56 Z2055 56),(R Z6562 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R Z3074 u64 64),(R Z7695 u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R Z4768 u72 72),Z1001,Z1001⟩,⟨Z1507,Z5461,Z1507,Z1507⟩,⟨(R (R u109 Z2328 109) u111 111),Z6912,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3677,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1137,(R Z4861 u72 72),Z1137,Z1137⟩,⟨Z1613,Z5666,Z1613,Z1613⟩,⟨Z2628,(R Z7192 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z509,(R Z3992 u72 72),Z509,Z509⟩,⟨(R u56 Z1214 56),Z5003,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1870,Z6210,Z1870,Z1870⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7526 u92 92),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4374,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1353,Z5265,Z1353,Z1353⟩,⟨Z2175,(R Z6614 u54 54),Z2175,Z2175⟩,⟨(R u62 (R u45 Z3115 45) 62),(R (R Z7753 u64 64) u92 92),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z139,Z3524,Z139,Z139⟩,⟨Z1028,(R Z4788 u72 72),Z1028,Z1028⟩,⟨(R u62 (R u14 Z1529 14) 62),Z5522,(R u62 (R u14 Z1529 14) 62),(R u62 (R u14 Z1529 14) 62)⟩,⟨(R u49 Z2496 49),(R Z6967 u54 54),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z345,Z3735,Z345,Z345⟩,⟨Z1156,Z4923,Z1156,Z1156⟩,⟨(R u16 Z1631 16),Z5751,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2679 u120 120),(R Z7255 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z565,(R Z4046 u72 72),Z565,Z565⟩,⟨Z1254,Z5055,Z1254,Z1254⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6406,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u62 Z2965 62),(R Z7602 u94 94),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z906,Z4472,Z906,Z906⟩,⟨Z1398,Z5318,Z1398,Z1398⟩,⟨(R u43 Z2214 43),(R Z6739 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3235 u64 64),(R (R Z7783 u54 54) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z4566,Z960,Z960⟩,⟨Z1422,Z5362,Z1422,Z1422⟩,⟨(R u43 Z2250 43),(R Z6820 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R Z189 u72 72),Z3582,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1076,(R Z4816 u72 72),Z1076,Z1076⟩,⟨Z1584,Z5571,Z1584,Z1584⟩,⟨(R u49 Z2526 49),(R Z7023 u54 54),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3858,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1181,Z4955,Z1181,Z1181⟩,⟨Z1755,(R Z6014 u54 54),Z1755,Z1755⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7430 u54 54),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4214,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1306,Z5219,Z1306,Z1306⟩,⟨Z2032,(R Z6494 u92 92),Z2032,Z2032⟩,⟨(R u107 Z3031 107),(R (R Z7656 u54 54) u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R Z4735 u72 72),Z989,Z989⟩,⟨Z1439,Z5420,Z1439,Z1439⟩,⟨(R u45 Z2311 45),Z6863,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3619,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1106,(R Z4840 u72 72),Z1106,Z1106⟩,⟨Z1601,Z5616,Z1601,Z1601⟩,⟨(R u49 Z2579 49),Z7115,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨Z1197,Z4980,Z1197,Z1197⟩,⟨Z1837,Z6090,Z1837,Z1837⟩,⟨(R Z2835 u120 120),(R (R Z7460 u64 64) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z762,Z4288,Z762,Z762⟩,⟨Z1322,Z5246,Z1322,Z1322⟩,⟨(R u38 Z2062 38),(R Z6581 u94 94),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨(R Z3078 u64 64),(R (R Z7701 u54 54) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1005,(R Z4772 u72 72),Z1005,Z1005⟩,⟨(R Z1514 u94 94),Z5467,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6935,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z308,Z3684,Z308,Z308⟩,⟨Z1144,(R Z4869 u72 72),Z1144,Z1144⟩,⟨Z1617,Z5695,Z1617,Z1617⟩,⟨Z2648,(R Z7205 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u43 Z522 43),(R Z4004 u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u56 Z1219 56),Z5011,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1877,Z6302,Z1877,Z1877⟩,⟨(R u113 Z2921 113),(R Z7536 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4384,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1358 u94 94),Z5271,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2180 u46 46),Z6682,(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u109 Z3147 109),(R (R Z7764 u54 54) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z160,Z3546,Z160,Z160⟩,⟨(R Z1037 u92 92),(R Z4793 u72 72),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u62 (R u14 Z1535 14) 62),Z5529,(R u62 (R u14 Z1535 14) 62),(R u62 (R u14 Z1535 14) 62)⟩,⟨(R u113 Z2506 113),Z6977,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3756,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1160,Z4927,Z1160,Z1160⟩,⟨(R u16 Z1639 16),Z5760,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2699 49),(R Z7263 u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4076,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1267,Z5196,Z1267,Z1267⟩,⟨(R u38 Z1947 38),Z6422,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨Z2986,Z7624,Z2986,Z2986⟩⟩,⟨⟨Z921,Z4488,Z921,Z921⟩,⟨Z1403,Z5327,Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z6779,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3239,(R Z7789 u94 94),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,Z4586,Z969,Z969⟩,⟨Z1426,Z5370,Z1426,Z1426⟩,⟨(R u107 Z2270 107),Z6833,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R Z193 u72 72),Z3591,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1089,(R Z4823 u72 72),Z1089,Z1089⟩,⟨Z1588,Z5587,Z1588,Z1588⟩,⟨(R u113 Z2549 113),(R Z7032 u54 54),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z372,Z3862,Z372,Z372⟩,⟨Z1185,Z4963,Z1185,Z1185⟩,⟨(R Z1779 u102 102),Z6042,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u56 Z2791 56),Z7442,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z4228,(R u16 (R u14 Z672 14) 16),(R u16 (R u14 Z672 14) 16)⟩,⟨Z1310,Z5224,Z1310,Z1310⟩,⟨(R Z2044 u111 111),Z6522,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u107 Z3041 107),(R Z7663 u54 54),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R Z4739 u72 72),Z993,Z993⟩,⟨Z1471,Z5437,Z1471,Z1471⟩,⟨(R u109 Z2316 109),Z6872,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3653,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1122,(R Z4848 u72 72),Z1122,Z1122⟩,⟨Z1605,Z5642,Z1605,Z1605⟩,⟨(R u113 Z2604 113),(R Z7139 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z495,Z3886,Z495,Z495⟩,⟨Z1204,Z4991,Z1204,Z1204⟩,⟨Z1858,Z6126,Z1858,Z1858⟩,⟨(R u56 Z2846 56),(R (R Z7485 u54 54) u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4322,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1326,Z5251,Z1326,Z1326⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R Z6587 u54 54) u94 94),(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨Z3099,(R (R Z7734 u92 92) u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3501,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1009,(R Z4777 u72 72),Z1009,Z1009⟩,⟨Z1518,Z5507,Z1518,Z1518⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z6949 u92 92),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z321,Z3710,Z321,Z321⟩,⟨Z1148,(R Z4883 u72 72),Z1148,Z1148⟩,⟨Z1621,Z5710,Z1621,Z1621⟩,⟨Z2664,(R Z7229 u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u107 Z547 107),(R Z4011 u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1228,Z5018,Z1228,Z1228⟩,⟨Z1883,Z6358,Z1883,Z1883⟩,⟨Z2942,(R (R Z7563 u54 54) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4412,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1362,Z5300,Z1362,Z1362⟩,⟨Z2202,(R Z6709 u64 64),Z2202,Z2202⟩,⟨(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64),(R (R Z7772 u54 54) u94 94),(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3557,Z164,Z164⟩,⟨(R Z1041 u92 92),(R Z4800 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1572,Z5535,Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z6992 u92 92) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3769,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1164,Z4937,Z1164,Z1164⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5778,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2713 113),Z7399,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4088,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1279,Z5201,Z1279,Z1279⟩,⟨(R (R u38 Z1965 38) u46 46),Z6438,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨(R Z2993 u126 126),(R Z7633 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z926,Z4515,Z926,Z926⟩,⟨(R Z1409 u92 92),Z5331,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2230 107),Z6787,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3246,(R (R (R Z7793 u54 54) u64 64) u94 94),Z3246,Z3246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36260 ok36260)
