import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s13560 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 114361021104176) (lf 1106053) (lf 1106053)) (lf 101717107957927) (lf 15906676901) (lf 864777999537651728)) (node (node (lf 927820697673220230) (lf 8781505964177399201848) (lf 927820697673220230) (lf 927820697673220230)) (lf 13893181639) (lf 62129722695761) (lf 900806791724908574)) (node (lf 1261716) (lf 62128917192721) (lf 2089087) (lf 13423345736)) (node (lf 128104447385737) (lf 1007643) (lf 3228003) (lf 107761266884616))) (node (node (node (lf 13221798021) (lf 6789194542823244169252) (lf 13221798021) (lf 13221798021)) (lf 3825541145) (lf 16175145191) (lf 12886081552)) (node (node (lf 114910844559503) (lf 1153052362060709992) (lf 114910844559503) (lf 114910844559503)) (lf 7969930299079227113608) (lf 132507057660081) (lf 8855355976573503766558)) (node (lf 999903581552459918) (lf 8855446076609906966728) (lf 141304358904001) (lf 131956428636256)) (node (lf 34637904994343) (lf 6510321741) (lf 3473791) (lf 6789194527430081380360))) (node (node (node (lf 110510650499207) (lf 7010591501604692099110) (lf 110510650499207) (lf 110510650499207)) (lf 106115691372703) (lf 1941613) (lf 8855148807692109463576)) (node (lf 2080579607) (lf 100949364644900102929465414) (lf 8523800691) (lf 1008911880922333224)) (node (lf 8486322021408760414342) (lf 778263) (lf 3359007) (lf 7600977402648716738632)) (node (lf 132504104607917) (lf 1843297) (lf 1335342) (lf 90169483231246))) (node (node (node (lf 11476787339) (lf 8560145030894435418160) (lf 11476787339) (lf 11476787339)) (lf 1153027620231119024) (lf 140203907735787) (lf 900825488791502872)) (node (lf 84628054252196339615170568) (lf 44535523155985) (lf 16443580601) (lf 113262583201838)) (node (lf 31338833158153) (lf 5973385289) (lf 3457357) (lf 9372026976508780085344)) (node (lf 3422855189) (lf 1876131) (lf 113262785462350) (lf 134150351650836)))) (node (node (node (node (lf 1138823) (lf 127555295051826) (lf 1138823) (lf 1138823)) (lf 135802102669479) (lf 16040927463) (lf 7379454313390888255504)) (node (node (lf 1187857) (lf 1153049060304551992) (lf 1187857) (lf 1187857)) (lf 8486430125394151096454) (lf 13577312605488510992464) (lf 100066161770526)) (node (lf 14765211796) (lf 114912858316945) (lf 14093884494345342271550) (lf 15033958496)) (node (lf 128654404575394) (lf 2056413) (lf 3457393) (lf 6125057697579801018376))) (node (node (node (lf 13355786375) (lf 9002812838871671652388) (lf 13355786375) (lf 13355786375)) (lf 12416639145) (lf 16175145189) (lf 131951059927056)) (node (lf 936845489248256136) (lf 8560262142083443753096) (lf 9445818464107210014896) (lf 11274666024)) (node (lf 1400995) (lf 8855446076609906933904) (lf 141303419248833) (lf 927851487286640712)) (node (lf 61027123585063) (lf 761933) (lf 734170311808974864) (lf 1153018270757289992))) (node (node (node (lf 110510650499205) (lf 1153022670817132582) (lf 110510650499205) (lf 110510650499205)) (lf 105565935550622) (lf 132507057823917) (lf 10200924184)) (node (lf 10671562903) (lf 100949364644899552838074382) (lf 2023655) (lf 9371954888128416448552)) (node (lf 31338833174565) (lf 103367511432038938879508502) (lf 3490079) (lf 8855365006862502707272)) (node (lf 1080969475564830864) (lf 1585320401457348688) (lf 112163272884270) (lf 101164599672846))) (node (node (node (lf 1171471) (lf 8560226095687728234544) (lf 1171471) (lf 1171471)) (lf 1630403) (lf 1144046262788374758) (lf 8855355973274968883224)) (node (lf 101715094462613) (lf 62128917192783) (lf 1153056760913527000) (lf 1008918473160097838)) (node (lf 57728186064937) (lf 5973286937) (lf 3391829) (lf 14966439950)) (node (lf 958521) (lf 1990891) (lf 131952334995540) (lf 9002839851673342902292)))) (node (node (node (node (lf 1597579) (lf 130854635290686) (lf 1597579) (lf 1597579)) (lf 9076653869361651925142) (lf 16040911047) (lf 9664053264)) (node (node (lf 44531361898505) (lf 8707908152260916215888) (lf 44531361898505) (lf 44531361898505)) (lf 57729796874249) (lf 132507192107241) (lf 12886196254)) (node (lf 10551960982613777399830) (lf 123709085573265) (lf 9445881521099734106334) (lf 13690896460)) (node (lf 96768634470564) (lf 2056403) (lf 3375485) (lf 6272640657369000624136))) (node (node (node (lf 11208417415) (lf 8560226089090658467876) (lf 11208417415) (lf 11208417415)) (lf 12953526425) (lf 16175145129) (lf 1008911879311720464)) (node (lf 10403094675) (lf 13893214411) (lf 16846332147) (lf 12886278184)) (node (lf 125905692598437) (lf 1990867) (lf 3547567) (lf 1080976073640771660)) (node (lf 62125695688745) (lf 794719) (lf 927848735823216664) (lf 8781505937789120135176))) (node (node (node (lf 110512261243017) (lf 1153035864956862502) (lf 110512261243017) (lf 110512261243017)) (lf 139650796011678) (lf 1080994218402152620) (lf 819738700702728216)) (node (lf 12282159251) (lf 131405532684431) (lf 17114783975) (lf 12214255662)) (node (lf 26940786663433) (lf 1777815) (lf 3244337) (lf 8265069198701746569292)) (node (lf 1089971177395601554) (lf 1153045214564942040) (lf 1597632) (lf 1153018271159943182))) (node (node (node (lf 43433863667727) (lf 1153035865627951152) (lf 43433863667727) (lf 43433863667727)) (lf 112713432342661) (lf 1144045712696983758) (lf 8855446045267516456984)) (node (lf 972861642219094152) (lf 62127843418185) (lf 1153056760108089528) (lf 112162400469046)) (node (lf 101716168335525) (lf 14564270233) (lf 3490135) (lf 2097375)) (node (lf 1499191) (lf 1990819) (lf 83572547584016) (lf 97867541135396)))) (node (node (node (node (lf 11074084997) (lf 6789149506826970382372) (lf 11074084997) (lf 11074084997)) (lf 1515577) (lf 1908841) (lf 100065222246416)) (node (node (lf 44533509398537) (lf 1153051260938453072) (lf 44533509398537) (lf 44533509398537)) (lf 114912455614601) (lf 132507191877809) (lf 131951999451166)) (node (lf 87421577519247) (lf 114912724066449) (lf 9408965512754617893054) (lf 123159127523406)) (node (lf 129754184655012) (lf 2056347) (lf 3359103) (lf 8560036922513145774088))) (node (node (node (lf 40133852274697) (lf 6789194543922755797030) (lf 40133852274697) (lf 40133852274697)) (lf 34638307647519) (lf 16846266603) (lf 711652307095502872)) (node (lf 10268876947) (lf 1062963875027697860) (lf 9224480056519836713138) (lf 139649252048936)) (node (lf 127005875314855) (lf 102762974726248130400632852) (lf 3375385) (lf 1144027567935701070)) (node (lf 106114751766697) (lf 1843423) (lf 927848736225869854) (lf 1153055654153191432))) (node (node (node (lf 7379454317793297612932) (lf 9003083058147849257002) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 141300197695665) (lf 69826572574799) (lf 10201235480)) (node (lf 1253401) (lf 1712209) (lf 17249001705) (lf 688174)) (node (lf 57727112241161) (lf 2023575) (lf 3522871) (lf 1080977167783460942)) (node (lf 7852204083) (lf 1892581) (lf 15033720928) (lf 91269397528596))) (node (node (node (lf 113810124955787) (lf 8781713125362212110384) (lf 113810124955787) (lf 113810124955787)) (lf 1026930679425286276) (lf 62129856946225) (lf 92369580261406)) (node (lf 1302683) (lf 62127843418129) (lf 17114816747) (lf 139650191573046)) (node (lf 128104984289447) (lf 761883) (lf 3473761) (lf 9126903816)) (node (lf 93696104730989123407855654) (lf 15638241477) (lf 8855121781696298680336) (lf 17181212708))))) (node (node (node (node (node (lf 1138821) (lf 127555160834096) (lf 1138821) (lf 1138821)) (lf 105015777091751) (lf 16443547845) (lf 8264852992934283558928)) (node (node (lf 927828394321764490) (lf 7674728341350577111096) (lf 927828394321764490) (lf 927828394321764490)) (lf 15503794375) (lf 62129722695729) (lf 918821190502826014)) (node (lf 14765211796) (lf 114912858317001) (lf 14093884496544902529118) (lf 13691781196)) (node (lf 8560118009301034123428) (lf 1827037) (lf 3342691) (lf 114358336749576))) (node (node (node (lf 9597689991) (lf 8560081973902582349860) (lf 9597689991) (lf 9597689991)) (lf 106115288719513) (lf 132506789404841) (lf 112159850332176)) (node (lf 114910844559497) (lf 8560226109437932765320) (lf 132506789224625) (lf 1144001175227105310)) (node (lf 999903581552427150) (lf 8265082710607389065360) (lf 17248952545) (lf 139653010145376)) (node (lf 61026184060967) (lf 794717) (lf 3506559) (lf 7010555456314998652936))) (node (node (node (lf 92919001325703) (lf 8560118003799113007142) (lf 92919001325703) (lf 92919001325703)) (lf 140200686117047) (lf 7584194637) (lf 9371657641756916432920)) (node (lf 3691192343) (lf 100948774286038799349235726) (lf 8523800631) (lf 1080969474960392232)) (node (lf 1035927981061849222) (lf 974919) (lf 3408159) (lf 8265060189303468556360)) (node (lf 132503030833297) (lf 12986944728738600517712) (lf 1597486) (lf 91268994875406))) (node (node (node (lf 11476885643) (lf 8707718983484380266544) (lf 11476885643) (lf 11476885643)) (lf 140750441873584) (lf 140203907735783) (lf 918839887301017624)) (node (lf 10330573028832560988168) (lf 53331750412361) (lf 16443449529) (lf 123158187999278)) (node (lf 57728185999397) (lf 5973385241) (lf 3359055) (lf 1004380791356112904)) (node (lf 7852154917) (lf 1925351) (lf 113262784577614) (lf 17181081620)))) (node (node (node (node (lf 1204359) (lf 134152364916786) (lf 1204359) (lf 1204359)) (lf 105015642841255) (lf 16577798375) (lf 7527028265980833103888)) (node (node (lf 9346855575561) (lf 8781695118660283990078) (lf 9346855575561) (lf 9346855575561)) (lf 1646665) (lf 13577312605488510795824) (lf 864791194616905758)) (node (lf 1802388) (lf 123709085573321) (lf 115457101795695841518534718) (lf 16107700336)) (node (lf 128654337392778) (lf 1810587) (lf 3482023) (lf 6493992579054663139336))) (node (node (node (lf 10134610055) (lf 8560118002699601379364) (lf 10134610055) (lf 10134610055)) (lf 12416639129) (lf 15638241481) (lf 139647641436176)) (node (lf 114361021636750) (lf 1663051) (lf 8892402629997261095088) (lf 105564390932520)) (node (lf 1466531) (lf 8855446076609772716176) (lf 1157564758318907584) (lf 1008916280579457096)) (node (lf 91277957943850287122137102) (lf 15101305037) (lf 819744752043212816) (lf 7674674271766769500168))) (node (node (node (lf 92919001391241) (lf 8781505954281794551846) (lf 92919001391241) (lf 92919001391241)) (lf 139650863194294) (lf 132507057627309) (lf 1008889885857529880)) (node (lf 10268893319) (lf 114912858267791) (lf 2023607) (lf 1573036)) (node (lf 22542605918217) (lf 1777875) (lf 3522847) (lf 1080973869248577608)) (node (lf 133602945163411) (lf 1585320401457315920) (lf 13087719478) (lf 114358739402766))) (node (node (node (lf 25840603766799) (lf 8707800048277673082928) (lf 25840603766799) (lf 25840603766799)) (lf 1663171) (lf 1080995317913796814) (lf 9371864807339775852568)) (node (lf 101715094446217) (lf 53331750412305) (lf 1153056760913526968) (lf 1080987063388209198)) (node (lf 57727649128457) (lf 1843417) (lf 3473749) (lf 950356287928270862)) (node (lf 303125) (lf 1925315) (lf 131954482479188) (lf 1153035863748902932)))) (node (node (node (node (lf 1597587) (lf 17181425726) (lf 1597587) (lf 1597587)) (lf 9076626847213796245654) (lf 16040911015) (lf 105562780319760)) (node (node (lf 44533509398543) (lf 8781695128555888640080) (lf 44533509398543) (lf 44533509398543)) (lf 99135164195684672269221896) (lf 132507192107217) (lf 112160789856286)) (node (lf 10551960982613777399822) (lf 132505178595473) (lf 9445881521099733975230) (lf 123158993305676)) (node (lf 1062946280693907620) (lf 1728667) (lf 3391869) (lf 6494001586253917896712))) (node (node (node (lf 13356032135) (lf 1153035864822644772) (lf 13356032135) (lf 13356032135)) (lf 12416524441) (lf 15638012073) (lf 8265060158517142978576)) (node (lf 12013707411) (lf 15772262603) (lf 16443662515) (lf 112161460944936)) (node (lf 774711505958748292) (lf 1728659) (lf 3375377) (lf 113262583251022)) (node (lf 62125695688721) (lf 778319) (lf 107212987285534) (lf 8560226073697495678984))) (node (node (node (lf 6198790635083801870468) (lf 9003083055948826001446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106115691389105) (lf 1957999) (lf 12886147096)) (node (lf 10671546503) (lf 8781650092566125297862) (lf 17114783927) (lf 1572910)) (node (lf 57727649128487) (lf 2023635) (lf 3326257) (lf 8855365009061525962828)) (node (lf 133052920774802) (lf 1153045214564942032) (lf 13423370312) (lf 8707800029585975410702))) (node (node (node (lf 87420906365067) (lf 8707908134668730171440) (lf 87420906365067) (lf 87420906365067)) (lf 1026932878649893058) (lf 1974385) (lf 9371954879332323426328)) (node (lf 972878684850667668) (lf 44535388905489) (lf 1153055660596461752) (lf 12214501430)) (node (lf 92919941079177) (lf 1777817) (lf 3375457) (lf 140752455073840)) (node (lf 34638441930775) (lf 8929278100447367282850) (lf 864774701002719248) (lf 101166076067876)))) (node (node (node (node (lf 13221568645) (lf 7674593222366639472676) (lf 13221568645) (lf 13221568645)) (lf 3825655849) (lf 62129454243913) (lf 7379517363785671557136)) (node (node (lf 10035389090457605750792) (lf 1153052360450097232) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 128106595147913) (lf 132507057856721) (lf 139648580960286)) (node (lf 105014031999119) (lf 132505178579089) (lf 17249067249) (lf 139651802185806)) (node (lf 26941189349415) (lf 9224371956932425629850) (lf 3383707) (lf 1153012773199069192))) (node (node (node (lf 40134926016521) (lf 7010555472807673069606) (lf 40134926016521) (lf 40134926016521)) (lf 69823216672815) (lf 15906726059) (lf 6715326495137909162008)) (node (lf 10268876933) (lf 1062970472298815690) (lf 2007157) (lf 900825489865244712)) (node (lf 819747502366670982) (lf 729159) (lf 3408153) (lf 123158187999316)) (node (lf 97318390276241) (lf 1827023) (lf 13087604776) (lf 9529573388))) (node (node (node (lf 7379454317793767399558) (lf 7674647272159237783600) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106115624272048) (lf 69826572574767) (lf 123155503644696)) (node (lf 10330428896601853558792) (lf 44535523156041) (lf 17248985321) (lf 15033172014)) (node (lf 31339370061861) (lf 9076798002143725928598) (lf 3547567) (lf 8855446074954330406990)) (node (lf 417829) (lf 1925349) (lf 15033983072) (lf 97866467393556))) (node (node (node (lf 113810124955783) (lf 1153052358302613552) (lf 113810124955783) (lf 113810124955783)) (lf 1026932878448541828) (lf 62129856913489) (lf 819741997224280094)) (node (lf 1269907) (lf 62128917192777) (lf 139654823035114) (lf 1008906378532257846)) (node (lf 128104447402121) (lf 680011) (lf 3490145) (lf 78074452492296)) (node (lf 93696104730989123407855638) (lf 15638241445) (lf 711647909048991760) (lf 97867675353126))))) (node (node (node (node (node (lf 1204357) (lf 17181311024) (lf 1204357) (lf 1204357)) (lf 105015777091735) (lf 16443547813) (lf 92368640737296)) (node (node (lf 927828394321764486) (lf 8560226100085774745656) (lf 927828394321764486) (lf 927828394321764486)) (lf 13490512007) (lf 62129722499121) (lf 86867056115742)) (node (lf 14765211796) (lf 123709085573325) (lf 14093884496544902398014) (lf 13825998926)) (node (lf 8560118009301034123400) (lf 1810643) (lf 3375473) (lf 127552476479496))) (node (node (node (lf 10134560903) (lf 1153018272636338212) (lf 10134560903) (lf 10134560903)) (lf 12953526455) (lf 15638257865) (lf 9664364560)) (node (lf 96766755192968) (lf 8560262138234951729288) (lf 141303419117745) (lf 8855446048566051340318)) (node (lf 1351843) (lf 8855378520966094717072) (lf 17248952513) (lf 139654083887216)) (node (lf 34637770743847) (lf 6241820749) (lf 3539327) (lf 7674638242969750470664))) (node (node (node (lf 110511187370119) (lf 8707691956389057855526) (lf 110511187370119) (lf 110511187370119)) (lf 140200686117023) (lf 132507057873069) (lf 92369177608216)) (node (lf 3691241495) (lf 100949364644900102929465358) (lf 2023667) (lf 1144019869743693864)) (node (lf 1384489) (lf 581655) (lf 3440927) (lf 8855355999663247949896)) (node (lf 132503030800529) (lf 12986944728738600517712) (lf 13087801390) (lf 96766553096206))) (node (node (node (lf 13624500363) (lf 8781505959779352690736) (lf 13624500363) (lf 13624500363)) (lf 1597507) (lf 140203907735759) (lf 1080969473886650392)) (node (lf 10330573028832560971784) (lf 62127843434569) (lf 17248886969) (lf 131954281152558)) (node (lf 57727112224777) (lf 6510288969) (lf 3440975) (lf 950356287525617672)) (node (lf 466981) (lf 1990887) (lf 1008919579315667022) (lf 6789140490831622602772)))) (node (node (node (node (lf 1597575) (lf 17181327410) (lf 1597575) (lf 1597575)) (lf 7010591510958326464662) (lf 15638257863) (lf 7600815242275805528080)) (node (node (lf 26939175854093) (lf 8781587035567761784900) (lf 26939175854093) (lf 26939175854093)) (lf 57729796874309) (lf 13577312605488242360368) (lf 8264961087021922041886)) (node (lf 1302559) (lf 132505178595529) (lf 141304358887615) (lf 17047224446)) (node (lf 97318390292645) (lf 1826971) (lf 3506545) (lf 8560027915313891016712))) (node (node (node (lf 11208351879) (lf 9002839860469435924516) (lf 11208351879) (lf 11208351879)) (lf 106115288604825) (lf 15638241449) (lf 900825488254631952)) (node (lf 114361021636744) (lf 5302231115) (lf 9445818464106941382832) (lf 100066832859176)) (node (lf 1351717) (lf 696403) (lf 3252619) (lf 1080973874617516104)) (node (lf 1450033) (lf 1843421) (lf 13087408144) (lf 8560117987306438590472))) (node (node (node (lf 110511187435657) (lf 1153025969352065062) (lf 110511187435657) (lf 110511187435657)) (lf 139650863194270) (lf 130307497500845) (lf 100065759117336)) (node (lf 12282175639) (lf 131405666967695) (lf 17114783987) (lf 1409108)) (node (lf 57727112241189) (lf 1777863) (lf 3424553) (lf 8855446071655795523656)) (node (lf 100067571941522) (lf 9445746397716005191888) (lf 927848737836482614) (lf 17181032462))) (node (node (node (lf 43432789811215) (lf 8781587024572645507120) (lf 43432789811215) (lf 43432789811215)) (lf 1613893) (lf 1144046262788374734) (lf 1008889885857841176)) (node (lf 119307280490633) (lf 62127843434513) (lf 1153056760913395896) (lf 1144037459110920238)) (node (lf 57728185999369) (lf 15101272217) (lf 3490133) (lf 1004417075643023374)) (node (lf 958501) (lf 1925283) (lf 5829855753602429288464) (lf 91270471270436)))) (node (node (node (node (lf 7158066364012550996100) (lf 17181868148) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653869361651826838) (lf 15503777959) (lf 1008885487811018768)) (node (node (lf 26939175837705) (lf 1153049061915164752) (lf 26939175837705) (lf 26939175837705)) (lf 99135754527527676485877768) (lf 132507192074449) (lf 10603888670)) (node (lf 10551960982613777367054) (lf 123709085556937) (lf 9445881521099197104318) (lf 131955086458956)) (node (lf 129754184655018) (lf 2056395) (lf 3416479) (lf 6789149491433807593480))) (node (node (node (lf 1122313) (lf 1153049058962374692) (lf 1122313) (lf 1122313)) (lf 864792845495894168) (lf 8855486620552901755048) (lf 8855446040869469945872)) (node (lf 1220629) (lf 100344827939109294114947140) (lf 16577880243) (lf 11274977320)) (node (lf 1026913085091496068) (lf 102762974726248130400632900) (lf 3457297) (lf 1008919579114340430)) (node (lf 62125695639569) (lf 1040479) (lf 13087522846) (lf 1153049057083326472))) (node (node (node (lf 7379382255801213173892) (lf 7010555475006696325162) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 141300197744825) (lf 62129856929871) (lf 109961363914776)) (node (lf 12282224791) (lf 8191291231262545068174) (lf 16577781943) (lf 13690830894)) (node (lf 31338833174537) (lf 2023623) (lf 3359031) (lf 8855446073854818779212)) (node (lf 1089971177395601554) (lf 1153045214564909264) (lf 13691805772) (lf 8781587005880947834894))) (node (node (node (lf 87420906365063) (lf 8781695110963702595632) (lf 87420906365063) (lf 87420906365063)) (lf 918844288368394372) (lf 62129856946281) (lf 9372026936926361485336)) (node (lf 972878684850667656) (lf 62128917192781) (lf 1040507) (lf 123157516910646)) (node (lf 128104447402149) (lf 761931) (lf 3408225) (lf 1071972722542493758)) (node (lf 34638307680295) (lf 15906709733) (lf 7526956208386795044880) (lf 127554355527716)))) (node (node (node (node (lf 11074183301) (lf 8560036937906308562980) (lf 11074183301) (lf 11074183301)) (lf 3825655833) (lf 62129454227529) (lf 7527091316375616405520)) (node (node (lf 97316511015049) (lf 1153055658985029712) (lf 97316511015049) (lf 97316511015049)) (lf 128107132035209) (lf 132507057856689) (lf 927847086958428190)) (node (lf 999886538786652302) (lf 132506252353737) (lf 17249067233) (lf 15033172052)) (node (lf 34637904994347) (lf 1810525) (lf 3408255) (lf 6494019600652427411464))) (node (node (node (lf 40134926082057) (lf 8560081975002093977638) (lf 40134926082057) (lf 40134926082057)) (lf 69823216672799) (lf 16040943787) (lf 86871619387416)) (node (lf 83572884127876) (lf 1062970472097464516) (lf 958549) (lf 927847087629516840)) (node (lf 1035927981128999074) (lf 974937) (lf 3424537) (lf 131954281152596)) (node (lf 132503030833321) (lf 2089183) (lf 1597612) (lf 11811553292))) (node (node (node (lf 7379454317793767399556) (lf 7674674293757002055728) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1153027620231119024) (lf 62129856700463) (lf 131951596797976)) (node (lf 10330573011789929414664) (lf 53331750412365) (lf 17248985305) (lf 16107044910)) (node (lf 26940786647049) (lf 1777753) (lf 3424585) (lf 1144037459110920276)) (node (lf 417813) (lf 1990885) (lf 16107724912) (lf 101165002326036))) (node (node (node (lf 711647915559436422) (lf 9002839868166017318962) (lf 711647915559436422) (lf 711647915559436422)) (lf 1630279) (lf 62129856913457) (lf 10603577374)) (node (lf 1269899) (lf 53331750363153) (lf 958573) (lf 1144014369366638646)) (node (lf 101716168319113) (lf 1007691) (lf 3514795) (lf 90169080578056)) (node (lf 93696104730989123407757334) (lf 16443613413) (lf 6715326490739862650896) (lf 17181229094))))) (node (node (node (node (node (lf 1597573) (lf 101167015591986) (lf 1597573) (lf 1597573)) (lf 101717107859607) (lf 15369543845) (lf 864783497095872528)) (node (node (lf 927828394254614662) (lf 1153035866164822072) (lf 927828394254614662) (lf 927828394254614662)) (lf 15503843527) (lf 62129454063665) (lf 1008893184392413214)) (node (lf 1802394) (lf 132505178595533) (lf 14093884496544365527102) (lf 1572948)) (node (lf 8560118009301034107016) (lf 1810635) (lf 3441009) (lf 17180983304))) (node (node (node (lf 11208302727) (lf 6789203550022498926628) (lf 11208302727) (lf 11208302727)) (lf 101717107875993) (lf 15638257833) (lf 123154966773776)) (node (lf 114358941237384) (lf 8560262142083443769480) (lf 9445818464107210014928) (lf 9371954882630858309662)) (node (lf 1368227) (lf 8855446076609906966672) (lf 17248821441) (lf 918844288031883336)) (node (lf 61026049810447) (lf 761941) (lf 1597475) (lf 8560081958509419560968))) (node (node (node (lf 84122371432581) (lf 9002839861568947552294) (lf 84122371432581) (lf 84122371432581)) (lf 140200551833759) (lf 130307900154029) (lf 864783497632743448)) (node (lf 10268893331) (lf 100949364644900102929432590) (lf 2089207) (lf 8855446054063609479208)) (node (lf 26940786663461) (lf 974871) (lf 3473695) (lf 8265069196502723313736)) (node (lf 132504104607889) (lf 1585320401457348696) (lf 109964249595950) (lf 97866064740366))) (node (node (node (lf 909820593553129611) (lf 7674728336952530599984) (lf 909820593553129611) (lf 909820593553129611)) (lf 1614019) (lf 140203773485263) (lf 8265060162915189489688)) (node (lf 84122774184073) (lf 44535523123217) (lf 15638143161) (lf 139650862661678)) (node (lf 31339370061833) (lf 6510288921) (lf 3457359) (lf 17181696012)) (node (lf 466965) (lf 1892547) (lf 1144027568137027662) (lf 9002749779680795328532)))) (node (node (node (node (lf 1204363) (lf 134152767569976) (lf 1204363) (lf 1204363)) (lf 9076653869361651925158) (lf 15638257831) (lf 819734300642885648)) (node (node (lf 26939175854089) (lf 1153035866970128452) (lf 26939175854089) (lf 26939175854089)) (lf 57729259970569) (lf 13577312604388730732592) (lf 9371765731446508404766)) (node (lf 10551960965571011592206) (lf 132506252353743) (lf 140204310388927) (lf 139651399532616)) (node (lf 130303739125925) (lf 1728715) (lf 3449251) (lf 1153011673687425032))) (node (node (node (lf 13355835527) (lf 1153022670682914852) (lf 13355835527) (lf 13355835527)) (lf 12953526441) (lf 16175145161) (lf 927847086018904080)) (node (lf 10134659219) (lf 7181295691) (lf 9445818463007429755056) (lf 864791195287994408)) (node (lf 95119098552453) (lf 1728707) (lf 3350935) (lf 1008918479602712652)) (node (lf 26941189333009) (lf 1810637) (lf 13087473688) (lf 1153022668803866632))) (node (node (node (lf 110512261177481) (lf 8560226090190170095654) (lf 110512261177481) (lf 110512261177481)) (lf 1144019871287656606) (lf 1080994218402152652) (lf 864791194214252568)) (node (lf 10671546515) (lf 131405532717199) (lf 16577880247) (lf 15033794656)) (node (lf 31339370061863) (lf 2023641) (lf 3457327) (lf 9371954905720602493000)) (node (lf 133053122240674) (lf 1013431976714764496) (lf 1573027) (lf 7010555459613533536270))) (node (node (node (lf 43433863553039) (lf 9002947953457562779696) (lf 43433863553039) (lf 43433863553039)) (lf 46734412161093) (lf 1144046262788341966) (lf 1143997876692221976)) (node (lf 119309428007061) (lf 53331750395977) (lf 1108019664322756792) (lf 12886392886)) (node (lf 89462576903014139050622984) (lf 1777865) (lf 3539285) (lf 16376389748)) (node (lf 958485) (lf 1990851) (lf 6715299469142098378768) (lf 96768029491236)))) (node (node (node (node (lf 10000343173) (lf 6494001601647080685604) (lf 10000343173) (lf 10000343173)) (lf 9076653868811560468630) (lf 9076870068535266164902) (lf 1143993478645399568)) (node (node (lf 44533509398541) (lf 8781713142954398154832) (lf 44533509398541) (lf 44533509398541)) (lf 99135754527527676485861384) (lf 132507192074417) (lf 123155906297886)) (node (lf 86441664369572064459407374) (lf 132505178579145) (lf 9445881518900173848766) (lf 139651667968076)) (node (lf 129753983303844) (lf 1663131) (lf 3506557) (lf 7010510420318724866056))) (node (node (node (lf 22541666230281) (lf 9002776811174164250662) (lf 22541666230281) (lf 22541666230281)) (lf 1564735) (lf 16040960235) (lf 9371954874934276915216)) (node (lf 5704458261) (lf 990906280989769924) (lf 16846315699) (lf 123156577386536)) (node (lf 30239724216359) (lf 102762089264516544363790356) (lf 3522833) (lf 1080977173152399438)) (node (lf 1369121227842846736) (lf 778271) (lf 918841536971112478) (lf 1153051256106614792))) (node (node (node (lf 7379454313395251101828) (lf 1153018273038991402) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 141300197744817) (lf 62129856897103) (lf 112160387203096)) (node (lf 12282159239) (lf 8781650092016033906830) (lf 16577896681) (lf 13825065006)) (node (lf 57728185999399) (lf 1630359) (lf 3424567) (lf 9371954907919625748556)) (node (lf 466995) (lf 106994141370981130044981282) (lf 1597524) (lf 90169885884436))) (node (node (node (lf 113810124972175) (lf 1153049059767681072) (lf 113810124972175) (lf 113810124972175)) (lf 8412634141899923931268) (lf 62129856946257) (lf 6715371534432717832222)) (node (lf 1269787) (lf 53331750395921) (lf 17114816755) (lf 131953610063926)) (node (lf 97318121824393) (lf 1007709) (lf 3440993) (lf 1071979319612260414)) (node (lf 93694038668630720082395158) (lf 16443580645) (lf 8264825971336519286800) (lf 134151425392676)))) (node (node (node (node (lf 13221666949) (lf 1153012775078117412) (lf 13221666949) (lf 13221666949)) (lf 31339772715033) (lf 62129453998121) (lf 9371765723749927010320)) (node (node (lf 114908697059465) (lf 8781713156148537688168) (lf 114908697059465) (lf 114908697059465)) (lf 8560262142083443769540) (lf 141303419347153) (lf 8265060166213724373022)) (node (lf 999903581552459926) (lf 132505178546321) (lf 17249067201) (lf 17046683732)) (node (lf 61026184060971) (lf 6510321749) (lf 3441023) (lf 7010528434717234380808))) (node (node (node (lf 84122371432583) (lf 1153018272770555942) (lf 84122371432583) (lf 84122371432583)) (lf 69823216607263) (lf 15772246187) (lf 7526983234382605828120)) (node (lf 1237015) (lf 1062970472298815684) (lf 16443654372) (lf 105564391243816)) (node (lf 1035920284480454790) (lf 729111) (lf 3522841) (lf 1144037463540351072)) (node (lf 106114751766673) (lf 1826975) (lf 107214597963822) (lf 81373390077966))) (node (node (node (lf 10403045515) (lf 8560118009296671146032) (lf 10403045515) (lf 10403045515)) (lf 140750441922736) (lf 69826438094895) (lf 139648178307096)) (node (lf 10330573028832560988180) (lf 62127843434573) (lf 16443580633) (lf 17046683694)) (node (lf 57727649128485) (lf 6510288981) (lf 3539273) (lf 1144046255204073556)) (node (lf 958515) (lf 1876163) (lf 17047249022) (lf 127553281785876))) (node (node (node (lf 7600770206283894702214) (lf 1153035865762168882) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 5302198343) (lf 62129856716849) (lf 105563719843870)) (node (lf 10671579275) (lf 62127843385361) (lf 1711434936395595868) (lf 9371954895824997842998)) (node (lf 128105521160357) (lf 614427) (lf 3539297) (lf 96766150443016)) (node (lf 105015777091763) (lf 15906676933) (lf 86871082516496) (lf 101166881374256))))))
set_option maxRecDepth 524288 in
private def p13560 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xad61378337056a15842b5494b866e22e42ba83c49293033c00a450589ea14124a3c443091525161b3833892871174163494186d624fe1d683ce927b0dfc161493b878a22ec196455389a6144a1ebc3d70aa524e62b98338926f0ab4160492982ea084a491c35509dd23fe22d823b0a11235627a88f48f1b0a0414f458f843e248a2c5c0d70afb00a41ad43b381a20052155c3b3055515c61d9892883fb130c0fe45698a362352297c39f0ad10ec61d888fe879704a429743b782a21e32089c3b702250ce61d883ca85870ecc161432d865a0ce219ac32d06690f261d883c88a0b0ed42824117876e045a087c3b7021d04561db81148a0f0ed42834503876a140a285c3b50a150b261d982c8858f0ecc16342c187660b02162c3b305890d262be83488ac3162c2b045358b1614d22a6c58f0a990d262b8834887870ec41e1493586ce0f161d883c4926703e4498c0c9023d14261da850889130dcc24448d38456234a2c1c1270b05231e1df88c685530efc15448cb8252232a0d2c12b03490a0e0938282916b04ac45a446f825211ba139c26704e512e619884b88283049c0a04143824e050a1e9c3b907a50f461dc83d0879f0ee41e743cd87720f3209fc127027d04f6093813c8277049c09d427584ce09d216ac3bb05a90f561dc83d4851309a4144418b8252062a0c4c12903110b4e1dd82d285af0eec16b4519877a1462288c3bd0a2114561de851483a704ac0e941d1825607420e6c12b0399073e09581ce914704ac45148b1819a22c2091c3bf024504761df811c823f0efc08f4121877e0482289c3bd0a25145e1de851682f3049c0bc492f802a237406380f0925b006c15b48ab877e22aa495c3af020524a6087837f0585249e00b8059124b002c05e4923818622961b383b101c623f4452492186ce14fc456491f85620aea29fc53f0afd236e1de824711b5246e1dd828106b523b61df88ec8b2f0a6c1ad455b8ab6165a03ac07300ea00521e3c3b1078d04461db80c10221166e171891a8abb163c2ae45998b360ed42cc8504923b14b427748d991b20cfc19e88ae8913132c11584f0855712241608441055510561df824708290cde1968336923709fc14a4919898e13b246fc3b711bd22a606080de8adb00dc0714563876e08f4454416d82da1e3a2adc57d0ad914de2ad853681cb166c2b140db81ca0cfc06d41fd847607f20cec03d0339245e472858491f313a447c88d48b13162c2c448b3907a05b445941fd826e07f22a7c5a10b16153a457c3b5115d241e05a80dc841f0ec41d184f5120d08361068359041d22be457811091df0e2c1c188ee922b013445e45558b361552489c3ad122303e4083490f899a13441f9490d8702238a485c1db0fe524262d085678b16159a483c50511ce0f1a47ac3b5047e23d2478c0f911e10f0e1b282fb078524161cf84bd0ad1240e27a88e2920300e406e48ff86ca0bf41e248df91be03042bf81110a97156c2a545578b1e155a47ec5770a7b163c29e44c5899213141f948f3877a09142898399023d1506479854091f713e427b83f291f30cc427b84b88af70ebc18482b1056d0aae15582bc80bb15f42bd405b80b6000402e48d58852235247bc46108c60fca079c37301e523d622d850691b30ed446c48f38b3615ca478c3bf048223be06a811e91b30f1c2b9859b0a82166446c48d386e6234a463c0d3118d23b607f8073023914ee1b1832d0a7515662ad855891d70dbc21784f08a4f0ee41b5852691d313d445688e311cf15cc472c59b0b31238e1da84c3047a1412470c42f0959237e1b383c691bb02ec05c801491b70354455459587720eb41e845938b2a164a293c3ad0a4e0f4246bc3730462235a2b4c32d06be0ce445d88ac8a770ce406f85690b2a14ea46cc111068e141246bc0c901e5235626383bd08420fcc27c84610a21234e06680f2918301b404d45498afa152220ac4d30a25082609388d304120d6c20a88c091a7049c09e879f89921e7a468c0630735233e1b7835a8a5b04ac2964179881e05e42c1402b80560d6a466c36f086613ba460c033027d0756095800b03a91e8e1fb84348f3f10541ad44f3803e2302275c4eb069e13ca228c40108a114fe07185318a6214fa09ac12507f604d23cec4010f2f049409a427b84ce09ea3c8c4090869160e016813e8a5f04ec09e800907c6062a208c1250042101c09a43d787ae14bc2c142cf859e0e6a168c269005e0b44208828884ef099c010840704ed09e61338021080e09e215fc4cb04260d4427742b9857e0e1c15c4581917e0422099c125026514b605981a58966074a0d0c52d0b020f5a042c59b0a81020e0418009010906760ce87910f3a06843cf419d834a1e5c0ce8792834b06940cd87a29197018421d818a9193070c05548c780ea0aa2252c4a503911e360a981470f1923161dc836b0a460f42461c3b9060a0ac416a42a981f20472142c0ff00290a0e141828502850a8e154834d05452306133840304f522fe07d80fd002922f61b880f4917715d445cc5950ad10d061a383410a0922de1dd828105620c0c16a48b5896e074a459c7930f42055c3d3446f887a062a236c46f07c611b2458c22b06e603d2457c5050a9215f42d148ad87620d7c1cf83c6915703e408f48a9818a0442453c3b106020d9c1e548a586ce0f0a451c0b303a1) (ReplayFast.packedGroup 6 0x27fe391823f0db527f611c86ec93f711141f949c9939212a24fcc06b0dbd09ee1ff827a866b0bbc1378335078927de013814293eb0bdc4e049f3915223f44dc49af8702044a4d5c45d135d26a607e8106931709a4197835a925f0d4449749598256049c10942278a1224244d7404b819a012c11380f49297245c2454095811a025229dc4bd0a7515ae062856a8e8b1d043a2474385d21d0a47fc4c311fd24ee1cf893a8a3303144c54501935614044d44515877a27ca1e6c3ab079912de1b18958896b12d41f483e508d612dc28c448f86be0e7c4a540d388b2034c28342fb87860bec2bc8589091d134626884cd11f623dc28a42c185c609fc1604749855a1d224f9c32f04d20dcc263835a93e302ac052804f064116f629282628af7099c13583af06360ada116c5bd045a0fac008818b000e0f7c4f981bf03221e5c02580ad093e113c0df8267075e15ec48889f0845b0fac008818b000e0f7c2de81bf04c60644116879693e70fac00881bf03160652448c3af112113ee221859d0b2613fa1cdc4fb073527c600383eb00220f7c006818b010e0644052804b0f2d246611883731231224e25e83b49123099c13582bc88f322444348479112527ae18c82b68cd311a416b43b78cd227ac1db881d02ba1e624f7c26704d20dc415248a5806e22924f6c1890325279e1de832f04d2134c4f349eb8cd21e9c411814b107926761338269133927a61b9832f04d2132c4f3c0cd06b503ce11880f2928f01b43e3478d8a3625c221cc9cf089e10e428843b5874e0ed4196442d85f2251a186c30d0f19109e213842c93a70eb44e9437786ee0e0446f46318c621cbc179872a93cb0004001808693c7103c09e49e18cb218f4474865e92cf0ab427a89668ed301b43b449df882604f24ebc02d02751db611f870c8c271b8403686128ec7009c04bc40f027d02561dd83b90112025404b87630eda126c4eb48d989ea23624eec23d0d21276e1ed818a93b3008c04349d7853a0ca24eac06108dd26461af899093a70db41e841f986e613c20fbc1f9068e07da4e8c36f06e601623a9c45f0a0d1d2613f82e305851d163a4874505c61d4a3a0c2f50e811d0e16f82e50e851d0617482fb0e811d2616e82ef0e91273e21b844e939b0fd41fe84e880bf02c402f801486730d9419c49cb81aa0904091496785d211644208503067a0d0c1e28967058121062d085a30ace0174160833b07891e4e1b282fb0b3106260cc81888f1704dc11d88408f13062c0c846698cd2057c0a9816b0f1119a63348165029a1e4a334c6690f1527262328323095d25d600b805890131fc43fd814d101124ee1af893a879b0c141e6466982b2205a2fcc41312e917d62fa82f7060219a22fac5f905ea17d24e3c2c5138b0dd41e249c38a2a145c26888fa93830e841e249bf87420bd41e2407980f601e400a49bd87ce0fac235456387b611aa256c465062612b2142c563078d034e1be82c0819f1484122825e80eb033c03a80cf0246048406982848217243c28b410182020e2c08549bb863202b24dcc367078d26de03b80aa936b01cc23749b386a20d5c15249b18986083a1ebc39f07ad07ee0ef81fa819f033c45542cd859a0c9a4d7c2ad058914ee05b853a9293034c4a4434f869e0d44479411f87160e24122811f135b09142894995816e265229dc3a70a75232e0c888cb03312496000892493571b4411f8688935322b411e867c915b08e411d869a801f000c00780bc81bf22b406f427b803e09ea206c50911ce0f12205c40d08160d6a4d1c39f065926861af89a08adf15bc4d149a1898616662cc83c48adf077c4d045598ab215ba4d3c1db0ff1268e4d1880a934b12cc4514995874e26524d1c1db0fed26860f687f087a70c3c1e947bb8f761dec04a87c4933f014411380cd117923ae11284cb11d516662cc857281b700dc06d48ad8a7a15dc456499d86de10bc14f4995818612f44ca42b586c20ad24cdc1b308b612324ccc0610029265e0d9809a88a310ec2284995843a14ea2b1c5630ae5241e01b8906932715fc29b809a91d714944754989847e26224c8c39f0789263e0d9806b0135102620488fa931b10241fb83f2931708e44c4c06b0229261e47d8510930b0ff421b83f29233147c48c455b80da156c1624921806e24822c7c0370b1d03fe07f80790239260e144835a930301b44a7497f819a03d24bec28105a525ee13f893692f30dcc218823309e125de1cf835f05de09bc4a543d787ae0cb24bac02d0285255613f895492e7146c26384f08a8315041e248ed819223b446388dc92e3131c288450589861412216c42d07e525be15882d692db101c13d496b81920aa24b4c3af020d259e2b38578925f032c497496588b20b1c16283450ab70dfc08743b58ab613fa1a4c3b50186130c1a485a30a05258e1d688c492bf0eb4083411f86b2047a2a2c27f00da257c2a2496181aa0aa24afc55d052925661d380b712b1257606a84d3048e08424adc4cb09e1256625e832c92af134c123851892ab01b42b8495388b6141a486c4f50a0515961be85028ac70214472890d0ac515162a285650ae115ae11e856b11c50a4e1a282928fab117403787d492a3030c10e80e2929f09fc161494d86d6148c1ea43b381ae0eca2b5c5a30ac3152408a433591760cd21ebc8b90aea0f1a19bc3d7036d)) (q (ReplayFast.packedGroup 6 0x8b4476459986be1662523c367136128ee03482a89407155c2cf850493470ba422c89a292f708ec50145678b42159c4bd4a098292217a291c4cb0452148a4bfc4cb086208a42784223844625fa4a8c03512a1148e1b585231475034e47280e508b20bb4069490180a2291a3b1c369120115161238a0886c30da401c854482f7084c0bd876285870e9c1b041cf80da0b0c2b881ce843f030c10f4a51816a0402485c90b100d13561f284d50423074c108434587420d12212c4c706de10942784a4f9086057c41c436186c20cb2526c8b9087d102626385170812144a525c4c7138a07e21bcc017017903be1b380c306f103a607780e906b526b6091812106b20e644d6458f85ee163a524c3e9097d1e8e4a4835a89db132c1b984890f4613b24c7c3410a66263a523c373148d268e4d18990948f08cc07a48f9898e23e2522c373098e146c4e284e894870aa40068011010115962b282c0925f06fc12d486784de219a48dc36f123524461d7891090c724bc07a481b875e28ac15e47b38cf208fc35c429b86b60a6c07a412d825a206c0ac87b2825b04b40b287b2894f271425343f7899608ac1b9848909da0fdc4d747bd81920472045c7bd01161dfa430c86110ca11d44314a41819615f2467c3ab11891b2e29386ca8fcb10d426588ce892f0d841da420d892e27120f7c7e503de0832413c1ed104d28fe0ef8828892b12544e24207840e286249bc45905da13d421685850687039447289370686140a51ac367041d289e1ec840f097e13ba4a9c4f512a527f6019813e938b15a427b878c87a30eb41e8451d8a3a274a49fc36d127d268e1628572917b032c02288bc92f3003c492808092b30fd42754517898e145a3f0c50d08d9082610487dd03d21f82104c1e713f9081e10382088573112c15c493d8012000c029405f815a02ac08381010092010402f43d38a520f4a3f1c14b02ba20fa0f0c7e303c2203243bc00310ed24ee221889290ef01844c441338f3a0654099484d826e2132438c93b10ee11ec438493b88fe11f444a4307875e0ac41838a26922b232c00e879d0f2e06541ed887d80c2062a416c2eb0ab520a6416882903ca21f2416c1d71059242605d8100858b039447282c4835704dc0d543d586d60f52415c37309d9208600c81348fd3208441581531031150607c81208a330e8417b83c88a170cc425f437f85fa27121a2c2f70a821462162c2c7058a0d0c2b242c984462452089c11502260d141a3837f07020b24484850a839f15cc19f4171840605c409d4143839a073c00583e502851f963f481ed0fc90f461b5851d07a120c6263851b12f105de07a825b004e05dc09f442b819a132c2154547897a24ea215c22b12b11096215842511f50cfe08a8113067e28d219dc5471062159c19d82c68ab70e8c1e4445380da0214072893d046e145c229855a887f0d7c4d14065887e01924aac2e712a928f614382d685870d9417e806d058526be25984be868308fc1a048a987460d9c2bb853d0aea164c27f853903de22a22b6c2210ad90d06042834100d626ba3afc9050ebd0b0e13f82c28ae30bac49e433985fa0ce21d8c2eb00da0d941d8827f0ae60b0c0728570947710c42784a37880a12fa4c4c1950f3a06421a0c8e5010a08fc1a08988941b004c00380bc915f02cc506456187fa12fa29cc1e909fd142611f853881a714241a180d28a7313d43a985390b460cfc02e8a248a731d4c2d180710ac1044629c853d010a15dc088421f843e07f21bcc037146d0dde180858e822326e41bc8110850b0d9c060823d09860a141bb8379115d28e621782a293e70d9c4f94a37843e038a49ec0e5010a01b408a8113068a24f243fc0c102290aee0eb887e813706bc04d42b388960aec15c82b300ca065c0ca81bd0821288631682eb0e5125be17e82e30c5d127e24f8a2084fb114c13e896e92cb01b44b2492d836610b22adc55b068a0b1a203c3af089a066420382bc821324b4084429580760a524bec2b1060625f24e2c03901350b0e2a380850ace15cc4e282c2946b0de41e249c789a6090c28b484f821e156c1bc80e50ae624d2418c547010a159c2b989c68f671ecc418814b109d1b9622f86e494070e8450144d189a2144a519c573067128c620881988f0f1e1c3fc814b0ff928be00e8a00945b112c0e18198925b0ebc1cb892d117d28ae1cb8106928709fc4a1402b805e00aa46fc3a311bd27ce1d189f29453013c056497b85b625ea513c44b057528961d183c69447008415243ff847a1bba139c3ff04e5283e124851293030bcc156898093fb07bc40749ab940a06624b6c4f50e190b7e16f807113551bfe0dd81908b170f64507439b87de0fac135839a81fb03f41c980cd12b2262c2c588dc8cd30f9c13483eb04d619a21fcc9fd0dfd09de011807c84eb08bc0dc8262804300844b6401b84ea09cc13b801b07f2061a510c4930a21287e0d78804943b00743cb4a1b8166074a50cc13b027a00c43cf4a1784a6204a032c065031528560928129032120b60ed882c93b7276c3cb4a1381660842508c43b089d283e1f1844e941b007405e420d83d620b2068c20d042a03440e949f7830627dc0c34a0b8bee06cc3254a0989a6145a503c4f50e4528161ee83e9089d280e15682dd08be210428449c185ba2702130c1c70a420982500c4050f2d) (q (ReplayFast.packedGroup 6 0x75e0dc800583ae00140d2852d03d9001600281d783be075c16f81e503d21fc4517880a83bf201c48581dd03be1f74517880e85bf201c0f387da841328bc1eb84ea83db07b43f981eb0fb907b60f281e70fad06960d281ed03d21fca0d2c80f03ca1fda002c2b5041206940028a00856b007450d83dd0f2d0346068855284ff131c289411984fe094c12c81b902320ad43d982c9898e144c163c3890732041a160c9a710190ad60dc86a8823306e4354827f0372046411286ad04761ae208cc259023e054c26388f30232041a155c45b11fe0a8648b842c84ff096450b40f1819203c20ecc5730a31026636986ef04721a42049c85b10ba0764437409181221e0c3e5808f10010246048809301321dea048c77f01221f12108c50b09d1035e4ef888081a313dc26980d1138e104c09f800b01ae08420dbc1b71436071a085c4f709f223dc0854267819a0b22132c3bd085627a41324135803a04d2132c4f709f20e441de80cd04560dcc24484251496109c20584ec84c30cc4197898c847f0cc41978984842b0e4c1c2810682ff05fc09a420b8516016a0fac3f5093610d20f9c0eb06f107be198833303a501f61b183b480230f641ed8468801b0034008807c83a30d5428782d2839f221c0f4889c838f28fc2e641b783de079c0f281e90fcd067626584c7049d050e105814282d30c3c4a641678702110c454415b81e624ca0abc3a10b1d054e12289ac829f0e8419a414b831e11420a0c669000d040e00c810281fb0e3407e4113874a0ad206fc5330a6a02142bc833e81a7034c06f88b302d2059c3cc40df81a61e5441c816b1085034e06980df02a2054c3d640df81a61e840ac885e81a7053c0ab81550f4d01fe069807f0fd2053c0ab882281a7034c527815b02c620f2069c819102e05a440e407f828e0534504406d8f5e052c417405587b62922009c5f50bee19c417c8666800f001c29385d0800f176c02a806d0026001c00685df0a2a16bc2e882450a3e145c13089ad136a089411785f90b76170c4de8215038e174c02c819c8027004c2ea80df05ba01fc22f85c280db004c2ea806d0b6a037c1d082dd0bba0f242b980e505be170a036c5b501be004c02a82150baa174c1b289c10ae603943a480710b85015600980df0b5a034c02a806c80ff13d403f405580aa16d417585df098e146c22985731059015602a82eb09ea05042ad856b022615cc07281b7130217142df88eb0b8d06de17581130b91050627a82eb0b6e01fc22f85b280ff0e8415688410686140c2b9833d078901b61e08327001a004403f80df0b5a0bac1ef83eb089e17542da85dd00da110c3e940d380260f0406f8267000e09a40068141064e17542ee81b701a6174c2ef836f05420a7c28a843300a505060a085d083430dbc152414191e2178420d85cb0b5e177c2618a35046e0b8a089c07108be08fc19d811281a70e844b3405580da0cda009c1a101be16b417580550bba06dc2e9855b0aee14f400985af01a616d42a8845681a70d9c1b7826704d21b742e580ef0b7610cc4a882a48027037c0d085ad00aa17740db85d30b720bac2ad857306de0fbc1f380130022003406985df0a2a279c03f85b503a2172c0a0806d0ae2251c0fa87c281a70394042896501a616d411b8932836f0f0406f85ad05d60a2c19485dd0b5a037c008800d0b8602044de87d480ab06842d68007065e00340db85d3075e17440e785af00aa00e40f983bf01f2106c1cd41f38b5a037c008800d00fe11542da41cf81be16b41758011001a08c42f0807f0b6a175c3b4806d039e0e7c4f487c9076207cc2e541b7862e26720d0c57b0342178c2e941a181be177417485d108d616bc0db85df0342039451941a1912211041d7827f0aa20ba41b385a70112099c13282c7058201a41be837506f60d241e285cb0ae615dc2bc89cb11ca15742c485b50a420aac2458509098210740d0455188ba170a290c4590ac911ae11685d088af030403682eb0676213a22ac06d0ef5106e008800d0a42091404089ac866f01bc2d9431b81aa048a15cc31b0571026e037809a85c7003400882e2866b0d7c19a426187d60f9c130846a85c702042a042af81ee237a0dbc57b137a147c4b8839912d10686157845508ae11f40d0859b0aa200f40db42af85c609fc16082ab055e107c20d83368bc7099c13583af13d517860648a428b9b20a441381e9105116e6028843313dd16c628f85168a2b032428a4215863e267206fc0df0bc105de0bb821481bf037c2e685e307de0f7c25f84bd020228343b789e887af060441040df81be149c2f240df8bc6037c4ca85b081bf037c2f383ef07be12fc48c40df8bc60d7c06f85b1097a23a41eb85b9016a235a06fc5e306be02dc061821d01bd1b9e11d89b08dbb132c1df80d5131517061c183850815166e1b2859a8b2b1ce422e86e686c303041b04529889227ea081c17d140103ce08186dd04821b442e083a301e6091411b86110dbe1b6418084f513410236046877887a72804274410394ae14a44e98a570a5203cc07c83ad0b2a0f4c1a882a912f2040a52bc6db048208dc52b86d10986141451a859d0c9222e446b80b50db2296625e843e94af091436f45c18a4e1b6a079c0f30c92091436f85c1046e14142ce88b914ab12dc36c4a53846e26c22e0c2410da103ce06485c101e6) (ReplayFast.packedGroup 6 0x89437b85270462086432e81b10e4207dc34c42598e2a055c31441b18462149c112865d045e08642d8851f04fe0e241cc810513be02d434c89f306861ff209dc13b04a60954293822f044a06c412c820f0db60e8c1bb8610836308c432481b11009096620e8804841f06c4234413b8a4e08bc1188225043204ec177820f04b20b22177c527045e08c4112821904be147c107c20f0c9a115c1a380c10d19083e177820f06f2265438e437986ee18942ff88e90c55083e4f0865a8277149c1178231044a25a40808399016a0de412c827f041e249409d420f841e0474409420f84320e8c20389f3041e0e5c1bb85fa880f19343248397915a21321bcc96907320e5c1c68101075e08541178407143a0de40cc405f875e0c6402f44578c9a186435686f30d12030449042f785ee115a23ac629137e188a11cc25504710b7e0ca818b05be0622237c2310c8911a609b8238884b01a40f441a7828a069a1e5c8ad0a021b7a0d3c1af026e069a108c1450cb61a5c1088626874306bc11cc239107d0a1611d8722834f20ec1e589df13ae215443281a70f9d08e61e589df13ae215c43d81a70fa105460a8880482d721440ac889482bb10940ae877d02d61fd20a8c2850c2a06d43754147828e0e843f18150842300dc0d7806b0efe08e43e2413d827a278c50c83d9099208420a3c3a10f1e051c3cd43a18f521f8c4124327864e262210fc21f0ab212da1a3c53b0df50a160d781b10c6908e649e827683ab04f409d83e503a905be1d0816e841f17f433d867701c61a3a0fbc3a3050a27cc4dc84690ae600dc2aa8617026e08e40ee81f683b30d040ec41a98a0a12f4526859c82df0bdc45240e386ce28942bb853d0a9a15cc47284f5043206bc01b80db01c607ac1a3816f0a0606a410741fd843e08ec501415f818a07f4481415d884a057c0ae878488d700dc234441d836206d4307414188861072006c00d028111a61b380c10a7e26e222bc3010d411146283850508b619ea0e6c1b508a100ee01d81cc835706ac47f409b8076026a22ac3210159114e4b78a2088a306cc3554447923a0cda21cc47510d9108648a80a483d300dc0da81e887df0d8409e43ab8476197a1b8c44913d90d4e239837086970d4c1a541878466061a178c2f10755002e210800a86970d2c10840d1848603421b0c4c906c1072e1f781ca81a7051406941ab8a9e06aa21ac313136d103e154840f0a81038607088fd078910b617e82f70e4d0c6e123831a852709b414943a7836a24da177c3a705dd109e17688c086e30dc42ca44258efe200c0b287ee883b0ea40fd43ff8e1a0ffc4ee868a883712dc312440f81aa092a05fc0bf14750e96034887e85df0ea438842dd8e5e0e9417782dd0e51088e111873c87f706841904355869a0d544e643ab8e8a1d343aa82db0eb50bc63a082f0803300643cb439b924a0e6a084c3af02110a1e00c841a83a30b4c0e88287130d0e9639582db0e6905d648783a4812f0ff44ac4033802e0eaa018c17507f6278c2078097006600c220dc9d107a50096012857c882f0064500405789ae137c2cb805688270dbc13c403180621f92205c0eb03f10166004800300b10fde007846e87e30efc3d143eb92920aa21f3c3d908e10f7e114895a87bb132c11a43c98e7a265433243b1924a27421d5c92500a50e9620b898681f703ec05e439f89d625c427b84be80af015c02d837314810c961458324873703ac4ba437986f206421c3c38714550e2e075810087031cbc39d826f0e550df61fb833685e31d0c3a382f10ea10dee2f986610076191a038c37b0c2601ac038862e86f7180434e806f0cfd0de621d806511a2062a149c03906d2157429e829282a3054440f42238e5a09bc398417b84620334265822307ee05ec244403d86f2181c01e862c86f300e401b86ba86e30dc422d84590dc10dc6372873683fb167c2ab81fc85c3113c4f6429385261d8a0d5c1b10355089e22f82e100de089a135c1c10a4a0972134c1c10b79001e003807704d605020b8c51b04d103f607580fc805b00b40b8429b86e20a6a1b0c3e5144d09a613484a6825b146c47c40fd81da03f2047c03502590236173836081171eec045808f01190dd62668a0e85970b2c1ad42ad855a0b6c4a7436588ca1e321b1c45f0ace1d4a1a4c7250dbe117438d43438dee1bac09b86c681ff110c07f433f888e1e22186c42f06de0c3219bc33704250cee065803f01e90cde1ad879f13f90cc638789770e2d073620f8296818f0eac182891e80c711bc4ea8062801708ac00383730a36131c1de842f09c215a447c8331039a002c063898284cb09944b8433592ee1a0207fc2f5091501ee07f807b00290cce2168710865f0bd4177874a864f00640c84317898e273421c40db8442036a187c759098625ea174c45b1259042e08584d085c708ac265882a83cf091c085841483cb239c2ad4087805e021a0e7c1cf110e07940f38833145e1faa0fdc4f50986031411e88e30b3a167c2c9855709fe14e40fd40d380fe034c00c879c85431abc10e864684d709ac1504067870e0e2c033426984d209ac169800685bf000c50042a184d20a8400341cb87e2133c00a81cb09710a8618982d4823b27fc34b406380c604720c3c0510866061a089c2ad022507b608c825a83d30c044c988a683bf116c15041198232)))) (q (q (ReplayFast.packedGroup 6 0x14203cc0d1018a0e8c00980bf01ae08dc06f88d901ee25a407e826900f103f632488d3016a03f203cc07903b21c5207ec9050db1037e05f82690cbe234c45880b5006a1b7c3af806b0602037c0af40ef92d2040407e88b081c7132c1b980cd11a602e426a817681af02fc0eb825a81a303141d180d102a226e2068c01301ae02fc13480d10be203864698625016a0d7c31584f50c4624ec31440d7885616a2068c10112d20e341c983af1352004c47880bf04d2003426581870be1031600980c3817e090c28f825d03720342028c3670182040448381aa803727e443f40138a4e004c37a8013017e014413486f71222069c1d186190602030c49a85790b12006c37880cf01e603142a040cf8366116c07f40c5884a06aa061c0bf04d21bdc18089110df21bc4221864d01f224c40ad82370366116c4a5895280a3004c02886f480fb12f405b807c80f708dc15740518026069c05f801b00a201ec13486f680f70e8c1b383c70ae6239427a807b0bfa23d43074051838213d41d186f7001a014403dc6d10d1201e618084f503ca23d2028c0bf0bfa17bc30785ab121223d42d1805d0786186c45e88bf12d2189430e82f51321006e00981a70c3e02fc13486f70602156c2ba88b9020202d452c86fc802702fc03d82691222006c00981a700a204ec28285a10b12189c08f81ab01e61c841748712803702fc03d82691222004c00d80790ce217dc333864b14160aaa03cc4c31222004c0d3890902b625ac46b813b0172189c38982270bb6176403c8718803702fc03d82691222004c0d3801b0ce501ee05f826900a2004c0d380e300f6030c06284f50d0e1a9434f84510366077a062c0c50dd2050437540c580d6094439080e10355030e3018635028218ca03dc051034e004c07180bf12d2094407b825b035614140dc85a30a92030c06280cf022d01460d380130e45006e0d380130ec21d5c221863705f21bb40d98373017e1d7425e807b0d920464028874f0656006c433407b8dda051410d813707de035a009c3a3021a004c1b3807b098606a4077891103da28d437382370daa055c0d541ed86ce130c31186290c220bd422d823b081906a605f81ec81df265434a407b80260d9c08681a7017e01ec134862b144a15dc29e80ef03560464079821d0ffe06cc392407b932a1a8a009c0bf04d207dc0d381fb122206a403d8013019313d41d184c30c9219641d5859880f703e448889091262056c4b580c911ae08dc05a80b90a0a16742d085a31172162402e81fd14b217a42f5871100f60c3a0fec30108b606cc4c88332835317c407c893111ae08dc31280b5035107ee08681a7017e094412d81ab0372030e128821b018507de05f8269021a069c315869b03ee235c32f41f7816a1c7c1d1835f097a10fc45c8575078a0c0439241ed94a609aa0e0c0bf04d1061e05f890906e623745208862821b04340d381ed038101462198901030e014401089b283db02fc0a28004838309440d5c0bf03d9069e05f851f04ea00120b0c8490f36058440f4115819e04520c1c18306c227da0b7c4bd0585057e1808996829305243c74153906a22240b087b482770a1436d40e381c608ec11e868681c70fe435340e18476116c0d540d7908a211c5028560819f1b6c313806b0d2d030e34c867d0d360f2c22d80d70f1502fe0708153045e02fc0e080e10a4a097c11b8527019e23c406186b70d5a1ae4523846e8187038405f81c10a4a097c07982370a4e033c48888f10462030c391865b0dea087c38e40c38186186432680e30df1030e10c80c303fa04ec2f840c38cbe18ac38b80c302dd04ee09b81a7035e08e2070c0bf01c208bc0af40e18a4e08bc1188225027602fc07086450cf21adc1b386ad0c0a1aa41a286b281c308bc0e080e083630f6c0988370827702fc0a2813b02bf04040e08231122a1084464831f073504ee05f85250a4e08c411281450382038409d85ff02be1a5c34481570d2504ee29381b10a4a08c409d82310432287c32480c102de1b520d8c231044a17c430c89950c49057e0a286390c7604dc1d040e1889628c440d40bf84320894118822f017e1ab432280c30a761ad205fc0e1017e054e1178231037e040450a8a0d001e054c00b891507d5054e08081bf045e108205fc0bf01c224442938231044a196c37a811f8a4e189c390871305f2110c08f872303fa1b6a08fc2450a3e0d3c0a985b1062e0b3444c40bf81c2244411882250432047c37b86190c9a1bc40f480bf02dd047e07083a31222047c1b3825906ee11d40a8c5751172106a08fc9110a4e08c432e85f10026195c0da8443023e197c324845b129623fa08fc0f90a3e047c083413b84221b6a070c101016a149c118821901c2197439089f30d31038608080b50a4e089410c8151036204ec0df822f0202057c48a80ab05b2108401a825502a2089405a85270432030c070820f0db503861d1836701c1057e0a8813b020202d40df8527044a086412f851f02be06c634489f30de9057e0d882190d2e1c8c0af86da8363086405a89f30d3607f433e415184620894326813b037e08bc50a815104aa0894118820f0c91054611282310a4e097c28f864d0cb60e8c31e85af0cbe08f427a84c303f61e4c221865500be195a09dc5270462086409d81b104aa094c0a8865d07461a6423586288363) (q (ReplayFast.packedGroup 6 0x9c0228029122605740ac836d077200941c7876b00e20b5c008879101921ac205dc0e10175032e070815906da03d406580ba82bb0eb44d4827682b308cc35889d3071614741d688c502c213941158233127e0db40ae86210622244c2368353049e0ffc0e8888b0f620564425415d93a624fc1198089094a13941d6815d03121e5c4d483db031604ca0f0c42d0c61036e27483dd09d502de05b80da82571c1c4ca86ee82070f5c08184f081af04ac21e843701ad070621e84a883530a440e0888280a700940294189803a0402071c0e302c905c6251849b02e9017622f805c82b70d941ca851b08ca05c4169835502b5057e18f88e082a705ec0d4403b85fe00ea04dc2e7013504ce09981648257062406b4051838a0142089c2db02250456172894281df03bc0a94047808e00fc08a8106822304ac259811081d703ac1cd400b81c2002a0adc15f02b5077e139802102e9076607080f90f7a003c0aa41998da601bc3824191833209e40c8403d807a0dea0ebc7b909fa1eda0eac023019d02162138533010a03944aa41d18eea1ddc10341a3906e068c42c41c38a361fe20a2c14500fe0edc075823483830a3c14687aa837f0e0c1ad41bd84020752096c1ff0259033628d8831098e0ef41b980e104ca0334115848905c61184130837c8377146c232854481ef060c0564051863e28a2025c35901ee22aa024c0510092120c02541b9886212aa0dbc411033106c625e873280d71bfc03541ab85be01aa0d4c1b100d5069e465806a829f053c0354199857201aa0cbc30700d5065643b806a832724540354191945a01aa0c7c2b300d506360c7806a830f06340354185888a01aa0c1c1c300d505ee0de806a82ef112c0354175833201aa0b6c44d00d504c6098806a82cf11240354165832201aa0b1c1bb00d50586003870a818b03140ba415f818a0742084c0c50211056e06289c282af03141f84155818a0faa0a9c0c503cd054606284c482170314085414f818a14a20a4c0c508110506062894882770314522412d818a04b209bc0c5041904be06289c4824f031424a411f818a0eca03ac0c500e9047606288ec8233031447d4117818a160208ac0c5117d044606283f2802b031400a410f87b60fa425f81b6821b054c086816302ca1eba086c16d105d03fe150821b0442193a07ec3fd135d01b60b0806d02aa052207bc4c70996092a079c7f9101a078c40a40ef89a6049c095824701aa085a071c4a1011d038600385ce81bf285403540d7832601aa068c3d90ac5033e06281291331032603f841709dd02ee062895f020202ec45f40c58ba2001e003806a8187065403540bf897a053a058c7070e0209bc381408f832e01aa03ec6d30eda1a42035c6cd00d601ee528890480f307843fc406b8d961b3a02ec2eb06ce0b1449c4049835a0124025405990e221ec450848711350146028886910e611dc43a405180a2120423d887880a310e4435404b88f211fc242889e809311f424388968037023c3c1400d88a60b72003c00d037e001c05f85bc800f00340df80bf009624bc122824101e6244408080f9020e0eb4003805111da02d411b80490036016403580790b3a168c45c805d00f612dc4a2871c80f70b644db82f080f3254c28286f680d71c8c198871e80b30164035866d0e22194419780c880d7196c32b89770ca9012647688c7001e10844ba891500920faa02cc06b0ce501461f0812507da0b82025c0bf001a06fc131851f00a2012c02c85270e46196c390871d09ea01e4389405f896e1c42028c04b00a101660258051001a06fc05f825b046e040405a82630a3e0e8c02c807d0d3613d4349869500f21a6202cc06b0cae1974221807b0cb1014600681bf020225a405883af1352014402f812f0179012e0068373017e0cec0df8a15020208b446e89a9070a242445f896904b6098c28f852704a2132c06682670096016448a80aa80fb0d9c08889b9018203742b98035010a0e94052407b89ea0d7c449406b8cde19ac33a835f14b222ec4df405f867e066202cc00d037e02fc19083bb066e286c15a89aa80a3014402c80a5015a232c43b830913ca276c4c4405980b20c9c0c5843b07b600640cc405193760c6419380ab00c227544be89d880370dbc0278433030a060c1418a228027178c02f400d8a4e02fc134801b002623c434b800d0036004c478836707460f1c2ba88b9096e1a52006c01b002623c434b801b018a01ac028801311e2003432086430c7e18e422d80cf0b0a1634472805d121a0cf44df400d818a004c478800d0036014403582f7017e0dcc469817b016a038c12b807b065601f434c81b3100101f634183350d0901ee469842b019a0dcc265899f117a23744d48383070a0a6c223406b802601ac478863c80a3004c47885ed00d6030c070401b80a2030400d801311e202fc03d826b046e04542a188b9096e1c7203dc01301860144060801b11e2047408a854b0b4a1c8c36d88d50e4101e6221807c80a3006c028807909ea02fc38986db075209a438e8721097a13ec46a40798026006c32d806b899603ba028c01b0026030c391401b81a203141d18079137215cc2ba88b900a2006c1a08a5480370e8c4dc8573010a02fc38b806b04d608dc00d406b8dbe0e8c4dc8573010a0304035810f02ce1c92028c3a3137215dc29e896900f6) (ReplayFast.packedGroup 6 0x7e40ea850b00ae1dcc04a8766801b007c05f8101041205d404b80df017610ec0a88017001a013401f80470172039c07681f9019e170408b400d803e02fc080820902ea025c05d843b01be00344938013089d007e05f838b0202005c05d8009042a132c05e80eb01ae014c020801f019e0184057891b13b1014e029838d00b5007e1c582150202005c0558299053a007c0df809881af040446d819301e903162b081c6817f022c0c98100817704cc0c48164814b02fc05d80c501de268c06b408b814a022c06d4119817a014a089c17514220592059c247077e02cc0e981ef116a12d4167895682230a04013410b916e009a082c081091e05c2081c1a91109020e0ba81b7032e24440414007800e088a064c007019103f6003812a81f7001c0cc40f7800e06c2025c007009501f6003807c81eb001c20740f3800e0e02078c00712d903be00386c081d3001c0e440e3800e1cba06dc0070c41035e00386bc81a7001c38240cd800e1cd2062c0070d8502fe00386be8177001c36240b1800e198a054c0070ddd02460038702810f001c3294081800e1c2203fc0070a5501e6003824c80e3001c369406f800e1b8a035c0070d2100ce003873e8037001c386401184061e1a006c011001a249c00d813502b1006e0c18011001a249c00580b509d6006c254844102ce287401981bd01e5006e0c180bb00de05d403f8a1d06260f9a006c36f085e0032008c00b00aa01ac0bb856104f60f9400d818300220c34238815e802328bc0c189250ac20f9409f80b5124e0042037c49301ed00460038441028e0042019c007076e004200dc007124a01ac2b083e5027e05dc13d8a2f00aa003c019818b01c605941ea8a39093a0194069801a80d701540078a2f0316023a02dc383020d00f6200844e805f001c1254027800e1c02011c41f05fe0a52006c00701b5002e003802708ca146c00684c7001610c427883df1062008c07083bd02a6042c1a5824900d600f4017806f0c4100be08d835b005e016c040406f82ca030c0be8493012101ae005802708c220c40c5805b801e040201ec00d0a36131c005843109d20f7c0ae806a804f003428d84c7001610c4274802300dd002e003802301c2003428d84c7007a002c11a805b09d201bc003800d0a36131c070803d001608d402d84e9004611840d589cd000e008c01e800b046a146c00684c701c2016c27484610356124c2328463077a042c285811101de08141ad8071004e06340c5800f00f1009e274802702ca040c0544071832a021a02dc51b09c210a40968148801700f4006851b098e038402d813b09d21194005405b807a008c28d84e100b601be3c684a909ee158202dc00700b600f427080cd004603844ef806f028a035c263851b09c2102c05a846508c60ef42208493047e05dc07b80e909e628e4168808b0c4a182430681130c1501be230846300b6008c006851b098e035c4e6811100f1016e01e84e1001a146c263818907a500f6070800d12e604bc248802301ae00344b981350201008e28d803d001a131c070813709d2060c011805a804f001c04180710f8e07740ed87bf145e1f02011c51b12fe131c278822b09d20ef406a8247082a15140dd80ef06360e4401384990806008c151405b8a36016c1b28389073213dc037810514360b0202dc007010601c43e6403d81c2003401e851b098e04dc27882330162016c03240b1800e146c00684c701c204dc278803d046613a45178103146e03c407d4065800e1ac202dc0e1001a146c263813709d213c401e83bd046604f402d81c303b607ac0a68809134a1f7a02dc7ed03b607ac3fd89a50fb100f6003851b001a131c070813709e205ec11a400d80b600f400683af031d003600380e100b600f40ad836f07a20034058405b86de06441e8836f000e1c0405f8170807b0384093851b007a138c032805b09321e3427b80fc80cb059c249839e807b0384093836f069a146c26383d109d600f402d816702ee127c249818502160464062839501ea00b40a1856e80b70dbc28d83d10952272406b8413004a0194061403d800e146c1b78373094205ec01e805b03ad03f627184bf02a60012058c51b0162066c27180fd0576221a0cdc51b113a12f40b840b181620dbc28d83d10336272421884e7039d066e003836f06e605ec01e805b0f0502c6003836f0306077c28d80b1111d02fe0038709017e1c0a0b8c0070e0d0576218834b038a12b42638831000e038425f83e501f6231c080805103120a2400781568177061405d415982e203da08bc1f5015503fe00380fe8013001c11a400381c20024001800f022d007e057801e82ab058c061412385ae0fea07dc4f706e9008e011893d010103d62498a3d0645034e0f08620817b005c1d8401982fa006200fc0bd03e6007c0d040cb801e062a064c3c90ded00062938000817707040614099820203ec083407f830612ba013c02706b501be2588a3680cf08a415f405d87760b2a022c06f00b9010e07c815500ce041a014c1a3033e066c429402785a2048a012c3af0579004636286bf0d7613d425e8496800305641d688c513a624fc28e80e102c2244c06580470c4202ec0008043004e12940e68025099613640ce86b101a601fc3cb801101322182012c51d075a231407081610196011c31080bb008607344e9893f094a))) (q (ReplayFast.packedGroup 6 0x15b2007c00b000e0024048803d0002000c032803700160364003802d0f0100360b4896101aa0174014876480170f4400d80090122000c03280d3001600341d38160801700244b1802e801300040018065006e002c04088cf02c206d4489806b0182003c0048305010a034a007c00b12820202005c3c100020d9c0018065006e0364005802d05fa0ce42bb857f0af2157429b8589002201c404d81af01a6065c0b08029001e1e92008c3390afe14dc03481e906fe05840d68020801f11cc0da841f0046007c13e848c801701c400180650002003c0f48161032e002c06980450035003e034810b01f5000e0098035007e08a404883af001e03e44958003002a006a001c03502c2003c03881b30026024407c892b016a0ebc00080030102229c2bc85890aee0c0422d80450916034c22082b1123e00941498018801f000401a81610006020445385770a7a0c0401f822900d6040406080b50ec6003c008401581f20c6c059895c8007010c01f8229006a05840098091008e005417682ff0006034a00ac043008e004c048891307a200fc1148035007200c4001c009122603841b583d1075a0ee4265800101b20ac40638111056e05b4461801d00f2005c285802b0212000c00a40398002244c03583d1003600d40b080390081011e0098091122601ac1b580010832003c26d808d079a034a021c03f06d60f4411484cb006a058400084ef001e00e417f8913003601ac020c98f00e100fe01980a8806b004c048800b0002233c04081970036034c02280708027004c20c800f0862058401a808107a2006c1798001007200fc2ae8587133601c201fc00106d20a5c01ec26f02e100d6009843102c21064007844307520bec0d980708027004c04085190aea22e400084b702e1004e1d48033015208a4265852307a20dac0b0801b01e213bc22184bb09fe1644489806b068201c2008c01102e20f0400089450aee14f41b3810501ba14bc13680350976248c0094033800207c407e4001810e009c0008080804f01ec0b84015802a047c5094005800a0f444b180270063058403e807908da20441a4845908b61b5a013c3ad06d6009c1e7402f81120c9200fc089003d00b6044820a8053022407440278622036a002c00501b500860bb8082803f0a2c194401d854e009a00cc303004d005e138802680230dbc013400f8866009a006c31d004d002618a8026800f0c2c0134005800a002c0034005800e236c07c810112be24440068077001e0494010811d000a028404e8163001204d4151802705e21e0c07f8102800b0014080800d001e24440988011007a015443e4011801e040407c80b512be004400c80ad05b202042a3817080230014007810101f2041c092811d115e007403a800d000e01dc03488db016a0e744af8911009a012c27588cd0fc20c84056817305e20c84013802100220c8407980171119004604980c9078601242b985750296039445c801102de1b62008c029022a03da007c00d034e001c00688db0202058c0078129023a0024087887c801f001c46d891102c60404047801f140a0474451800901890036006804102020044006804102c600b407c895f058e001c1548359001e1444006804106ae0d443de8101070e231c48884db09e600bc053829f12e900be0518122805b003402080f9000e058c46d87bd0012069200bc721019a1174037400f801a010407c87bd020224440688017139e0fdc047400d801a003c00bc1010023049400e81870085003e07c800702420e1c154835705ae1434488846702020d443de83170196023a006c38705520d5c16a80170115001e08080b501f2041c1c288c7000e060c21a800501be014408e80110976003c02a8431001a00742028a3702a20f94238828902ae0d7426e84a9088205c407883b48023001c0c180df0202003400e8075005e001c0c180110186037c080800d003a01d411b811d01f2041c0028051004e10d405a839d070a257c463891101aa003c0ec8063031601a40dc83e305b20a24025815706ba00b41e285730aea039445c803101ee0ab402f80b080630cb40b8402d8066038c0668a0706c601ba008c0070306037c080800d003a01d408e88af000a0b1c46380f5005e01cc0e5814f0272108c033400d800e03d40c181a6800f03e44af8101122201fc07a807708da00340088163022605d401f83f504f6013c04f82f100b2001c447401180ee01a407c895f00fe041c0808005014a0274016808f02520474008806d02f20432008c009002223ba016c005013a24442c585830f0d003607a8073020224440068055031600f2006c91101f2257c07a80770202231c092801d00ea00c4016817f00d201fc017804b045213a400680a5050e0dbc05082f102d61e0a018c911020203e44af807f01ea01cc0928107023a22bc00e814100ea0e141df8047005e00f4275804b0062084a01ec055145e00f40aa4047820203e44af80f500e6049408e88af003a050403a8187000a011c0c5404d830210cc22a404780fe015401784eb009624a2020c0f912be24444f88004807f069c04540178202005c04f81d8803f0f841f680df0306113a009c2a5004d001600f8004801b02ec00f8101017e005c06f820902ea10ec04b8151001a004c3b882150231004e06d820902ea025c06f843b02a2005c05c80e71056) (q (ReplayFast.packedGroup 1 0x27d42bb853d000602dc03240079282000400180330152132c032803706d6002c06c8007005a05a40b081b5001a01ac0608369001e09b401d855f0a62) (ReplayFast.packedGroup 0 0x40138080800300140b8800701020024048800106ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13560 : (runProg 6 (evenMask 217) (s13560,get4 s13560 0) p13560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u26 Z1526 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1532 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1537 26) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13560 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7337 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1388,(R u113 Z2555 113),(R Z4774 u32 32)⟩,⟨⟨(R Z349 u87 87),Z7745,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u107 Z1815 107),Z2852,(R Z5226 u87 87)⟩,⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z2069,Z3211,(R (R (R Z5708 u29 29) u32 32) u93 93)⟩,⟨Z1031,(R u45 Z2311 45),Z3769,(R (R Z6772 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7424,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z1427 26),(R u124 Z2659 124),(R (R (R Z4849 u29 29) u32 32) u93 93)⟩,⟨⟨Z389,(R Z7847 u64 64),Z389,Z389⟩,Z1885,Z2882,Z5288⟩,⟨(R Z774 u80 80),Z2096,Z3299,(R (R Z5743 u29 29) u93 93)⟩,⟨Z1153,(R u45 Z2331 45),Z3884,Z6819⟩⟩,⟨⟨⟨Z174,Z7523,Z174,Z174⟩,Z1604,Z2734,Z4933⟩,⟨(R u43 Z519 43),Z2017,(R u43 Z3011 43),(R Z5377 u32 32)⟩,⟨Z986,(R u43 Z2221 43),Z3460,Z5789⟩,⟨Z1242,Z2435,(R (R (R Z4378 u29 29) u87 87) u93 93),(R (R Z7053 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7662,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1676 u80 80),Z2815,(R Z5012 u32 32)⟩,⟨Z589,Z2053,(R u124 Z3093 124),(R (R Z5544 u32 32) u87 87)⟩,⟨Z1003,(R u43 Z2244 43),Z3675,Z5865⟩,⟨(R u26 Z1315 26),(R u113 Z2510 113),(R Z4564 u32 32),(R (R Z7186 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7348 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1395,(R u113 Z2602 113),Z4790⟩,⟨⟨Z353,(R Z7762 u64 64),Z353,Z353⟩,Z1833,(R Z2861 u64 64),(R (R Z5247 u29 29) u93 93)⟩,⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z2079,(R Z3236 u64 64),(R (R (R Z5712 u29 29) u32 32) u93 93)⟩,⟨(R (R Z1090 u87 87) u93 93),(R u109 Z2316 109),Z3829,Z6779⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7442,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u124 Z1448 124),(R u124 Z2665 124),(R (R Z4855 u29 29) u93 93)⟩,⟨(R Z402 u70 70),Z1889,Z2888,(R (R (R Z5329 u29 29) u87 87) u93 93)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2100,Z3310,(R Z5754 u32 32)⟩,⟨Z1166,(R u62 (R u45 Z2337 45) 62),Z3974,(R Z6828 u64 64)⟩⟩,⟨⟨⟨Z180,(R Z7530 u64 64),Z180,Z180⟩,(R (R Z1619 u87 87) u93 93),Z2773,(R (R (R Z4968 u29 29) u87 87) u93 93)⟩,⟨(R u107 Z545 107),Z2022,(R u124 (R u107 Z3033 107) 124),Z5411⟩,⟨Z991,(R u43 Z2225 43),Z3465,Z5798⟩,⟨(R Z1252 u87 87),(R (R Z2459 u16 16) u64 64),(R Z4392 u87 87),(R (R Z7058 u16 16) u80 80)⟩⟩,⟨⟨⟨Z300,Z7673,Z300,Z300⟩,(R u113 (R u65 Z1720 65) 113),(R Z2835 u87 87),Z5032⟩,⟨Z594,Z2057,(R u124 Z3099 124),(R Z5561 u87 87)⟩,⟨Z1007,(R u43 Z2251 43),Z3708,(R (R Z6108 u16 16) u80 80)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R u113 Z2515 113),(R Z4678 u106 106),Z7255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7374 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1409,(R u113 Z2613 113),(R (R (R Z4815 u29 29) u87 87) u93 93)⟩,⟨⟨Z360,Z7833,Z360,Z360⟩,Z1856,Z2867,(R (R (R Z5258 u29 29) u32 32) u93 93)⟩,⟨(R Z747 u16 16),Z2084,Z3258,(R (R (R Z5726 u29 29) u93 93) u106 106)⟩,⟨(R (R Z1142 u70 70) u94 94),(R u109 Z2323 109),Z3873,Z6793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7474,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u124 Z1458 124),(R u124 Z2672 124),(R Z4863 u32 32)⟩,⟨(R u65 Z437 65),(R u109 Z1918 109),(R u113 Z2924 113),(R (R (R Z5363 u29 29) u32 32) u93 93)⟩,⟨Z922,(R u109 (R u107 Z2140 107) 109),Z3339,(R Z5764 u32 32)⟩,⟨Z1208,(R u45 (R u43 Z2383 43) 45),Z4096,Z6860⟩⟩,⟨⟨⟨Z187,(R Z7556 u64 64),Z187,Z187⟩,(R (R Z1624 u87 87) u93 93),(R Z2782 u126 126),(R Z4996 u106 106)⟩,⟨(R u107 Z554 107),Z2041,(R u107 Z3042 107),(R (R (R Z5521 u29 29) u87 87) u93 93)⟩,⟨Z995,(R u107 Z2230 107),Z3547,Z5818⟩,⟨(R Z1304 u90 90),(R Z2484 u80 80),(R (R (R Z4516 u29 29) u32 32) u93 93),(R Z7117 u64 64)⟩⟩,⟨⟨⟨Z320,(R Z7677 u64 64),Z320,Z320⟩,Z1770,(R Z2839 u87 87),Z5047⟩,⟨(R Z613 u80 80),Z2061,(R u124 Z3103 124),(R (R Z5655 u29 29) u93 93)⟩,⟨Z1017,(R u107 Z2277 107),Z3722,(R (R (R Z6292 u16 16) u64 64) u80 80)⟩,⟨Z1360,(R u113 Z2519 113),(R (R Z4740 u29 29) u93 93),(R (R Z7296 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7401,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1413,Z2628,(R (R Z4838 u29 29) u93 93)⟩,⟨⟨Z372,(R Z7839 u64 64),Z372,Z372⟩,Z1870,Z2876,(R (R Z5264 u29 29) u93 93)⟩,⟨Z761,Z2088,Z3263,(R (R Z5733 u29 29) u93 93)⟩,⟨(R (R Z1147 u70 70) u94 94),(R u109 Z2327 109),Z3880,Z6801⟩⟩,⟨⟨⟨Z159,Z7502,Z159,Z159⟩,Z1589,(R u113 Z2712 113),(R Z4923 u87 87)⟩,⟨(R u78 Z486 78),(R Z1992 u70 70),Z2942,(R (R Z5372 u29 29) u93 93)⟩,⟨Z971,Z2178,Z3432,(R Z5773 u32 32)⟩,⟨Z1238,(R u109 (R u107 Z2409 107) 109),Z4228,(R Z6883 u64 64)⟩⟩,⟨⟨⟨Z191,Z7630,Z191,Z191⟩,Z1669,Z2795,(R (R (R Z5006 u29 29) u93 93) u106 106)⟩,⟨Z565,Z2049,(R u124 Z3083 124),(R (R (R (R Z5536 u29 29) u87 87) u93 93) u106 106)⟩,⟨Z999,(R u107 Z2240 107),Z3579,(R Z5839 u106 106)⟩,⟨(R u26 Z1311 26),(R u113 Z2506 113),(R (R Z4534 u29 29) u93 93),(R (R Z7174 u16 16) u80 80)⟩⟩,⟨⟨⟨Z341,Z7682,Z341,Z341⟩,(R Z1781 u106 106),Z2844,(R (R Z5197 u29 29) u93 93)⟩,⟨(R u109 (R u78 Z648 78) 109),Z2065,(R u109 Z3145 109),(R (R Z5662 u29 29) u93 93)⟩,⟨Z1022,(R u45 Z2301 45),Z3761,(R (R (R Z6715 u16 16) u70 70) u80 80)⟩,⟨Z1382,(R u113 Z2551 113),Z4747,(R (R (R Z7306 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7338 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1391,(R u113 Z2556 113),Z4779⟩,⟨⟨(R Z350 u87 87),Z7748,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u107 Z1818 107),Z2853,(R Z5227 u87 87)⟩,⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z2076,(R Z3232 u64 64),(R (R (R Z5709 u29 29) u32 32) u93 93)⟩,⟨Z1037,(R u109 Z2313 109),Z3774,(R (R Z6773 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7429,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1445,Z2661,(R (R Z4851 u29 29) u93 93)⟩,⟨Z398,Z1886,Z2885,(R Z5302 u106 106)⟩,⟨(R Z775 u80 80),Z2097,(R u124 Z3307 124),(R (R Z5746 u29 29) u93 93)⟩,⟨Z1155,(R u62 (R u45 Z2332 45) 62),Z3885,Z6821⟩⟩,⟨⟨⟨Z175,Z7526,Z175,Z175⟩,Z1605,(R u62 Z2748 62),Z4936⟩,⟨(R u43 Z522 43),Z2018,(R u43 Z3018 43),(R Z5378 u32 32)⟩,⟨(R Z988 u87 87),(R u43 Z2222 43),Z3462,Z5791⟩,⟨Z1243,(R Z2456 u64 64),(R (R (R Z4380 u29 29) u87 87) u93 93),(R (R Z7054 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z7663,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1677 u80 80) u94 94),Z2818,(R Z5013 u32 32)⟩,⟨(R Z590 u16 16),Z2054,(R u124 Z3094 124),(R (R Z5546 u32 32) u87 87)⟩,⟨Z1004,(R u43 Z2246 43),Z3680,Z5960⟩,⟨(R u26 Z1316 26),(R u113 Z2511 113),(R Z4652 u106 106),(R (R (R Z7187 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7351 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1397,(R u113 Z2603 113),Z4791⟩,⟨⟨Z354,Z7809,Z354,Z354⟩,Z1837,(R Z2864 u64 64),(R Z5248 u32 32)⟩,⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z2080,Z3237,(R (R (R Z5713 u29 29) u32 32) u93 93)⟩,⟨(R (R Z1094 u87 87) u93 93),(R u109 Z2317 109),Z3830,Z6781⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7448,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u124 Z1449 124),(R u124 Z2668 124),(R (R Z4858 u29 29) u93 93)⟩,⟨(R (R Z403 u70 70) u80 80),Z1890,Z2889,(R (R Z5330 u32 32) u87 87)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2101,(R Z3314 u126 126),(R Z5756 u32 32)⟩,⟨Z1173,(R u109 Z2357 109),Z4002,Z6842⟩⟩,⟨⟨⟨Z184,Z7543,Z184,Z184⟩,(R (R Z1620 u87 87) u93 93),Z2776,(R Z4974 u87 87)⟩,⟨(R u107 Z547 107),Z2029,(R u124 (R u107 Z3035 107) 124),(R (R (R (R Z5454 u22 22) u29 29) u32 32) u93 93)⟩,⟨Z992,(R u107 Z2226 107),Z3467,(R Z5803 u106 106)⟩,⟨Z1296,(R (R Z2460 u16 16) u64 64),(R (R Z4472 u29 29) u93 93),(R (R Z7062 u16 16) u80 80)⟩⟩,⟨⟨⟨Z308,Z7674,Z308,Z308⟩,(R u113 (R u65 Z1723 65) 113),(R Z2836 u87 87),Z5035⟩,⟨Z605,Z2058,(R u124 Z3100 124),(R Z5577 u87 87)⟩,⟨Z1008,(R u124 (R u107 Z2274 107) 124),Z3712,Z6122⟩,⟨(R u30 (R u26 Z1324 26) 30),(R u113 Z2516 113),(R Z4680 u106 106),(R Z7282 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1410,(R u113 Z2614 113),(R (R Z4816 u32 32) u87 87)⟩,⟨⟨Z363,Z7834,Z363,Z363⟩,Z1859,Z2869,(R (R Z5260 u29 29) u93 93)⟩,⟨(R Z748 u16 16),Z2085,Z3260,(R (R Z5727 u29 29) u93 93)⟩,⟨(R Z1143 u94 94),(R u109 Z2324 109),Z3874,Z6794⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7478 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u124 Z1459 124),(R u124 Z2674 124),Z4878⟩,⟨(R u65 Z440 65),(R u109 Z1924 109),(R u113 Z2928 113),(R (R Z5365 u29 29) u93 93)⟩,⟨(R Z930 u90 90),(R u109 (R u107 Z2141 107) 109),Z3392,(R (R Z5768 u32 32) u106 106)⟩,⟨Z1211,(R u45 (R u43 Z2393 43) 45),(R Z4200 u87 87),Z6869⟩⟩,⟨⟨⟨Z188,Z7564,Z188,Z188⟩,Z1656,Z2787,(R (R (R Z5002 u29 29) u32 32) u93 93)⟩,⟨(R u107 Z556 107),Z2043,(R u107 Z3044 107),(R (R (R (R Z5532 u29 29) u32 32) u87 87) u93 93)⟩,⟨Z996,(R u107 Z2233 107),Z3551,Z5819⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z2485 u80 80),(R (R Z4520 u29 29) u93 93),Z7159⟩⟩,⟨⟨⟨Z328,Z7678,Z328,Z328⟩,(R Z1778 u106 106),Z2840,Z5050⟩,⟨(R Z614 u80 80),Z2062,(R u124 Z3104 124),(R (R (R Z5657 u29 29) u93 93) u106 106)⟩,⟨Z1018,(R u124 (R u107 Z2278 107) 124),Z3758,(R Z6492 u64 64)⟩,⟨Z1366,(R u113 Z2521 113),(R Z4741 u32 32),(R (R Z7297 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7405,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z1415 26),Z2634,Z4840⟩,⟨⟨(R Z378 u16 16),(R Z7841 u64 64),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1873,Z2878,(R (R Z5267 u29 29) u93 93)⟩,⟨Z767,Z2091,(R u124 Z3295 124),(R (R Z5737 u29 29) u93 93)⟩,⟨Z1149,(R u109 Z2328 109),Z3881,(R Z6805 u64 64)⟩⟩,⟨⟨⟨Z160,Z7504,Z160,Z160⟩,Z1590,(R u113 Z2714 113),Z4925⟩,⟨(R u78 Z496 78),(R Z1993 u70 70),Z2946,(R Z5373 u32 32)⟩,⟨(R Z983 u87 87),(R u43 Z2212 43),Z3433,(R (R Z5774 u32 32) u106 106)⟩,⟨Z1239,(R u109 (R u107 Z2419 107) 109),(R (R Z4272 u29 29) u93 93),(R (R (R Z6885 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z192,Z7637,Z192,Z192⟩,(R (R Z1672 u80 80) u94 94),Z2796,(R (R Z5007 u29 29) u93 93)⟩,⟨(R Z586 u16 16),Z2050,(R u124 Z3089 124),(R (R (R Z5537 u29 29) u87 87) u93 93)⟩,⟨Z1000,(R u107 Z2241 107),Z3620,Z5843⟩,⟨(R u30 (R u26 Z1312 26) 30),(R u113 Z2507 113),(R (R Z4536 u29 29) u93 93),(R (R Z7177 u16 16) u80 80)⟩⟩,⟨⟨⟨Z344,(R Z7686 u64 64),Z344,Z344⟩,(R Z1782 u106 106),Z2846,(R Z5223 u87 87)⟩,⟨(R u109 (R u78 Z651 78) 109),Z2066,(R (R Z3153 u93 93) u126 126),(R Z5693 u106 106)⟩,⟨Z1025,(R u45 Z2306 45),Z3762,(R (R Z6732 u16 16) u80 80)⟩,⟨Z1383,(R u113 Z2552 113),(R Z4770 u87 87),(R (R Z7309 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1392,(R u113 Z2557 113),(R (R Z4788 u29 29) u93 93)⟩,⟨⟨(R Z351 u87 87),Z7754,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u107 Z1819 107),Z2856,(R (R Z5229 u87 87) u106 106)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z2077,(R Z3234 u64 64),(R (R (R Z5710 u29 29) u32 32) u93 93)⟩,⟨Z1040,(R u109 Z2314 109),Z3826,(R (R Z6774 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7433 u64 64),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u124 Z1446 124),(R u124 Z2662 124),(R (R (R Z4853 u29 29) u93 93) u106 106)⟩,⟨(R (R Z400 u70 70) u80 80),Z1887,Z2886,Z5303⟩,⟨(R u113 (R u65 Z866 65) 113),Z2098,(R u124 Z3308 124),(R (R Z5749 u29 29) u93 93)⟩,⟨Z1159,(R u45 Z2334 45),Z3886,Z6823⟩⟩,⟨⟨⟨Z176,Z7527,Z176,Z176⟩,Z1608,Z2764,(R (R Z4941 u29 29) u93 93)⟩,⟨(R u43 Z531 43),Z2020,(R u124 (R u107 Z3028 107) 124),(R Z5381 u32 32)⟩,⟨Z989,(R u43 Z2223 43),Z3463,Z5792⟩,⟨Z1246,(R Z2457 u16 16),(R (R Z4384 u32 32) u87 87),(R (R Z7056 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7664,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1678,Z2821,(R Z5017 u32 32)⟩,⟨(R Z591 u16 16),Z2055,(R u124 Z3096 124),(R (R Z5547 u32 32) u87 87)⟩,⟨Z1005,(R u43 Z2247 43),Z3683,Z5982⟩,⟨(R u30 (R u26 Z1318 26) 30),(R u113 Z2512 113),Z4656,Z7192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1407,(R u113 Z2604 113),Z4792⟩,⟨⟨Z356,Z7820,Z356,Z356⟩,Z1849,(R Z2865 u64 64),Z5253⟩,⟨Z724,Z2081,Z3246,(R (R (R Z5716 u29 29) u32 32) u93 93)⟩,⟨Z1122,(R u109 Z2321 109),Z3831,Z6788⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7451,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1456,(R u124 Z2669 124),(R Z4859 u32 32)⟩,⟨(R (R Z405 u70 70) u80 80),(R u45 Z1892 45),Z2891,(R (R Z5352 u29 29) u93 93)⟩,⟨Z883,(R u45 (R u43 Z2103 43) 45),Z3322,(R Z5757 u32 32)⟩,⟨Z1201,(R u109 (R u78 Z2359 78) 109),(R (R Z4008 u29 29) u93 93),Z6843⟩⟩,⟨⟨⟨Z185,(R Z7545 u64 64),Z185,Z185⟩,(R (R Z1622 u87 87) u93 93),Z2779,(R (R Z4991 u29 29) u93 93)⟩,⟨(R u107 Z548 107),Z2032,(R u107 Z3037 107),(R (R (R (R Z5458 u22 22) u29 29) u93 93) u106 106)⟩,⟨Z993,(R u107 Z2228 107),Z3510,Z5807⟩,⟨(R (R Z1301 u90 90) u93 93),Z2482,Z4488,(R (R (R Z7067 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨Z309,Z7675,Z309,Z309⟩,Z1731,(R Z2837 u87 87),(R Z5042 u106 106)⟩,⟨Z606,Z2059,(R u124 Z3101 124),(R Z5580 u87 87)⟩,⟨Z1009,(R u107 Z2275 107),Z3713,Z6148⟩,⟨(R u30 (R u26 Z1325 26) 30),(R u113 Z2517 113),Z4734,(R (R Z7293 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1411,(R u113 Z2617 113),(R Z4821 u87 87)⟩,⟨⟨Z365,(R Z7836 u64 64),Z365,Z365⟩,Z1862,Z2872,(R (R (R Z5262 u29 29) u93 93) u106 106)⟩,⟨(R Z749 u16 16),Z2086,Z3261,(R (R Z5728 u29 29) u93 93)⟩,⟨(R (R Z1145 u70 70) u94 94),(R u109 Z2325 109),Z3875,Z6796⟩⟩,⟨⟨⟨Z141,(R Z7482 u64 64),Z141,Z141⟩,(R Z1460 u90 90),Z2677,Z4894⟩,⟨Z459,Z1964,(R u113 Z2934 113),(R (R (R Z5367 u29 29) u93 93) u106 106)⟩,⟨(R Z933 u90 90),Z2176,Z3395,(R Z5769 u32 32)⟩,⟨Z1220,(R u45 (R u43 Z2394 43) 45),(R (R Z4212 u29 29) u93 93),(R Z6877 u64 64)⟩⟩,⟨⟨⟨Z189,Z7570,Z189,Z189⟩,Z1658,Z2790,(R (R Z5003 u29 29) u93 93)⟩,⟨(R u107 Z557 107),Z2044,(R u107 Z3045 107),(R (R (R Z5534 u29 29) u87 87) u93 93)⟩,⟨Z997,(R u107 Z2238 107),Z3572,Z5828⟩,⟨(R Z1306 u93 93),(R Z2486 u80 80),(R (R Z4524 u29 29) u93 93),Z7160⟩⟩,⟨⟨⟨Z331,Z7679,Z331,Z331⟩,(R Z1779 u106 106),Z2841,Z5053⟩,⟨(R Z616 u80 80),Z2063,(R u62 (R u45 Z3108 45) 62),(R (R Z5658 u29 29) u93 93)⟩,⟨Z1019,(R u45 Z2299 45),Z3759,Z6618⟩,⟨Z1371,(R u113 Z2549 113),Z4743,(R (R Z7302 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7406,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z1416 26),Z2640,Z4841⟩,⟨⟨Z385,(R Z7842 u64 64),Z385,Z385⟩,Z1882,Z2879,(R Z5270 u32 32)⟩,⟨(R Z772 u80 80),Z2092,(R u124 Z3296 124),(R (R (R Z5738 u29 29) u93 93) u106 106)⟩,⟨Z1150,Z2329,Z3882,Z6806⟩⟩,⟨⟨⟨Z161,Z7507,Z161,Z161⟩,Z1591,(R u113 Z2720 113),(R (R Z4926 u29 29) u93 93)⟩,⟨(R (R Z509 u90 90) u106 106),(R Z1994 u70 70),(R u62 (R u26 Z2965 26) 62),(R Z5375 u32 32)⟩,⟨(R Z984 u87 87),(R u43 Z2213 43),Z3434,(R (R Z5775 u32 32) u106 106)⟩,⟨Z1240,(R u109 (R u107 Z2420 107) 109),(R (R (R Z4328 u22 22) u29 29) u93 93),(R (R (R Z6920 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z193,Z7646,Z193,Z193⟩,(R Z1673 u94 94),Z2797,(R (R Z5008 u29 29) u93 93)⟩,⟨(R Z587 u16 16),Z2051,(R u124 Z3090 124),(R (R (R Z5538 u29 29) u87 87) u93 93)⟩,⟨Z1001,Z2242,Z3654,(R Z5856 u106 106)⟩,⟨(R u30 (R u26 Z1313 26) 30),(R u113 Z2508 113),(R (R Z4540 u29 29) u93 93),(R (R Z7178 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z347 u87 87),Z7695,(R Z347 u87 87),(R Z347 u87 87)⟩,Z1784,Z2847,(R (R (R Z5224 u29 29) u87 87) u93 93)⟩,⟨(R u109 (R u78 Z653 78) 109),Z2067,(R u62 (R u30 Z3176 30) 62),(R Z5697 u106 106)⟩,⟨Z1029,(R u45 Z2309 45),Z3763,(R (R Z6764 u16 16) u80 80)⟩,⟨Z1385,(R u113 Z2553 113),Z4772,(R (R (R Z7319 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7343 u16 16) u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1394,(R u113 Z2558 113),(R Z4789 u32 32)⟩,⟨⟨(R Z352 u87 87),(R Z7758 u64 64),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u107 Z1827 107),Z2859,(R Z5230 u87 87)⟩,⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z2078,(R Z3235 u64 64),(R (R (R (R Z5711 u29 29) u32 32) u93 93) u106 106)⟩,⟨Z1041,(R u109 Z2315 109),Z3828,(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7434,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1447,(R u124 Z2663 124),(R (R Z4854 u29 29) u93 93)⟩,⟨(R (R Z401 u70 70) u80 80),Z1888,Z2887,Z5306⟩,⟨(R u113 (R u65 Z872 65) 113),Z2099,(R u124 Z3309 124),(R Z5753 u32 32)⟩,⟨Z1164,(R u62 (R u45 Z2335 45) 62),(R (R Z3930 u29 29) u93 93),Z6824⟩⟩,⟨⟨⟨Z178,Z7529,Z178,Z178⟩,Z1617,Z2770,(R Z4942 u32 32)⟩,⟨(R u107 Z542 107),Z2021,(R u124 (R u107 Z3031 107) 124),Z5408⟩,⟨Z990,(R u43 Z2224 43),Z3464,Z5797⟩,⟨Z1247,(R (R Z2458 u16 16) u64 64),(R Z4388 u87 87),(R (R Z7057 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z7667,(R Z244 u70 70),(R Z244 u70 70)⟩,(R u113 (R u65 Z1714 65) 113),Z2827,Z5031⟩,⟨Z593,Z2056,(R u124 Z3098 124),(R (R Z5550 u32 32) u87 87)⟩,⟨Z1006,(R u43 Z2249 43),Z3684,(R (R Z6100 u64 64) u70 70)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R u113 Z2513 113),Z4672,Z7200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7360 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1408,(R u113 Z2605 113),(R Z4814 u87 87)⟩,⟨⟨Z359,(R Z7822 u64 64),Z359,Z359⟩,Z1853,(R Z2866 u64 64),Z5257⟩,⟨(R Z746 u16 16),Z2083,Z3255,(R (R Z5724 u29 29) u93 93)⟩,⟨Z1128,(R u109 Z2322 109),Z3861,(R Z6792 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7452 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u124 Z1457 124),(R u124 Z2671 124),(R Z4861 u32 32)⟩,⟨(R u65 Z434 65),(R u45 Z1904 45),Z2892,(R Z5353 u32 32)⟩,⟨Z921,(R u109 (R u107 Z2139 107) 109),Z3328,(R Z5763 u32 32)⟩,⟨Z1207,(R u109 (R u78 Z2364 78) 109),(R (R Z4080 u29 29) u93 93),(R Z6847 u64 64)⟩⟩,⟨⟨⟨Z186,Z7552,Z186,Z186⟩,(R Z1623 u87 87),(R Z2781 u126 126),(R Z4992 u32 32)⟩,⟨(R u107 Z551 107),Z2038,(R u107 Z3041 107),(R (R (R Z5459 u22 22) u29 29) u93 93)⟩,⟨Z994,(R u107 Z2229 107),Z3540,Z5810⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z2483 u80 80),(R (R (R Z4514 u29 29) u32 32) u93 93),Z7110⟩⟩,⟨⟨⟨Z310,Z7676,Z310,Z310⟩,Z1742,(R Z2838 u87 87),(R Z5046 u106 106)⟩,⟨Z607,Z2060,(R u124 Z3102 124),(R (R (R Z5653 u29 29) u32 32) u93 93)⟩,⟨Z1010,(R u124 (R u107 Z2276 107) 124),Z3715,(R (R Z6288 u16 16) u80 80)⟩,⟨(R u30 (R u26 Z1326 26) 30),(R u113 Z2518 113),Z4739,(R (R Z7295 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z7399,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1412,Z2626,(R Z4825 u87 87)⟩,⟨⟨Z369,Z7837,Z369,Z369⟩,Z1863,Z2873,(R (R Z5263 u29 29) u93 93)⟩,⟨Z750,Z2087,Z3262,(R (R Z5731 u29 29) u93 93)⟩,⟨(R (R Z1146 u70 70) u94 94),(R u109 Z2326 109),Z3878,Z6798⟩⟩,⟨⟨⟨Z158,Z7499,Z158,Z158⟩,Z1572,(R u113 Z2708 113),Z4897⟩,⟨(R u26 Z475 26),(R Z1991 u70 70),(R u113 Z2937 113),(R (R Z5368 u29 29) u93 93)⟩,⟨Z941,Z2177,Z3399,(R Z5770 u32 32)⟩,⟨(R (R Z1222 u22 22) u32 32),(R u45 (R u43 Z2395 43) 45),Z4224,(R Z6880 u64 64)⟩⟩,⟨⟨⟨Z190,(R Z7577 u64 64),Z190,Z190⟩,Z1660,Z2793,(R (R Z5004 u29 29) u93 93)⟩,⟨(R u107 Z558 107),Z2048,(R u124 Z3080 124),(R (R (R Z5535 u29 29) u87 87) u93 93)⟩,⟨Z998,(R u107 Z2239 107),Z3575,Z5831⟩,⟨(R u30 (R u26 Z1308 26) 30),(R u49 Z2505 49),(R (R (R Z4532 u29 29) u93 93) u106 106),(R (R Z7173 u16 16) u80 80)⟩⟩,⟨⟨⟨Z335,(R Z7681 u64 64),Z335,Z335⟩,Z1780,Z2843,Z5196⟩,⟨Z618,Z2064,(R u109 Z3143 109),(R (R Z5659 u29 29) u93 93)⟩,⟨Z1021,(R u45 Z2300 45),Z3760,Z6620⟩,⟨Z1381,(R u113 Z2550 113),Z4746,(R (R Z7305 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7410 u64 64),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1421,Z2647,Z4848⟩,⟨⟨Z386,Z7843,Z386,Z386⟩,Z1884,Z2880,Z5287⟩,⟨(R Z773 u80 80),Z2094,(R u124 Z3297 124),(R (R (R Z5742 u29 29) u93 93) u106 106)⟩,⟨Z1152,(R u45 Z2330 45),Z3883,Z6810⟩⟩,⟨⟨⟨Z172,(R Z7511 u64 64),Z172,Z172⟩,Z1592,(R u113 Z2726 113),Z4929⟩,⟨Z512,(R Z1995 u70 70),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z5376 u32 32) u106 106)⟩,⟨(R Z985 u87 87),(R u43 Z2214 43),Z3439,(R Z5782 u32 32)⟩,⟨Z1241,(R u109 (R u107 Z2421 107) 109),(R Z4376 u87 87),(R (R Z7037 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7647,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1675 u80 80) u94 94),Z2807,(R (R Z5011 u29 29) u93 93)⟩,⟨(R Z588 u16 16),Z2052,(R u124 Z3092 124),(R (R (R Z5541 u29 29) u87 87) u93 93)⟩,⟨Z1002,(R u43 Z2243 43),Z3660,(R Z5859 u106 106)⟩,⟨(R u30 (R u26 Z1314 26) 30),(R u113 Z2509 113),(R (R Z4552 u29 29) u93 93),(R (R Z7183 u16 16) u80 80)⟩⟩,⟨⟨⟨Z348,(R Z7722 u64 64),Z348,Z348⟩,(R u43 Z1789 43),Z2850,(R (R Z5225 u32 32) u87 87)⟩,⟨(R u109 Z659 109),Z2068,(R (R u62 Z3179 62) u64 64),Z5701⟩,⟨Z1030,(R u45 Z2310 45),Z3764,(R (R Z6767 u16 16) u80 80)⟩,⟨Z1387,(R u113 Z2554 113),(R (R Z4773 u29 29) u93 93),(R (R Z7333 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13560 ok13560)
