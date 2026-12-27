import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s30041 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259883) (lf 8265069185507607035956) (lf 4228259883) (lf 4228259883)) (node (lf 5436465225) (lf 6567779561946705330196) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 134156257230956) (lf 1974385) (lf 1974385))) (node (node (lf 909820592747806859) (lf 1116999921515298860) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 99517816152213) (lf 9150593980134220103758) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254427451590) (lf 936856485370658884) (lf 135254427451590) (lf 135254427451590)) (lf 9298276040563618513076)) (node (node (lf 12416458889) (lf 1144030866671910996) (lf 12416458889) (lf 12416458889)) (node (lf 16980123837) (lf 720652915320127496) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 7231916403891613597738) (lf 843877) (lf 843877)) (lf 1139548160517701820)) (node (node (lf 15637717129) (lf 954876376337989660) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 7674611223571009454092) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016103) (lf 101167015591986) (lf 16712016103) (lf 16712016103)) (lf 3440961))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 11142112670088564097038) (lf 9372062981116543303732) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 62128917192777) (lf 7010609506107596963860) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107217)) (node (node (lf 122887) (lf 1116999922052169780) (lf 122887) (lf 122887)) (node (lf 3825623079) (lf 9372081013107238862932) (lf 3825623079) (lf 3825623079)) (node (lf 1777865) (lf 93469494558756) (lf 1777865) (lf 1777865)) (lf 1144050661371822310)) (node (node (lf 10478164998020038606860) (lf 1135039055815114787) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356228145) (lf 93467615510536) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990851) (lf 8707746001783609655338) (lf 1990851) (lf 1990851)) (lf 3195139)) (node (node (lf 1417261) (lf 1135039055815114780) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 6936804511016068513804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 9002857885863061717048) (lf 16846266603) (lf 16846266603)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 98966985670684) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 8855392024062220468288) (lf 131954281685164) (lf 131954281685164)) (node (lf 1745107) (lf 801732003874881574) (lf 1745107) (lf 1745107)) (lf 16577896691)) (node (node (lf 1225005487863463944) (lf 1008911876090257472) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 12953526453) (lf 950367282910494732) (lf 12953526453) (lf 12953526453)) (node (lf 137453719142602) (lf 8707709969688055742500) (lf 137453719142602) (lf 137453719142602)) (lf 1121531562716496056)) (node (node (lf 1400995) (lf 900814488306286620) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 78074720927756) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 97868346441776) (lf 15638241477) (lf 15638241477)) (lf 3490065)) (node (node (lf 59926672416781) (lf 9298023798844391161900) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315480645) (lf 8781587004781436207116) (lf 7315480645) (lf 7315480645)) (node (lf 132507057873069) (lf 104466221613116) (lf 132507057873069) (lf 132507057873069)) (lf 3391835))) (node (node (node (lf 1122439) (lf 136350381572124) (lf 1122439) (lf 1122439)) (node (lf 64324987412501) (lf 8855365006862502707272) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 828759099197292592) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 112434676543674628493180980)) (node (node (lf 10182981059645553156100) (lf 1008916280780783688) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 137451571396778) (lf 950373882530496562) (lf 137451571396778) (lf 137451571396778)) (node (lf 794719) (lf 8560090982201348735014) (lf 794719) (lf 794719)) (lf 2056427)) (node (node (lf 15503515783) (lf 1144013269854748700) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 10738565132) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 107763951239216) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 97318390243469) (lf 9298276000423524368428) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929432590) (lf 91268994875406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 127556503011396) (lf 8523735143) (lf 8523735143)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 3288653839) (lf 8855392017465150701620) (lf 3288653839) (lf 3288653839)) (node (lf 53331750412361) (lf 6494019607249497178132) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913489)) (node (node (lf 3020136461) (lf 878307492533633076) (lf 3020136461) (lf 3020136461)) (node (lf 103916265447573) (lf 9372026966613175435342) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901717) (lf 1071971071261786192) (lf 8120901717) (lf 8120901717)) (lf 9298276040562678857908)) (node (node (lf 118757994430600) (lf 1080987068958376032) (lf 118757994430600) (lf 118757994430600)) (node (lf 139100905971885) (lf 720654014831771656) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892581) (lf 96768432144426) (lf 1892581) (lf 1892581)) (lf 14093884496544902529118)) (node (node (lf 15637880969) (lf 1135020364117164060) (lf 15637880969) (lf 15637880969)) (node (lf 99135164195684672269221896) (lf 6567833600744187363340) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145189) (lf 8560172053591711318066) (lf 16175145189) (lf 16175145189)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 8265042170506912530496) (lf 4362477613) (lf 4362477613)) (node (lf 123709085573321) (lf 114359142055956) (lf 123709085573321) (lf 123709085573321)) (lf 132507057856721)) (node (node (lf 13892706439) (lf 900825483422728227) (lf 13892706439) (lf 13892706439)) (node (lf 7986421799) (lf 9298276029010826690656) (lf 7986421799) (lf 7986421799)) (node (lf 761883) (lf 8707655926492527198244) (lf 761883) (lf 761883)) (lf 13872496543863466164280)) (node (node (lf 1310862) (lf 1144046257687216240) (lf 1310862) (lf 1310862)) (node (lf 1441187619047702576) (lf 7674674271766769500168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 114360618450986) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 59926672416811) (lf 1144052852273938460) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 8707691942095406694412) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 8560172056890246201400) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 2617319431) (lf 109962102112284) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 8855446067257749012544) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 1098969579281874982) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 1225023082331209736) (lf 1116998271643877440) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 1581241) (lf 936826793389326350) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 107763145932836) (lf 8389402717) (lf 8389402717)) (lf 8389615731)) (node (node (lf 10773348923200854310916) (lf 1080958476085461020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5704851525) (lf 81373255860236) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 7674674293757002055728) (lf 15906676901) (lf 15906676901)) (lf 3293461)) (node (node (lf 59927477723149) (lf 9298086849239174463532) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315529741) (lf 9003074034455920082956) (lf 7315529741) (lf 7315529741)) (node (lf 139104396091565) (lf 127555966140476) (lf 139104396091565) (lf 139104396091565)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 138551552344092) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 9150593976835685220424) (lf 31339638464533) (lf 31339638464533)) (node (lf 729159) (lf 1062946279820984368) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 12147925125) (lf 1008919579315667022) (lf 12147925125) (lf 12147925125)) (node (lf 35738221977629) (lf 1062965523153518652) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600517712) (lf 103365233573926) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347516)) (node (node (lf 11208532105) (lf 1008911876090232860) (lf 11208532105) (lf 11208532105)) (node (lf 6912811079) (lf 7674584201973245181964) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 114361021104176) (lf 1908841) (lf 1908841)) (lf 3309867)) (node (node (lf 130304007577741) (lf 7600923348458071916596) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 97866064740366) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 8707908152260916215888) (lf 132507192090831) (lf 132507192090831)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 7449485327) (lf 8855446060660679245876) (lf 7449485327) (lf 7449485327)) (node (lf 6510223439) (lf 7010555462912068419604) (lf 6510223439) (lf 6510223439)) (lf 62129722695729)) (node (node (lf 94567463469188) (lf 1008905279020367907) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460773) (lf 9150593983432754987092) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272277) (lf 15839002732) (lf 15101272277) (lf 15101272277)) (lf 8523800691)) (node (node (lf 1946378259) (lf 1135030264486920288) (lf 1946378259) (lf 1946378259)) (node (lf 8523358271) (lf 738678308946083848) (lf 8523358271) (lf 8523358271)) (node (lf 1876131) (lf 8560118005998136262698) (lf 1876131) (lf 1876131)) (lf 115457101795695841518534718)) (node (node (lf 1044936279761125512) (lf 1117009263874179100) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035271) (lf 7231916387398939181068) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712081641) (lf 8781695112063214223410) (lf 16712081641) (lf 16712081641)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 925745) (lf 9371846814931498893376) (lf 925745) (lf 925745)) (node (lf 1080987069898670280) (lf 765702107344224292) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367919587504)) (node (node (lf 5435940877) (lf 927847087293972544) (lf 5435940877) (lf 5435940877)) (node (lf 11437512784544570589206) (lf 9372063014101892137072) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007643) (lf 9002812838871671652388) (lf 1007643) (lf 1007643)) (lf 136905775554793)) (node (node (lf 1581217) (lf 1135043453861691459) (lf 1581217) (lf 1581217)) (node (lf 106115691323553) (lf 8707800026287440527368) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852630117) (lf 9003074050948594499626) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 33538124898317) (lf 9297969755648862617644) (lf 33538124898317) (lf 33538124898317)) (node (lf 876619) (lf 103363488743436) (lf 876619) (lf 876619)) (node (lf 1941613) (lf 8707800052675719594040) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 116561319460892) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 9150666030031676768320) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 828755800662409258) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329415221)) (node (node (lf 115460667506835) (lf 1135012667535679552) (lf 115460667506835) (lf 115460667506835)) (node (lf 12819341483) (lf 950373881590972452) (lf 12819341483) (lf 12819341483)) (node (lf 6241820701) (lf 129753378816036) (lf 6241820701) (lf 6241820701)) (lf 17114833147)) (node (node (lf 12148056197) (lf 864790088797028380) (lf 12148056197) (lf 12148056197)) (node (lf 5704818693) (lf 792721504743063564) (lf 5704818693) (lf 5704818693)) (node (lf 7449944167) (lf 7010609521500759752752) (lf 7449944167) (lf 7449944167)) (lf 3440925)) (node (node (lf 130304007577771) (lf 9371900847131911159852) (lf 130304007577771) (lf 130304007577771)) (node (lf 12249124497688330010636) (lf 81373390077966) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1135039063399415980) (lf 134153036005436) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3539297))) (node (node (node (lf 2885787659) (lf 864785697394393132) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299813) (lf 9298239987019668127816) (lf 64325524299813) (lf 64325524299813)) (node (lf 974871) (lf 1062947379332612146) (lf 974871) (lf 974871)) (lf 139104933028021)) (node (node (lf 954862087049461892) (lf 1144027568137027662) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723839311901) (lf 936853181668393022) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585320401457315920) (lf 114360350015526) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139105067245805)) (node (node (lf 15637815463) (lf 1144019866924613660) (lf 15637815463) (lf 15637815463)) (node (lf 15503843527) (lf 6494001588452941152268) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040712) (lf 8781713125362212110384) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359031)) (node (node (lf 130304812884109) (lf 9150449850652492824628) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717199) (lf 8781587005880947834894) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 129756331606096) (lf 140203773485263) (lf 140203773485263)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 7449600043) (lf 9150666023434607001652) (lf 7449600043) (lf 7449600043)) (node (lf 663625) (lf 6936777493816350752788) (lf 663625) (lf 663625)) (lf 13577312605488510795824)) (node (node (lf 94567463469188) (lf 1080962874132160564) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759972) (lf 9298239993616737894484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272265) (lf 6494019616045590200356) (lf 15101272265) (lf 15101272265)) (lf 17114800375)) (node (node (lf 33537050976269) (lf 1144037463741677664) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114341567) (lf 1044923083607834632) (lf 17114341567) (lf 17114341567)) (node (lf 1892515) (lf 8707709972986590625834) (lf 1892515) (lf 1892515)) (lf 140204511707326)) (node (node (lf 10994736873683535806474) (lf 1117015860944044060) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912455598217) (lf 96766418878476) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 134152364916786) (lf 7449976939) (lf 7449976939)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 94560953065500) (lf 10000375941) (lf 10000375941)) (node (lf 7583834161) (lf 9150512907644345892928) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 1062939682751217700) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085497268139327664)) (node (node (lf 3288440841) (lf 954868679756505152) (lf 3288440841) (lf 3288440841)) (node (lf 8120639541) (lf 950350790235832332) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 8707691955289546227748) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 869298094524989600) (lf 720654015100207116) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 6936777509209513541680) (lf 7852564517) (lf 7852564517)) (lf 3326217)) (node (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772278987) (lf 8707745985290935238668) (lf 15772278987) (lf 15772278987)) (node (lf 7584194605) (lf 9003074058645175894072) (lf 7584194605) (lf 7584194605)) (lf 3539285))) (node (node (node (lf 1122313) (lf 123158389325852) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 9372062987713613070400) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330671253) (lf 1062942981286101034) (lf 121510330671253) (lf 121510330671253)) (lf 66528305913909)) (node (node (lf 46731190509573) (lf 1144019866924638272) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819259563) (lf 950363986791481392) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 93469628776486) (lf 15101305045) (lf 15101305045)) (lf 17114816755)) (node (node (lf 8412526040113556504708) (lf 1008905279020367900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571875973) (lf 936836692819181580) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 8707718983484380266544) (lf 16577798375) (lf 16577798375)) (lf 3178789)) (node (node (lf 103915460059277) (lf 9371954890327439704108) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 792721504877281294) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 129755123646526) (lf 69826572574799) (lf 69826572574799)) (lf 3260771))) (node (node (node (lf 13624254603) (lf 1008900880973791267) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 9372081006510169096264) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023641) (lf 12349341752) (lf 2023641) (lf 2023641)) (lf 139104664461525)) (node (node (lf 12416458901) (lf 1135023667417153620) (lf 12416458901) (lf 12416458901)) (node (lf 68723570745373) (lf 1062965524495695952) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013430876934635680) (lf 134151559610406) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 139104664395965)) (node (node (lf 11879620745) (lf 1080973869248479260) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 6567806579146423091212) (lf 1646665) (lf 1646665)) (node (lf 136905372803303) (lf 134152230699056) (lf 136905372803303) (lf 136905372803303)) (lf 3277117)) (node (node (lf 8707709976289488486540) (lf 8855337974269622157364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 765699907515662356) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1080995317913796814) (lf 129757942218856) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 3288686607) (lf 9150512901047276126260) (lf 3288686607) (lf 3288686607)) (node (lf 6510223439) (lf 6936714443421567451156) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 134156391448686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 9298167932724164952142) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1062957274937262148) (lf 1777753) (lf 1777753)) (lf 9298276040563618382004)) (node (node (lf 14563942537) (lf 1080987063388209187) (lf 14563942537) (lf 14563942537)) (node (lf 12685058221) (lf 6493884492663606050824) (lf 12685058221) (lf 12685058221)) (node (lf 942183) (lf 7674638261661448142890) (lf 942183) (lf 942183)) (lf 9335178535360133824700)) (node (node (lf 12416589961) (lf 1008919572671741980) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 8707628891700623392780) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 9002857882564526833714) (lf 15638257865) (lf 15638257865)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 11142328850567661961230) (lf 9372080995515052818484) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 6510223433) (lf 9002857866071852417044) (lf 6510223433) (lf 6510223433)) (lf 132507192107185)) (node (node (lf 5301723143) (lf 1135006070465789987) (lf 5301723143) (lf 5301723143)) (node (lf 3825623063) (lf 9150666047623862812768) (lf 3825623063) (lf 3825623063)) (node (lf 2040025) (lf 6936768495413189017636) (lf 2040025) (lf 2040025)) (lf 2039929)) (node (node (lf 85837127663780156267462668) (lf 1135039058432458864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806208975238779568176) (lf 6936768480020026228744) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 107763548586026) (lf 1990819) (lf 1990819)) (lf 3227907)) (node (node (lf 26941055131685) (lf 1144046255204073500) (lf 26941055131685) (lf 26941055131685)) (node (lf 7969930299079227113608) (lf 7231952416195958210572) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 103366441533496) (lf 15906726091) (lf 15906726091)) (lf 3490125))) (node (node (node (lf 13221798021) (lf 107214463729692) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9150539929242110165056) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 828753601639153702) (lf 1728707) (lf 1728707)) (lf 16846332147)) (node (node (lf 1225023080049508360) (lf 1008913531800387648) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1515701) (lf 950373879980359692) (lf 1515701) (lf 1515701)) (node (lf 1810525) (lf 9002857874867945439268) (lf 1810525) (lf 1810525)) (lf 1121530463204868280)) (node (node (lf 1466531) (lf 927836086473162780) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 6272559594774731063308) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6936804530807277813808) (lf 15638241445) (lf 15638241445)) (lf 3522833)) (node (node (lf 33538124849165) (lf 9371810775139363586092) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315480589) (lf 9002947933666353479692) (lf 7315480589) (lf 7315480589)) (node (lf 139104127639725) (lf 107764756545596) (lf 139104127639725) (lf 139104127639725)) (lf 3318163))) (node (node (node (lf 13490004103) (lf 136347495456796) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286629) (lf 8265096218100487585864) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406036) (lf 846773497706807344) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 12147925139) (lf 1117002671837872200) (lf 12147925139) (lf 12147925139)) (node (lf 137451705614506) (lf 1062965522482430002) (lf 137451705614506) (lf 137451705614506)) (node (lf 778319) (lf 97867675353126) (lf 778319) (lf 778319)) (lf 2072701)) (node (node (lf 126455045701766) (lf 900825483422728220) (lf 126455045701766) (lf 126455045701766)) (node (lf 1026937276495052932) (lf 6272631652368769122316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 8560226095687728234544) (lf 16577781927) (lf 16577781927)) (lf 3326245)) (node (node (lf 130304007577765) (lf 9372062976718496792620) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 6936768483318561112078) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 129755526299716) (lf 8523735119) (lf 8523735119)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 7449485351) (lf 9150539922645040398388) (lf 7449485351) (lf 7449485351)) (node (lf 62127843434569) (lf 8707628896098669903892) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913457)) (node (node (lf 237581) (lf 927848737702264884) (lf 237581) (lf 237581)) (node (lf 134702859493557) (lf 9298276019115222040654) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288969) (lf 13959954512) (lf 6510288969) (lf 6510288969)) (lf 2023543)) (node (node (lf 118759605141652) (lf 1117015863829921888) (lf 118759605141652) (lf 118759605141652)) (node (lf 1135012671898681516) (lf 6493893499862860808200) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 8560090984400371990570) (lf 1925349) (lf 1925349)) (lf 14093884496544902398014)) (node (node (lf 828759099600830600) (lf 1144027563506122780) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99135754527527676485861384) (lf 6789194529629104635916) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712016101) (lf 107764085456946) (lf 16712016101) (lf 16712016101)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 401453) (lf 8855337980866691924032) (lf 401453) (lf 401453)) (node (lf 132505178595529) (lf 129752305074196) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 113259295359110) (lf 900825489529700416) (lf 113259295359110) (lf 113259295359110)) (node (lf 11437260579666500304918) (lf 9372063005305799114848) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1007699) (lf 96768029491236) (lf 1007699) (lf 1007699)) (lf 13872496543863466033208)) (node (node (lf 1556640) (lf 1144046259834699888) (lf 1556640) (lf 1556640)) (node (lf 1441187619047669808) (lf 101164197019656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852597349) (lf 8781695107665167712298) (lf 7852597349) (lf 7852597349)) (lf 3318163)) (node (node (lf 33538124898341) (lf 7084360466799689891884) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443753096) (lf 101164465455116) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 8707746009480191049784) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 4764803079) (lf 109964249595932) (lf 4764803079) (lf 4764803079)) (node (lf 1089970077883973778) (lf 9150593972437638709312) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 11141382182) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 3422724115) (lf 1116999922857476160) (lf 3422724115) (lf 3422724115)) (node (lf 16711688377) (lf 1062965520469164052) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 8707800041680603316260) (lf 6510321693) (lf 6510321693)) (lf 8389615723)) (node (node (lf 10773348927598900822020) (lf 1116987273641295900) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6778593349) (lf 738678309214519308) (lf 6778593349) (lf 6778593349)) (node (lf 16443547845) (lf 8560118009296671146032) (lf 16443547845) (lf 16443547845)) (lf 3293467)) (node (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 7315431437) (lf 129751768203276) (lf 7315431437) (lf 7315431437)) (node (lf 139104127590573) (lf 9003074060844199149628) (lf 139104127590573) (lf 139104127590573)) (lf 3473761))) (node (node (node (lf 1646729) (lf 139648916504604) (lf 1646729) (lf 1646729)) (node (lf 64325255864357) (lf 9298167929425630068808) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 1098975076840013872) (lf 974937) (lf 974937)) (lf 139104664576181)) (node (node (lf 14295408773) (lf 1080977173353726030) (lf 14295408773) (lf 14295408773)) (node (lf 68723839311925) (lf 12617146428) (lf 68723839311925) (lf 68723839311925)) (node (lf 12986944728738600517712) (lf 104464745218086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675216444)) (node (node (lf 15637733541) (lf 1080969471201902620) (lf 15637733541) (lf 15637733541)) (node (lf 13893181639) (lf 8707601870102859120652) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 8707908134668730171440) (lf 66527500755017) (lf 66527500755017)) (lf 3359023)) (node (node (lf 103915460010125) (lf 7822284277342989189172) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967695) (lf 103363622961166) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735783) (lf 8781695128555888640080) (lf 140203907735783) (lf 140203907735783)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 4228210727) (lf 9150593965840568942644) (lf 4228210727) (lf 4228210727)) (node (lf 7583965263) (lf 7674638249566820237332) (lf 7583965263) (lf 7583965263)) (lf 62129722499121)) (node (node (lf 9463480452) (lf 1008905279020490804) (lf 9463480452) (lf 9463480452)) (node (lf 134702859460757) (lf 9298167936022699835476) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368585) (lf 15973220462) (lf 14564368585) (lf 14564368585)) (lf 8523800679)) (node (node (lf 1946378251) (lf 1144037459110920227) (lf 1946378251) (lf 1946378251)) (node (lf 8523358271) (lf 747685508200841224) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 8707691958588081111082) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 1044936280432230536) (lf 1135023662652096540) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614601) (lf 7674638245168773726220) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 7822347334334842257472) (lf 4362477613) (lf 4362477613)) (node (lf 123159329751240) (lf 792723705108496420) (lf 123159329751240) (lf 123159329751240)) (lf 8892402629997261095088)) (node (node (lf 3288457225) (lf 927848738507571264) (lf 3288457225) (lf 3288457225)) (node (lf 11437512784544167936022) (lf 9372081028500401651824) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 104576584825608356753915930) (lf 97867541135396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238745)) (node (node (lf 1843361) (lf 1135043458626453624) (lf 1843361) (lf 1843361)) (node (lf 106115557171361) (lf 114358336749576) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 129753781469226) (lf 7315693637) (lf 7315693637)) (lf 3178761)) (node (node (lf 59927477723179) (lf 9371756731943835041836) (lf 59927477723179) (lf 59927477723179)) (node (lf 614411) (lf 8707718963693170966540) (lf 614411) (lf 614411)) (node (lf 8389501035) (lf 9002947957855609290808) (lf 8389501035) (lf 8389501035)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 123151745048604) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 9298239982621621616704) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726246480931749908) (lf 846770199171924010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727597867093)) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 12685041835) (lf 14161313828) (lf 12685041835) (lf 12685041835)) (node (lf 1024093) (lf 130852890460196) (lf 1024093) (lf 1024093)) (lf 16980599027)) (node (node (lf 15369412773) (lf 900818886352863260) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 801728703997820940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 7674692308155511570480) (lf 7047274535) (lf 7047274535)) (lf 3473693)) (node (node (lf 103915460059301) (lf 8855446056262632734764) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124504285802479628) (lf 738678309348737038) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1135037413930598572) (lf 7674728344649111994430) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162467))) (node (node (node (lf 2885804043) (lf 864785690951942188) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299797) (lf 9372026963314640552008) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038938879508502) (lf 11946688562) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641205973)) (node (node (lf 188435) (lf 1008922877850550356) (lf 188435) (lf 188435)) (node (lf 33538661785629) (lf 950373883335802942) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 9003056034351061729318) (lf 123709890896033) (lf 123709890896033)) (lf 139105067245757)) (node (node (lf 12416508041) (lf 927851479636181020) (lf 12416508041) (lf 12416508041)) (node (lf 13893165191) (lf 8560036924712169029644) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004680) (lf 9003074054247129382960) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424567)) (node (node (lf 6936768500368374268044) (lf 9298023803242437673012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 114358739402766) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 130855843250256) (lf 140203773452495) (lf 140203773452495)) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 7449436175) (lf 9298239976024551850036) (lf 7449436175) (lf 7449436175)) (node (lf 7584096337) (lf 9002812830075578630164) (lf 7584096337) (lf 7584096337)) (lf 13577312605488242360368)) (node (node (lf 11543879812) (lf 1116991671687872547) (lf 11543879812) (lf 11543879812)) (node (lf 9002839869819446395028) (lf 9372026969911710318676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 6936741473815424745508) (lf 16711950553) (lf 16711950553)) (lf 16712130791)) (node (node (lf 10478020865789331144716) (lf 1117024657037197347) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2089151) (lf 1062937482117349384) (lf 2089151) (lf 2089151)) (node (lf 1990891) (lf 103365502009386) (lf 1990891) (lf 1990891)) (lf 140204243271870)) (node (node (lf 11611234443) (lf 1135030259721961500) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8560090967907697573900) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 7231970454783723536440) (lf 7315742763) (lf 7315742763)) (lf 3457353))) (node (node (node (lf 11074117765) (lf 94568939094044) (lf 11074117765) (lf 11074117765)) (node (lf 12953460909) (lf 9298086860234290741312) (lf 12953460909) (lf 12953460909)) (node (lf 131956429430984) (lf 11007164452) (lf 131956429430984) (lf 131956429430984)) (lf 1990771)) (node (node (lf 5435924489) (lf 954870336271843392) (lf 5435924489) (lf 5435924489)) (node (lf 8120705081) (lf 950356287794053132) (lf 8120705081) (lf 8120705081)) (node (lf 1728715) (lf 9002839860469435924516) (lf 1728715) (lf 1728715)) (lf 1121531563521933496)) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 6493893502061884063756) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 7010564485504485965872) (lf 6778560549) (lf 6778560549)) (lf 3375377)) (node (node (lf 59926672416805) (lf 8265006130714777223212) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 107761535320076) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 129754720993336) (lf 8389500973) (lf 8389500973)) (lf 3359063))) (node (node (node (lf 4899020807) (lf 131952334995484) (lf 4899020807) (lf 4899020807)) (node (lf 64325524299827) (lf 9372081002112122585152) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206549) (lf 1098971778305130538) (lf 134705007206549) (lf 134705007206549)) (lf 68727329300533)) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222563498) (lf 950373882396278832) (lf 104466222563498) (lf 104466222563498)) (node (lf 16980386013) (lf 8560081975002093977638) (lf 16980386013) (lf 16980386013)) (lf 17114816747)) (node (node (lf 1368103) (lf 1080962874132037660) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 1044923083876270092) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257831) (lf 9002866888664269963312) (lf 15638257831) (lf 15638257831)) (lf 3195173)) (node (node (lf 130304812884139) (lf 9150666019036560490540) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 1098966279539032078) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 134153170223166) (lf 8523751535) (lf 8523751535)) (lf 3309923))) (node (node (node (lf 11476787339) (lf 1008900880973979692) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 9298113889528636407886) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728711) (lf 1098981673909780540) (lf 1728711) (lf 1728711)) (lf 139104664461493)) (node (node (lf 12416360585) (lf 1144030862041055267) (lf 12416360585) (lf 12416360585)) (node (lf 11658900736126696718380) (lf 14161674320) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 123709823844512) (lf 6567833617236861780010) (lf 123709823844512) (lf 123709823844512)) (lf 1139548161054703836)) (node (node (lf 15637815461) (lf 1117002666804314140) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 6789167508031340363788) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 6936804531906789441586) (lf 132506789404873) (lf 132506789404873)) (lf 3350935)) (node (node (lf 8707709974640019669132) (lf 9150485879449511854132) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 792721505279934484) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1144046262788374734) (lf 130857453863016) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3457393))))) (node (node (node (node (node (lf 1138821) (lf 3195253) (lf 1138821) (lf 1138821)) (node (lf 7449485355) (lf 9298086853637220974644) (lf 7449485355) (lf 7449485355)) (node (lf 7583965263) (lf 9002749779680795328532) (lf 7583965263) (lf 7583965263)) (lf 62129856946257)) (node (node (lf 1946263563) (lf 1135014320024813612) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 9371954909019137376334) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 13154648132) (lf 6510288981) (lf 6510288981)) (lf 9150688575524852891828)) (node (node (lf 14564139169) (lf 1080987066810892384) (lf 14564139169) (lf 14564139169)) (node (lf 16980091061) (lf 7674476113383164837896) (lf 16980091061) (lf 16980091061)) (node (lf 942115) (lf 8707655929791062081578) (lf 942115) (lf 942115)) (lf 1139544861982818492)) (node (node (lf 15637881009) (lf 1080977167783411740) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 9002776796880513089548) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 103366038880306) (lf 136905372803301) (lf 136905372803301)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567661928462) (lf 7600959383852160712768) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 7583965257) (lf 103364025614356) (lf 7583965257) (lf 7583965257)) (lf 132507192074449)) (node (node (lf 647183) (lf 1135006070465912884) (lf 647183) (lf 647183)) (node (lf 4228325415) (lf 9298240000213807661152) (lf 4228325415) (lf 4228325415)) (node (lf 761931) (lf 7010555471708161441828) (lf 761931) (lf 761931)) (lf 66528306077753)) (node (node (lf 10478164998020038557708) (lf 1135039055815114819) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11806208975238779568176) (lf 96766150443016) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1597603) (lf 8560226092389193351210) (lf 1597603) (lf 1597603)) (lf 3252619)) (node (node (lf 33538393350187) (lf 1135043453861691420) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560226109437932765320) (lf 7674674273965792755724) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 104465953177656) (lf 15906726059) (lf 15906726059)) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 105564055535644) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11289920812058490978322) (lf 9298113881832055013440) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 1044926383753330726) (lf 1990867) (lf 1990867)) (lf 16443662515)) (node (node (lf 1225023082331226124) (lf 1080969474624847936) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711622837) (lf 1062965519932293132) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 103365099356196) (lf 6510321749) (lf 6510321749)) (lf 2056315)) (node (node (lf 1351717) (lf 954857684640038940) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 6493920523659648335884) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 7010591507102250238000) (lf 16443613413) (lf 16443613413)) (lf 3195157)) (node (node (lf 59927477723173) (lf 9150485875051465343020) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315529797) (lf 114358605185036) (lf 7315529797) (lf 7315529797)) (node (lf 139104396091621) (lf 8560226102284798001212) (lf 139104396091621) (lf 139104396091621)) (lf 3375457))) (node (node (node (lf 13490004103) (lf 136352529055772) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286613) (lf 9371900862525073948744) (lf 33538930286613) (lf 33538930286613)) (node (lf 9002984002601856041108) (lf 882802294725836848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320661)) (node (node (lf 14295408787) (lf 1144024269602144328) (lf 14295408787) (lf 14295408787)) (node (lf 1548349) (lf 14161428530) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 7674674288259443916838) (lf 1040479) (lf 1040479)) (lf 68727329366077)) (node (node (lf 11879637157) (lf 927847081589604380) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 6493992581253686394892) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 8707800048277673082928) (lf 15503777959) (lf 15503777959)) (lf 3162411)) (node (node (lf 103915728511117) (lf 9372080991117006307372) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 7674638246268285353998) (lf 114912858300615) (lf 114912858300615)) (node (lf 110621361578709332567834702) (lf 130855037943876) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 4228259855) (lf 9298113875234985246772) (lf 4228259855) (lf 4228259855)) (node (lf 5436465225) (lf 93468420816916) (lf 5436465225) (lf 5436465225)) (lf 62129856716849)) (node (node (lf 368653) (lf 954862082686615587) (lf 368653) (lf 368653)) (node (lf 101716973625493) (lf 9372081009808703979598) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967257) (lf 1062977066146562152) (lf 8120967257) (lf 8120967257)) (lf 8523817079)) (node (node (lf 118759605043336) (lf 1117015865977405536) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564735) (lf 7674485120582419595272) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8707664936990316838954) (lf 1990885) (lf 1990885)) (lf 14093884496544365527102)) (node (node (lf 1044936280432230564) (lf 1008922871206674460) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912455614661) (lf 6936768482219049484300) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 8560226096787239862322) (lf 15638241481) (lf 15638241481)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 532529) (lf 9150485886046581620800) (lf 532529) (lf 532529)) (node (lf 132506252353743) (lf 134150351650836) (lf 132506252353743) (lf 132506252353743)) (lf 132506789224625)) (node (node (lf 1006739465) (lf 900825483422752832) (lf 1006739465) (lf 1006739465)) (node (lf 11437512784544570687526) (lf 9372081019704308629600) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007691) (lf 6789203550022498926628) (lf 1007691) (lf 1007691)) (lf 13872496543862660726840)) (node (node (lf 12751995022) (lf 1135043453861691427) (lf 12751995022) (lf 12751995022)) (node (lf 1441187618913452080) (lf 103363220307976) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258181) (lf 9003056036550084984874) (lf 7047258181) (lf 7047258181)) (lf 3326211)) (node (node (lf 24741897609229) (lf 8264952087519248678956) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 7674692288364302270476) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 107764488110136) (lf 15772246187) (lf 15772246187)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 113262784528412) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 9298167925027583557696) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 792727003643379754) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727597867123)) (node (node (lf 1812127763) (lf 1135012667535654947) (lf 1812127763) (lf 1812127763)) (node (lf 2039993) (lf 14161182740) (lf 2039993) (lf 2039993)) (node (lf 761941) (lf 114360215797796) (lf 761941) (lf 761941)) (lf 8523833459)) (node (node (lf 12148121765) (lf 1135001672419213340) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 747685508469276684) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547813) (lf 8707691961886615994416) (lf 16443547813) (lf 16443547813)) (lf 3375389)) (node (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802479684) (lf 130851279847436) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1135039063399416036) (lf 129754989428796) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145))) (node (node (node (lf 1138699) (lf 139651063988252) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 9371954905720602493000) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 11812470832) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 14295670933) (lf 1117005970372755534) (lf 14295670933) (lf 14295670933)) (node (lf 35738221912093) (lf 14161510460) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401457348696) (lf 8560172046994641551398) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050138345532)) (node (node (lf 12416589991) (lf 1116998268757737500) (lf 12416589991) (lf 12416589991)) (node (lf 15503794375) (lf 90169349013516) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 8781695110963702595632) (lf 66528037642313) (lf 66528037642313)) (lf 3457327)) (node (node (lf 130304812884133) (lf 8265006135112823734324) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532717255) (lf 7674728318260832927758) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 127557308317776) (lf 132507192058063) (lf 132507192058063)) (lf 3260781)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (node (lf 2886000655) (lf 9298167918430513791028) (lf 2886000655) (lf 2886000655)) (node (lf 6510223433) (lf 8707655917696434176020) (lf 6510223433) (lf 6510223433)) (lf 62129454063665)) (node (node (lf 94567463469188) (lf 1008913530995081268) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322458773) (lf 9371954912317672259668) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885013) (lf 16375873652) (lf 16711885013) (lf 16711885013)) (lf 1040503)) (node (node (lf 1270030489893355530) (lf 1144037461594194016) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 1040447) (lf 765699906710355976) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 101166478721066) (lf 1990887) (lf 1990887)) (lf 140204511772910)) (node (node (lf 1044936280432214152) (lf 1144030862041055260) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 119311039013061) (lf 8707655913298387664908) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016073) (lf 129754318340146) (lf 16712016073) (lf 16712016073)) (lf 3375433))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 8265069192104676802624) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773448) (lf 846766900637040676) (lf 131955422773448) (lf 131955422773448)) (lf 1085498367919390896)) (node (node (lf 5435940873) (lf 954868679756480547) (lf 5435940873) (lf 5435940873)) (node (lf 1515577) (lf 9372081032898448162936) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 6936804524210208047140) (lf 1810643) (lf 1810643)) (lf 136905641238713)) (node (node (lf 15101075617) (lf 1144050655733727352) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118384) (lf 129751499767816) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 134151828045866) (lf 7315693605) (lf 7315693605)) (lf 3211529)) (node (node (lf 59926403964941) (lf 7379562415175108132908) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 104463000387596) (lf 7181295691) (lf 7181295691)) (node (lf 8389533805) (lf 114361557975096) (lf 8389533805) (lf 8389533805)) (lf 3473749))) (node (node (node (lf 13356032135) (lf 123156241842204) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 9372026958916594040896) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771093) (lf 882798996190953514) (lf 134704738771093) (lf 134704738771093)) (lf 68727597867061)) (node (node (lf 46731190509587) (lf 1144019866924613667) (lf 46731190509587) (lf 46731190509587)) (node (lf 16845873331) (lf 14161362986) (lf 16845873331) (lf 16845873331)) (node (lf 761885) (lf 134151425392676) (lf 761885) (lf 761885)) (lf 16980599019)) (node (node (lf 99517413499013) (lf 927840484519739420) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 828750301762093068) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927751) (lf 8707709976285125509168) (lf 7449927751) (lf 7449927751)) (lf 3490077)) (node (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285399777292) (lf 747685508603494414) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1135039063399366828) (lf 9002947961154144174142) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195235))) (node (node (node (lf 9597722763) (lf 878307491996762156) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 9298276015816687157320) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 846777895753318456) (lf 1777875) (lf 1777875)) (lf 136905641205941)) (node (node (lf 188423) (lf 1117009268907638868) (lf 188423) (lf 188423)) (node (lf 68723570810925) (lf 950373883738456132) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 127554489745446) (lf 123709622460577) (lf 123709622460577)) (lf 139104664527069)) (node (node (lf 15637880999) (lf 954873077803057180) (lf 15637880999) (lf 15637880999)) (node (lf 15503777927) (lf 91268860657676) (lf 15503777927) (lf 15503777927)) (node (lf 13282196226605860044872) (lf 129754184122416) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178809)) (node (node (lf 8707709976289488486564) (lf 9371810779537410097204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 134149948997646) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9372026984762366017742) (lf 134154378182736) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 7449600039) (lf 9372026952319524274228) (lf 7449600039) (lf 7449600039)) (node (lf 794705) (lf 97866467393556) (lf 794705) (lf 794705)) (lf 13577312604388730732592)) (node (node (lf 1171471) (lf 1116991674574110772) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 9298276022413756923988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843417) (lf 7674611236765148987428) (lf 1843417) (lf 1843417)) (lf 17114783987)) (node (node (lf 10478164980977407000588) (lf 1117024657037197379) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 1098966279136378888) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 104465013653546) (lf 1925315) (lf 1925315)) (lf 1148555360443678910)) (node (node (lf 15772000427) (lf 1144037459110920220) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 8707664920497642422284) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449960491) (lf 7674692312553558081592) (lf 7449960491) (lf 7449960491)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 94562496643100) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 9371873836529263165504) (lf 16174686381) (lf 16174686381)) (node (lf 696403) (lf 765703206855852070) (lf 696403) (lf 696403)) (lf 7852679219)) (node (node (lf 5436219405) (lf 1008911876090232867) (lf 5436219405) (lf 5436219405)) (node (lf 66524816023605) (lf 950362884863918092) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 101166076067876) (lf 2056403) (lf 2056403)) (lf 1121531563521802424)) (node (node (lf 1351843) (lf 810742494416699420) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7674485122781442850828) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8560090987698906873904) (lf 15906709733) (lf 15906709733)) (lf 3408145)) (node (node (lf 33538393350157) (lf 8855301941074556616748) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772246155) (lf 8560226075896518934540) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 130854232637496) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424599))) (node (node (node (lf 4899020805) (lf 131954482479132) (lf 4899020805) (lf 4899020805)) (node (lf 29140480991253) (lf 7822347338732888768584) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 11409817642) (lf 134704470204565) (lf 134704470204565)) (lf 68727329169461)) (node (node (lf 10182981046450943836164) (lf 927851487487967304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451705696434) (lf 1062965522348212272) (lf 137451705696434) (lf 137451705696434)) (node (lf 16980353237) (lf 8707655927592038826022) (lf 16980353237) (lf 16980353237)) (lf 2089211)) (node (node (lf 319495) (lf 1116991671687872540) (lf 319495) (lf 319495)) (node (lf 954873085387358340) (lf 1062937482385784844) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577847527) (lf 104465416306736) (lf 16577847527) (lf 16577847527)) (lf 3227941)) (node (node (lf 130303739125901) (lf 9298239971626505338924) (lf 130303739125901) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 10738581518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211023) (lf 8707800059272789360708) (lf 7584211023) (lf 7584211023)) (lf 3342691))) (node (node (node (lf 13624270987) (lf 1116987273641295907) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 9371900865823608832078) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023635) (lf 12617777212) (lf 2023635) (lf 2023635)) (lf 139104664330421)) (node (node (lf 14563844233) (lf 1144030864524427348) (lf 14563844233) (lf 14563844233)) (node (lf 12953559221) (lf 15839420524) (lf 12953559221) (lf 12953559221)) (node (lf 123709823778976) (lf 6789194546121779052586) (lf 123709823778976) (lf 123709823778976)) (lf 1139548161054703804)) (node (node (lf 12416491657) (lf 1135017065582231580) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 6936741460621285212172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145191) (lf 7674674294856513683506) (lf 16175145191) (lf 16175145191)) (lf 3375425)) (node (node (lf 8707709976289488437388) (lf 9298059832039456702516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 1062937482922655764) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1144046262788341966) (lf 134155988795496) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3482023))))) (node (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 4228259879) (lf 8265096207105371308084) (lf 4228259879) (lf 4228259879)) (node (lf 663631) (lf 90169885884436) (lf 663631) (lf 663631)) (lf 62129856946225)) (node (node (lf 1946263557) (lf 864790095440904244) (lf 1946263557) (lf 1946263557)) (node (lf 103916265447589) (lf 9298239990318203011150) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 1062963872007028816) (lf 5973385289) (lf 5973385289)) (lf 9298262528114529304756)) (node (node (lf 101165808386184) (lf 1080987063388209219) (lf 101165808386184) (lf 101165808386184)) (node (lf 16980091053) (lf 76974940848136) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 9002803834970951778346) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 15637815433) (lf 1117005965339246620) (lf 15637815433) (lf 15637815433)) (node (lf 99135754527527676485877828) (lf 93467883945996) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 104465550524466) (lf 132506789388489) (lf 132506789388489)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 1450033) (lf 7822320312737077985344) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 104463537258516) (lf 7584096337) (lf 7584096337)) (lf 132507191877809)) (node (node (lf 13892706443) (lf 1135014320561684532) (lf 13892706443) (lf 13892706443)) (node (lf 3825524759) (lf 9372026976508780085344) (lf 3825524759) (lf 3825524759)) (node (lf 1007709) (lf 7674638258362913259556) (lf 1007709) (lf 1007709)) (lf 13872496543863466164312)) (node (node (lf 12819112079) (lf 1135039060579942512) (lf 12819112079) (lf 12819112079)) (node (lf 1441187619047702584) (lf 6936804508817045258248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 8707800044979138199594) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3285391)) (node (node (lf 26941055131661) (lf 1144050653250650140) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 8560117989505461846028) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 7674728341350577111096) (lf 16846282987) (lf 16846282987)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 107215269134364) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 9371900858127027437632) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 1062940782262845478) (lf 1728659) (lf 1728659)) (lf 16577880243)) (node (node (lf 1225023082331226120) (lf 1080971125838446656) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16711622837) (lf 14161117196) (lf 16711622837) (lf 16711622837)) (node (lf 794717) (lf 104464611000356) (lf 794717) (lf 794717)) (lf 8523849851)) (node (node (lf 10773132750418740527108) (lf 1008900880973791260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1613893) (lf 8707529812508821061644) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7231952435987167510576) (lf 15906676933) (lf 15906676933)) (lf 3277077)) (node (node (lf 59926403915789) (lf 9298059827641410191404) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436383245) (lf 127552744914956) (lf 5436383245) (lf 5436383245)) (node (lf 132507057823917) (lf 114361826410556) (lf 132507057823917) (lf 132507057823917)) (lf 3408225))) (node (node (node (lf 1122437) (lf 138549404860444) (lf 1122437) (lf 1122437)) (node (lf 64325524332597) (lf 8855446071655795523656) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002017000365523092) (lf 1044931881311469616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320629)) (node (node (lf 117110136283283) (lf 954876383787122766) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738221977645) (lf 950373882933149752) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 101166210285606) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548)) (node (node (lf 12416508069) (lf 954868679756480540) (lf 12416508069) (lf 12416508069)) (node (lf 5302198343) (lf 6936714439023520940044) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 8781587024572645507120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331)) (node (node (lf 130304812916909) (lf 7379562419573154644020) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 96766553096206) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 134153572876356) (lf 140203907735787) (lf 140203907735787)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 7449600049) (lf 9371900851529957670964) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192783) (lf 6936768486617095995412) (lf 62128917192783) (lf 62128917192783)) (lf 62129722695761)) (node (node (lf 3020136461) (lf 954870335466537012) (lf 3020136461) (lf 3020136461)) (node (lf 103915996881045) (lf 8855446078252865290324) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 15570567272) (lf 8120901705) (lf 8120901705)) (lf 991351)) (node (node (lf 118759605141640) (lf 1135030262339436640) (lf 118759605141640) (lf 118759605141640)) (node (lf 532543) (lf 78074452492296) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 97867943788586) (lf 1876163) (lf 1876163)) (lf 14093884494345342271550)) (node (node (lf 1044931881714614408) (lf 1080980466318344220) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595147973) (lf 7010555458514021908492) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 114361155321906) (lf 136905372803273) (lf 136905372803273)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 7583834161) (lf 9298059838636526469184) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353737) (lf 747687708834709540) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536)) (node (node (lf 3288457229) (lf 900827140743299136) (lf 3288457229) (lf 3288457229)) (node (lf 11437512784544570687510) (lf 9298276037806919712880) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 614427) (lf 6936777502612443775012) (lf 614427) (lf 614427)) (lf 13872496542763149099064)) (node (node (lf 1556622) (lf 1135043456478969976) (lf 1556622) (lf 1556622)) (node (lf 106115691389089) (lf 7674701293364533772296) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 127554758180906) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 59926403964965) (lf 9150395803058917769260) (lf 59926403964965) (lf 59926403964965)) (node (lf 647243) (lf 8707709956493916209164) (lf 647243) (lf 647243)) (node (lf 9224444023324234301610) (lf 8560226100085774745656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375445))) (node (node (node (lf 11208302727) (lf 116559171977244) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286643) (lf 9371954901322555981888) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762089264516544363790356) (lf 801734202898137130) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306159701)) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 12819341491) (lf 116012436684880) (lf 12819341491) (lf 12819341491)) (node (lf 8389369941) (lf 9003074047650059616292) (lf 8389369941) (lf 8389369941)) (lf 8523833451)) (node (node (lf 15369347237) (lf 1144008871808172060) (lf 15369347237) (lf 15369347237)) (node (lf 46734143692805) (lf 765699906978791436) (lf 46734143692805) (lf 46734143692805)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845)) (lf 3391773)) (node (node (lf 97318390292621) (lf 9298113870836938735660) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249052440094292082700) (lf 134149814779916) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1080994218402152620) (lf 130854501072956) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3514795))) (node (node (node (lf 1812045835) (lf 864785690750451747) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 9150666034429723279432) (lf 33538661720085) (lf 33538661720085)) (node (lf 974919) (lf 1044932980823097394) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 117110136283269) (lf 1135020368882270286) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723839311917) (lf 12617244732) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457348688) (lf 8781587019075087368230) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088509751603462204)) (node (node (lf 11879637129) (lf 1135012667535654940) (lf 11879637129) (lf 11879637129)) (node (lf 13490512007) (lf 6272640659568023879692) (lf 13490512007) (lf 13490512007)) (node (lf 13282196226605860044900) (lf 127555160834096) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162419)) (node (node (lf 130303739076749) (lf 8855301945472603127860) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 8560226076996030562318) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 8781713142954398154832) (lf 140203907735759) (lf 140203907735759)) (lf 3342701)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 7449436199) (lf 9371954894725486215220) (lf 7449436199) (lf 7449436199)) (node (lf 7583965257) (lf 96766955749396) (lf 7583965257) (lf 7583965257)) (lf 13577312605488510992464)) (node (node (lf 11543879818) (lf 1080962874132037667) (lf 11543879818) (lf 11543879818)) (node (lf 6936804533563976614036) (lf 9150666041026793046100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777877) (lf 91270471270436) (lf 1777877) (lf 1777877)) (lf 16712130803)) (node (node (lf 33537051025429) (lf 1144037459110920259) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581247) (lf 792721504474628104) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 7674692304856976687146) (lf 1892547) (lf 1892547)) (lf 140204511772862)) (node (node (lf 1400875) (lf 1080987063388209180) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 9002803818478277361676) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 130853829984306) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408201))) (node (node (node (lf 13221568645) (lf 139651063988259) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 8855365002464456196160) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430990) (lf 882795697656070180) (lf 131956429430990) (lf 131956429430990)) (lf 1085498367650955440)) (node (node (lf 5436219407) (lf 954868685058244672) (lf 5436219407) (lf 5436219407)) (node (lf 4362543157) (lf 950337596096102412) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 7674674287159932289060) (lf 1810635) (lf 1810635)) (lf 136905641107641)) (node (node (lf 303139) (lf 1144050657881211000) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 130851011411976) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852564549) (lf 6789203556619568693296) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 33538393350181) (lf 7600923344060025405484) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302214667) (lf 7674728317161321299980) (lf 5302214667) (lf 5302214667)) (node (lf 68727060930605) (lf 8781695115361749106744) (lf 68727060930605) (lf 68727060930605)) (lf 3490133))) (node (node (node (lf 891803995215036551) (lf 123151745310748) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 33538661834789) (lf 9298276011418640646208) (lf 33538661834789) (lf 33538661834789)) (node (lf 134705007206597) (lf 1044928582776586282) (lf 134705007206597) (lf 134705007206597)) (lf 66528306045013)) (node (node (lf 29139004465157) (lf 1144019869408149568) (lf 29139004465157) (lf 29139004465157)) (node (lf 16845873323) (lf 950362887279837232) (lf 16845873323) (lf 16845873323)) (node (lf 8389369885) (lf 6494019617145101828134) (lf 8389369885) (lf 8389369885)) (lf 2072827)) (node (node (lf 125906229502117) (lf 954862082686615580) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 882793497290637324) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 103365904662576) (lf 16040927463) (lf 16040927463)) (lf 3522845)) (node (node (lf 130303739125925) (lf 9298167914032467279916) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802430476) (lf 765699907113009166) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1957999) (lf 114361960628286) (lf 1957999) (lf 1957999)) (lf 3228003))) (node (node (node (lf 11476770955) (lf 927848737165393964) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447603) (lf 9372062992111659581512) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777863) (lf 1044936279357980728) (lf 1777863) (lf 1777863)) (lf 136905641074869)) (node (node (lf 10805747849) (lf 1135023665269669972) (lf 10805747849) (lf 10805747849)) (node (lf 68723570810909) (lf 1062965523690389572) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709823844560) (lf 129753513033766) (lf 123709823844560) (lf 123709823844560)) (lf 139104664527037)) (node (node (lf 12416589989) (lf 1008916274136809500) (lf 12416589989) (lf 12416589989)) (node (lf 8486430125394151096454) (lf 6494019602851450667020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 130853695766576) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244349)) (node (node (lf 8707655931444491223180) (lf 8265042163909842763828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936862535504150670) (lf 747685509006147604) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1144046262788374758) (lf 8781713156148537688168) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3408241)))) (node (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449403407) (lf 9298276004821570879540) (lf 7449403407) (lf 7449403407)) (node (lf 925777) (lf 101165002326036) (lf 925777) (lf 925777)) (lf 132507192107241)) (node (node (lf 122891) (lf 1116991671687995444) (lf 122891) (lf 122891)) (node (lf 9002857885867424645268) (lf 9372062998708729348180) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711885001) (lf 8707628904894762926116) (lf 16711885001) (lf 16711885001)) (lf 17114783975)) (node (node (lf 10478164998020038606868) (lf 1117024662070427760) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356260921) (lf 10738532360) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925283) (lf 8560172049193664806954) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 1053936882281627786) (lf 1117024657037197340) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 97865930522636) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8707709980683172020280) (lf 16040960235) (lf 16040960235)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 107213926793244) (lf 11074183301) (lf 11074183301)) (node (lf 16174817457) (lf 8265096213702441074752) (lf 16174817457) (lf 16174817457)) (node (lf 942163) (lf 792724804620124198) (lf 942163) (lf 942163)) (lf 111830139851395719213236274)) (node (node (lf 5436219401) (lf 1008911880586788928) (lf 5436219401) (lf 5436219401)) (node (lf 1405189058732695604) (lf 950363984375562252) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056395) (lf 7674692301558441803812) (lf 2056395) (lf 2056395)) (lf 9187586568371679461560)) (node (node (lf 1368227) (lf 864785690750451740) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8781289767206029213708) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8707664940288851722288) (lf 16443580645) (lf 16443580645)) (lf 3457297)) (node (node (lf 59927477755949) (lf 9150449846254446313516) (lf 59927477755949) (lf 59927477755949)) (node (lf 1053955576127045770) (lf 8707800028486463782924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 134152767569976) (lf 139104396091627) (lf 139104396091627)) (lf 3359067))) (node (node (node (lf 1188989884648439812) (lf 136347495194652) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 8265069196502723313736) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 801737501433020464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 112434676557187077582389300)) (node (node (lf 10182981059645083369476) (lf 1008916274136809507) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 137451705696426) (lf 14161412144) (lf 137451705696426) (lf 137451705696426)) (node (lf 138553499295956) (lf 96768163708966) (lf 138553499295956) (lf 138553499295956)) (lf 2056435)) (node (node (lf 843815) (lf 1135006070465789980) (lf 843815) (lf 843815)) (node (lf 1026930679425286276) (lf 1098966279404814348) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 8707746005082144538672) (lf 16040911047) (lf 16040911047)) (lf 3260709)) (node (node (lf 103915728511141) (lf 9372026947921477763116) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465358) (lf 90169483231246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735147) (lf 114362363281476) (lf 8523735147) (lf 8523735147)) (lf 3178857))) (node (node (node (lf 13624500363) (lf 1116987273641484332) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 8855446074954330406990) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023623) (lf 12751994942) (lf 2023623) (lf 2023623)) (lf 9298276040563618513108)) (node (node (lf 14564139157) (lf 1144030862041055299) (lf 14564139157) (lf 14564139157)) (node (lf 12953559213) (lf 5239505895649074839560) (lf 12953559213) (lf 12953559213)) (node (lf 123709555343520) (lf 6936768498711723900970) (lf 123709555343520) (lf 123709555343520)) (lf 1139548161054572732)) (node (node (lf 15637880997) (lf 1144024264971190300) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 7010528436916257636364) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 9002839868166017318962) (lf 136904835915977) (lf 136904835915977)) (lf 3408193)) (node (node (lf 3288686631) (lf 9371846808334429126708) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 10738630676) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 130857722298476) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p30041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cf27b7c4d51d511ede3e787b68e871e243a147a590561e927b6c6d7060a19c437f4f6789ca1a347b34e55828239527b5c4db1ed304cc27d4f678bb6186c3878f659d8e1fd27b1c7710ef93d8625884a7023d3bee2208efa9ebf104426584e1075e3d6439d873f10561ff43d287cb07ba11a42754f5d88da11ac1584f5b887a122406d865909a211427acc08b080e03127abc7d11eab1e1c19647fb8ffa1fea7a9c69b0af21ae2799c4cb09c219bc4dc843d090a3ccc50084ea9e67192c3378f3313713c7e2708f1e9ea30d5422f4f4f85ba0b7c0a1831b025e01ec0cf85ab1c453d3616386710dfa3d3435e4efb8cde3bea783c44109ba3c1a7a6c5c50b7e3bca7a5c42b1c4d3c7e78f8f0c8edb1ff43b64f4988823c1a79dc6ab103b3cec40e4f479d561dfa796cf2d0d553aee2728eba81df03bc073801e9e8b0bdc32a8e9a9e87022c08e4f418cd2149a748c48d1c2219647484f3f86263c2a79ec2e9064d3c2e27084c90d8e3c2a79dc81f10193ce63aa87cf10493cde24b810a9e6b12e416e4f3381b61142798c43d0ca6114227dc49d09f53cbe74683289e5b15dc4064f2b8cb21aaa794c68d1d493a6e270848d09923a6a793c43d069211323b8c82b0ee13c96763880a9e470d9c3ddc82b0f7611ca790c69d0d3e149a78fcecf0655118e24b84629e3b10bc24c84f68f0f1e243c34f1b845a0caa78cc8310f531ff43d44f178da21c5a78ac67d09ba1bfa789c30f064d3c4604b808b16c13c3e32a86aa9e1b123426584ec9e171c2c76484ec9e130c6c0954f0781da118a782c48f0ada1ab2274c48b084213a2781c5851e02149a77ac4e50d2a3bd2780c5bf0daa1bea77fc48b084613aa77ec31702553bee26e84629df320ac4148ec09def176c30d4e75888239d277ac3150e151dce40887729de71a6c34b85269d730c4475c8ec09d1b3a344144ef18bde0fd2777c3eb0bf11b6636d86d90a4d3bb622286d90c913bae36e831b0e393ba622084629dcf16d43774ee58882117a3e6c7cf0f993b8e1b784809dc3136c37f4edf845a0ca276ec0971db7022c5d846678cce19d42934ed9845e0caa74ec43d1d393b5e2f385eb0a4d3b56251810a9d6b139475a4ed39c223b461938ecf8f9a1f3c3c24ecd81a60a5a765c49f0b1e1b02751cea30f613b263e28ec7905620a2762c2f11d113b0e3638ec189ca1a54188870a9d7f125475ec4d909f53aee3858eb9905220ac3be83269d6f176c3864eb589923a24752881d08d6207c3e384ec9d671a541888ea49d631a547524eaf845e0ca2756c36b07513aae40f881c904320843d984508f2f207c3cb47b390221eca754c08b02493a9e21e848508a228047084ea589ca1b1c744870b103a3a8e40f882c9d431b7434c83190e2d3a7e24d8e929d3b11443d988110ea2047a74dc6eb09da38be717881c9d33110433985a70a4d3a5e32586ea9d2b198c33685268e9f207c3a74e9389b613ea748c6ab1d1f1f343e788129d1b20ac3be4e8b8d321c5a744c6c70dd50ef61de84c0829300bc0a44e8780ee39422b1c5650ac61202742c5ab0bed3a0e01c80989d0301dc048476f8ede1d6273fc54b08ba1a22730c55b1cc139f637b85450ba5026e2a286fe812f025c002809a9ca715842d58e5302c539ee25186990d7d39e62cf81fa89eb11dc23c84f48ef31fcc3bc4e778aae17da73ac4d908c539ce24f85950d7d39c603d819e84f7050c13d864504951e463e187909cdf1bdc1854e6d8aa615ca734c6031cd11e3e301878e9cd70cf422583529cd316642de4e678c021732732c4930901398e020845d01e116a602085a88d771aec23c86c29cc301440b14e5f8a3617da38fc71f00011c8639080009cbb1544305856e900f201440c87e08fdf04f401f828f02b11dbe40b876e8e571cac403478f8b321544382c5bd0a0e1f9c40b87d28dfb1bf425c870486c70d041b1472781961e3c393874701bd1cbe39787ee8fbb141c39787dc8abf0d0c02983f30abe0dda72dc5cd0b4316842d184c09cb304f42a6864502b2001c1254e578c8a1a0272ac5a5033d1d261a080430a9e0d7a395c72b0e911d9640b87649ca700340cf47d78fd61d76404875c8e4b1c943eb85069ca316ac0cf45d589b2124427c45d18ba2142c2ea4e4f8a8e1bea726c64505061a12725c419083e101c530431f9b8e0c7c6eb4e4980fe1302723c68d0d5a3916195880f10221e0227ac4f50e2a12fc1fa479b8ffa1e6a721c077039e0242720c5ab0bf138fe1708e3d8dc21b7c29343ab86da0dbc0b143a5875611dc1d245a9868211742a583628b4f16a42d384c09c770ee426085a707f938e6250810c9c6f12840874a018f8e15de40f87b08aeb28d41748a008a0315dc28085749c6b1ecc40887509c67132c08e84eb1c631d3c717c81f0f8d38b61d783ce98cb0eec1fe4c37986e05dc63247ab969605dc5a847318e621eaa712c49908523894715c4b709ed38a616180ed0219389e1b583fa9c4b0dac21483f69c471b7438c45fd8dae1c0a2fdc5fd0a2617ea710c4a3021d387e2d684c09c3b08b46a24e1b8be202aa70cc53f0b2d385e11c841f0116031270ac5c30b96149a709c47f08f201ac1d3489d914222742934e1189c2121426284ec9c1f131c20e83ce9c1b01e42604e0b8a3e142c01f81589c13033c1254e07826e0522702c0390125) (ReplayFast.packedGroup 6 0x38443e3857708a23d6c06989ab058638e2276c06b059a3eac276504d8f521f2a7bac9b9127e26ec4de904d137e12142628fa90f8e15dc7ad89ab05861e7c3a7806b1eea109c71c80d308a2192c0458801024a12bc1728fd307a5413603584c5090a0b347d487c70aee38e40698451089e192c825c3471fbd3dd603589bb098a12144e08fa90f8e15dc7ba89bf1eb6194c4d5845105863eae0698e389eeb01ac4dd84c5090a0b342ca8fab1eea38e2824c5690d4d411e1b584369f572704325865d1f561aea822cec70f4a1b1c2ec870908de0f82821c59f0b9d3af62488ebc8d87126436150418116406281fc5910d7540f62ab85f8a0773cb4228503984820652802c42b200940de1e99035895a1b9a819c34701a61182818c0a5018540be1e9902d8f421d4a815c5950b160d7a814c6d70df5408e2da9022a04f0c6c812c6dd0e2d408e0458bcaa043192c7ba501f8d8e1c2280ec4710d55406e26d84f6a03313543a7879f023a405e25783cea02b3d6c32c8f2ca02712b43845011877217a41fa47d38fa61f82807c6c70d1a1c22806c5770899394603d8e50a0171a3438550098bc61c3a803c5a707e20efa802c36b07ed400e7a986d50dfd3fde1a48ff69ffb0d941b58ffca0031a34785469386ce0f72348c6c710e621bc1868f0b0e1a1a4c34885df1fff15bc3a5c74b0fc13ff67e489b69ff700dc1ae4ff980ea02627fbc4c50ca63844500844c9feb113c7f9c5770f8e3ea27f8cf1907b53fbe3d087b49fdb0f8478c870c9fd7113c2bb87c709d51cc639887fe9fc33f8438e4fe98d1a3f9e363870a9fcb3d843754fe38b6a18627f0c5d707c13f7e24f85951de33bc41d34fdd8a960d7a344c36707c11a0e344850d0d053f6e24d84fe9fb313ac50084509faf15840b14fd5861a04ba7e9c5b10df93f4636887188f7b1ca43de4fcf8bb61c3a7e2cfc50d4d3f3626c849109ed3f2e2da86169f930ebc1ee4fc78086153c0ac4fc588de0e1a7dcc56d0d5d3c367dc87149dff0ebc1ed4ef188fe1afa773c5950d753b16265864b0cee19bc4d589c105ee3b9a753ce691dc93a6623f86c09cd301041af4e538bb60c5438747758e3e1dd2719c54106b51c8639087349c530dac1d0482b806e207e2a3835e903300cc01b8460902f177430c481181a61192407c64b0b621b9a404c7a50f3920163328e9888bf110422f472784aa1c9a400c4e11c651ff62628ea68fe710ac77847f189c23bfa0a4c53b02911fa626b8ec48fcb138478647db8a5239a23ecc1411ca51f3e24b8e2889e313842784245827609120ccc13903310d4e19e835287bb138c1ee4451887a1142226c43d0899114e21e845289df1384277470b89ca1c2a386c4e50e191c2627287088e23139438843e389c60f8a1f0c4e307c10f6e27183da87bf138c1ef414b826e052a0a3c137028d1d063e787408eab1f3c3aa472390121c8a3a5c8190e951c8640c87208fab2064402478d90321e323a2c8190e891d6e40c875a8fa720643f447a18ffa1e8239fc7fd0e7d11ce40884728f872044407463f903e18fa396c81f0e591e7e40f879e896720ac259476b90561daa3bdc77b0fc91e4e3bd8792822b1f0c08a47378f861cda3a3c7f30e8d1efe40b87be8e3f205c38f47c1902e1fc231fc8010c7d141e3ec85068f7f1f4c28347bd8fb6141a3a5c7d50a0d12ce3df84b28e5b1f0425944738f7a11ca08ac74b0229000639680008e471c8c00044e989c213a2275c4e109d51c3e272870e9ea313747a84e61827e3982738c1411ce13a1e0a08e869c9b15347264e59850639621d5c13f0755056609e815886b70d041ad436186820d82324c4450c91034622380d082c704fc0b144678882119a230c44108c111962208464877f0d141df435d86820d721afc34106bd0dde1a18376833f05040cf424b8286092a704c1431c113f0e3688e8a9ddb1a747764f038d7a1aec7a986971e053f0624f858f0d7d3efe2da8c909f7b0ebc1e64fbb893e163c35c4f259e4a1aaa7d3c3ff1f4d3d4622086791ea13ee633c86691dad3ede2df8f209f6b0dac24048218cba20823d8c49f0d8710bc27f44ed8b1e121426b84e1093e13b43e3881f0f6210f4228864b0cba26ac16386c29f67027404580c29d3b197474e4fb1904a1e8e3e787a2904310f426b82f710413ebe3db88248f2f0d9c71683890f2e1e7a7d6c4871f593e262438f889f5b138427687c7103e1ec479348218dd6036c4104fab858e26aa74ec4d705ee3a727d4c4e109d93e9e2158e2d136d3e9634786aa9f4704cc0854fa1826604aa7cfc3151e153e76210861a9f37034c0854f979d1a0c9236ac6d50da6149a3ccc8110f311e262e28f968eaf1e243ab4f9985ca1bfa7cbc5bf0a4d3e56187832a9f27136c78e4f9185160a4c085482990561394414870a9d6f139475b4efb81a6036c77d89b89f1f19c47c6c2c70d753e2e2d887009f130d241c54f07892e3c1a3cac7a50f29113e21e844e9f0f022c0904f85811610745e2445f88be0d542e74f838e9e1dfa7c0c59f1e413dfe04580c89bc30d246f04f7d8f4a1cea7a1c4d51e853dee24a8efa9d3b036c74e4f798d321af27bbc349070d047e130825b023d1ca600087c30e513c1e33e8f069ca305047284463888213742314f75887a034c2284f73812e022c20e8b589de30dac7784f718e9e)) (q (ReplayFast.packedGroup 6 0x16c788893e937711347f783d6936b13347168fef089926ae1a48b5690eb0b0c087405b8266016a438c4db1ed91c8e29f8e1906f71454340434f8a960d6a02dc37b10ea21c402d89bd069e1a444df8f07135626d415c8c7886f726ec49f84cb10ea21c402d89bd069e1a444df848d06f6192c754437b90ea21c402d89bd069e1a444df868f138203ac069837b1376123426e89b5092e3b94799893f09963ea43e287c71d8e1d3c78489c30dae1c0c1728f610e160c34095437b937621d4438805b137a0d3c34889bf091a26d449f84cb1f521f243e1837b0c9640e21bdc9bb127e132c43a887100b626f41a78691137e12344da837b1f521f1c06984dd092e3b94391834707fe41021bdc9bb127e132c03589bd10ea21c402d834f0d2226fc24684dd136a125c2308ee9020e0d1c325872306f6022c406879f1f4d3aa61bd8813136f1f347d446438c861a024dac9bb136e26d420a805b069e270449f89bb099626dc4da848b1f521f1c3cf874f01a6137475482e50dae022c40084af1e8b3e2c1e94f338b8a0d7a348c4dd0cde1a424dbc9c101f203dc02d80eb01a60d3c49f89bb09963c1c4de84971ea2164c7998159137e065424682271f521f1c3e88743083a022c82080c5068e02941d2842b136d27064dd893f09960d3c02d8f071356137424b8f7b1dd226fc325848d1f4a3ea21a7c05b137627042648fb9136a122c7d487c70e9e0d3c4df893f1f56034c07689ab05ee3d847a24fab93823ee44da89bb091613247d487c90f860d3c4df8fe5127e1f443a187c51d8e016c24b810d00b2108c7d98faa9fcb0b0c1bd865513550d3e4dd84c91f7226d42458fa90f8e3aac4de805b092e0b342c8834f13861b1c49f86bb0c9619dc37582f713553ee64dd84c900b6125c0358fb9137e12347d487c70f921d3c3e1893f0f9e26ac17b86551e8a0dec7b080d302193ee603589bd0b2626ec264805b092e0b3449f87cf0eee26ac06982f71d521d3c3e384ef1d960ffc762c47f075126f64dd805b127e132c7628f07135626f482f89bf091a3ea43e487c320c6192c7f29039136a0ae47dc503986f638de0358e369fcb3f9407c80f700b603ac7628f0720c619e40ac864b127e26ec265905f137e12347d487c90f8640e43479048a0c73b1402d8fe5127e26ec26e80d30996417c4df848d1f521f1c24b8ee5137a106c1a39040a0c30dac1fa505f80b6125c76284dd0cde3b941a38fe5127e26ec26580d3137a417620d84ef20821f1a82dc06102113f964dd89bd1d8a016c7bd89bf091a137424b8ee90c963c1c4d5841b098e13ac7d2c7c90f863b9e15c8fa49d8b26f402d89bb1382132476280d301da03ac49f89ab06160bdc82d89bf059a3b9c4da84e90f8e1d3c755905d0c963f9282ecda30d7637442c5826b02b2331282dc2f70992123432a8fa90f8e3ff63a78eab1fc93b9e24b82cd0b2a3b9c360845d1c253b1649f89bb137a27042648ec5137e12347d487c71d561e7c02d85d1083616d46158ffd0c961bbc3738119206b12b41e94ffd892e11941a3808b07ad3b1649f89bb137a270476289b5084217442da843b1be13fce3e187991f893ede2da903507993b1616689bb137a2704264805b1dce106c76288251f131f342774f0380c21dda77dc5c51f6d26e623c810890e700f41ae486f8b223e3a348c4a3059a3c0a1d9c3671dfd028e2518591059a1b0202dc0a3136a26ec4dc805b01a60e2e2628485082a0d247f543878b220b3435d43699fe611421a6c05102c5016e05189b513720d2402d405d814a0f7202dc9b91376121426280a3136a3ff470887c70aee1f243cc8423069a1a444df879f10e621bc227844d0cae193c77d838b070e017402d8369127e03540458e0f07660ec43de4efb937226ec24284c5014626d47fe8e110f8e15dc1a68691137e113432c89ab0d4a0b0c49f809701162eaa3efc6d7060a1c0a348c3490b223e3c4d584a3089e3bec49f434d937626e424280a3136a27041a6905a86f70ad47d2434d9376028c4da8ffd084626e470887d10e861f243cc87c70aee1f147638601098a121435184a3059a164449f877700b20d3c4e1834d1f12113429586911f6604ba1a7c6990d810d362118e110f921e643008f890d8e0d341a784a30d46108c70887d10e861f1476387c7098a121421e84e110e621bc1bd8691025e0274061808520ba192c35f868b0f761c2407a80f30aa21c7c3ef856ea0bb3aac2bb845102321baa82dcff7137d41661c18b32a0af1b4482ac6990e29414e25182cd02153ff64dd80a3136a26f421089b9098a121427587c70aee3ff406990518692113a7fecffd127e019c4dd80a3136a26f421089b90876025c1ae834901162eda7fec93f1376028c4da89bd084226e43bb89bf0ada10ec04b834901162ef47198bb69f5704bc186831b13863dd634a8fe69ee7162c293477789460b3408647239ee624fa276c06b09420422051cf75127e164c03584a1137626e4262848510e621bc27689c11e6626fc7d580d30116107440084eb0222044c3e287c70f4a1d3c2bb9019024a3d6c1a3835105f60e941d3877708563ff439180a3136d413e2a783629f5701ac49f8e3909da270479989bf056a0b0c4d5868f1d213cce2c9806b09420b347c786bb1d9626ac23f8f3307fe0ea2276c06b098a121427689bf0ca6) (ReplayFast.packedGroup 6 0x3a4a8a8c54706c5453e20c8a28a29b0164064514b94b2178c51c49c993ca178c4e45149828605041704e5580ee39528a3c32b1d1a1c3a122c63d0489451639b8760a287092432451418916289a89fc63d0cbd44f6305913b8aa215c289cc45d211544de300911ca26b131c1d784eb08d20f727d9c4851f6544ce34a84851e1511c630085fa855b128c36042ab855a11c41555131804a381a897c5a503a239c2860c5510a5e43048964eef8b3e15843108eeea25b00a4703512b87321d22894c5e30e19449e1b3840907b944962ee840f07bd448e246848b14dd4486322824aa23f00c48754a6188061054530511d8b3e173288dcbff187609a463c4c29985233341348db4a233125426e866f1dc9445e2f6837107e9020605380809de3127c77849bb890e26ea88ac48b21b9444e24584f08f1f14a43c7471d80a21c727f9c48f0ada3fca886d10b0e1211ac23784eb209a0f6a885c83110661ea43e683db08d213aa78bcb8d1946071c6aa439b8b161afa19bc0370a820e6c1af43358b4a15240eb85ce8133075401d809885b721742b6884a85833c5c34e8fc30602442c37e82db066a143c368870109ba1a1428e801905820cda885c2db066a14742878301221a173c11d910aa2231fec3e5510f89ba0d8a16dc1410602050c16d50638a8e152c37e433586020cd48854f239e46355c65581c317313c8e7918cc503722ec2791c1b7037a2db23ecc00701250cd611d8334866f067c86a4335866a1f64180833721aa3c8a19bc6d10602444219ac3350fb21b4478b830120c6142c34e82dd033e0054164824b066e19ec0a9829f01ee0642883d10719422e1c0e18d1aa20f441c0d881ab16d9441e8838cc4997f443c65f81ad1759443e0d881ab16d142a668b8b81038632723ecc3011e2e1b4438c87d91e413e068548f8116fa06bc5b34f81836a3e02854cbaf198206b468c4e4f9c9e06c40e18c9e9c9f2e0c0d58b6a866b0c043688719066a1f662cf85ab21aa1c0219ac3011e2e1a7c34e86d11e420cd470a86fd0cf642a219ac6d11e2e11e4727871906020cd43ec871d059205bc001800f221e444633d90d50dfd443e78b847901e2043219ac30122150b06160823b06693f662428fd8a21b0c0411f910b85920cd2884c7430fa1441e5d881ad1a35441665f8bad0372354a7c0c1c719353c8e1808f1708f21b4438c8fc31e461c047278f80869b167c2a4834d02b1440e6a08d4f04aa094c1288d79182e424c6554e4f89ba19e47278ee4a203097c61650ff99562db40e08cd0a1fb094461d5079a0f21ab287dc061003d43e600a80f0a1ef38347f88090895300e4078434d8012002c79041258ac20d3208dc11b095204922acc5590d4143d626e85c50cf21bea879c59320e143c6263841b09d543be05480a7003d43b601e90eb80ea024a874c0770125439e31c83eb0c611d2e3a58570827f04fc09e818ea1cb00fc02184608e3b058c34f85610e39438e2eb8e229df71c0477d86fea10b42143e350e185f2048286fc49320e1437626484eaa1b7050c0a082daa1b3191486bc5450d01435625c82dea1a71b5432150d18006024a867c56302c5433604584190185432e3d290aaa1930eec00f4ff1807200f42304f0d8bc60d9c1d78ff10e213bee3688efb1e19431e29e818ea0ff00ec83f50c580ea02aa861cd6901722f12860c571217f1dec3b150bd8b2618da85dc51b0d0942e634a8f0aa16f19743fe4369898a0da285ac48509a2107404584eb10021f1c257879f0aee0f4c7e98450a1671cdc3f150b187d610da857c031012542b620190ab875e0f7a854c163001e092c16e501589124052853c5c90e013db62ec870e9e473c5c368869d0dfe3db438041238962048a271c4e31e453cb63298f2ca14b172437e50a386923212796cf2d089926ee266834913752f6e0598bda9beb37d46c7825f199942862dd86eca13f19543298a06a13b17240fe5097a12e427c84e8cff03862dda84fc1a3037206dc5be509d835606b45c65097a12e328c5b281b11931425e84b8b63037a326a84dc1a3037606dc68c5099835606bc6aa5097834e06945b350958a2a1a12849c03f212315340ac508f8ada3d9a846c5c903e9422e0208362a113129c7d44ec98e1e0e7676484ea87230e741c88480a10f131422850858f3e0f4a831c53f20c5420e0d581b71a11420634a8829905213aa83fc54903de056281dc659099a40ea7d7cfaf1d1141f632a8f258d8e3c94385507b8d5641e674784eaa0ef191c7045075885a13f272ac1dd1ca941ce0ce852696732ce458480b917b141c61b5842b075141be21384eea0db3fbc1d0506b8e2e1c6434e8efb1dae19ec37e506981160d245dd482990521f12500ca011eb5417e20e905ea0cf194c355455b8ab6058a7e9c64b1fa500063c980009def08c477b506580f6007a831c53d0df9417e0458800a09315443df504586fa1eea81cc077033d3fbe01b83629fcb0d142604fb98f9a38427d9c4c509d53e7e34a8f9e9f57155c36c4ef58d8e3bd27d3c5ad00fe067a7d2c03b02b13e2e34686aa8b1b160c2c685269edb15143424f518a8a167c2934f338dba0b72754c5950d8138663c98762938717cc2f8852693833ba477286fb01d6207a4dfc01f137b029c094412d8bb21b1c76390450e1a0274186812c927f022c2da8bae80b7))) (q (q (ReplayFast.packedGroup 6 0xc9a930c7850f9a444a3f6c7790fd93e762b68f9ca4bf11847ee8ee8936f26dc3c2517b81c645ea844c48d2111497625080eb0e2942263be87851d8e1f34844525b8d1a3a4292cc77f0e9e3d8292bc2ed247d324e2ec85fb192549561b384010711494e2a385451dc9494632a8ee6a49f135c17c85bb247e3ce679c86eca49b192c232523da47a204a925c82f0f861a9a798cfe91d463cc291ec7cd247133f62d88b7b036a070467e42f585ea48f2833c48920cd4926329922a9f6f134c7db524786523e0e7c18120a48b264c1a4897ca1134224805524380ce03a408348038f7e200a91fc4d5247d490611680c68e631774398523f8112048291ec5b70dd147de1a491f7076548ee7f880928e2b0d5c40c8ff121ca011227ac4f50bde10b425b84b907ea11fc38a51938b6a135c045841f02421d4c3ab87a1104e464a1d9c401076548e624692369e63133c798523789923ea283dc4c9203b123483d47318c361cc41f04f559eaa2052236c46d203948d62dd808d206a487a919c4d30dda12b41e6522b882e48aa817c08b205e3e1a918c5b5132d489e2018fc8a3ef47dc913522f8692489a916c73f018948ae26683490ada1e6a906c3af241948a616191e4a44f1224266844ca3df1ebc3da8ec70f4247bc3854b2597322c940568be6a43b01ac879509fa43a427c50a5225952a3c1c50b5223868e15a482352218a8e0d6a3cdc48f0f35487e26982ef2141361e6c38c2704ba331a90ec24d213e1964549521b8c96391290cc67b0cd6149a90bc3b91e4148563d083cc9f8b126421484f68f3711343da85770f3620347e24e459c8a1aaa1dfc5ad077d484e11c832ca423101c716520f9f620f52906c40707b939d62488e74a41711bc77f520989320dac21483a2a06f1e7c7559036a40f107c118919ea0db10a41b5849920da465a902c569032141d620f808d0b720f4a27ac5ef085a41d427a84f6a4070d1c3259164a403068c66251ff8d1e0aec35551fd8ca61baa8fdc6791dd1172e33c85cb0e0547e633c85c50e0547de3d487b486f714241bd51f582c60dc42b083fca3a714248e951f38a2e14843509186a3e3062c7308194a3df12b41e751ed9d8e1c3a8f5c399072e0654827c043209d37862b68de08a830d741ad8749006e15040ca51e9a0c60d6a8dcc03f2371479e06991e5829a0a7a8ecc56d23b1478e320868123c3142435051df8c8e1a828aac4911cea3f748aa51dd9d8e394a1ebc13d028207ca1e8c3d1094a0f5a8edc56d1bd947661188f668b47168c2a384c10dc217328ebc0cf04f2092a798c4891e61168e2a385a30b9947562d285cca3a7144c2e651d186de01941d351cf8a16146c34051cda386435a8e3c6c7238d472e285851b0cfd47260f185d0a34b06348d28194a38f459c7f451c58c8a46a28e1c50d0a361732885c3af0806178c885870ea383178c8dfc0a5215546f624990f2a377100c27851b98a92056283ec68d20f946de68d8d09036e3282197c32f18f946d636887009ccb0dac73251b38f3e0f3a8d8c5c10a4d46be2018a36a35b178c8855047874e411c1d251ab8a8e422a396c3491bbd0f06755857709a61224329844d07821cb28d4c54d0d01469e1fc83fd06d610ea1e0c3c10dcd46960278162a177142c85d445f8926117a8d1c8190211468617586550dd5467e2ee91990e6218628cec22f0d1a176c1899146a337107c2ee91990e623f8a8ccc5dd21553d1e7a38328a32f12642148eac9ec70cac7b182aea32b0b9c119832ca32740d437651918fea1fdc763879f0e1640d62539034a31f16d4374518d8f461ffa8c5cca90c7e34128c4d1890caa194c4f5518993e6196452251878686110c24051858b7218628c1c44109ba1b447065181892e0394084517f9ade18a46ba517d9b5a36ec1e58baaa2f7091c0684d5f88ea0422690cb9708962d12680cd010382069c6904d019abe06d4680517986de015a795c54106c5213e2448f2a8e5b10f4266872c8d5f213c428801e8d531aa423586aea2ef1a34269865505d63a928bac68d22e717648b8c70f22df3c64855516d80c604228b1c69d0495426624c842909f1414626690509f0f13547c34ff789163fda165c2cb22c5394e34a8e529fb313147ec4a618836298231fc1a3213110fe21f863e9ee7152c7b940818776020204cc0770131052609b81489fd712142628feaa2ab12448aa5093852a424a864c2491dd93a762448e9c86e70fec1fc8373219145ae27484210f961fec30e4efd82623bf236cc69f0d3a1b6476b87189ccb11047325007898201f48034f3b8d1a3cec7445169853e0a5c322867e971710741eb8b8b1f653a7674e84b11041372e22183431b73128c6cfc6990901333e6cf8ba10796366a65cc6710df9229e4538ccf04ce09c465c4ccf9b3e372c1358cc0914f36e466782631b95223e8b4888f0ca6229a8b4c6590caa23e28b3c82d1d561b9a8b2c49109b23b92854c3410a42143c24b84611dca03b43404deb9bd2358c3038dea997f32fc8545163847e16440c94145828a3e040e28e4ea2c31b5c380515f892e1182842c4c708060ebc8428fb297171e843e54b7b97162ea40d48b7aa2bb0d2445d515b91ca0d2448051598606455e0a682989fc7107c7f14e29885638a28aac4d908c13dce22e83608ddf16047b946e98dd2129c3775153893a) (ReplayFast.packedGroup 6 0xda277fcf191dfd3ec67d886eca6b74c3c258921e824312c40905359801a024a9abc595266139ce34c8e729ee33dc408d5355841e1c229a9c40d0d251c462f18710a6a313540459210a69f1b1c905534d89ba13029a5c30d1f414d2625182c702194d1e0529012a68b0de41a4841916b221cc64053438d361a5c70a534180ce043299fc6770e294cf61a380d320814cee88484eea6730274057812f061a0ca2870c08921c14cde04480c8a66b0c4c8855277868e49da999c7410f094cc624f83a8a65f0fac2fd4f7d8dba0c6c16f4bef875e3df41ee4b0d961a2fba996c68d0e1d11de23f8477058e1b02586cb0d07062fb2995cdcf1a364ca610b8ce8a64f133c3298f28a64b3af407c8e749c6f0b0c71b532381c6330a990c14302820b8a398c0a50e614c7e1188a50914309cc192488f911e228203ec07d01554c765a880ad162d4c6e8ae88ae9af706d464c4cc1a312295c521865d13e1228647a88a10cba24ca65ac68d109d326e84483288c7f326c84d863f19fd326e6518cc10352326a656c271195932be12d824e86330c6412a826b195d0c6665a825f1af50b0618c82c0a63317a483044fb89461a6409984fb096a12e424090550abe04a293dc1330b353aa625182cd1d5114ae011852b0706112c1a9927b0ae54c5e0828480a62b14d40e3912c8b6f135c17c85b6a6271a1c35f53118d2e3822987c2f9247d4c36186900a9d6f1b1c75b4f4d89463d3279ec2b71e794c2e8ee87c49f870c6c7e1530985ca3c4a983c5c925a540062469000936f26dc1944f1385763c4a982c31b1f414c0e15d92c6a4d308bc8474f818d2a0c449344ed58d32409a727c6991dd538fe3e88787258d360e1668e7299870b1c76a4cb1a0261f12611ce3f033a199a60dcdcd198a06bc68d4c1989b617243b4c6d7060e1c02394c7290ed130160478bb09033206492f4c038a7a1aea600c6990e35166e24e84fe8a7301c412cc59b0331095e12c8539183209c412b8c1a84b3300412c8cc304c232ba12cc25904e632c2600cc011806096c6024c198a72306412f8c228a7309d4137825d1b05052e7c08e4f039206cc5b1402b8a7209d4015814aa60314bc0a552ffa1da447c1d1519f8b6a08bc8cf52fd809a43128b9c13509f51cae20291728cc3032c225863d01be1cac33052fba5f609a412e8d80a5f7307c1288c1ca5f32ffc12e8c728097012c02f52f1a5e2411c21d52f7a5ee4be4603825919654be6137825718394bde6628c2504ba361297acb2d0706370a979c2851c114bc624f849b08754bbe29f86b10d014bb61dc83fca5d7003c00a80aaa5d3182c3088dfea2eb10148ba52e78d1e41e62469078a0f7195483d52e5898e3e22971c41d011a4b862349109a212031274bce971ce94b7e18d8e231ca204ba96ec069003d13a6246856d09d23a3c35352db888e110407851a3892e03ac8d152d9845a3e527a0c4dd21ea3d0437d4f499eb6036c3dc875702353c5e00280aa99df081c1078cee96cf3c5c5b34d7fa00e04ba65dc6dd1dd6394416f471d8e3a04ba38ac4971e91098e2498714849f093c6588d8304c635fa127c24f198609446d0424f849e095c65d52d7891a13c2809c7a51d8e404a94bc69b0d2e149c74a9296a4173b1c3d285e324161c2296ac4a30d793c5e96a8f17036e06e45d74f17a5aa2e540e18f16a5ab07140e381bb17192d9e96a8b6716ca072478b4b67837e2d9a96acca916d606f46604ee18da23b82969c309197111a6263841d09dd0f6e3fa87ff0f4a1f3427784f1094a11a41ed43df875e101c05283df1efb3df47ac52d189ba1b4437d52cf985a36fc1348cd4a59b11042228686a5970c4c7e752c9826604a28cbc06b232d4b1e1878ed8a0270f841ef846f20250f8e3878f1907c5451e2f18313045a451a962c053258703fc2404f899f12394a960d28d1452109452452bf86223cbc76152bd8d32028a95dc2391eae41ba95cc5a51ce14ade15b8322a56b13242775199880a4662843c485210d4a162429284a0a3121c828516d894245b287bc44121ed270626e89c0a20709348814f0d88023c323cbc4010f2d4ace32286869d3311dc74c52b181a61ff2889c42322254abe3778190a55b153434352ab8d8e0bac954c2b71d712d9e0e08b66a54f1a6c36042f58cba0bd2952c7c509dd4a8e01f8158a54315143434be58d8e1bb259ecb3d01722f9294fc447088a092a401c8030cbd4a76363870ca4ef01647ef4409a4ee10245155277884249da2dbc5b70dd94a6e2c783a49f133e24419529986ca0ff294bc5850d75482e201920aa52b0b0c93f45878aba1a822bdc5870af6149a7f2c4431fc94a4e0d88d08a52303dc0c9528f88222892946c423084e28aa30bc56d0c2d4a2e6508cd1036a2db221fc43f0f794a2632c8ee6a50f38bc3765285898a1132941d14d02194a061208ade9e1f0af4787527f80d638e293ec059021949ee3c687e0a30b08dc8c252798cb248ba204c421081145ae2b6916aa4ef103c51252438586490a93ac2b90d1e4052500ca011c2149ce51f903b8912036c15c903aa4e3192c773510b898e442a776c403215641342754ed79dda3b5a937c479021d49b618491e48db31b4487a86d8a4d73ba423384930e911b6636c87168813102451b52699d7649641935267819e499601f80f09ee701047b95263a112)) (q (ReplayFast.packedGroup 6 0x32143c6852b052206a463680430342153c0ac827d036a059404b8b5516a60a845a6452b8a060a440da81a903662d5c2d881a10a5630d40bb8c628a5730ec3d582871f4a153c61b4503852206d40d48b5703421e34281852b18760a1c0bb8b5118b2319a295cb57187614ac281878d052206a40d0857318ce31dc9bf87ef051e14340b28c451c120a8463745738a561e3414881b5035216c42b9817b26d515ce0d085430fde009c299803b1f4a4db40bd824d04fa2fec6358c5f0b761982295c503052206d40d48b130a562c5c0bd8b188a5706049b88b5a8a072d5c61d850307060a440da85b103424dbc0bc80971601140e14881b516ae06842818021004e14ac588857316963fe410a8bd28ae714ac58881b502f20854584452b836a06a46198b1702d22c5410a8c3e8a071e3414881b503522d5c0d0852b0a06154c3528c3316a230fc01d816726da31846358739049a09b412a8fa517f615cc62f46a58a56154c281878d052206d40d08b1302ee05946218b4d00764db46248739049a09b412a8fa517ee31042b9c50d1c1114ae3c68533052206d40d48b5703421f8c3c9880718662d4458a8c3f00762c240b3936d18c231ac352852b0ae62fec3f0828f0e4d201e3f18793052206d40d08b1302ca2d344038bd496272d5c61d47e3852206d45ab81a1042a1f8c5898165012e2d2a589c09716992c4658d8b1302ca2c4258dc16f02f230ba58ac1a118662d445ec80351ff11e4e14881b503522d5c10a8793161231b40bc8c3a961306845888b011612201e01d8ff88f270124859853318711e3614881b318f91ce635285330b7616e432f88070a010a465ab8c310522314439c8c53037e05dc62647398522314439c8c550a662d5c61885b103420a1c0be817702fe2c546348c4d18ae1e4c9b58b5d188d0a465ab8c310b620a4462981bf189a059461e878d227e2c6a3c6cb5718620a4462981bf189a05ec62b8165187a154c39c8c5502f22c543c682b50b62316c7ef8267191a1b9435286fd143d0a4639c8c550a661e341bc8b57186216c40d082910fc62c6c0bd817902ca316c62b8b15187a1a942a9937d0ae614ac5a78b5d8fc22fe401d87268fc716c49b7429185220a3c0168bf88e732d5c61881a10a9e010c0ac87e318a21ce458a817902d2313461e81bf16ba314a39cc7e318a22d5c61880430342153c0ac873918b64db41418c53189e06fc626816527011f8e5ab8c31008606842a7815902ee0a1c62681bf18a51ce65ab8c31008606842a7878d06f216c439c8c3d02ca05ac6348c4d18ae4dac0df86110d4a314c28087ef0fc62fe439b802317ad1ce62988b571862010c0d0854f02b21e341bc804917fa2fe4011805f0e721dec1508c4f04fa314c0df8c4d02f6315c3528e6c97fb2d5c61881a10086153c63881588f1b2d5c618878d17f931c61408e6a96bb09f4735478d98e22d5c618817b18ae059461e855316ba2c54294817718a216c43c68c531906323462d913f850639ae1508c4e991b09341c185290d4a1b94295857317f21f8414087d5227e313a641c5b116ae30c45ae8c7102ee05ec62b852902ca30f42a9878d18a62c541c18c511636316c13386a50d7627ea3c6cb150706009c62881a105222c6c62d81070d4a00fc0468573169e1f84393c78d19050a46147829117f2316c735829118b6112c13e8287189e1c9c6284c7183422d5c61885b118d24dac01d8c4d037e314c9b68c5b0a622d7458a8c710fde0a3c2a1854f18ae31541c1861119061e443f18c4726ee1402641c02707060d4c22480f1002a3a0a638cb5718622d7458a8bf90f262ff63a48c548f27008c0d08b57186216c4634936b007631340df8c5326da316c298844b17fa1e443c987e30e72311c628872717ae313c1c1827d18ae31662a18fa4988f059c0bf8c3d18ae154c1c186110ae12ff601181a116ae30c42d88c6926d600ec62681bf18a64db462d85311cd60e0c2dd8c570a860564126827d0cc2313a5aecb57186216c40d0803517fa31a4626936b02d230f41048b5c97fb2d5c0bc8c30848b032c1224bd780be011c5aecff917ad2d5e0d78c5c96370684849854d21223e940108043006a2d5c6348b1b02f605949bd8c5917fa320c6468c47027201c419e804900be1ccc38f80cb1cb231c25abd36b16ba2d5c580817b02ca14cc5ad8b4d0706154c024805f0e721dec61cc5b90ae130d66188c39036630d29c2c44b19094dee0da937a96372c6c0da8b14a707146c34350b3a166017a9c0c2a118794dfe02c8106a6fb31649bdc3cb18a94de637b91cf0ba53236646838319054dde3528c50a6eb325464786a518f14dce5b08c6d034e31729b8c1a1012d4dbe0d08c69012e4daa9b6c291212131a663481c1036a3132634cc59034e31a29b5cb5116ba06a45a749bfa4860b0c71b810f021610d403080e3137d4da61b58e291cca40441aa8ef29c5704cc75e4e19893210a471590608a7714ec1a98e1902914d9e02880aaa6c3128c9b0536586ce10341f05363854e0aa42394fed8bc63fb2658ccb11f654d86166810e894b123434684ad094a20a2844c22d05764224195526180b24902850d26106553c9624486530d1a3c9217cc4d705f2428299bc22b266d4d7e265808904664cea78fc2bb061e08b478f535d89ba3dec33791190df6010440f43698ca6) (ReplayFast.packedGroup 6 0x46ec3e287c70f921e943cf87c30d1e0aec8ff86ad0c9e12848ad88e5079e0f341d9808f0f1d3b7638c814b0d4647ca74dc0590185316e18d80190026316a38cc6dd1fca130c18d814b091a213438c85d7025e02747764e6d85e23a6a633c313264d317e1258f349117133c1758c668297052c62f884d1cda222c6e589190a562162765c31105e23b0c41a87871dbd39b6445814b1cd93ace0058019012539b677e88c29b6f404c9524c6989160ecc3d28c6891df131c1d7910c8beb18845e280af1ad117663e887430185052e77e8c5f1daa36dc426841109ce0d0400583430032052c46984c7223222ec0498847090a022c27587c70fa21e7c3a1935122ba22bc24f85d90b1e0e9c02c90308bb3236c426851d0a2e10dc2fa88c70bb22f020a5cc5f1daa2134273800b0a3a006428b84c70126052c21b85f511de10447368f8910b923be005801901261044495886d011617745e0414b98be3acc1a091191daa36dc42684110686052c477886d1f661f1c3e8879f0e864d448ad849f0b1e0e9c02c8c008297131c426841109de1f140a593469d67317c76a8db7109a277449d4ea5a16a022c172811a9cdb022c2f18bc09cd70f2c5e24db79dfa213476a84c9082213bc3e28db7269e236a6dbc84d0992104427787c51d8e36da718c49f074d36de76a884d0946461c34580a5109a006400980ab025e0c347f3886d1b3708b47af4d479dfa211a63ac3112011317e00c801318be243405592c898bf00640098c7518be24da63ac84d08221c1c8f984830942125c27888e311ea1f1c3cf8c7510c932b62508341068601ac1d14c8d9202194c49d4c8385760caa63bccd1179606b46994c7586924d42638cd1b1aae06a46e6405d88020ebc1b3805c98df194c45d4c698f8a46ea0a5c5e3109905160a2814a91e3093c4788cad063123c61278267063123b6478885909ae134447648f1899223c2633c65d1d6523c626584c511d523be1a08901223224ea476c3411222446447948eb8682002c00e801900261abc88c886891d3136c473c6d71fc923767638ec291670c4c805484d909a23a4445c1330032004c055812890ef0c4485c484d91ba23b42518efd116621342658dcb230e23c4345831118ce239c2428e1121721f143e387d111de3b1c3a787871d823cf4258888b24ae21dc9838e5311d5319e77e88b306220d0488c88ef05e23a94955864b17f6222a62bc67717f5237677e88b3109a1f943e487c3091a0d0446e88ef24a2222c34782bb23fe419c62b48dd8dae3f9477e88b3109a1f943e487c30f8e15dc24684dd11ce3d6c445830511ba0aec8ff844b05860d0400580191b3604640498ba291bb21343f287c70aee1374473905111ba12848c386a30a42006428b80130d42317e18d8c5b815604ba1b4c48d06d1316626c90a898af239c3258bfb892e2fea62ac4bd09011f5e2cc85350b7a1f5c8984c53a21213aa628c5dd1479313e26e8ee4989b171c8d84b01815e2c02624c07521a24312623c64123c219fa622c0f11887000c78b479586ce0d241d792550f2a0f72620c0ed1e6d1ce639c8341223111ae91b846b1fcd30fe2c886308e73125439c4c3d840a36da2adc18b0ab606525adc22f16b530e618a910a90673ee44194c3790621ea41d94c359ed62002619c6950d1e278a618c6d726b930be15b893c97ef09045cc4b4d81160f3a584c2411a9d278604e8e1693af10944eb48038a6e200a4ebc31324d125361208d50900327941168801129a2fdc4eb8e110fa21e1c7ca4801857620044f0494d9dfa25324e7cb4d08d1271e15b92ba9363022c2348e31023525364e7894d00b626c458489c7164f03b494a49b193620c2c1748edd12992c265fb89d722262fdc4eb894d1dfa016c58482cd1e3e2782584cefd00b62fdc4eb87d10e86108c24b8b09164e043402c894d180308b47bf4bfd861e3cf2593c05b129a1f443c387c70e9e034c07680f713620c2c15b82e9065a046c05c8b269613253424b810b01da2c244d8480197ee20044eb4bfb81da11924f2cefd00b5277634a93349003253418788011362272679e88858f0a220e3e6846890030c3c11684a322f60b1c23487c50fa23b1c3c3880106520c6c34c82e5197604ba400c9e50d2a0c3c11684cb110a220c760870f259612c42eb89c913ba2fec7a589c7083a122c3f8808b0fa220043a180d324fa3dfa5fdc0a9014e007c074934097ef2fdc4a64bf98bb637925fbc1331e212fbe3bf8bd98e9e3dba5ebc06b26c12f568058bd389623e1a5aac49d1d262d5404b86c316c21744648808b129216d44a64b5d857a32d2096c12d10352d6e797870c96af176c8074b559e22250227fc42d09fd2d4e34a83151e192d3e24d8f1d085e163c76584d90d7611fc5a74b51a1ca42425a7c3a12662152c7f74b4d9c623e1a5a5c39f08751f8e26787e2963719149794b198d3615e43604b179c2601ac2d48e388c6f18e47a88636962b0d246a34b1382f60a62588c0751c092c2602d830b056e0ba463a48078da24b7c18d812f1efa1c6417183050bde4bac8b147e3890e11423d5c69918023eac38b479786921e5a3c9c04106b91e362c790708e73446433784dd20c6400a393c42b20c11a961918ecf1f65198626e86d11df515ce1b38bee8a5708b4281c5e307bd0a462cf86230b9d09f65ab8c3b0a06)))) (q (q (q (ReplayFast.packedGroup 6 0x33ae36b82e0975f2ebc6ab929317312ebe5d78d1b037a2e1a654cca919d6080466c4ca983fe081c68e4c9fa36e327c9008d56993f420c0d28caa99330d0c1a283f5029518fe31f8d19193206940df8c9e993332a40d98c989a3318fc84d81c52315091e12382dc99fb133479346d389ba1b4c33486fe975f069c0d28bb096fb33f45be8d19034e2eba68ccb7d1a3206f45c14b7d837e07040d48b7c9dcb3174636820317b939de220934c9a9b128c58c8e95252e4b524fdcf4b13f534c6007800301e12dae24b8b508f472dac3d14d07891a13aa60ac0350302424435d4b5189ba3f1c5a88c4e88cf13742334b85838233ea5a3cd07170a07046984b45968a069c0da8c14968b2d140d48b4696f72dec6a641b996a23b920d1c1a303722e1a6bdd39719552d962cf861f1ced1e8e3d18b65038e35ea5b2cb65035e2dda97dc201198d49a697d9269180d024600a800701214e5e68481ad17314e566ba81c7173143e600290f8a59f2db465581a71941307e9678c1f04d609b46034c1f983e09d465e53938a9a3e92861d0c316654e4611380bf01662cf29c7c22721fe06ec0dc8bcaa71b3a3c96b538b883e322a972c42725c94e26213861ca70f17ec88e906ca70717741ef5381814a46629bfd1210fb300543ec537d8bb63d92632c0a718c9397e28a8e5ea6f712347734f659eca3f8a7f6c0a51fd94dde18a9000988b4bac622536f883e16d47d84fcb88363f2a9afcc3926be3f5604e8fd48bb317647d9536b883a3ecc06d87c70e9e3a928f3c7c708d1405e18491e68f472dac6548d05035a2e523aac08b0eaa1e8c80b8f86a6cf0ca43be878508d73b1c3e6846a9ec708b41878f62a6cb08b4797c3131e5e3fa29aec4d7083e022c2da8fb11f0d3e0e7c18322a69f094412a8cd4a68f3e9c2604d7f88fa35fa8fdc4dd23f54d0616193409fc31a2c2378fe0a66b11f42d38ef29ffb135c7fe4fdb885a3f6a998c133198538d671a90509e670c6c7995319809a0fac979c07b0155381e1f584348cc714bc70346498cc61922977c4db2131349e24a8480990332045ac4ccb9a4e2efc0d68cca8fdf15240f687ee9f6312bc2588fb107a54b8688f8b2ca54b0e0c01752899ff2000c862527d9aae2fac1048ce8a4d332f41298cb2a4af495c127526586da4c5a91ec48d0caa48f4773525781f2095a92ac0a5131129ae2128a6a9e2f3c5c76f522f82662a42903c6831ba147e602890cea3d7049467450c78a92431a57cc30f1b812bde13382650ff92bd657b8af515f10e6e162839a85370b0c14d4ae983822ba28f0c141088a110c2d285490a4d46c6181805aa33711048274af7878e2bda7ebc18d032a013e0278fd6a30f11d4086515d8882111c93245718a5e154c2b8515b8c4a42c289fc6230bf3167c2fc4d558dee44fa689c47509812ebe0d28bae99ff06840df81a916fa1fbc5a14cfd99fa33fc5bb81b3171933fe0e481b519fd33f65ca8d05036235525bdccfd16f6069c6894d4d99fa35325b5cb6b037207040d38c9e96d72d8c5b581a317052d8e0d481bb16c5451608c845095eb0f2c57a513f8a8a4b3288ec5090a1617da57bc3c915ed33e669a821719f13c9e2438f26a21b034c8284e6b894201ac7564caf88fe1c4c1fa4ba997522eec6ef83c91bc50fbe23d83ef09812ea65d48df1078e2f2a5d4c3c51cd52e961958e8d0e1923c65d28caf17510c6651783491489093e4788319049d32be1e28ba291e332bc4784e798bee3a1473c510b941a0d244fe4147804a051c8a2805ea213130436b8e5aa2030de440f50d18832017a859c4db223934866908b90873b1324246839d201d42a6329922e96630e0c59850a7845a08c4463506387060d4a830c07507d64d9a3e9c5290aa21f6c3e985709fdf189c8584cbb863632ea796c2311fdd14ee2678f2c805f00bc29d5031837244b2817c4c71f5909161308244a0370ee498c50098c824bba1dfc07f077d400e116822b00b53fbe052919a9717131c5c54f2d89123cb24e0c49713813ee620f91849f5702949034541a3d615027cdc48925113d4626d90a69e7313748fc47098e123c649b24f37831a04040c74f35883a4b82411c4d5104612bc2568f391f0d208e26a808b07a640bc3d084b110461bb274bc08b09a61d3c7558f87023612c40698e969e2f1e14788c7cd20dd3c360188ff89df709741308cd49ddb142c9c14c87a202301a640cc870796320276ec53522613ade6b48bc5038237c2736cbc51be2071c6664c8d83a6424a3f6c5310b7a1fb417d4c5b86263ada61cc23311cb0bb419448e18796370a428c4d1010e036408e484d829a0b0c0c548378682192c32a865310862fec428433b893a406a0a5c14b0d46316c19d849d23e50cee62d8efd0676052c351884d1186246434691f3094231d42f18c3711c10cee77e833a8e330ad47cd433b8e320cec0a586a3092e47ca1d9c4dd11cd0cee0a588e506761484351850f11ce19fc38c88371176234c32983b2906f052c346884d187220dc4344c3982960c4c80048e586763f94362814b11ce1c6446d893b191a39b443643b3909a147428b83b28677139c19d84de906f1f943e28ec718e90ece2ff85e31c050cee38c814b109a0cec46d868d18710cee76e84c30e32052c426833b02961a3499a884c86771b8c246833b106e240443683af0806) (ReplayFast.packedGroup 6 0x4e86403925909a22ab455994172742288aa0bc80715662ab42138e110f8e1f443c3935f10021d0c2bb8239090a0b1c18193d9029a451406987fd0c964b5435d941724de061c6365417900e2ab42428ab3084e08e470887c70aee1f443a1878726be2004181814d228a1344a0b5145858e13443bb829f00b2192c8a280c8a82f0b1c70887c70aee121406980f70ffa113c32583471fbe50561c58a78a4b30bc492c9413845a4afa92cc2f124b22a9ca08d3e11c21503e83b8480a4b30bc49ae93d8a14b08bc18990a524b20ca29eecfaf08a13e0606d82e9056e3e025adc5db06261b1c5ad5133862244ca999c303100142962ed831316b53f269998f58900f4c144034c21860e4292440c36708021e947e44807a7ba503c06d82e9110211248ba831b28223f4481385ef100e0c3c62283071841504618d8f0927ba503c06d822d05d250427b8c08b1ee2385aa08c31d056e0c3c6d280f918423044183824097fb38443e8878717f9503e76a8881142638443e887870f8a1dac9ee830f045a3b7c172917506363df404e81970446175c7e853dd9daa503c17482b727be0ba406d8aa90cba08b49ee540f91023b542688a13143e12149fec2f127f9503632e8ffca817197455454098bde3d2aa03c23d1aad22069828880a80b112c1ea5403a61e1dfaa00c2ed05e230d28b4d3d722d14ffe242905ea7cf469c25b87de9d9b07f40fa808305b23b3408e53e18fa21e1c8ccc30f1dbd438e18d812f013a41ae11693bc8f7b1ef44edd3e71fa122064ed848509a23ea43e2876b11020c3c18d812f27e202740cb822d15f3438c11149db9daa220457c8aa9061e0c24368890d121645ec18d812f27e208b4835809d032e066c5518e170e761dac3d282232332175c540871b015211e44a6d341003d220657c8ed509a225342428fa90fa21d0c36e831b025e4c8404e93fd05ca0bb4400888120d6385c4ed494d863a242c4868aa913aa0c3c176822906361ef4182894ca7af14242c491a4864337041908da295f30c6c9eb830305e22be29ebc4d11daa0bc49f0831b0dba1c74116812f27ae0224944c31b27de4b7c2f79289176a2e1c1098b74a7af275424293d6a68303a49a053e19daa0bc426893e1154612149fec30f27f708b44db53e1863a0c6c09793ef0bae0274178822f27c20c3c0cb8d5d27e209029fcc2a519e14fde3df8732a7eb409c9fa93ee8f7b1b743de53f58d3e39029f9c3071f4d4fc61818f7ca7df0c6c71153ed86360b8a9f5c09303f54fa60808c7ca7cf17bc0a553e5845a4f8e5f792b6a7af3ea43e8878727ad3de61668f78a29b034c08c914d26914f8618793d9240b088c3b68782844b02942098225018e186c0ad805924094f7e1878ed2a7bb0cb47fe877ea16f036c85b52d38b624b4a892c0a522494f6e17893d9845e4f5e1878328a7ab0ba41788a14a7a7106c30c522d937a02a400f516f8dc6306461a47bd860a41aa0afc15f0f792d5e2f1840716ad403e99980c49e5f10647bf4b57a2de403a54bcefd13c2290454b8b57093a04cc9828a9b062608b479784db09f24b241ff809d05760cac3c1808b24592d5e4f08efd14822a3c78f8a9693c33bf45ab8a4313c24c1454f93bba592027472988311c7f1cfc70b472b813a1a5439549e19dfa2d5c5218a910996106c27787c50fa23b1c3a189e127752d5e5ab8e3f259202749c0ce170e7e1e0c9814e3f96ae38fc9c053d1813a04ba9c0cb5705760c3c76c919d0f062a5439f89e1863627840974b579dfa2d5c9e88a470d1a4f4c099934b1f9e47644188a270f524bbc9c08a32a7a73bf49e88a47147e12349a753d196ae3dac77e8a3f0836123487887d10e864f3e118808b018a02748bac31b025d2d5e77e8b5702664f3c523927b1f4204a4186809d22ea28cc21491d9144d4f3e9828b579dfa291451f848d21e21f1426f8ec723162d5c5234d7f8dae136c6bf4e3f857638fc3f2518d9f72463483a538384624e0a9aec77f0e9e4d729e6c07d09014f2e1dc85aea793176c30c53c7802a024a9e2c591029a46928c8d0e903e92d4e8c88fe293032d4c4c053c384562e4a52ec407083229729e0cb99168202dc5e253bf84624ef60458f34a777394c54f53b988d21f147638ef4a76f0bdc411c5b5083e208a9dad001041e403a987ceab0e9e4c3c25882f8a7671aec34b8686a76302245b043319aae0cc46e047318ada0d9c1188730a3b310948ec51b7891a46da9d7c4cb20dd4eb60448233248d4eae0358776a7530a540c853a7846e4cea797ca9915360bc47974e8f9d1e47fa9d2c807204d4e8e9a48b1b0d7d4e8615b82e92575326e1148c9a94132824507539f94824d345234c9f9e46395464f539d84ca09cc7c5539b87fa052a9ccc089267528269a68a0891cb394c5204235846a23929cbc30f1b494d3e98590f0a69b109c7c45297a5be3df2949c089023546b620891aca40308ac5cc51b7a1e23b3c76c518b8dba35fe18d90271afe388a602c09718093d5e11c8f569e9b0c147a6470d86261c3284dc5db0bba2a321f7c49d0266042203ec05308f613041f7807ca1232ec46e681b51a35420e74a86fc9f770f244784d81812212a2389c7130d4319043504d199a323604659826b1b31347664a827517fd34669a78cbd04be36fa2e2c5c522323bcc0208fbb103d2f265e482611739)) (q (ReplayFast.packedGroup 6 0xace1598ecb045a243c488917b058e128c26893410116159411287508acb16440a6823d031a4f142b281610ac2319400f47518622491c535832885670acc3a8472986263b7a159ce110fa21e1c3e385770e9e1f147638771090a052c8bd82c7094616449a087b302731644268869506223b0461c84b10d8a1b3c40088510606053411e8ef7229206349e2824302b6058434d85630566007c35f80f301ea01b40cd864b15aa113409c8199067a1ca23eac69518e91ece70887c71d5612143f4864b0d7e1a2c79f47519d9614ac54143ab89a20eac3a88485058e128c26885910e7a107411684eb0fa21d0c7bf8059021a41c406994148ea32ab448a891922f6128c9a0830f21de0b1c116812f05e20ca4492877f261e27621d5c3ab0e7a2a340528d9a8e7b121426893fc875713441d5873c8e3f08f49e243ab813a2ab454282f1045a0b1c251859107561c7c4ec8303029a08f49e2818d15ae158a39ecaad150a0bc411680a507561c7c4ec8303047a2f8a1d5c591058e0ffc2068a6d00d64a549ab847f07564ea47e0471f8112031439d873d0f4a1d3c870811b095e034c349929514d9197e2c78e288a6f38d408d45058606025a229c22d26cd089617682f1100104761128f6b094614144038225023a114c70887d10e861e1c3e28ec706261b8c26886951f023b0438786cf0d9a178429b8897113208d416680d3045a043476f805900d60464064842313f114de1128807023a114c2828e110f8a3b1c1898ec109621f443c387431dbe08b49ff841d229914164038225023a14145088f8108a5141622982c7045a19c418985050a6e0bb4069926d13a514de11686710626141417689d30a0629fc16389290c920c148bd86d70d2a2424482926d029a249c29b8ec10e1e12c42eb8f430e9a1d443b587b30442414416c8a6701020dac63280928a6f0b1c3388927029a49b44948649060a45ec36b8909120a20b441885770eda41441108a6705b2360c2ca806b1ffa0202282c3290efa1dfc763874f17a63b02229c453143a2ff45534453954e0b1c187822d0ce212142688e11136e1f1c3e882ed0e86277c93680d3011610741c59041019249dc5394451862608bc229411d823a1414985845088a7394c15b8f9688a3308c189822f0946394c4168831106a1cfc3c3832b06520ad422880d30232043402c806b019210944fb44518aee134429b864b08a2114c243834713ee16547098ea88a6f15dc20f8f7f20a2410402c904b13ed141608e8225100e14dc2518e110fa21d0c3c3822f061e4f649638f3d056a109c49c85048a6f285c17480db17de4f6208ec22f023a38443e88743090a134418789b7084e453408e8225049a141637187fd090a134470887c70aee113c29b833d084e08bc3e887430e9e385c7bf8f4307160d4404f80a10222017c39987350e3e1f54282865e84434524095812f05be03dc04e8197033a0884377815b03213bc6050805e823b0894403811c91bf12c47a1411d823a3be42ed822f1ca620b4418873f0ff6237c06981191ee1237e2bb874f045e0b1c338808b083e385c82090511e86032430d809f01420cf41a3835100be044402c85691de21ccc46f871e810302040fd801f0b8638540308161255d3f260cb82d927a2088a08ec2c70ce2128c224917b01163f2417689d91252107c7ef901702393f7e338841f01160c141178919122a1cf43fb8e17019202740528059124e05340978a8505b240842eb8373234e10ec25b8fdf22a21f7a810c6190c3616c42b481fb0d7e3ff60c880930d3600340b1411d811613443a7879f023a12bc96983d29f9308bc9ec877f0f061d3c39f811b01a63dc69a48059083e032277cce531d1a4f62543c5951d520b3458b493981a60464941492981d224a2324c6d70d2e092432449298612055414f49278612455a491cf611d8108961128807125224e455989231f02286a491d17b1246249c55992c902664cc411680e9245a140c543493b89a21124045910b079d24e6403822512524eec49c8a2301b6288c17492c9013a3dc249cd17b127624e411c92c902664cc4074922d151a426c1ef4c2381b6308a77bc14d22b22a26810829692533bdc40382251d9624a450e80db05e224ae7d0830d27c924a68bd892912564b240999331061e0274074822d245a2a241788fc906513bde112823905e23e84186935d0651308e17490a494e30c44a008c3506524eb4535c77d09623be2492c14d06060bc4194877f1d562494069829f052e192c16c86e90dd616c425881fb0106491a492c14d06063aac3a78ffd1ec2046c32586ed010645642d8892185b207ea401c0db2819089640384d124b24e841128aa5124a24842428e1106221a547c087c50f8e1f4450d8ec70aee1e1c3a18ec10e1e30e436786cd10020c0c0a6822d136e178411a80d3252a45142118a70846b38443e38577090a08d2112c80724b24e841128477084e13447c444779f022852112c2c72742201c92c8449044a384421387c50f963b1c3fd92cb1dee1a2c2b482ac846b1ff4401844e844b0c444878911047245ec16384a323ba1df439d87f5046a0ca440082e5268205342ed8e5310621db41128a8314d611dc15686bb184611f434d86671e06007c05384df1c7529ae2b4859514d63bda611c2c7055a1aec34d8675050a308a985d30b1c21) (ReplayFast.packedGroup 6 0x1643c68a6c86a7022c26a812f061a08b4923832909621dfc3c2874f0f3e3aac08d86eb01a6192c2328ee9068e12dc9a88755150a10648028a6c86470474000849509aa3b54191808b08d226c43e380d30e9e1e7c7558f87095e12c4707834708ca192c33b86eb1446271c559432389aa2a9c40f8aac8103100c48790ac800324647e18901152a23f426a808b083a000417282e905da283c4e886710c924c1c1168a9b20de3cd43e584a322f60b1c494809d014a1fec097812914fa0534936915901ee0b6481080810bae024c03c91a6800324647e1808b09aa2a5448d841d011613547e188fb11fe21bc50782b7045a0c3c1918f830efe1e0c3c284af022604443a7879f0e7e1f343aa83d3023603143f88533005a0d4c050800092372a5454d82391e2e3f5479a491992320bc476a8aa092333b5454a8911a7c211a240fc08b26de464a3efc77d0efe3b1c3a7892281cf0ecc073457f8bc630dc894445f8882494c72d42799ef619bc26e84410dae30c437f86fb060e16842e2845e81cf1b5c182914909ba110436b84c11ef64464020866f092a0c1432487df01ce207c2d092531de6149c771857f003e1afc03f827919d5243e82684ee8f67106c27787c70e9e1e7c75587b29213085468d48a3842a33a23d9d18f0c9616d43d986ec913310148cf481187ee052a3d9d2331ec20d1c40847958b6a4f4a1f1cecf1e7904e624384010f29047608e8f6b027104761f187b3023a3e04403cecb143d0f8e45189091132047409c8303093a201c09991f307c6136c36b8c1909f245244df43e382724b2404e8807093a04748f9813322f61ecc49786951c6e4d0453a922d1516178c3848367095a0f8a484c2f128261eca451c7b3027213441168a71045a04e4a0092bf0f65226618987b290fb0d246e147b38272047440387b305d20bc4a008a21156a306426d849d026621f427c487f9c7e1e0a43ec935126e26fa3d9c1390f66036c49547b3823a201c5108139045a12740998fa1061a0ca43bf874f1ede034c11ac2c3021504e643e81390f6638443e3879f0f8a3b1c08e880705d2288418982f1113e226c26887d50d2a3b04729870f095a1b3c3668a190bae178411682350232383c79a8349013a27ea3d9c87d090a134445187b28fab1f54501487d823a04e450988071f022aaa1efc089100104e609c889907be21fc172890910fa38443e3874f0f8a3b1c08e880709a23b0425882c3120b17248bd86d72292053411e890503ea4274095812f033647c40818031009a47cc00f487f827222641ef83131c221f1c3cf87c51d8e0bc4126811d09a21a547608e530e1e12b436786cd123624742f0823501a6046494a8e0f069229ba43ec3131c221f1c3cf87c51d8e0bc4176824d023a201c2688c3310fe21f4760870f095a1b3c36685e1046a034c08c92951c1e0d244e249099c221f1476382f105ca093408e84d10892089449689310d2a0c44760870f0d9e1b3472985e1155e08d4161814d047a034c8b44905829a08f476643df85860f7c44c811d05e204e48bd831315520bb44ea890b121a0b944828ceb033a066c0a6823d124e0a5c90c80e90afa007c0308194920b08b4485890d0492053411e93d7211a067416c852702562b64097857d23e23cdc081856287bf04741168139062622641788aa90dae0bb44ea82e5100e2a8c72985db083e20c441a83df01161cfc3fd87871502031406486190c360cac04e80590b6215a415a8701029a12dc0c891a723ea1584001800d1d0a4faa452ca890531228e18893fa913304e42688897845a1cf60458750827304744038aab0e7a1ecc17689e305e22ad42e482e50c0212142688e110f8a1f1c3e8876b0aee1d0c187822d058608f40a68139211a07f416c8fc9010604bc6528d59013a1f5c06047e9894248723d9c11d100e5044555473d900e047439e8ab5155638443e887430f0e1f1c3a78ab10472109c9af89e31d4a3dfc96380d300b20ad471c926d14ee192c817473d900e04745558e110fa21e1c9ed8ab08d4b10547bb43ab8d361a5c626413986063bda08ec2cd100e04741d581388acb164458b43ab90de0eac251903f0c96159470887fd0fa2034c3a1810d00b2107460045659ed640fc325831301461a2c2c884d10aca0adc58b89f7011610641a491ef1e4d15967b5822d207e028c2c886d709462c642b285c9060e08f458b91490c6218e46a1843305d217a444a90828acb3dac81f80a30b22112404b8b17069e3e044fb808b06922e8a1d5c86f1ed60eac2688591014640fc187822d0aca0adc81f864b0146164458b8fad13fd159632584490aca0ba417689b3162e08f41a78b1513fd1596352832308461dfc2bb908701a6036c93f89fe8757285c116830f01b60ba49f14139823a112409c83ab08ef04cc094927b085a311482943ab8266128c1639331163240fc1498c7d0e3e5002159c08b1c1d04e6403813905660eac23b8e110fa21d0c3c387c51d8e128c268869506223e04760870f114a228c36786cd0bc208b48cc82cd046a034c08c810d00b201ac064842313f911de70887d10f0e0bc439443aba7aa504c23b42b385661cf45fe8a2285674f5450b80db061e4f9209cc11d100e0eac159811d090a38443e28ec70f8e1f443c38ec30aee1d3c3b8831122f60b1c2519341187204e440085170e3d))) (q (q (ReplayFast.packedGroup 6 0x2cc580488d9c1a48ea43fc0af161d201e1878e448c930b0c32442218576047608e80010442201c24e888d153a21fc749488d85e221fc403811d000213540458f09122a2a7a43fc807023a000411084e7245d201e71582208fab0274111476f8116107c26a92130efe1e143a787552066046a143c5e9033a4f2a13bc4d52759091620885e31b6d08861228287092e09dc11083110ede27242208001100e1b5c26e84c1075a1b8c26583110d2a226c44f822d112e0b941768f39135e172411e85fd0cd21f541dc889d083a11a4835808b0afa158c3e287c71d8e1e7c760870f07a61b3410f878f19b51f563ea91ad1405201e188888d100e0adc19148078002201a3b7c245062209dc0008a1305d20adc39ec90f1d71091612282770002288415b82e90fce2aaa122d175013a41ac12246d98dba0c6c99083b30db109168ba809d00020a1c24b82770442284c122830f045a4adc3c1873f01163d6406080c51502016420c90f314d10f7ea01919486430ebc9a94287823a000413b8a0b05d22a4415b828711e62a7a143c11d00022a4413b8a0b05d2022c20e9175013a0c3c116900f256d09de13b82870e7a000478383df060603b4265822106420bc41878695045a0b0c11e814d252a31046ae829714ea049c16c848b08462f9c684821b1d910c861818c7d280e0c0c161814d06420a5c09382d917d61d461018d1a87bf3c1c265822d044a1d4495f83de8e7b09dc14384cb0e0e0884000811d083a11a43e287c70fa23b1c3a7878726be2734181872905e22a74189822d1d820cac25882b512090a1e1168001023a2a447838aa905e24afc13bc2870002047413b82f121c62a7c7838ab484ef0a1c1108001023a0c3c8718a9f1e0e2ad413b8303045a501a13bc00113c630e413b877e8cc32214194428b80b21f3a143c0011556000418d811d15223c1c5548245044208b418783290efe4c3c4ea8303047a354213bceab0e9e00049ad89e2848b0004485890d04420b941788661155100ae6a28d5105160a1c13b82891ab6329469d8c11048a1dbc0154221800221fc1108aa3124a0004558822d0e79249608e8001152e0ba41788a191e0e2aba39ec4cb0e790886000887f023a2a5c492811d00022a5c11083e389964d32110c4cb00020c3c1f18ab51e0e088451043e3892e0bc41f1492580022aac77c82e905e2284c7838aa892470d0c1a2939a911b0004494487f90fe248c000892514320ba44468a18924b0c6c36e9321025e248c08e8001152e125c220892509ba0ecc260807d09021a7449591631c1215cc8fd921692571b749f693f31e652496000887f063604bc49186dd27de1c74858892512530ba41788a1e924b132c2138f1727f24aea43fc0011546248c50982e9063604bc04e887f27b1248e49184cb023a000454b80ed1e0e08b44928aaf05e20c3c4db9295224524969f79175204e1a7c18d892505ca3df41878e41084e0fac6eb4925a7de45d4116812506360c744948241124a3572494d0270d3e45d49f793f1060639041f584271b8d249696f82411a12084c66f49238002047454b8f0715520bc426b881f1545247633c85fc9237480c8c745c5a23219bc1a084951ea613747808f7b0b8a1b5c7a0490186263aba110c41b044123fe0a691f091e70c44191488d856e1f9e1878322895f3a9c77442f98b76023c92782f9095e483a3efd30f0f8d1ece2f78e4e87c7132c3d9422187c613ba000c0011ed608823b6c0971731088608e80011c5608822b9d2eb025d088611081331d961db47ed85728edb088476593bb153115ce2958a7a84433b5409992c9013a3afc0998aa1045a08847ed87b114fa29742b98a648c930c0c6d145059b4614145d5422189ae0bc440f8a9a8003000408e88ff0dae088426e866f1f323dec069822d06221f7c194422186221a5437187070442022c20e84690f8a1f1c3e88ec70e9e1e7c3c387431d821c3c79e935f096212b436786cd206a273c7a18e0f0a660cf4324860110de16f444687e70bc21efa324c41d09962404504422186221a5425186d711e608b448d82e505d20bb450389cb0ce2192443782c7151e24a42ed92cb083e20c439f876d0ff63dfc0a6926d22b2016411082d92041246e11683111df22a3c4378a07256e1dfc3c1874f0e7e022c08d80d30eee4eac02c8f2f14c523fe000811d11fe08b4045841d08d21f143e387d11d8e1d3c3a18ec1019212c402c8f4301a61dda229c31308a523fe47f873927aa504c50a8729255224663bf84b10e9e3e1a48ac22d0ea1243e11684b1094e022c7c148ff91fe11a43e887430f0e1f1c3a787c51d8e10741888ec11d863cf42588a0d139e3d0c480c22d229923fe7658a928dd711a44d889cf11fa1f1c06984b1068e3aac92686ea91fb022c23489cf0f8e12bc3cf8e0e8e7319dc0768c57058e4d2419b86ba86473b442344001823a00041918fc30dae3dec88c80e701a60d1c47e82e505d2452450b87390996417450e48fd91fa3dec22086d709ba13041d69119068e034c0458e0f205a046a47ec3b31f86245413c4323823a000419182e505d20bc41128ed5144619dc07682c723c90d4e02983f325e50c8e08e832312220d4a47dc0a51ebd0d4e76a800106a62ab23c6c42b26d10d4e76a808b092a0d4c04e822d061e0ca43c1873f1eb203140608a850832) (ReplayFast.packedGroup 6 0x1c12048c3130121030618385c90bf9024647987d10f0e3c6a000c02b0002047415d831305da09da000c02b023a0aec04882c3044a3c1c37180c1000221e443d852b1395000604882c3044a0c2478386e301820c4c08e870700024674116832b0efa1dfc763874f201612c42538905028d089608e8225057608d2112c11d044a4d944004235818204741818da305e2467411685b71549051e54b8903120e08d2048c0910dc6047406082bb06261a3418e86d70e7a0b9417489ad112622448a3919d045a15d4508832b047a17243be87811d8e1f0c0458235265a281c220849709ba13042fe83bb0c9648ec7c586a9172a123c3e94091823a030415d831327aa0c9c08e80c106261df4763900b09621dfc3a793d51f0d00ae0a389270122051c11482af05da068408e831d06361414120802a8a0b0abc0a3831b0dba068404791750e3a4a22015c2bb061e00aa048c2af028e0bb4114831d03421414120917501223c2408e82bb0d92040407c81050ed902460d08f331976458c048808f17191db618d86dd0e3a0c7400081a10eda45d4990824104524fbc81392df08fa1a74492824b003a15cc04889c307e247ec86384c1152e1e8c04786f91f8e34823b6c30b252d1b260d08b088a0b068418e86dd274a0c6c1858f4e855f051c157831d0452068412080890ed90abe0a382af05da047404482c305761412157c0c1142e02241578a95092e0474300822905da0684347830f256e1dfc3c0874f0f86046c06986c90dae13745a890f71dd2192c15e846d1ec609745b646c9823a0af4060891712261b2455647839e6615cc8b1476f847a21323a5c14d1e6d1b2e07c9290828f24a40a345b7847a353a2a9c5ef0ae64482157c11d05d23d220a3c11d05760abc1748553028e0c6c8ba809d0b6e192616193968b6f047417480c1270228420a3c11d0d1e030411689d9154e285c1878ed90efa1e043c187710f861cfc20f808b02ba3c1406482c3029a051c65e42af823a0aec2a9822d065a1e0c39f87810f861df43b8811d0d1e16dc18780c122ea027418d8f09045a369416180f9055e385c50842af863604743478d5d184e05dc6c38cc7048609d423682ae8b6f030408e89d9154e3c1453684a10b6e192450b45b781822a9c000811d202a27844118aad09ba1dba2a9c11d0aa60aec1878f1b01820bc4174830f023a0aec34782e50efa1dfc3c087710aee1f0c2db90db0d963ccc12182af08da192c3a582c30f7a089411e8e1c8e970ba406089ad18424f52365c9d9142e08f411682c31a8916de060811d063627645568a17047a48940a682c30912134484682d91149154e490811d057616dc30080c1023a1b2c4ec887910f64e94187880109ae154c4d682c31b491b2e187823d12751b2626b85538f021f0c3bf8eab0efa1dc432a91a124a21ba435486cb0d92123c7ae85290aa61d2a49dc22d1ab916de3bf85770182047418d868f13b208b415d823d0b6e0c1c6318d43024e041416180f902022f8c50b8b23015a02947ad8b8d150a2a5487984dd1fe2497a2dbc2bb06360c343c087c30efa1dc45568d4f18da355c161812705a2285c5f38d091e1e08547ae42b18d8e16da13bc229064a1df4763900b096209da0aec15d0561249e47987d10f0e0bb4490cf130239246615d91b6856303d4158433b885a0cea47bc249124d1e4e1888f6c8a5708b411a44f99ff61e4c1f743df86361ef214ec68f05763912060cf6b018108d6045831109a20474244868d1c8a391c195864f0efa1dfc763874f0f3e3b0499684b1095a1e3ca028f428443122432993dc818303044d9823507be04cc08e8221233a31e41618a1a818326cc110852b28020b9411a87072592127409980c1000247cc08e868d07be451c47b8133093a10b427c84b9229212dc88b8fa1023a122411a83130d1a0f7c116832b1c8a1df43bf864b1d8e1e7c805932d095a175c39383f508fe24648bd86df245a3134074815507de0a7488f8920923324ec20c89fc91ef281411682c3047a3182295c221023a08d4189868d064e246475d40c1813a08d43838001093a47cc0998313023a0f7c71588f7141a08b415d808b0a560cac53d878322f61cfc91680c101d2259a480d2cb1d1a24024d9cecb046b4c1411a473188261cc2403c68f0576201a48ac68f057624524d7c80d23fd08d608e8235091226bc178849d1f424b24347830d013a0aec116832b0f021e0c3e1873f0d5a15a40458f59018a030454683ff083201647568a78935f022c08e92c9013a08b4789877f0f061d3c39f811b0182034c4b3c05907dd24e624e8133192a31f47c88682922b3d543554235a60a38ac55082f10116047411a80d302361d3c3bf8f12846b38ac09983df141e127411a43df87be022c26a82e912290f7e7b582e9023a24e4045824d1c560004341811d057a0ba40999305154208b432a83df18d631ec5af81e513a124e60458f48926b41cc16f48ef880623ba3e9c6030fa524c6116931e86e732641b9439b8cea0e6a497c6d722911c4e2ae8712925b07045b1492b8a5a418a494cf1f0239249636e93ec8cc7009433146df8dbe450a141c2832389243e2979030921b3bf44b3490b8856406a479c7e50239000635180008bd717ac2f385ef0296149a44fc449268917d631185f4913b0c4c844489b8a8a4de244bcb39263a)) (q (ReplayFast.packedGroup 6 0x1d522d1c43b0796370c1ca85a910260432036c06d0ca2136c8b9824083971d2447041998796370c1cc80718792371a036c1a100da07440f481e31a362ec4662807103961db426d84d923a601ac0cc91510a8e000c8598dcf042e058c67441999b8648240a4913f0eb2373c3b2859d0331072e68d8aed0b6e072c59682591b86488475e80ad09b22fac29bc12705be1b5c2d1425980e205243ac8765033202b42ce8beb078e373c1f58dc68397346c0b78ce9042a2fac99583eb00e73f3429b8dc680db373443e81cb0eda136403681e1209e21ea036c8a3165a346c6e681a1198a07ec76e87590eca0964036807301262fac001803d241243123b6cfc5231617ec3b68dcf130a178c4d141cb90fa37340d081cb039e33145d893150ec61dec1e58dc3111a2cb40568beb117a0f2446048bd89320de47e284f725e60e5c8c5805103221db43a6488d86f2061c0b783991b9233a46e3860f0ae121f66e685b7117a3da426c888d03f61d54439897910fa263a446c4d9039e2ec44468b2d017623066e384f318f922f60f0874910f723845d8475591462cb468d8dcd034233140fd8edd0eaa1d646e7876504b201b4039809317d600f41f5887a9147346c0bc816f03f633a488f8893842a2faa448c21d1b8122367fd88e090f7371c1e28dc290f3228c5f5484d86f210ca409c18302ee06140b68b2d198a37246748049004a198c3b0873700be43441bc865a901b371c5d8853787920f1c29b480b87d63902401ca3f069228a22bfc9630afe25923f1c23d012d1f4e04980770ea11ee60938c7c8f6f082c67447af843e373a3bfc0a512c91dce26d91b48edb17ec6e787138bb61c4a3aac1e91b9a180c6e4817126511016202841714bd1d360c2818302ee05b46e48b2d198a33a42979131217e15c239ec4371b8e1cf42038a7e8e7b10dc20f8dc6861302f405b80bf06111c4e4d185dd13151bb61a4897e855f07fc1018205055d1b264a38097011a2ec2089c113149919ae4b686531219196e21d8dc68ca3174417a8dcc8b6f392c21a8dc68a6f37349108dc28a57134c5f2430997d64b845d842f585ea25242dd89a085eb16d42dc8c3484c748c44cd4237840a373a115c49d1f4506e60d082408247116c2d0411b866231f2015cefd0055035e7e381b88057035c015800113da0bd411b8a3f01b6046c2958a4b0002023c26a812b061a1a54091905117ae28a208dc00113da036c0d08097011e14dc08d8a290e9a3b1c34a808f000208ac18a85031ca61c3c51a8a490bae3d2c0938bb4846f0c240158001118622fc17a849709ba08dc095812923460c3434a82f1146a48b407284ed24bd08de184802b0002135446188bf05ea035c36b8e77075a08dc3488a490bb6463211bc0010056035c17a83090342025c04782370002292c4f682b90342125c26e8097011e13541158503146a2eac07c85b71dd21184131864b068e28a420c848f0eaa204c77345b7892e03e408090f324bd0c262db80d682471ebc3dc8ec70eae048c3854237846e2922015c0d700560c222fec0f91a3108de11b8bf68613035c18485b702663a7a2dbc1a10616068460243098612035a2d9c34913cd15ee1a48a2a86133dac71581a100020c2c6608683026631ea015c135034200aa17ac00105ea3bf44fa42f581ae000417a82ff9dfa293a17acefd0266000417f83091d3e295452d8ebd148e0bd432e80db104a1edc3f18bd714610bfe099800114b23af417f432f9b460cbc6e0457588822232295c68d2075141606d905088ef080c5f543ed8bb6178c51b42e19c7a24d20afc42906d6389497f8bc481af3bf40af80d71ed6000402d8001149e27b41708a3f07da14ac52443ed800227b451f80db060e17246e686fd184a19b487c908b1b860f2c7028bb085c3000436b88c3117e1a4488c8e7714920d1c1d68e53105a1354045841f2365057e77e80d71ed6000402d80011496293c34689ed24e61b5c73b84dd092e11040008307149e0c540af8a490bb61bfc6e08dcf0bf61c4c1f6848082bf00044f68a4b05720c5436b8e7709ba0c1c46188bf0182192c334815f234604a423b8a2909da039458d922d077e0b8223bc12909ba468c24b868d118622fc1bc848f0d56202c763870f0bc628d491680e524bd057e36b8e7709ba125c3468001118622fc0af8a2924ba022c1788a35121610ac1dd857b01263ab40808ba085e3178c20380a522e1057e346848f0d56202c4068ec70e9e2f5206bc0d702bb00044f240d79dfa0bc40008a4d13da293c26b86c7062a3dd4416882f0e9e3aac3b98e8901ae1bb2089c5b51491035e0008a4d149e1a5418a88bd1182194432d8f870b66022c08881130236035c130826d02ba057c155432789ae3ca217fc0010d1e27d481d8a4685e30bfc1788fa1061a0c9c000847713e6208c4f744779f420c341938fa108ee0c340008e2b0a0a2914529852b81b6394c5ec882c8a0b000426b86c71eea20b475588030dda16d45204477800229544118a5a864f00041848a5913e2295c7ba882d10063a5c521430982663af423b42f185e20bfe17f813518f90bc6351800102663af48c4893885db135c32a8eb085d3053c9eb42af9b9e09de8f58bea846b1a3c15d86ac844b19ac47b411d9a82097465540918ad2384a015c097276100060158001023a0aec04841478a66) (ReplayFast.packedGroup 6 0x16c0fe8181078702e4596406f819a33a40378099037700a46ab406f9b9a33a46ab820917d600840008cc50376016c0fa83c3165a06240378da28787082c6e780bf1b8e18941e140cd80423b6c1e48601019a0ff668d81cf0481033667480cd01c303845f543c9830e37343f180470611038607087ae8787155c405439386f210ea1c4c207062e37021bfc20b1b9d0cfe047805a866f10cc3174309949200044cb42af8882349a150d04f072e3f3213bc37906bd07464848bea8397189c405932f0aba409a070c0951a36224c04a8d1b019b31f409382131b8102562d580948137087c5f5912f265502560e7903880e70754743406f840e370416c82a11b0901b61058dcf1ca211ca014c1ff1a3500860148dc7083a0082014c02900da04545d8808d00e601bc01084e7005201b4315843b072610dc1ff82270b62252404a85d70c32220c3ff40958ba2373c04a83fd25da12dc25f809b0b9d025689780e11a3501ce037802109ce00a403681d11a3603340708dce8053355c0e5806f005201b42a48d57012a16dc0398dce812b01bc014806d1aae008427381d706fd01ce0b487b68053355c037806d198a00a46e3807317623c8c1e38dc3066e20ac6e483790c2a243c86087631b9e1dec057857104ed00a66628d5700de01b401084e7012a2ec40148379073e3724297830880530084037806d012a2ec46ab80290c42373c05781dd97d606663288c7c80e3413c78a8fc680df2cb40378dc700e202ec5d8407180e20454036406f965a01c4036811500de2ec208ac1e9012d01ce6ab806d1caa0aba038cb2d1aae14dc6ab806d0042072c08a8b2c80db37340ee8bb100e207745d88dcd00da01cc662912b11c101ce010807300da07745d88dcd0332139c2798dc907fe10ec30086271b9e15442cc81c7026e14a402c931521820f2c3ac87630916370c397877b09e200dc7ee87db0ade1f246e887990c9a0e2419f87be80db07745d88b2d079201cc01084e71fde373c036807302ca31f46748127112101b60ee8bb100e6373401083c300da00e21e1c1dd176237341e188e088e708245f5407383ba2ec46e6807100e62cb40ee8bb11b9a355c01084e7015e0f2c0cc8beb1b8610ec219833721cd01ce0ee80731761086e02892f283bb07746e68021012e073c4518047812e078466281cf1a3606842738b2d083a00946e38edd0ec21cdc2398beb008e086c6e7862708ef10ec1bc805e88e7025c0d081e1198a3b743b1877b0a6a073c68d90ed1fde370c6e78473042e10ec674837902e212cc6e441dd83ba447c5f580310fa6355a0eecd5703ba026401d84771a3508de11b8d5688ef11dc04941dd965a37346ab8cc503763b743b1877b0042139c04b81f500ee024c01e8dc3078a371c0ee8dcf0cb6372430892f50ae202cc674906117d5196e8ad80b317d5077659681bb1dba1d8c3bd8535041608446748beb1cc2372497a84b2812b355c01881dd1d02025468d847780ea11da0eec4e703ba346c1028dcf0c4242c423b45e5a22243c22dbc621208504566ab84e701662fac08a8dcf0b47081472a8d1a89e718b45a544b38c0644ea239c6010c5a189c6e48dcf070644ea1e4c0ad17d50f0e5968073198a071c59683790042139c1e48dc7072e37240568beb1fde373c30190c086ff346c1bf8beb022a08da1bfc20902d233a2184c90f0ec61dec057913d17d6373c08ac6212161038610b816f19d103367f7816f10f101be01084e7015a2fac7f7912f18fa373c68d81270b4500a65d8802109ce00a432d406d8c02008427383c91b8e18b43138dcf00da0f64219406d8b3237242a88529165a00845758aef0796370c3a48cc5038e3b743eb90c10eb21d843b184c707864454245837f0f821dec3e287c90bca15bc34686c708e612cc066806f022900e6273843b00e100a61e483c71b9a20ac6e140218052355c27986c900da2ec4010911f00622fac049819b0ea100860368bb10b6e00a46ab84f30612371c36481a1165a02cc5f5807521da024c6e18003000e008401c803b184a33140a4875f0e8e03844bb842b015503861a4898d01c2125c232824d22424bda036c5b70052355c1848dc7017202bc5968beb009a01b40cc842b1b9a4bcc31082371a3501b60148d5709e602bc5f58c7d0b6e0c246e386c900da18846e78651824e083c6e045b789e600a46ab8231132d13ce0148d570612371c63e84f31ed114de05c8bb0855f0abc68d4259845a08c44b541cb8612371a039c0b91aad01b60418dcd039607f2014c06d0a6e1b2404b8bb100e6096478e84d91f260de43008593030605e40b78dc91b462d3c6628ce9005215c43f0875b26020934135920684b301cc0368537012e2ec43648259085a189c6e7862b1b9a05e46629297038e250c2f1894e84b3025c12c40738a6e025c5d886c900da2cb4039842f0176371a039c537012e2ec4364806d0b6e373431580728b6f2cb429b809717621b2403683c91b8e189c6e780ad18fa2fac0938dc10b6e086468d45b79f4e2bb40568c7d17d613cc73886e10981168e10c8dc08a6f08f403642599f9a2032036c06d132e107c6e3843b00d601b436481a10e7a2bb459685a303a207a40f18d1b17623314056825918fa2fac6e1812721aa14da2d1c06d0d92265c20f8dc703421cf46e682630dfa168c5d881cf03c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ae163822b052640fa1cfc293073e3e3219dcebd152d08861a484870cba3ebc226406d97fe4e1464a40299dfa0b94014806d1ed638ac5218a5712da135493d92c9013a088440f81d4844310bc2168a2d14720d24190880926a101b67b580290002269c715841b00020b940368b5b03a901b6099927b132210bc4bd84f9214500a6014806d12e2022c27382e512e20884015406d9ed601b20e8c0f7103101b6715806d03a1088696481330332447c5b041d18052139c172802b03a225ba036c029060601b4181805b011e025c0998b6080db025c02d896f011a19ac2dd8bcf1796472c73e40299c5600041108029132a25fc376806d083212241838305129e25840468659137626d42dc898b0676268a036c00112fe265424489a90ca642a42bb89ae80533dac1728221000249ec7b48fa109860c3403684b3085a00a44eb898e8053275c01444b38d1a000423b86c7264e260223bc2f1131108867b58001044226a4000927b259210bc214809d134622644c542219ed60004172822126ca264a110c2e50d1a133423989010053127420082210052034c15a8fa288e710bc93d441b934a000452b44059312000451d440194a600044d043fd85ca139c01542c980020b241e4cf2d13150b2662d882d083e0b221bfc95312aa25841b38fa10d8e0dfa1e1ca9712190e2626c933e86ff0c347f64331893a043a197c3ed18a10b2675582c900020a448c789610cba2652164c5b51d56246c3cf8eab24650a462da852a85131fe430e4199826606620e8c02b12a2243415c81d0847713343cb41e9a43e08a47a341d18d8e32d440e813e837702dc05e8afe817702ec59d4199893a0fbc144810e827f133c8fe4115934e178c4c3406d800225fc4bd897d18ce25d2014c4cf0ca6122479d4025804a2cfc05d8bf0804b02d40568bc0804300a40368b2d0042000408a8beb027e00946e392c101760e948768bb0804b00a40128b2d022a2fac8978d1b18fa049c6e090b10432373a09fcb2d005204545f5806d004200040128185027e371c96080bb176207a403a8e831c7104fe596811517d605c46748025225e346c10b8dcf07d604fa08ac1150049026e6128b1b1b0900a604d80291b8e355c6e4861500da00840008b2d149246bc6e38d571b9218540108001070a39ac515409b81363984012853d0052026c6ab806d004200045768ce90416373c2ab82c900b607fc68d81d71c82062c1f983f116ca081c6e08caf262e31f2014c09b004a00a47778dcf0332355a014c09b1aae009467481bb031e0cc401441bb99d2009404d82911aad01b60dd822700da009411d912f1a3604946e781d118f908ee0dd8b2d004a2fac08ac0ad022a2ec20ddcd57165a00940dd8dcf0172168c5d841bb81360494036409b965a2fac0598d5680db0094674806d0376188c04d41bb99d2355c1bf8b2d00da355c01286210375026e04d8dce827f155c89f406d847604fc012912f00da346a09fcb2d1aae04fc0dd42c9804a0684821413f804a431c6ab823b19d20b2409f8193056a0dfc012859f07d6052c9978f210dba1c5c186832e8593355c012829186fe167c1f5903c84772fac67487af19d249f411d8389004a08ec1488549059206421c4cbeb004a1ebc29e82908663075c95c4237800225e2108c5090a26174a107c415251d009e013892a83bb101c20e8a3480e701cc42a41d594a200044cf41cf94c2299c2008a7e82df292c000899882d7106c2024165834e2eb2066c4950cca1ae2039c001117d01be1a183451021013e1f383be80771b5c9a340398a8a300a012c03b004a00e40b28d5702d22cb402780730a6d013e01c803b1b9e05946ab81dd1b9e05941088d56807300e46ab803b019a04945f5804f00dd033601c8d571b9e083c1088dc10f722faa037c0b3165900e66628025007202545d8803b02de0754596403980de00ec0b88dc91b9a373c3018025004200040668a4902d62ec40e390c106f200e20b5c1cf012d03360108001047a025c02d8047838e2ec2012cdcd0076011c01280cd1aae18440b58dc8819b00940b2803a804b011c6e6803b004a355c3088dc9019a39845f54025808e373401d817102de372459686031b9e009411d80971762075605681d4804b331401d816f165a346c6e681af02e2372433187610e6e011c3018dcf0c1e371c01286010042000402d81fb20c22fac0508476808f011c68d803b00de355c1028dcf019a07560928bea83a3086419840479a360084000803b008e05940b48d5718e22cb402d80cd03f22fac11b9061037702fc6e340479b9a346c0108001007633140d7805b03f607d40b7823d008e29220cfc641235103866988f02807700ec0708d57071233a208dc1a1033d038601d806f8476025c070406d99d2089c109811a807700840008ce91b9a00ec6ab806d17620704104805b17d607e41e180bd1b8e4c641bf406d8076355c674806d00de06ec0ea8f0d08e501be036806f00764fa40c6406d80de00ec6ab8ce9031e06ec0ea806c807700ec070cbb10116008201dc06f004200046e6803b02f200c47218cc51a3606bc451805a807733a40e881e100763fe407041d19b9233a466281910792180c3078dcf1b8e02547f781d087931f8c1fe81af042a1d345f590ed25e903363a88d5680df00840008dcd019a355c0378bb10382) (ReplayFast.packedGroup 6 0x15fa364c8db0d910ace39c917b1dfa132c00093b9148a0c5470888330d2a091438787c70e1628ec2eb879f095a1b947a5831905651b9646986c989460afe05480a7129909160528244810b021477e80010142295452d93b713e9028677e800107c64ee45294087948227bc85b8a52810b3bf439c84cb00020214242939e810b0b1c0008efd09ce1ce4047824d0d46132c7d487c50fa21f2c76387430ff61ba43af8a5511aa236452d8427046202148a687fd0c961b943648f8c810b00040108da318fa016407b80c9018e30940438085014203543ba82be8ebf3e7c72984008eb717249f54757829e162479b475581da0b1c33b8c570e920a7a3a9ca2d14b228e48a58423014a32c23a8c143027a0a623a6d19103f91cf687e8c728e6f180c6b3472f963e31b405c8b608e570ecc26e8e15123a149a165c16305951c860a785268e3f0bcc94943c181161f1476384cb139e04842589354827f1f1c75583c1027d17b62f685e921051c56512838b14651c46210856d20f11bb634a83150e211ba64728a468d9315a41814693a41628e2335cf9f119d027e11893bd0cba028404f872100bd198e162829e8cc33e7c20d44cf883a133a0a8c151053d0f0691c87c709c20da408bc1170781197620e8f7e8cb7192c069829e83a3125c0e8432f8c020cba294c1c10a51073e0478e6e82d705ac0e742a185421d22143c6e1050d194604792288c9b023c44d433182660cc2066c697019919267838b6a8c4f00a47a8429f811e0a7a14cc08f05310a5e04782968617023c1854625811e3552311c0291dc117ae11f805a8b9f023c58945b9858a1c7a2b2c08f114914a667f892c89e70b342b24081898e020213cc3b304f10dfe0528b56860b1b7c37786be860708c49c4408f860a023a17ec5d70fa90be62c78f8e811f00a404782f909e5023e18182f9011e0bf41ea430385f20c0c400837f05ca0c44119866086ff0be4172830305fa20044b78695062a0224265846902431f143e38ec70e9e048438542f986fe00a404782f90a520dfc17c808f00520bf4527437f85fa0be41bf82e50b7208cc95f45b9805225a418a85a39eea4c3c416446b90b2000446142f9811e11ac18182f9000211dc4a742f985fa0c0c235808f00b60be44b8457f85f2016a235c2e508a61324172830305fa016c2dd8be5062a11aa2b7d38f272a43fa0d1cd7b03464b3a235c81b08d6209229bcb87038e3282279c2fd09e514a6000899c86ff0dfc29443d594b600044d4427f890a3e7a047ced504fe000404783d50606252a13fc2fd04fd0e6e242914085272ddc5c7821316e109fe29b84a326821a646e582c707361afc149827f1e06034418d856f12490e6e29b831b0ae2128c34c839b1b961eaa2b8c143028224922b7c14120ca04ba29bc08f236114ae2f58e4e8a5300a429b43d58a5200a429580010d460f5429bc303128d14ae35183d50a564cca29ad2390fa21e1c984452ba4721f443c393090a531a8c17e83d5236113ce52680011335023e17e808f08360f561ea808f045213cc246800105ca0aec48a830f1da6192c4db899309861c52279c08f07aa0004014899a899f131c0468c5287ab023c17e8029034229344b79175013a02248018f34811f0f5404782fd005225b44cc847788d238bc234841d0f8e1e7c91a4435846626da1eac43505ca0f5221ac08f05fa00a44b4831b057619221ead2390f8e1e7c26485bb011a107481a8434811f0bf40148001011e292c17cd30f23cd023e1e482fd0dba0c6c990917522f6022401480011186135c17285bb011e12c47d882f907fe101c20c8347146a28a405480a709420dac96e83a2811f135c000802905ca023c2dd923f249e1d4c3ab84ad0f42209c1ea86e9068e192c3298bfb147d10d6943923884fb09f464843fd834e34ca1e4c7df24710e7e5d58d4f038236ea1bfc00123610d3e5e88be904ba2f7a164c1830d810a462849094851f3a844a5422b990a0f2c648402982663c24014419998ba312c0ff8c6c825b22043ce40299dfa04b4014819910e20ff20ccc12d09ce0b94015812d000200a47d092c903324cc488f8293051e08ac7c6818706060b4402d85d10f4508ee2e882f519210886243823a825b3dac110812d052225c44d182391352268c2da927b1ed210a426c897f132a13e41a48de31ac2079c2e84291825a088416484d30052126c172927b1f424b247b4830d07d212d426c84810d163f9c4168eab05223a24295898f0cba0bd4181895a8593268493d92c91ed210a470384d9248a13e45fc412d844204b44d483c9134504b6110834f05ca0b244b589650266107c0968290859300a4110834f05ca49ec7b4843509b20dfc164895b1116263a1bfd27b03320e7c998434f934226247d092c9061a1caa110c02905ca0dfc4b7897108ee10b42798fcd12c6243420c83490442377c4a8834f1c663e3223bd27b085e25bc3638fa1061a15fa1bfc02906fe10b47e68477132a13cc4bf86ed0832377c1a7838688ef133c23b44f3885a3f6c24d8b4f0b1e040475644cf85ca504a1bfc47709a60dfc4c58407075e00a493d92c91ed210bc04e84d912fe08ac349899512c21e9c37684870cba4032110c4d304410dfe014847724f610bc1ff822b25560dfa23bc029135211dc259c1331fb511de7d0830d0d2a11da226c87f160d)) (q (ReplayFast.packedGroup 6 0x286118842709ce0c0c090861a805b1c1c77e84cb000200b425080df0142083c36b84dd1cee0eb4234841d01161f143e3827f0e9e1e7c3378669079e0d1c23080d313623d0c17284b105be39942ac8e2885bf3b1c1df8693261a0b7a107c0a1005a1c1c08f80170012024c20e808b0dca07462158bc48143037c01684a101421b5c0a3ce7701e70eb426e84cb08d2107404587c70f3e0f3c1e983470b62118438080d305ca26c206fc02d0e0e03cc06f87e908d21f147638efd00021ba206fc02d01e61fa406f8efd00024dac0a383e313dd051e70887c70e9e037c75280d3252a00b2090c5d70b624f9a079cefd099600042dc80df005a3bf42658001090a38443e287c71d8e15dc12280f3024228e47ad89e9062a402c258905f01a64a52090cefd00020be49b589e881e73bf400084cb01e5037e3838efd0002047c45b8e110f8a3b1c06f40f3a69a28da06fc4850e0e3bf4000811f119e1b1c4108887011e13cc86d402d8996083c0168441092e107427787c70f3e037c36b83b309ba39dc1d683b90776022c0a383cf0cf219a41a3846101a6039407589b105ca4524293801f21de0dc42b1812903a2015a06fc707005a000477e80df09160bea06fc4cb00023bf420e84ef0f921f0c3e388ab023e022c0a38f070c9619bc4f3937b145900b677e84cb09c200041cd8fa90f8a1f1c3e8879f0e860cfc37183ed0c0210741b4812f061a0ec404583c1117222d434a88291d92048425884ab095a1b3c36690350bc2417c1e78533005a1c9428387eb0e8e16f499b82f306fa037c07987ba8783022c2658fa90f8e1e7c1a48e0f095a42021d8c369025e0c340008efd083a0fb4300833f0dc6132c1cd8fa90fa21d0c3e3879f0e9e289c45488ad01161a544148ec9096212b436786cd206a178442883cf0a661c943df87eb0e6616f40d093371de20d2a1b4c0011dfa10741f68601041e0cfc37184cb07363ea43e887430f921f0c3e3879f013a176432e834b034243349de8059044e0da4521868d078215ec4f5939d20820e0c83c82670d4d0da6045800106d240bc1a48e0f171623f41d887ec8cbb3bf4000834b0b920c1c1438c21125e192c81788bb0949176604e80011dfa1074265839b1f521f1c2bb8a27115e22ac1a5808b277a172414385d9044e01642528a2d1eb6279c2bdc2c311fd12961668d4c87db0cfc2658efd00020e6c7d487c51d8e1c1c27392c10876025c18386e923d2377c9a6857a86d3036c1c540978002016c120809701124f0a19fcefd00020e6c38382fb8cd6047a107c4cb048a0cfc77e8001041e1b9436b84dd092e15d427384331cee0eb417d84cb09de1f243e187c70f3e052c51288b109161a44045827f079e28e45ac864b0d1a074482c86a68697132c000805b20064e6219fcefd00020d2c458833e8697132c122433f9dfa000426585b905f6083c37284ef0f8e1e7c3e28ec702961c1c512871501b6022c1a489e91c1e3d342568753062a402a17dc4e708723bf4000820f0e0e17ec1f68df285171f1c3e487c31dce192c13fc4dd0002051c060833e828f125c2318c4f01a60d1c80c411f9dfa00040a3811f14b6296413f923d13e909fe13f80ed252a000477e8147023e2964145809d04fe296c0528a3d025203b48bd849724721f443a188db058604349a0805903a201841e4865d096e007c8fa805b040608240cd8cd885173bf408f800104fe03b4145929514610a2e000811f1dfa051c52d8a59247209fc3e887430516433213fcefd0002047c52d814714b2291c74e836913ea034c94a8a311dfa047c000814714b2296c7fb8a46823f09fc77e81470002198420d811f13e603b417d9295145d047e3f287c90f861f1c3a787c51d8e1dc4346848d09960d2c04e812f061a1c2c3878ee7057212c410f811f05550d2e3f287c90f861f14763868d091a4ef41e0939d20be12c49aa900a85f7108c3f287d10e861f1c3cf87c51d8e3bf400084cb0d1a2344466824d062a1c2c38784a509621b3c36685e10116273c1e7834b0f9e141c02c8779266e0bea330c27f028e4ddc24b8efd000219845168b270ebf27c4375c2f70cbd198677e848b0cc104fe265813f1f5109fe0a38efd0996000437584a104fe106c34687e5048a1f1451d8ec706d60c547e7870f14a6175c2158f4b25fe3e1213fc27f247240043e2830d1d8e1d7a13fcefd000209fc52146eb828e3bf4265800107363ea43e3879f0dd6106c5178423062a129418c8b4c8dd7132c77e800107363ea43e28ec70dd64004186875f825e02749da93bc8dd73bf4000839b0cc113ce1868f7485673aa42798386828f0acc2518efd0002051c52d89f505ee42dc523865f89961baa0a3c2b3010a180477e84cb00021b943af87650cbe0c544f988cd11a21a54234808b083a1f143e381211d8e1e7c179870b0e1e12b436786cd206a17840a383ce8cbf000477e84a30cbe1dd42c7878c8eeb00043ba82f709961a5418a8469011604823bac9e70edb122c7cf465f86823e7c245865f115d1d9677e8001277229123afcefd000238443e287c71d8e1d3c13f89f301b60c5434a88df0e151b9677e84cb00024ee41228a3a8b730914519457f93d242dc51d42b380023bf404282b314b616e42bf40638946163c838806900c6007c05383bb200916e616384a3163216e22bfcefd0002) (ReplayFast.packedGroup 6 0x48e43e28ec700b6023c41d883f1d86253c18d8f7d0dba45d4025807b01111136098843f128e11a43e88787127a016c15e90031f2910fe000843d8262016a09ac13500b50fb671583de87c71df43c287a50f9a44d21efcefd00b600044a2439b844e0e6c1d841ab983606ac66881b3194106ae0d581c51a650f7626e85ca879f22fc1e4c02d10890f06462800110b50efe443800110810ede0a09072876b0ed46b18d6b0c0a35b21dac3b50c1e18246b843b58e6e35921d8cdeb0c1a184c6fb439b8c1618546f74369805a00aa1a8c1c91ae90d2e1358c94867f1b1c47743038bf616ba176c2f705d90bee0ff8ce685f3066c67542e192c200b450b42dfa1ca3fc40fe425b84b634da16ec41d083e106453342bf8b6a107c18a82310bb61a545a942a3862a0bc2145ccfd0cb60e2a13fcb25089a02cc05c8b4084930f148e34247a13e284ca058a90841f14542c0869b262505562c092a682a34ecc360414780c2043a09fc95b12c225748ec895282434df4729411f8d1a194c9258fe88223131c80e40f58d1e1c42079cf212049037e4d185b51351036632391d681ab123483e40a185ee00aa048d2d526861bf2042c64b1f1901f6047829f101e07d2025c08f048d00b603e8efd0002012c0508091005a15c436e86d906363c248ba85ef013a3bac38e868b0d3e1a74042848d0fca1f243e180d511a627cc15c93bd0d5a089c2b48f3701b210741a540d9989a0a1c39040d5810a00b4048807d0bde3bac34e869f0636028436e871d1dfa45d404e804b1e1200042b884970dd6197c1e493bd11120b9402d82270eae0b82042c04b014200b403e86d900023bf4079402d80023bf4016808500fa012c0508a5901be27d424687e5083a0a2a048c0a10096125c220807d1dfa132c00080d50dba1b6418d9175013a036420884ef0f8a1f1c3e487a50f3e1f0c7f080f5091a047c1ee811106ca120409089f305724d443568347012104860258441092e132c06c841109de1f143d280d522ea027408f83dd06ca1204050831b0cbe0b943c1411f875e0362088d12713ce48f451740f59dfa0354025807d0db2028400080f3892e02143af8a5681b33bf406a804b00fa1b6400080a1010a28e44f4923d14750356050804b00fa02140168efd0002296406f89f5147a12343f2841105150286025807d1e0e037c05080c38bde4fba050c04b1e0e037c8ba808f1efa01ec8bd85710296022624b87cf268243ea025c07d0112012c05086d1274a0c6c9f78c21060e154c16e40a1809602140168efd000229645238a0113e9012e044807d0222000477e802d010a01f404480a10fca1f1c3cf808f148e012c51e841d01161fa45188349205e3f4c1e8404b814a10440008efd005a021403e80a10d1e236446a87e50fa21d0c3e3879f0f8a1e9406a864f0cae022c9a88081244e0c84061908506a216642aa93f70095035621e80011dfa00b446c88d50fca1f243e187c70aee1f143d2848d0ffa1aac353928501a6036406a852d252a28c4271856b01ea0a8c07941118ae20f7a050ca5911920f7a044c07d010a3bf4273800101be0c6c8ba86dd013a04446608683011217bc775871d08fa137c260841d277a0f9c6778dd48113037c08f8efd000202140888cc122ea027436e831b011227ac91e8a4481131f943e487c30f8e15dc3e287a5091a037c77e80010ffa3d6c05080d313e610447f09067056a49fc04489e6823f04440428efd0002290c52b90b713e1044627380df22ea1b742b8807d22f604442f78eeb08f2137c7f282be82233bf406f9175011e3df4979804d083a086c04e807d0ede0d2a079d127095a0ed41db843e81bf00b477e800111ae047a044d353095a04fa03ec1110242125c77e808722ea02740008571010a132c06f807d00b602240798a5113de12343f287c70f921d3c3e1871f01a649c423140f3884e4e9a03ec6dd1cee1374220830700fa3df424085ad0d3e1a7439540df82223bf400080f301be294c91e89ee8243021477e8001152e037c5288111140227ba088c08700023bf42b8917501be023c7be917b118e409c9f784790d3e0afc72040df81be021a079cefd010e45d4042809d12624ef204bc0e902a1021e0168efd0002235c08f86d7010e291c24b8146810f3bf4016800114aa02149d787c70aee235c08f8a5909963d6c4fa808f0d1e08c40438a31252a034c85a408789d23f4c8b54085805a3bf400080851daa236c46b811f10de1a444fa936b148d02162518efd0002021c0428fc30d3245d477582af013a175c1b283f306a63df417280970cbe294a04bc001084e4ebc3e287a507c2208c51d4085810e1104251808509ba1b5c07984c0810f3bf400080971f8645d42b8809f010e025c06fd175013a4efa050c0010afd027e34c8eeb1b96023c8bd82c71e663df465d8249013e43bc4e180e902aa19d414f409f858e128c72092f30aae01349d14097805a3bf4265800111aa23645238a55090a109c27587d10e86025c4fa80db1fd60d2482f83510222027a04bcefd005a000452a84270996121427587cb0ff61f443a187c7012e3bf4016800114aa08c446b80850ce20b1c8bd8427094623ec51e836b0d9202847bf856900b238e499e83a6812f00b477e8001010a0b1c52a84270996121427587c70aee139c0008a310ce210ec04b901720a1))) (q (q (ReplayFast.packedGroup 6 0x4c6005814120c900766a78d15035236ea00cc9ed00022562009c2f30055002e00983b31dfa002c09888d280173bf4005846b003a00b400c8d4680170d040054131800221a2005cefd003a004c0988c5908d6002c0008869003320dc182400b9dfa002c00c80930a1e14742e688d3118e408c423401d9dfa10f2009c345003a000429081310a1e0b0433f851707f62194009859705b637f2009c013029610a4656401d803a0b0477e88d2803b3bf400e813118de232a1a2c0130683052c124c42d24f5007628782c10a3a00742e680130a4204c433f814b06823bf446382490b6a482483690a7030e35ca124c131119622ec4579249118d01be75190a8803b007429081310a1e0b0433f83411bce3bf498d401d8296004c2168c9900de0d04287920920da447c30f8ba880273bf41fc836700020b0443483450002004c1fd83f9081a123464c83ff1d1e13aa009c013029617bc16081310bae0d1400083f9081a1484287867f06820fec4368de7073a0c4c124401387f20d1424680010026175c00e885d045e0f7e2f28794803b00041ef401380020b04434813105823bf41fc840d068a143c28e85cd0002148433f800b003a006400990a70d5e0d043298de71c02248c04e8c9907fe0f2c99d434587f204c416088f5126612141a2891f21e208bc3e287cb1d8e1fec62d8795126e0fb62eb93ee868b0fe409888f5090a0b0449985210a1e19fc0a5834507da48dc3e28ec7087e1c9c471902f0716223c0698650887f04c40a585d70bde24dc363870c87db04c416089330a3a143c02d85d30b760bbc1f6888f011e373221ec13110ca0004465440d8582131426488f887f70b04098800b003a0064009886910ca194c35743f99dfa11aa1f6c13105821484287867f1c010f7e1608868843334246bb82191ab90b0677e82c111d211aa160c2c10016007400c8013005a21b43578131005a21944238e110fa21e1c15d83111e350b0616083df07da0c6c4ed801d0026002c00c86af10b238443e88787108e04c4432930310b90fb60a584f502620fec311864b07be002c00e80190026217443286af2456212a1efc2c1000222ec1ef814b07f20fb41fdc4db1f890fe6463813111960d0428b850f0b2e378445743df8002052c1a083450fe63acc83488ae86cf00b442341fba60e016a098cefd0a421494287836703f60f7c0008869056e0bac09888ed08d64aec955885d0a5621b2098c1fb07be0d9c000886905d6052c15b81311d660d0428e850f00523f6c2e682cd199d0f7e0fd836702623acc0a5851d0a1e211c46982f707be00a47ed88c70b9a24fa1efc3ed108d07ee1b381311d660d040fd88471112315c1ef83ed805a11aa1efc8d302960d0428e850f1fb6231c2e6808b083e16d45df8bb908524c6a0fdc3670262052c28e850f000221a40fd8fdb10ba17347df41fb83f611aa1b3c1311d3e11ac371802d108e23ac70887d10e8604a404e822d083a0d0e063805926c104c62518521088600741a18dcb026604c4240846b0d1600b4423886d062207ec43488eb1c221f143e88ec70f0e239c38785d70bb61ca4491885d10de0b940938c5e83f7002c00c8013003a00b46e5886d06220d0485c92ab090a07ec62b86ae8673128c08641f996fa07e402d431785de4afa0fdc895005a210a0a2c1fb028a016a182c48d1d1e48e217ad2f9187508ee24284c51f521f443c382391e2e057657b832a826b0fe41fd83b908fe0dc43338062813f0bac6d1405b82ba016a031c2c50609016e09a894700c62504211809f129e0c5411d893d1dfa016c80183388477027c4a78315026a251c0318941091608ec4a5883f107642e49a782f51001027e09a894700c62504211823b129620ec18b894904623a8402d830f067224f404f917486730adc85043178476252c3d9836680c73bf4801823b1296127c1b3836b062e20fc41d8481088e018c94043178476252c34c894f062a1a2c09a8947107e20f441c883b062e2504245842322263c2c9a787c50f8e20044a48ec70f3e1c3c38585df0bc2129c25686cd0d220f7c8178349079a14c438243178476252c34c894f062a1a6c34b868b06ce20fc41d83170f8a3b1c7ba870f1ca620042eb89490f12163c215862e862f04d4234894685eb3d344a4423b826a251c11d843f07be38443e88787087a0a3e15d92d8847708ec784894e847704d44a38315113a016c18b8c7e826b0bd411d894b026a2d54147894f0d1a0fb461a802900b649241a489490a760ad42f5833884770bd409a8367093630d437184ff04750a3e17a805b051e0d9c27a894905ea30d41f6813524922d5217acc3506ce0bd44a784f5129208e476a894b07da1224329880685eb08b41b3840d186a1b8c76188310ff604cc7ed8b551292109417a93c8881b30d44a583ed06260aec7924367881a253c9828947128602941b3894b13ca0aec226440d928602942f1840d128e104480987c506ce4b5c4a5440d986a1b1c206813316a910362f180a50e121a344a5836793ca0d9c4a380a5089a30bc1b3894713ba253c230917486cf30d40998b5506f210341b384fb129e0c4c255446188c2251c61a813316aa3e841bc840d06ce0c3427d894f09571b1c7f644618e720f7c04784c5048a253c34c8cba889b0c74801841107c63e5221fc43f128e11340988f071002) (ReplayFast.packedGroup 6 0xb9429293df12ad149604782bb091a0b9436c839d02950c76016808f0052149c242831d1dfa0c1c4a8895f1daa21dc170431d805a149c18e8525090a023c014895112be3a847cf82e0863b1314242808f00520b9418e830b1f860b8418884348a4f00b404789568a4b023c180895088434e4459e80ad1725103e2cb8f7c8817356466e82131a090f9656381bd15bd0f761ee8983081625da1eec421081e25ca1dac61d222213c21d9cb471ae606d45cb43b199f60ecc0da8b88810f24340438a3e87370ed41cd861107610f0628382ae85f300040168a4c826b2e7c5a48261179d02462eb822280173bf4005896b010e0be2005c3dd00160adc0a5400b8a4a0c4c1ee800100160aec4cf400b811e0f7415a82f90a4a00041e088850e72263c24290b9134204d4338800b01210f7617c852500020c4c44283e485f30c24715852680b70be402d43b787ba016a16fc2df00b506861db805a81af068406b42e985d2016a304c74d00b518163b7805a80fb01f402d40918122016a108c1a1042100ee0d0803a80e3068403845fd83424a8a2f6c1a10c9116de0d085b6850f0a1c02d45eb8e96016a060c0c100b50896112805a8bcb194402d43ab8756016a2efcc2100b517669f8805a8ba706846c045d183424e4a2e5c1a1268d17260d08c148b8f39e402d44fb89f6016a2e1c1a126d917060d093a4839f06840e745bd834219322ddc1a11f8d16e60d08fa48b5f1da402d459783424b7a2c6c1a11f4d1606313805a8aff06848dc434d83420d322bdc1a11ca115ae0d091028ab30684849455583423a1a2a0c1a11cb11036206805a8a77170c02d45378342382a0f6c1ed00b507be0f7805a83c7078c02d4159834205620f3c1e700b5077e0ef805a83e307c402d41eb83d6016a183c30700b507660ec805a83c3078402d41e583ca016a0edc1db00b5075e0eb805a83a7074c02d419d833a016a0e6c1cd00b505360a6805a8a67170402d423d847a016a296c1a10ba114ae0d085d283fb07f402d41f783ee016a0a7c14f00b514a62e3805a82af055c02d41f383e6016a185c1a10615066e0cd805a8a4f3bf418485271ed61002293cefd0a520c2429285270a56222c0a5452786123bf44b585270a570f0424e813309e649ea1d6c3ad097e3d12294c98f000229020f4c2ef03d1149e050814a8a4b295400089a28a4700b4184cefd06110f9612c832a848b0c3c641415d8fa226dc3c3815c8483101c178846f1fd904d6251800110b60c74094812b04b20c344ee832b130a0ad415b9361137a02a4085814b0066038c00f400b834200040998997063a11a43e887870f8a3b1c251885b059a04d40a58f0722f64d044c784c504820c3c34a82450e1e26142eb85210016469c1f2843b0a8212ec24085951c2504d617387288017002c09a43b780160eda290c00b21dd03ce00580f28113002c04444a580161292048c00b0121147600585ec80c7002c03143ab80160eaa28bc00b2459143e0058ed68a0f002c77944ff80164cd227dc00b189913ce00589be89df002c31b44eb80163d02271c00b0ddd132e00590d28963002c2c644ab8016270a235c00b0da91186005866688bf002c74a40ef801603ba226c00b1009112e0058f208887002c71e440d80163852204c00b0a4d007e005801e84c731dc94581af0a6d05460098998824737140e48bbc80270934009411384c63bf4000811281fb10245148a350816292201ccefd00720c2c01481ed24fe03c621d82dd185103362a292b280733bf418581ed03ce103401c80fd032900e6066840d1dfa0c2c0f6808f01e2048c01c81508247023c34190771a3103c677e830b03da079c066808f081a1b043418d19019e03c40198194819b002c2218495081a023c00886bb019a00e436081231de5110e77e830b03da023c8e191cd087f382468c440da386103221ecca1040a334a206c08f1c123bf418581ed0819048e047862502464a82206c08f1a32435c95086b308b6117a1fdccab1a9e09ac6bc434b98f20d2c61d43f989461afa123c08f0052091a1e4ccd51992112c60341c59a32382460f4047808e33145b681c919a1011e0e280471b9907160e281c317950efe1df83c904a614a460443c9970a2de21dfcb45035206d41298b88868b2dec1d9825306890ece69f8b9d034e34321a2cb4518150c9622d84de85b72b4426042c199ae07045b742298b92016a008cefd00220f2416d401182860504492801105820004955886a802300441fd401b98ba30ec0d68b60802315c41d983f90582000416d81410036002400b8143002221ac1a28ceb056e0c44183805b04520c943c287cd1c220efc35743f98582000416d8861000205040a183f9124a21aa1fcc2bd0282050c36b8ceb05c60b941869262877f0b0409e81430cde3dec2fe83f887673bf41df83b305d600040a0814310b624945ad886a87670ecc1fdc00110cd0fe609e814307af30ec639825f19290ece2b880010282050c42d82c110d633ac1728450873b3d5c8784367800221821a2c141027a002400b82e505ce1d6c02d43418c56051216dc0731dfa0efc0998ebd005204f400d8009028603c416d8256860b3bec64340739dfa01ca179c141027a0f5c84b805a83eb07d431f805a85b7148c28886871d3e1a12160cefd077d0a8e34a82a282973bf44f7800112b5)) (q (ReplayFast.packedGroup 6 0x642ac854d0a820efa160c96d005a292a108c2d3040e023c2e8855900320b040e0821085830ad42b5801884232e7c1298b48840f0b2c1858211011e174416081670de61be41038d75011e174410882c102ce1bcc37c8207173206d4684808f0ba2084416081670de61be41038adf0b95081e1b882d1073e37641038cf6873f172c0e08ab9040e2afa1b8c33303820ff2199cb8703522f2a165c2c10666023c2e8821116c232440e08c6c8583023c2e88211073d06ee9c881ba84230b042e1803500060842160c6f70a59084637b85bd039e0844165420f83520b041038b7e83db19c433141e78df613742e941db856a34620d0c44303420b8a0bac73d18f105862d3905481ff03fc30686131bfd03fe6f886071be5033625182cd01c20332068c4a3059a023c00885c5163214d2066c20f02c5014607f822901a20144322808f002205d486c84fb019a1154312808f092a04bc890848106e24baa028c17502c203440ed81ed03ce19840478e090a2a469407c825f02c601447724421840218721c0c0190052266c955899c8433125c257420b89461ae20bac2cf01a1058606882cf02c205d40f381db01fe187c0f8cca9043105860f680ff01a2023c008816109f6079c0ed80190c8a0fec1678ca91cc204ba0b0c57d01fd04de080861481a303fc1c081f103da04dc31080d102c205242d4842082c3058406881f103da03fc2998529026e082c280850f03b610f2287c08f0022006430f86210ac2143c2ff8b6d1bea05cc1e38cc92356437c7344501826e034407f81ed03e216a41c0862108432db466483c719990e06105813703b607b421e420b826e07b40f38caa840b112c7754161826e076c0f681e7192e32840ff8caa826f058406880f9026e19420b0c1ed026e052668c8018826f023c07f80d10b52058429781370452076c0f881e70292082c3ac863721ae18ec1028d091ac235dc2ce833d2091081604780ff0452079c2d486370d0611243108205005e3582102cd61070235a20a4c0ff029203442d481db03e208146f28621177602f46ef4205840a348a0a4c517011e03fc0b0852f026e08a40ed8019067a05243b1877b0842154472e913d0d460e0c86b863b0fba16745908d0f04a205cc68a442182921d843c88517011e03fc06885a902c208a40f880190a021a8c3418449005e009c210450182921d8c3bd851701fe03442d481610c0207c400c8501070610861c0863f0c4210840b98b328c7f00646cb8b3704a205cc6de463781fe023c22a80a28a2f07b40b0856903ce145c0c6462387060e04594451781a207b40b0856903ce097e07d818e841705248968b9082c3082c28b81610032188c12f8dfc8c47082c28b8d9282c3082c28b80d101fe076c0f881e7003216a40b0863704a234f468586230c4208146c846379a9636a45d38d11078e36bc3108c3c8c4736345cd83c71b1111561148011075618fa0b0c6250416034407f8229011e0044311805502c213ec32084810d6e11543414623841618943118479219d188e10580ff0452023c0b180a306f5145e0f680190a2e05d468c451781fe18a406881f1003216a40ba84218c9218dc6c7420b81a203fc0ed81f10032082c210861f0a2e16a431186498c9209445cf83c71b1519266d683c71755188e07f8229011e402431280d10a521ad4321868308b6115407c93cd0251145e3268018884310840f38d6e8843082c06881f1003210846708b7304be33cc2d483c719d9108610580d101fe14a40ed801908420f1c0ff8d0b04be188a210c1f1178d082e10580ff0c5233c407f861f0c52076c6f982171a51082e07f81e70b62082c8bf8d62841733d407f81db03fe082c69286211a55034604780ff0022108406844eda4d2006219fc97112de25a419f896481a3192431280ff0a5208a40ed81ed03e2079c047837b21ae190c341864101a20064171812724d2040413f40d181a2023c24b905b02121204008812909da019c28b837688430eac05140bf816e02c458140b5816a108205dcb3d017e02ea324c1ed0a8b0c1400c40ff8cce03fc32481ed03ce00640148efd0cba151432b82590462148a2a2c08f0dee151476a8e568cbb006404782e506d2096432e86568ccf03fc0ed81ed03ce006404782e51dfa24941b482590239198600c86570c3a080432fcca1181a09d469a465d8dee15141668e568caf32ac60b82751af1193e62e820118d903fe32480ff01f2076c0f3864f0c4a3b9462e8c6d23f207fc625464f8c9203e4183864f0ca307b4305464fa386475a326c64d19f2097c687821719c519366cb825f1c05192600c8307007118fe32090d68c6f09446da411d823a305a317c44305c5011607580448c4f03e41eb46239a3e44e4696460b87ae0062182c3051966182c6cc461d9bb6331c13a8c268c2b347461d460f9afa32dc12f8db28c1709d460e44bd897a4a7c17143dd883a107c18440fd81fa00041ee459785ea006229ac0e102c5149e072801e8a4b0c1c4cd431d800225ea13cc4a320ae17c42f9845f1ef10066047802904f23bf400c4279805a3bf413c42e1805a254213cc279011e254213cc029011e1494000895d04f23b54170895f05ca114a13cc525011e00044ae801104f20c72292c525011e000429a895e8a4b023c01482e50a4a0b8418383131935149604782bb0002) (ReplayFast.packedGroup 6 0xcf6319800a8667046c2f690f8841b18042fd8df28293023c183833280ff3834260807f04c503f6183802f9dfa052400c802f1a320b3c169808f05ca0da40e08d151b4a03f40b8821319cd03f600c820107f500be0a4820d011e14fc73f92cd0c861a0c22d80fd005d03ae075852681fb006410680511dfa023c172823d01fa0cf40288e0522f900be0a4808f041a1a0c2248e7f0e460de40178019011e0b9477e833d86d20702017ccbd005e36b20a4c08f02920cce80490268293083436e8149041f023c06782cf22c61c5a106c019183e14fc028808f09da395c37c85ae80a7014c1c883e906ed036606c89b8837f0064014890d037e25c207ece0d1c9207da012c00b005203f421c80b3004a2cca0e0c2b7057225b20dfd25b12d100d601a801916f606d410741599322000452140f592da03d44b1414b803200a421d82dd0c1d04ee04785d303c900fe05d814a804f4e3c01f83331796009c0df8bcd176215ec1688b41041a2ed201fc1c1037a373411380351c0200640d38d3305a6365412a8dbb02fa02e459a4027a71e089c1998bcb0c0e16640df8bb1011e006401a85bb179e2eec298833d007e05642a182d3178e2e7c2a8813b04aa18f45d58fff0f7e05f432c878b004e2c1a01fc019007e0b4c09a45358a6a2592107c3b304da071e5a28c08836b00d400c808d036a2d140d48bc9059e08045d941b5806a023400c8b83168e2d0c130826d16f22dec1678167041d06be66581af038e06d20d7cb69177e06bc5c045bd8b8206e22dbc39b00150dd661d8c85163e4a94647415589460b340aa42678cee0044332867307820dd4204425b84b6099c12a8d3884b7096c6a145b3827a05040fa44cb89962e4a2d2cbdd01622d8202bc37500ad16766dd81c917551526217929a8a6b00044c492ab131514be14c80ba8a5b10748a741b5993a06d45b442c9830e0b22295c2c7052d145e0c0852e8a2b00a43b9450f90ce000446743c5809a007a14ac5ab0c610a36030801e84132bd456083c51589054e116823114a504c68cd852d029a14b428b8281052a0a3423d84750262173c295413188fa11d429685170a2a11ec1d083a7011e4dc42878ad5007e111c0a991d102d204c410485350a92478229ac53515d22b5a29ac1bd03922b7228ac52d011e4dc42878ad508f611d40c083a30a6a14522a4c5b70acd0f161e28ac28a6b18a419a452f82fa1b02296c06b22ba38e423a847b02fe0e9a295c179074d145e23d847500d60e9c0bf91868a2b2bf457681bf15bd082655d8ab904122ada287c50f157a069455d450f8362069c56b4501845a25a227dc51f0a5513d64d3802d1555132e6a981c3194d059668b81651aa50a6e0468b6084af0a6c12b80ba870b0e143118da6896705e41d244af8052136c8b04341868207ca21ac5a50a9214aa0d9c1b317950dfe048895081773bf405d43519aae0d445cc43218c5a18a40fe40bb81760b8604882e113d902ee05d8091064212cc4f4432181760c8409987b086430294048895113ce0c843d3879f26a216cc71589ea8177024421a89ed1ed6024405d89e913e227cc1bf89f522ea024405d89e913e227cc1bf89f500324bac7999163204d02ee048843513da13d44fa842d1ed63f344f889f3017627aa21ac09105c1100e2018fbc862f08a411e8c3e81230c5c04841cba4723b3c12240918002072c4b0822d061e02440a5823d063635720e5c0010396256444e895d094627744aa80910296004405182cd02aa0a1c34b82e90811072e00080910296072c4b082a3049225520e5c09102960004187822d003213d44aa840706363df48ba8e231aba072c6eb4317800200649b8808d062e25647b5895f05de2ec218bc001045a0c3c048814b00220c5c23492e312be1f4404e80a50f0e2554122832b12ba0ad425285910bd23a649764317800208b4187809102960bbc18b84c9086a258424692bd12b904fe34a87928123000409f895901224b944b0409180020c3c09f8959123225747e1800112b2109c117830f0032257c95a831b1efa45d43e28e23032e02743b5809085fb45d4775819705f904fe0008133027e3c244b0413f800208bc1878e5310621fec09f82a312a904fe2ed87070c023f8c4af92ef1d3e04fa24ac4c720dd058636d816088ab122c35242e9847a0ba201cc039003110f60be85c887fb073c02843bf8022132a143c533050d016e183805a812f0b0c04b439f8f4607da110c751002104b60a18645081102ce389800a815f101c1a480af017202cc0968e2c83e72ebc0f9413986261a5417840af827202bc11041fd96ce07f21b8c443077a102205dc49d02663e8418680ba868b28c45178a2d1e62289a18eca25000225ca165c3d5059625c2180c31d1459028612680a08597000405089f4837725f40008a2e817f258c17b8a2e816b02d459981bb017d01be0378fe8817f02fc58540bb9e4a1c6479840b5816a02ea103cefd061500d61658559040e170c01a8300837706ec9c88b3286030ad419c42118422081c15a808f0ba200642ac86f7060215042c6834486031be437986f70422081c2ac854100321304571825315950b2e1088207011e17442e1855905960a0c8e785bd056a001400c811b06890b2e103801900520dc418082b70581084610882ca86e3081c15c8018859716c4103808f0ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x33c07b802f0106014403f81f7003208f403580f0819f038404c805100fe023c07a80cf1cc608aa07ad11b0031038603f801901c203ec09b40e180fe006460f80f70695026603f802f0106098c0d1801903063bf41fe8099183e06b407b8c3a81af01440fb4099805e328400c8d350cbe09ac07d8d1480ff020c0bc802f003205f403f809918ba03dc606826d04a634d468780f7004a040c0358e4d00aa0a0a04cc17902d2026466f821517ce084c6ae812718d902660ff8169005e080c6548be1024e312a03fc02f1a9e34540d3805103ee05a417d405589ba2062029c309005a25aa017c07f060e00ba01cc6310132002a017c053011e01fc77e802500721a0c1bd80d70d4200bc02a80e1031211040cd81d9039a004407c80eb258a225a029c08f05a201fc77e802500721a0c24b837b01ae1a8402a80e108820b4c0e98051039a0064172811d090204bc1b4835300a618d412c4055811e3bf401280390d06125c1bd80d70d4211040b180550901038603f802f03a6073412f8f3701c100be047807f1dfa00e4012837b03a6073401791a481af023c03f8efd00720b440e981cd204a388c8048fd700fe3bf401c808f05a2409480480250d06125c22081d303b2073407f80d701c301fc16981d30b2d035e03f82d11dfa00e4047902503a640240e682d70e3a3cda04cc0f51bf637e43038d6e80ff01fc77e81cf007101fe04c82d7011e163403f85c30a9a001408d851b004a1a0434286f91a26035a03fc207004a1be42c682d705a6023c73b90bb023643e4070807e826b023c00880f281333bf401cc08f0072074c04c853706660c2a04cc03903a6023401c82d30032026409a414b92da49e4486403985a6006401c8304829316ac07940ff81f203ec12f91f9112d03d69748d750c0618446bb40e180322b94569825d1599026e12882690135034623c8ec4819b0a540fc40a392d203d44b540458dbe1022013c02706a100e63138d18804b128c00c82cd004a00e435d810d0302307a01cc025059a00e477e8045014601ac06680511daa002c06884ed05a60b3c097911f073d0346014818108760b746f88ded0c2235a2066c08f061610f437b80b5a6e215ba051c0250eed01160128777004a3bf401c82cd09460064047802905ca01ac16481790d32002c1b48261084e10ec61440399dfa028c34b847d056616440aa82cd011e004401c84ef008a02d41748506816b00a41438432808b055415980a308fa00e42c882cd06160844068818c807316440478011047a0c2c37c845f0dee1bcc26085a7077202d2012c03901fe0334012823f061608f2012c0ff019a00e40aa82cd0946023c00882e5008a3a643608b1b08fa1a6477e830b03be07941b481490322058c8fc800f01c2099c731845b089a38c471d80248293006409dc0f702e9011677e80ff019a023c00881550b16110c01c864b01a60b9418581cd0292002c1b48b1b04c20b8c2138fd9061a01144c98eb51329011601c8187059a128c07f80cd0616043c0e6808f002205542c5844316360b8c09382e5029200a41b481e50b2a3dcc0bd804501ca116c226843b06e6009207fc039059a006404792d50d761a5c0bd843e819b00e437c82cd0cde1bcc09d808f1a621bdc0aa801108be006401485a9150e03340bd85910d62062c1bb843102d6052c07f82db1d1605841678ae104a22b9a0c5c3b9098210ec104414b950e00e40aa802906ee10c40b580ff1cda073418140ff894612ec24040cd950e00e437c82cd0cde128c379813b0cda1bdc0aa808f0022117c01486c108fa13fc26085ad077202d4218816b060e17f40d740b580520cda01cc155059a00e405a80ff0d622c5c06640ff811e0b3435d85950022055405a858b08d6270487c838701fe00a4702843b05ba430a07fc0b500721a5c0478e0902aa0b3400c806b019a0e1c35d818103b6052a066c69908fa023c00880290d621be422f86f70b4e18c421d85b6816b00e434b808f1c1211f40aa82cd002202d407b80cd0d624694956854d08b60dc414940cd859a006435d81811a3102d601c8697011e38240aa82cd003249bc05a86bb040e162c68c81eb011e00440d0812704fd02d6166803924de1a5c23f847d02aa128c047801100521ac436581950fde323495685590a9a117422d81eb0a0e110c71885a7279647e421980b48073055416684a3011e00a40518ea90d7a0ab42c583b3259a00e4066818b204e1204005827f0abe014c07f82dd1ad1062e06682cd01460ecc01c84a301ee145c1cf82d10255033606680f703160f1e03a8128831742bc066c2cd055a162c047801102aa0ecc25186bd078e1024332820703d603340c543c7859a0ab42c5808f002205541d9844309461af49668eed08b6383470243b39d52128c16686bd1ee6023c88c90f91c0a128c16686bd0de61bdc0aa808f0022117c37c83b300ce145c96d8e1f073d0ece0478ea909460b3435e8f73223234c418382110ab50ec6334867908110e4668181b117250a061409266852703ac24b8146843723c41e38fbb1b55071e00c82bd05ca3c24116832d0f021f0c236831b0dba1c743478f63048624940e681d31e6d06d610d818e806b023c2dd81c7036a00d4167816708160a4c1e58d0084c3006401482e512d211444ce41bf837e25b20e3c019036a0ecc1d88261038d) (ReplayFast.packedGroup 6 0x76e00a8340819b0054066409f802a027a0ecc0151971074e00a825a82cb00540b241cf802a095a0e6c0150641071e00a83ac8247005409141bf802a0bca0dbc015076d06ce00a82de8363005430441af802a1472038c01500e106b600a8bae8357005436941a9802a46d20d3c0150b8d068e00a9256834300540fc4199802a3cca0c6c01525ed062e00a81fc8313005486d4183802a229a0c0c015197d05f600a81f282eb005418f4173802a1bfa0b5c0150e0505a600a8700828b00540a24163802a07d20b0c015181d055600a8c2482a30054576413b802a368209bc015194504d600a8d52824b00546ce411d802a350a08dc0151761041600a8dc6820700546d140ff802a374207ec0151b09006e00a801b212103ee69481b1178903d6160856d01e728a4016896281e300040168a348043005401040e1802a441a06bc0151ef9033e1b388c88187005464f40b9802a2cb205bc0151aad026600a8ce8812b00546624047802a011c06180950b6607d404c91750bce02dc18d858901e5026600a8047012a07d4061809922ea02de97e81b48133005404a81f5008e02642d98589033a0812051d17b0519026600a81f50aaa4fba04ac047013202549f74099802a06ac11e4047802a07f4023823c811f00044bb407f802a3732036c015081d00d600a80352209014600a8f22806b005426581b7037a2da2017d371003900a600a86fc804f0054127852e804b00540d5401d802a011a00dc01b1a6607245c3401b836206ca00cc027002b3bf400d807f005e023c1728025002a0da400e830b0052006401a81be8033009404782e5002a0da40e080188053023c172801506d2009400c81c1003a00a400c8885232900a600e830b003600a404782e5002a0da4012807f005e00640a88969133a0af48ca868d0f021f0c427898d006b17b413186f708c603e40468baa803b0c1c04782e5002a0da4012807f003a006401a827f0382014404782e5005200541b48025014500d600d8127011e0b9400a8369004a01fc00c81c100a200d403680990032070401482e5014708f400580a312da13d4229841a8147109c00c82e50d1e123483d839d12dd01b600e802f03be02dc0b381f0806b006c00a808f05ca0da40288127005e12f40128019038201fc092806d014602e407c931723c600d42a240b9804a007407e8190814700740ef80a3016f2eac59580b91a9d028e047802f097a0094008814f262e157401a862e80db175c04e836507e614d420883e10f4a1f1495a92d713490146014838112d100d62ae91de802b01fc017808f0022014401a9175124a409c9f79163001e005470d814f089500d604786dd005e0c2c492902727de17042a0820f069a06e401a405180fe026402885bd0615014603f8099044e00a404786dd004a007401782e5060e45d418d8925204e4fbc25e820f08f2458c0868573056a08f41f583f1030a034426084c300a2028c19687850f9a01b47d492bb224501b60128019005226644cd8655038d01460148025000200b416092c10612476c514401b80fe00bc5b08c5d00da006c61d8051192214e43b3875d262901b603f8b61003a2c7c05c8c6d03be01fc77e802f011e0c2c9b9827d0b7605ec37b857f02ee1aec233806d26ea056203fc0cf016e01fc012801d0032023c9b883070d06112406b82f501c216a4321853f06e9038604780250d06125c05b807f003200a417a83250ae9035e047937f019f02dc03f802f26e2079406782cf0c9e31fa067c0b700fe182a05bd37103d501fe03f9371004a023c05b83070d0502de3ec807f005e023c05b9121124902de00e8efd019e125c08687d900fe4dc40f2802f016e01d4093923b097209ec17140b7811e0b941b4801d092e043415a8025005204bc18680b712da0c8c4cc40b7811e0b941b4801900520c3405b8969133a45dc29240b7803a043415a848d0c96006404791210d1e047407086ab016e4e32067d37103ca009400e80ce80ff4dc40f28025003a01fc067c0f901fa065203fc07f019e006460f8105060a1f649b88efd004a023c172824b060e0b3c286851b025e04d4876836908ca0f241238159247a264a03fc0cf00324dc40f28657005e197c13a820300fe2f42067c01926e2079432b802f0cbe080c5fa807f824e108200ec07f003a03dc1e3807f1c0a007600c801d019e49a407880d7019e01fc0f28d4f005e345416782011b4903c600c801d019e49a403f80d703ca00bc0788ca119560b3c97d40f180fe035c0f2801904d2305c0178c0d003a033c93482cf0402309a06bd37100fd007603f80cf005e023c0f5817920fe007403f81eb011e41fc0bc85d101ae0604017801904da03ec07a80f1035234ba07ac08f00fe41fc0bc81eb0ba23bf40678019182e03d42b540fb803201fc0f5808f20fe05e42e880d704da095477e8c2b1b2a03d618582d503cd03c600c807f03d6023c83f81790ba2035c13682550b72142c2848efd005e00440d48611181a343c18582d505024b44275800a80ff01fc0178b8701e205e45cc81ff02d22dd2078c07f019e2eac00c8b6d04d22d2407b8b6081af00bc69a8e01035235e2018c03100ea0f12067c101005e060c0b98198813300bc0d180d680ff00bc041809900a201fc0fb8183019d03861a78018819f01fc00c80cf027649a2067c0990052)) (q (ReplayFast.packedGroup 6 0x39c216859a80973bf402580d103aa1254057830f1dfa045404787d10f0e1f1476380af000203440ea822f0102039c067832b0382394c04889a722f612840749174822b3bf43e28ec701a207541bc80471ca613d2068cefd01a2056402581391c223b3c77e80af045a03440ac804b06520cac57b80911dfa02bc15a804b01a2056470887c70aee0454116809d25c604b40478081023504b60a6828a822b3bf402580d102b2131405780010c020204073886310be045427a83131c221f143e387c91d8e1e7c3cc8ec11d861a5425686cd0d9e269438785d70bc23d2c0478349205e10541e6864b0b6214c48148fff096e4a6422a40d18096034427a813f025a057404791130f8a3b1c05780011d86081c4d2415d815e0c4c220808101ce0dac2158e270926175c23484810f8a1a2c8f6413f8fa211a2096c08101ce02bc05480a7013a034427a8313045a012c3c3874306560ad409f812d011d04fe77e80af0096033c211924100b2125c075810c825b0204073809d015e46f402c841d24810346220804b0102039c023811506d610ac249809d083a11a43e884810e86034208ad409008d03462c980af24c20342040c0af000202041ec83ed02290206096804b014a020209cc30f015d04b693d83ff237e02bc000812d085e011c15189a6825b0ffc77e81d5015e00040528899134a1ea441887a50fea080c2d88515027e269a057cefd015e0b0208dc7e901cd02be099811b015e039a08dcefd12da022c08d842d0baa056444f86c3011d046e77e896d0116075420f811b09324264214836b096e2d6497f83f682373bf44b6808b1dfa023c75e8b6102b221cc85140af9dfa25b475e815909a24e0c0ea86c3011e011c057850314b1039e77e8987000228e2025cefd02dd011e047804b0002039c18d811b008e04b436c8fd100da177c2eb85ef22de192c4c191f7131904b60238d7f1dfa046c02580e70002023c184868f05763c1440a87870a020912023c11b0096000402393051335046e02580e7011e444c044c7d100f71e1c147404d809a1f22025cefd0ae2011c047831b260a04bc100804b1f86014c96082c100f610ec0448731018b3bf4078896481133bf418d871b0d3e1a7423f93051f860b0402980d70dba0fd425b85ad0b1a081420681b72052192c91583c280f73bf47e182c100a615b404e85d70462186c3ff87cd0e82444c062808b12d1012e0cc831b0f7a17047e885530bbd011e0239305009501363e1823480970c6c02590271c463bf418d8699149611f48ba847923f201b406b807b0332022405593f50ae60134302916281133bf404785ef07d60c24960856d046233c46eb8ded1ad20a940c28db48097023c073848f1dfa000411680d722ea01ec18d81890dba0c3c14e86550ca60dfc4c6804b0111011e77e84e7008e023c245802d0636035c0cc8e2322ea175c2d5855f013a096408d928d00a643743e287cb0f4a1fec3448f9d0c3625944b685690be6128c166869909020fe494f86750259046e0e580e6808f45d418d81890332035c9f785ef0af615cc813814922c614a40ab804681d34d0429040e79daa023c9828001061e035c0cb831b133245d4889822d013a1f143b58af8817f049c9918520811f04e405f80e9011e08da05fc15d01d1023e77e8139011e109c074823901ce00044bf830f12320c0434c811b12fa132495a8f170f8a02fc177876b06fe0bf42ec413981d2039c000930512fd046e074800101ce3f0c4bf40e78272046c8a980e6827304e4074800112f2176c11781eb03ef3d94761413981d2057408d859b085a04e410441eb81d200044be411b8266039e77e80e9000205744bc820f0602023c0fb934d056e1324262809112fa039c4ba4117a6e2023408d40f388f612ec56781eb15e503a677e8211146203cc27389631156045c1098a2f0d8e02844f3813326464cc47d092c901d20c34290820a822f03cc7b58efd042a289c1808a2f0ca6084451886c709ca258c18a8ef5068a0c9c08b882c842b3bf410980f31f9a28bc1088a3112c6022c1518209085a0afc51542139ed603ca108d30501e5057677e800102ba25f4107830104220dfc95e92ab12fd084677e820f06024af477e8001041e0c04108875512e90846047815d000225f4899897e82bb3bf41078001011e212418085c5098e25d44378efd00020dfc95e897f06261214708822d02b9072e11681ca841f0004107830f01ae065c18d808f22ea08b404e82450efa1e143b587cd044648e42eb8fd112f9083e000808f113a25fa047cefd011e28a2105c241041106e677e81b884133bf418e42079dfa0004383820700163c1c1bf82b703ed081e77e869506220004783837f056e081c8a38986840f3bf43f48301083a08b48504203845e205a100cefd05f225ba079cefd01e5014e77e805283ff2c4408641bb837605520fec1fd012906ee13a80fe817f3bf405f82eb037507f6138826f1859025666a809504e6301a0eecefd03b907e60a6866283ef08e418985db06562e943c284a71e2107d628884fa82a30f940a841f3858e0ab20a4d3ef0636052406b41f19b4e36c41e588f083d7049c1fb41e7875e44920f2ce410289030e1cd833c816b030c05a40578522015c0754015802a02520efc6bb0d821a6c230410389c6141c105409b8b3a040a00ac0150135) (ReplayFast.packedGroup 6 0x1b5c0b94019819a012a009c0190026054401d81ac803737b41c18dde80334dc408b8019003a03ec00e81b90c56006a00ec1b900261b5c00e862b02d1007636b802f0032004c038816b0a9a00742dd80430cfa0d8a00ec17b00a205e408b801d0262023c0e4825c80e30064017817916661b5c0bd912f00e2026a017c1b90032004c05686d726e205a4315802f020902b69b880e681370074098808f015a2c32028c1231bd100be36b858d0026070c01d401980321064047401980320f74203841d0fd20612013c41d02b100667c981b8802700bc26e8027209e004c1ff93710832023c00e8018805f1374013904f00260ffc9b88419011e00741ff81ad066a42f40d6857b0161009e04d802f0dea4dc40708051225e04bc16c81b9039e03e4013409b816a004c017937101c244bc2d2408d882e023a009c08d26e2004a00ec17b0965004e04d9201003a136c26e84c3005a05bc0dc80e5019a023c0fd804700960bfc009868d01760b0c18a91ef20a233f4069864b053e413c5dd40e589b6480404d802d003a089c0dc81d1030a140c03682fe81374804113801d09b6137426184b7121a05647d984850f8e1f2c3cf87fb013604b407281d1042a133a072c01d096e130c26d920102b2137448684851f661f1c3cf87cb0ff6026c09680e5011d026e0ac82270c023ee483a85d7075e07ac13391a6803b4dc41198b9926e2007412c8bc4803b4dc400e81770002045c173821326e2076411b809a82632edc5828bbd074a094205fc0bf0002080405f8153041204c49c182068263057470c813102a644740ae836b027e126c111815f270e110426c84ff0901057e0ae8595027d05760ae81310422054c8ee820882bb054c1048231011e109409f80bf0e76022c0648059059a0cc20a9c13f0262084405f8249040e0004203808b014a47043d387ad0f3e1d0c9a8834702a638ac10241539d36152209fc0bf000204fc0ae813102a6002c12482070422012c3468fa1061a0bc20a9c131042202fc000860102a604fc0ae804b0a06081c20f808b03c2023c24c815e83c3107c9a5908e827f00b405f4131817e4c140008200817f04c405f8f09042102fe0f08131017e266c2398ebd09f2491464240bf817e081c4ee813e80674c8c12f8cc30066148205fc13f062204c411184690fa21e1c44e822d00960cac15b8213025604a492180be83c304c410481e1040e07f4649821083fb3b54025813f03c2081c104841324aa177498190cb0ef907860fe81e113360824108813f047204c47298831106a4b2439f8787013a0a3c025841f068507f60f0899b041204c40238429271507860fe82111e1204c609882110266266c0f081fda5ca08220f0c133133604fc0988211113a012c4ee8207045a0c440f087c50f8e1f44763879f0aee1e1c760832b095a0ad415b87e90426023c3aa8993248a0a2c707808d029907860998469133504c60988133133504c609f822d027e04c44d092bd009622141224131827e011c1878919084e012c098820724aa17741ed83e30c360cac2b482b5056e39ec03582130c9619dc71c92b1132504c609f830f1232012c34c8427008e12847328fb5132604c411d8fb3090a131410987c7058e15dc7398565050a4a520ddc4a326221afa0d7cb1d17b631aa04ac09503fa06ea066c0cd04e209a41c386710022164418b8639035e0acc21940cd84e203341c38671017619bc0f087d9095244840c6427184d20e1c338827126e200740bc81770ab20ce2138c0b50ba20062134c3870ce200442df84a484cf0274267415782ae062a131c4a1011d098629e8579008b1184283804484bf0b1c710425d966237720e1cac303860b6a051ce31011d019e03380a284b713147fa42598c5606e2059c0b30002080a12bc3a7011d06160c280011305095603b816284a710d40eb422180220b1c11041f58afa1022012c13d028207d401242518706023a127c18b23aa05f2123c447090109061b5808e847f3b5402542378576012a11ac5690ada465c04740bd870a36ba031c6990be217cc230806281634f0411a80b1017a2f9a11ac5f517e5086e4c58001031103a626980e883e3086c0f841b180ce08f40d840f19dfa03c20a5cefd029508be77e852c81eb3bf407a422b9dfa0b820e0cefd0381054e77e815284473bf428742159dfa1dfa109cefd06fd084677e83d4841f3bf419f420b9dfa0b2a043cefd010d082677e8400840f3bf420242059dfa0c62101cefd065d07ee77e880283ef3bf442241eb9dfa25920eacefd1465072e77e8a3683133bf451e41859dfa28d20c0cefd148d05be77e8a3e82bb3bf452641599dfa25a209fcefd12dd04e677e8970825b3bf44b5411b9dfa27b208acefd11ad03a63639167203d03360fd801104521644252823d0199039e0ed818081cb0d24817864b005216c4114808d07a1033e77e83ce815f3bf44b8802d149d02461d2808e81030b140ef404b80960204099809081033bf404080e70096039421481d5009602bc00080470266033c4d340e5a4f6012a068c06b011d033e7298efd0102039c02580d109b613f4977808f093a02bc000809103aa269c189822f019e20b441a85770f0e13cc1bf80e902b2468c8aa80e50a424b22074d05119fa09b445040d19dfa02bc000809103aa269c2ed822f03ee106a048c04b0102))) (q (q (ReplayFast.packedGroup 6 0x2404981be823312dc25f816a822f050c09e852b0021014e029808e8037109400d411580020562089d3710535042e000821280fb01f400540e381c6042a028c0af00a2023a00cd32d253a0062081c03700820fba07ac41d022241ec3258463017d01e6005807901e903ee068936081eb028412080ae81e308f4005402d811e3cac056400b801608fc005802d0636035c8ba8e23032e02742eb822d061e481414740eb8c8e092a074c4d3206d02f605e809081cf088408140e58dc20ef2070c48504b5036e263840281b3004c112402580260092067c0d924dd030600980c0818b004c20640bb802608a205ac37906b502ce1bc836081630de41ae408f8752023a057c3a1011d02b61d1808e814b0d5c04740a18856023a04dc397011d02361cc808e81170e3c0474087871a023a03ec593011d01e62c7808e80ef160c047406b86aa023a034c359011d01761ca808e80af01a4047405586de023a029c36d011d011e24f808e80630bbc08b402d800204b200dc01b166500ae2ca808e800300ac016800108e6011a000c02b005a127409984d500620f649648c490002022c0298ebd0302015c02a87a680af101c74980bf014a0174906808f06ca10bc3d88ac3009612043298c4717850156203808b075e1e7c90883d3068e16c41a4808f085e3202029c06300663c64376402d805a00c4000805305460bfa029c3ed0062029401583d90002077426a808b21561e9c3cf9211068e011c250859323a245d497980d6805700ac000805300564c14005403180560004018808f00aa072c02b842924f5015e01580550a45006600c80be80ab00c404787e901e200c4239808e806300ac018805500ae002c124821a80af0de4023405580620de40008047015d00c61bc802b00021c1c005806b01e200b4018848f090e012c0b780cd0eaa02fc050822a806300ac383800b0002033c03c802d06f200c406682290dae012c02b81b100c20534115927502de125c73b8055077603aa02bc23d0002033c045822f019a012c36b8229050e00b403b822b24ea05bc220849721ea137473b8219076206cc2ba835f22be0eec2be8563034204c4027805680ef08f4161814d044a0ba40fa819480631c1c015800b000201e418a802d06f202fc3638f75014220b405d85771d5600c403e8077009501f60008315005a00ac383800b047a0b0c0a687cf032a05bc2b4811e80ef1d549a4910d02dd00c626b802b001600040678031047a0534033819b02f900c68bd80310252040407b823d029a019c03b807c80f30c5400985a3017d01ae000802b0e0e002c124808b06f204cc9648c491d7a075427c89aa80c71b1436380bf00261602019c407238100ae015803300b73dac05f403380564c1402d82310056139c3008133259200cc19d405b80b6012c01584e71daa08c409992c9006704843718001022a082c0198f2d0311016e329805b2456023a02dc6530d461b8c015860100d6016c796806280b712647e28e19096a016a031c0010406018a035d3050055018e05f821b0b6a1a54074402b80c6180401587ff0e820f749e7402b8056175c9f78062805718041ee8063008e00ac025802d0002180403c8569011a021c0d4802909ba05bc93a811b094201ac9a0867b06c6411a043c6010226021a046c5b1010f08c430c40798462186a031c02b00961a3c0168601000202bc72985db105e20c43e187fb00c6023c04680f5091e185c35385b102260196325802880c7000426a80af1ca620c43fd882f0f8620b42bb879f0056012c18a85db0c02128403580630f9e4a541ee808701a608c430d84892446113a031c00109aa02bc025802d04560ae41768cb5017e05bc36b84dd1cee0f7404581c68057000403180af1ca620c43fd873f105a3aac2bb85db00ca023403c91850002023c300802b058a1d5404390510cb633f2015c001011e00b4115802b05ee02fc36b850502de44647bd81b71cd101e6000808f015e00b4300874900f2004c88c814d010e14141154079800202fc15880a1029a046a032c595093e000405785db0c0208c41ee93831fc63dfc06280bf00b23ab49788347003a41040698f7b03da021c06d822a80c7011c24f86990002033c8ba806d0636066406b8eeb0dba1c741a98063253e1202031c595093e0b14031814d25e601940c840718bf2079202dce5f0b0e3ed201cc0b30015007682787490926014400e803902ee043201cc051209e1d2400e8493021a014409e80430a9e466c8278749221e0074935807100b601e40d481a10cd23dec01c85ab0b0e026a01cc0510086153c8cd904f0e92443c00e807102fe06a401c409ba4ca0ec203cd0eb02ce49ac0bf80711ef604f48bc93c71e0e124c00f8079230639dc1df836d18aa157401c405b80a2010c82787490a9e443c00e926b027a004c8b69181020e09ec02d801e80e349ac334813d002614ec0f181ef0de21034258836d00e226e4083889702ce401c2b34071a4d619a409e8013081a0db4783853b0962075c0f781e300e2305c05b8d091732046404d81671a9e0994109409b8326337c98b82170aba35da038d26b0cd204f4009840d09260db411480710462002a038c69f09010076021854f221e16a400e4051806e01440358fdc80a300a4035882a8077503c68c402f82ca0e440de81a51701004e9b88012803b) (ReplayFast.packedGroup 6 0x4c416882f0aee1f0c67e905116ba00d632580d30bca00fa012c22d0266044c06a402189ce008402580c1017e11dc0128035029a00fc17587e6806b009427380210096030405f8477056e00d2012c4e70042012c06080bf004a0bac488402589ce008402580c1017e11dc078803f09ce008402580c1017e11dc08d802503360674163803d032a00360068036807b046c0334025823600fc27380210096030405f847702c6010c05d84e70042012c06080bf08ee046c0b180b303e500860448468801f037401291750332035c18d93ef029201b4812819b007a02ac621800f012600848b140dd80da03c2012c11b004a03c206ac0f118d901e677f80188063004c01880be804300840ab4045808e01e201ac14d007d00be009802f006a094c75b4037806e0112038c60100e1002e30090b080030004005406380c6002a00cc0190015033e3008392819b180421b40398c0200e2060c0cd001502ee130800a817318041ee40b58182002a059c3ab00150296143800a814302ec005409b8c02037a04cc601223902563008e5e811b18040d340878c0213ca02fd0110015017630091c8809f18048e140498c024732021c533001500f62f7800a807715f400540378af2002a011c6010bed0086294800a80231624005400d8b0a002a002c5dd02a5000e0018037010e023400e83310586042c002804101f216a405992c3019e0f5a002c08d07dd000e01b809b011a00740018023047a0014008400781da117408581bb03450016003800507fe4b5c3e88787044e0912003c005000e026c046800d00230124025400d861e002c113809b011a0174122868f05761df43c0919d0ee21f0c09f800d032204340ad82ab048616a414c81a302150036039808700ba0b0c085884f02a21104035843709024fbc2f8844a800f002c046805d001a043c9b082b5000e012a006c08d061e002c043891900960b34083926f0259001e8ce8f09027d0016043808d00ba0014087811502b2023415a82cd0586012c085868f1d22050c05291810252148421b4005822a001415a80f9059a0b0c025810b0d1e3a4407a8142800b0d1c08680d301c2050c220845d01da042c126803b183d000e00291ab22a200dc00180a1011a021c02e801d004200340038480801b2b34569826f2682042a003c0072682042c075818c800b151c01b80030142021c002803d0b9a0294220805d07fe3c1c240801102161a2c225800c807b167c976400d8016151c2e683c1221e1b5c025816502e6192c0888115233a04fa002c037011a026c00180a1000a007402e83e7001a06447f78547010e02a4632803d0086115c22c80950586042a021c4411cb613040d586f11dd203e48eb805e807b151c28f80111e0e1732006c547003a05b4006845708b203ba006c4412211001601b80a50006026c046801d000a063c8768093001a0eec8fa4005806e000c0508547011a00740be827f049e013c36b8e76800700dc04684370c56000c8a88441006e023421b862b0006026c02e801d000a00f40da81da807b007401b805d011a026c21b862b000643b4002c27f26b20352001c003000a00f404c4037806e02c401e803700860e4c05a8529024500de01b8043003a110424b80b9000600f41c981cd047a0356867818e806f037400e803701ee040406a80ef983e0a7c08540dd803a02e401e80ef039a00dc06e823d0316225c0c785471abe02d424b91f881df010c1c940dd808202e68808043004608f41c940b388ea21d496d4023803a008a02fc0ef07ae042a021c01d0172008c02180b300160ffc1a385b10a8e09dc05a80411ef639d4025864b0462017a05cc0b30016010c1ff8347044e02e42d8854704ee02d40208f7b1cea012c325805e81ab152c13b40cb8bb604e205cc4af008502ce8b780438086002c11e80430016092400e80230a5209dc0018005007a00dc04cc0ab04fd010e081804280bf15b47f98288808709dc2a580b1092213647748547017e007499285b5030603b408540238316058c01e90e8803b053400e80bf0216010c2a7904f04ee034401184d900be05dc166804b0caa026493580f9035e43b439740998a9e010c13b80d1016616a4084919b0a9e010c13b80230166053402f82cd003a067c82784d9262e021c27b405f80460a842a7804304ee02cc02f85a901321aec0254099829a007405f810b0caa1a8c2a78043016609dc02f85a902ca36fa02fc0d10219008e2a7804304ee0344011804b0056012616686bb0b520ce2011c0d5029a153c021827701a2413c224801d017e042c05986a30caa04ac17582bd0276059c07c80ff02aa02e404c82830046012407e805f01961cd43a280dc827704ec2d4810c8257053400e80bf021648f408a40d5829a153c021827701a2007405f810b0166043c0849361056a16a4025865501fe0bac784812b022a04e418680d48117028400540278d7e022c24040018002101c124815280030004013414b8002052a0b2c0010381057e000821482bb000410740df8002037a0acc00103ed037600080dc82a700040f54151800226320a7c0011329050e000890c8273000409c413f8002267209ec00110ad04c60008852825b0e4c023802b04ae16a435f401b80360242091c23d029e062a090c247003d014e06880528167098c24b80b2823f0924005411b802e)) (q (ReplayFast.packedGroup 6 0xec17880b502a5003638380bb017e00349a5929d10621fec0088042801b02fc9dc81148007023c00182568017045401284c700d5002605f8e9f0095001e0008115009600942698d070f961fec000801100860fb405d40018002016c007800100621b8c003800b029a003400482c3093a04cc9a0814701c604a4037801f014e00e464440098a22005c00481410a3e024c0178144801b001c00a85190a3e003200ac0330dc6001c018807d007e00d42eb80430fee01ec0058001002a006420485571bf100660a68033001e144c03c808301d2192c04b809300ea4b2200aceab0f3e01ec03e8037029a0b0c019800f0ad202d40258389002a144c03c8083010a03a200ac4d30066102407385610c96064401e86e701a20d24363814e801700cc371800f000200c401a810b05d601fc005804b059a006417586e3013e02dc02e801480330b34027810b01fe006402e81c48033047409a81d304da09ac0018161026e4594140400b8dc61a8c32a804901fd001e98280018016009400084830946098c278804b00460132000c019005600c4000804b004e0b3400e810d000e006c00e802b008a042c000804b059a00c40a68027021a001c00591130f961fec3e887870916006401280350ad2026401085b100a6015402c804104aa062a02cd1130f921f14012817119e2122c01284e100b2049c245802509c20aa41538b33043e2fb4564904480b32cbc5788dd306fa4d8a02ac30d02e9014e01a832b1a9205c410e8ce4808b0004025802b004e00c4166801d021a001c00591130fa21e1c2458019004a00d40228569013216c415b832b061a04bc0ff81f0808b00ac000804b059a006400e800b004a2ccc0138031021a001c15b80bc803b002c01580010096009c88987d10e861e1c1668019004a00d402c80f7018e0324051809d010604bc99c830d214200740858265185205e4609401d822e00c40a681ed03f20a5c33b84df05b2051457d85a103bd000615d800b004a0064018803501120c3402285690046014c068808f012211fc1208055003a017c00090c5025d017e38d80390135011696b87cb0ff61f243e1848d0132008435686a90b62175c345868d0c961c6c014808c803300640054041829a4d04049818a8057002c0128c8b003302e413180b3048200c400180d104ae0c3c01580708017011400584a3061e02840398035059a009c05c804100c203dc051801902f230a4077810b0ce202fc02f818500ce19dc26f80f301ca020200cc0351a922b6c00c82b7219e17ac08540a3830e35a2020c00b004e02e416680a10eee00c4003872d02a2446462b80bf02160adc1758124800f0b34020801d2056001c0584027859a128c01580d10eee00c4051808f012211fc23d85a9004d028e05980030482028a022c00b0142322c05c80fa8017012c00780a505760c3c0228dd7027e4fbc0059174814b012c15d8045063604fa038c0a5009500060388000800b001400040bb81960002005c00b000102e60678000816b08d400040b3819a0002055c1e7000100e601c80008037006c00040a592320002050c0b90001026e106800081330ed4000409587be0002046c09b0001022e7ce8000811346dc00040879f96000203ec099000101ee04a800080f30234000406f810e0002036c4e9000101ae7c4800080cb45ac00040639f56000202ec05d0001013e027800080930124000405f9e5a0002022d19d0001010e7f18000807f44dc000403d9f6e000201dcf67000100de2388000806b08e400040338b6a0002017ce67000100962138000804715b400040218c360002008c2310001003e20f8000801b008c000c00d001e04e400082a302a5000600080110116003408f811522261f243e187c70aee1f14763848b001e04e4012804b1dea02fc00980030042050c0a5902f006a0e2a010c4971e0e313c938803e800300340004011801e003409c801102a6057c2f190130f8a008408a815d23760304246804a80430034007813900661ea44188063269644a2008c02100220096006811f022a444c3e28ec7001e04e4060802e8023003408f81150042122c263800f02720564025868d004a02fc00980a1014a0c5476480f10bae030c2b48011007641e420482b50572036401f402582721db408a4021823e003408a800f0272090402f802509e21f147638021005f3bd405f40258482003408f811502b21234242804b0286011403583c08043098c03e805080334dc4017400d80321064006822d1ad200c40784019801a00840128019080e0614120826300fa0344047401984c601f40108025001a00640c28241006e041402880bf05de03c201bc00d045a35a200cc021001e009409f831300310036010800f004a04fc18983ff001a022c0c280198bc60bc42378078801b00840078025027e006402580c1017e0c4c116800d006e0caa006c0250032012c06080bf0042003c09f83130d8e21340f484a300e60ad401e803f014a00340ef403d804a008406080bf001e4aac09f403791ba1df200cc0250042003c09f8313045a1a34247801902a200dc7f480bf1e0e137401f80b5057a486a01bc07b1069006601b8021001e009409f831300de02fc0098349099a0ffc09e81311166006425686cd007a33f43cd87b50f1e485201ec0a100c900de010800f004a04fc189806f017e) (ReplayFast.packedGroup 4 0x2002409c8f090266002409c8115004a00340058003017e001c34c8005001e3ecc1578142800b002c0a98115000a31a2007c03302a604543e3879f01b60d1c3e587fb000e011c00780b3015d003e2b48005010d000e0068115004a131c0098011009612343478d070f921f0c007864b0d4e01b4001400f822a00340078011009600942638d070f921f0c00481390da2004c005816b09ba050c7cd810b012e1794069838b04c60344059802c802300247e18138801f002c0a985b100c5000e2b480028017002c00491750271002e0068115001204e40ac800b002202a405385d707d6003c13180150d32367c090844500ae12ac03480ac802b0094263804b000e341c05f87cb00a21fec2b48020801f131c3f8848b0f9602543fd80bf011609e4025400b801204e4008800d022a002c05c83f5097636e4263804b000e1a3c03280bf00da16c432581188017002409c800d022a0564007801320ae002a007c009027202fc7278006801b045423487c50f4a11fc00481390156054c18d8eeb07e604ba005c00b0007098c068800280170094263804b1a0e1f243e18007017e1a3c246856900ee4b9c35381650c96042c86480c500510026005934b001a1b8c008800f02660022007c00f0d1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30041 : (runProg 6 (evenMask 217) (s30041,get4 s30041 0) p30041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h38 h64 h72 h76 h78 h79 h84 h87 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R u107 (R u79 (R u76 Z545 76) 79) 107)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s30041 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1150 23),Z5633,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u38 Z2050 38),Z7191,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2840,(R (R Z7851 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z244 u77 77),Z4360,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1341,Z5844,Z1341,Z1341⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u111 111),(R Z7377 u16 16),(R (R u107 (R Z2241 u75 75) 107) u111 111),(R (R u107 (R Z2241 u75 75) 107) u111 111)⟩,Z2994⟩,⟨⟨(R u76 Z608 76),Z4692,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u93 Z1549 93),(R Z6715 u16 16),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),Z7571,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u84 Z1031 84),(R Z5172 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,Z6965,Z1849,Z1849⟩,⟨(R u84 Z2663 84),(R (R Z7696 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3616⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u23 Z1169 23),Z5651,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2066,Z7257,Z2066,Z2066⟩,Z2869⟩,⟨⟨(R u23 (R u8 Z306 8) 23),Z4460,(R u23 (R u8 Z306 8) 23),(R u23 (R u8 Z306 8) 23)⟩,⟨(R u27 Z1362 27),Z5862,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z7422 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R Z695 u16 16),Z4713,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1630,(R (R Z6817 u64 64) u128 128),Z1630,Z1630⟩,⟨(R u113 Z2518 113),Z7614,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3319⟩,⟨⟨Z1095,(R Z5188 u78 78),Z1095,Z1095⟩,⟨Z1884,Z6992,Z1884,Z1884⟩,⟨(R u113 Z2712 113),Z7739,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4138 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5775,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4571,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u84 Z1450 84),Z6074,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7457,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5093 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6900 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7642 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3397⟩,⟨⟨Z1111,Z5471,Z1111,Z1111⟩,⟨(R u38 Z1949 38),Z7024,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2764,(R (R Z7775 u64 64) u128 128),Z2764,Z2764⟩,Z3735⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4178 u78 78),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1317,Z5798,Z1317,Z1317⟩,⟨Z2203,(R Z7333 u16 16),Z2203,Z2203⟩,Z2971⟩,⟨⟨(R Z485 u12 12),Z4604,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 (R Z1517 u77 77) 93),Z6510,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7517,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z972 84),(R Z5126 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1781,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2614 113),(R (R Z7672 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩,⟨⟨Z1133,Z5506,Z1133,Z1133⟩,⟨Z2021,(R (R Z7094 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u23 Z2805 23),(R (R Z7826 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1154 23),Z5639,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2054,Z7215,Z2054,Z2054⟩,Z2846⟩,⟨⟨(R u8 Z261 8),Z4432,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1345,Z5849,Z1345,Z1345⟩,⟨(R u43 Z2245 43),(R Z7385 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2998⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4696,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1563,(R Z6732 u16 16),Z1563,Z1563⟩,⟨(R u113 Z2506 113),(R (R Z7577 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z1035 84),(R Z5176 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1859,Z6971,Z1859,Z1859⟩,⟨(R u84 Z2667 84),Z7713,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1203 23),Z5756,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2080,(R (R Z7282 u64 64) u128 128),Z2080,Z2080⟩,Z2878⟩,⟨⟨(R u79 Z344 79),Z4553,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u27 Z1369 27),Z5866,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2301 45),Z7430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),Z4718,(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z772 u75 75) u77 77) 79) u111 111)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6842,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7622 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3325⟩,⟨⟨Z1099,(R Z5192 u78 78),Z1099,Z1099⟩,⟨Z1888,Z6997,Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z7749,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4154 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),Z5779,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2155,(R Z7318 u16 16),Z2155,Z2155⟩,Z2942⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4578,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6145,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u45 Z2332 45),(R (R Z7473 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R Z906 u20 20),(R Z5098 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u38 Z1742 38),(R (R Z6916 u64 64) u128 128),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2555 113),Z7646,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩,⟨⟨Z1115,Z5492,Z1115,Z1115⟩,⟨(R u38 Z1959 38),Z7032,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2775,(R (R Z7790 u64 64) u128 128),Z2775,Z2775⟩,Z3760⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4184 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1321,Z5808,Z1321,Z1321⟩,⟨(R u43 Z2212 43),(R Z7339 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨(R u76 Z499 76),Z4656,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1531,Z6586,Z1531,Z1531⟩,⟨(R Z2456 u64 64),(R (R Z7538 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z1018 84),(R Z5152 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u43 Z1792 43),Z6940,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,(R (R Z7677 u64 64) u128 128),Z2628,Z2628⟩,Z3524⟩,⟨⟨Z1137,Z5610,Z1137,Z1137⟩,⟨Z2029,(R (R Z7127 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2816,Z7833,Z2816,Z2816⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1158 23),Z5643,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u8 Z2058 8),Z7230,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2853⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4449,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1351,Z5854,Z1351,Z1351⟩,⟨(R u107 Z2269 107),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u45 Z625 45),Z4704,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1579 27),(R Z6764 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2510 113),Z7592,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3237⟩,⟨⟨(R u84 Z1039 84),(R Z5180 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1869,Z6975,Z1869,Z1869⟩,⟨(R u84 Z2672 84),Z7724,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5760,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R Z2096 u102 102),(R Z7294 u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u8 Z357 8),Z4562,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1385 27),Z5870,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2311 45),Z7442,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3080⟩,⟨⟨(R u79 (R u76 Z809 76) 79),Z4723,(R u79 (R u76 Z809 76) 79),(R u79 (R u76 Z809 76) 79)⟩,⟨Z1659,Z6870,Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z7628,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩,⟨⟨Z1103,Z5441,Z1103,Z1103⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7008 u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2734,Z7755,Z2734,Z2734⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4168 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,Z5783,Z1309,Z1309⟩,⟨Z2178,(R Z7322 u16 16),Z2178,Z2178⟩,Z2953⟩,⟨⟨(R (R Z455 u75 75) u77 77),Z4583,(R (R Z455 u75 75) u77 77),(R (R Z455 u75 75) u77 77)⟩,⟨(R u93 Z1494 93),Z6326,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R (R Z7485 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u84 Z923 84),(R Z5117 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u38 Z1749 38),(R Z6920 u16 16),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u49 Z2576 49),Z7652,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3454⟩,⟨⟨Z1125,Z5498,Z1125,Z1125⟩,⟨(R u38 Z1966 38),(R (R Z7052 u64 64) u128 128),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R Z2784 u102 102),(R (R Z7796 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4330,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1325,Z5812,Z1325,Z1325⟩,⟨(R u43 Z2224 43),(R Z7349 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2985⟩,⟨⟨(R Z510 u78 78),Z4672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1535,Z6605,Z1535,Z1535⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7556 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3189⟩,⟨⟨(R u84 Z1022 84),(R Z5156 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1827 107),Z6947,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2651 u20 20),Z7682,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3572⟩,⟨⟨Z1141,Z5614,Z1141,Z1141⟩,⟨Z2038,Z7160,Z2038,Z2038⟩,⟨Z2827,(R (R Z7839 u64 64) u128 128),Z2827,Z2827⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1163 23),Z5647,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),Z7239,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4455,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1355,Z5858,Z1355,Z1355⟩,⟨(R u107 Z2273 107),Z7411,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z688,Z4708,Z688,Z688⟩,⟨(R u93 Z1602 93),(R Z6774 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2514 113),Z7601,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z1067 u29 29),(R Z5184 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1876,(R (R Z6981 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4129 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1221 8),Z5771,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2100 u72 72),(R Z7303 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u8 Z365 8),Z4567,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1417 27),Z6046,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2316 109),Z7449,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1677 u128 128),(R Z6885 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),Z7634,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3359⟩,⟨⟨Z1107,Z5467,Z1107,Z1107⟩,⟨(R u109 Z1930 109),Z7018,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u38 Z2750 38),Z7764,(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R Z4172 u78 78),Z141,Z141⟩,⟨Z1313,Z5787,Z1313,Z1313⟩,⟨Z2199,(R Z7328 u16 16),Z2199,Z2199⟩,Z2962⟩,⟨⟨Z477,Z4587,Z477,Z477⟩,⟨(R u93 Z1503 93),Z6462,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),(R (R Z7500 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z934,(R Z5122 u78 78),Z934,Z934⟩,⟨Z1773,(R Z6926 u16 16),Z1773,Z1773⟩,⟨(R u113 Z2603 113),Z7663,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩,⟨⟨Z1129,Z5502,Z1129,Z1129⟩,⟨Z1996,(R Z7056 u16 16),Z1996,Z1996⟩,⟨Z2795,(R (R Z7814 u64 64) u128 128),Z2795,Z2795⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4349,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1336,Z5816,Z1336,Z1336⟩,⟨(R u107 Z2229 107),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2989⟩,⟨⟨(R u76 Z603 76),Z4688,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1539,Z6658,Z1539,Z1539⟩,⟨(R Z2483 u111 111),(R (R Z7566 u64 64) u128 128),(R Z2483 u111 111),(R Z2483 u111 111)⟩,Z3203⟩,⟨⟨(R u84 Z1027 84),(R Z5161 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1837,Z6960,Z1837,Z1837⟩,⟨Z2659,(R (R Z7687 u64 64) u128 128),Z2659,Z2659⟩,Z3602⟩,⟨⟨Z1145,Z5621,Z1145,Z1145⟩,⟨(R Z2046 u111 111),(R Z7175 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2836 u87 87),(R (R Z7845 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1151 23),Z5635,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u38 Z2051 38),Z7193,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2841,(R (R Z7852 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨Z1342,Z5845,Z1342,Z1342⟩,⟨Z2242,(R Z7379 u16 16),Z2242,Z2242⟩,Z2995⟩,⟨⟨(R u76 Z609 76),Z4693,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u93 Z1550 93),Z6719,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2496 49),Z7572,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3209⟩,⟨⟨(R u84 Z1032 84),(R Z5173 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1853,Z6967,Z1853,Z1853⟩,⟨(R u84 Z2664 84),Z7703,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1172 23),Z5652,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u8 Z2067 8),Z7263,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2870⟩,⟨⟨(R u8 Z307 8),Z4461,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u27 Z1363 27),Z5863,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7425,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3052⟩,⟨⟨Z696,Z4714,Z696,Z696⟩,⟨(R Z1646 u16 16),Z6820,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2519 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3321⟩,⟨⟨Z1096,(R Z5189 u78 78),Z1096,Z1096⟩,⟨Z1885,Z6994,Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1254,Z5776,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4572,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6078,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2329,Z7459,Z2329,Z2329⟩,(R Z3104 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5095 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6904,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7643,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3399⟩,⟨⟨Z1112,Z5472,Z1112,Z1112⟩,⟨(R u38 Z1953 38),Z7025,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2769,(R (R Z7781 u64 64) u128 128),Z2769,Z2769⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4179 u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1318,Z5802,Z1318,Z1318⟩,⟨Z2204,(R Z7334 u16 16),Z2204,Z2204⟩,Z2973⟩,⟨⟨(R u76 Z488 76),Z4612,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 (R Z1518 u77 77) 93),Z6518,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3158⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5148 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R Z1782 u102 102),Z6933,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2616 113),Z7673,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩,⟨⟨Z1134,Z5507,Z1134,Z1134⟩,⟨Z2022,Z7109,Z2022,Z2022⟩,⟨(R u23 Z2807 23),(R (R Z7829 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1155 23),Z5640,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2055,Z7223,Z2055,Z2055⟩,Z2847⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4444,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1346,Z5850,Z1346,Z1346⟩,⟨(R u43 Z2247 43),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2999⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z4698,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R Z1571 u78 78),Z6736,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),Z7583,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z1036 84),(R Z5177 u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1863,Z6972,Z1863,Z1863⟩,⟨(R u84 Z2669 84),(R (R Z7717 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5757,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨Z2081,(R (R Z7289 u64 64) u128 128),Z2081,Z2081⟩,Z2882⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4554,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u27 Z1381 27),Z5867,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2307 45),(R (R Z7433 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),Z4720,(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z773 u75 75) u77 77) 79) u111 111)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6847 u64 64) u128 128),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),Z7624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨Z1100,Z5433,Z1100,Z1100⟩,⟨Z1889,(R (R Z7000 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u113 Z2720 113),Z7750,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1304 u91 91),Z5780,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2175,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2175,Z2175⟩,Z2946⟩,⟨⟨(R u1 Z414 1),Z4580,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1457 84),Z6218,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2333 45),Z7475,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z907 u20 20),(R Z5099 u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u38 Z1743 38),(R Z6917 u16 16),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u113 Z2556 113),Z7647,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3447⟩,⟨⟨Z1122,Z5494,Z1122,Z1122⟩,⟨(R u38 Z1962 38),(R (R Z7033 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2778,Z7792,Z2778,Z2778⟩,Z3761⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4186 u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1322,Z5809,Z1322,Z1322⟩,⟨(R u43 Z2213 43),(R Z7341 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2979⟩,⟨⟨(R u76 Z500 76),Z4660,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1532,(R (R Z6597 u64 64) u128 128),Z1532,Z1532⟩,⟨(R Z2457 u16 16),(R (R Z7545 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u84 Z1019 84),(R Z5153 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1815 107),Z6942,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2636,Z7678,Z2636,Z2636⟩,Z3536⟩,⟨⟨Z1138,Z5611,Z1138,Z1138⟩,⟨Z2032,(R (R Z7144 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2818,Z7834,Z2818,Z2818⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1159 23),Z5644,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u8 Z2059 8),Z7232,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2856⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4451,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1352,Z5855,Z1352,Z1352⟩,⟨(R u107 Z2270 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u45 Z627 45),Z4705,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1581 23),(R Z6765 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2511 113),Z7593,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨(R u84 Z1040 84),(R Z5181 u78 78),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1870,Z6976,Z1870,Z1870⟩,⟨(R u84 Z2673 84),(R (R Z7726 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1215 8),Z5768,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z7295 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2889⟩,⟨⟨(R u8 Z359 8),Z4564,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1386 27),Z5871,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2312 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3092⟩,⟨⟨(R u79 (R u76 Z810 76) 79),Z4724,(R u79 (R u76 Z810 76) 79),(R u79 (R u76 Z810 76) 79)⟩,⟨Z1663,(R (R Z6873 u64 64) u128 128),Z1663,Z1663⟩,⟨(R u49 Z2528 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3351⟩,⟨⟨Z1104,Z5442,Z1104,Z1104⟩,⟨(R u45 (R u38 Z1899 38) 45),Z7012,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u38 Z2742 38),Z7757,(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4169 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,Z5784,Z1310,Z1310⟩,⟨Z2180,(R Z7323 u16 16),Z2180,Z2180⟩,Z2958⟩,⟨⟨Z459,Z4584,Z459,Z459⟩,⟨(R u93 Z1497 93),(R (R Z6346 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),(R (R Z7487 u64 64) u128 128),(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z924 84),(R Z5118 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1755,(R Z6921 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7654,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3455⟩,⟨⟨Z1126,Z5499,Z1126,Z1126⟩,⟨(R u38 Z1967 38),(R Z7053 u16 16),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R Z2785 u102 102),Z7797,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4331,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1326,Z5813,Z1326,Z1326⟩,⟨(R u43 Z2225 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2986⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4676,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1536,Z6606,Z1536,Z1536⟩,⟨Z2476,Z7559,Z2476,Z2476⟩,Z3191⟩,⟨⟨(R u84 Z1023 84),(R Z5158 u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1828 107),Z6954,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2652 u20 20),Z7683,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3575⟩,⟨⟨Z1142,Z5615,Z1142,Z1142⟩,⟨Z2041,(R (R Z7162 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2830,(R (R Z7841 u64 64) u128 128),Z2830,Z2830⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1164 23),Z5648,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u38 Z2063 38),Z7246,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4457,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1357,Z5859,Z1357,Z1357⟩,⟨(R u107 Z2274 107),Z7414,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z692 u16 16),Z4709,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u79 Z1614 79) 93),(R Z6775 u16 16),(R u93 (R u79 Z1614 79) 93),(R u93 (R u79 Z1614 79) 93)⟩,⟨(R u113 Z2515 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R u93 Z1076 93),(R Z5185 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1879,Z6987,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z7734,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1238 84),Z5772,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2893⟩,⟨⟨(R u8 Z366 8),Z4568,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u27 Z1420 27),Z6054,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2322 109),Z7451,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1678,Z6889,Z1678,Z1678⟩,⟨(R u49 Z2532 49),Z7635,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3392⟩,⟨⟨Z1108,Z5468,Z1108,Z1108⟩,⟨(R u109 Z1931 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u38 Z2754 38),(R (R Z7765 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4174 u78 78),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1314,Z5788,Z1314,Z1314⟩,⟨Z2200,(R Z7330 u16 16),Z2200,Z2200⟩,Z2964⟩,⟨⟨Z478,Z4588,Z478,Z478⟩,⟨(R u93 (R Z1513 u77 77) 93),Z6470,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u109 Z2358 109),Z7507,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z936,(R Z5123 u78 78),Z936,Z936⟩,⟨(R Z1778 u102 102),(R Z6927 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2605 113),Z7665,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩,⟨⟨Z1130,Z5503,Z1130,Z1130⟩,⟨Z2017,(R Z7066 u16 16),Z2017,Z2017⟩,⟨(R u23 Z2796 23),(R (R Z7817 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4351,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,Z5841,Z1337,Z1337⟩,⟨(R u107 Z2232 107),(R Z7368 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2990⟩,⟨⟨(R u76 Z605 76),Z4689,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1541 u29 29),(R (R Z6670 u64 64) u128 128),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R (R Z2484 u111 111) u128 128),Z7567,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u84 Z1028 84),(R Z5162 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1840,Z6961,Z1840,Z1840⟩,⟨Z2660,Z7688,Z2660,Z2660⟩,Z3613⟩,⟨⟨Z1146,Z5622,Z1146,Z1146⟩,⟨(R Z2047 u111 111),(R Z7176 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2837 u87 87),(R (R Z7847 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3843,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1152 23),Z5636,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u38 Z2052 38),Z7200,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2843⟩,⟨⟨(R u8 Z249 8),Z4364,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1343,Z5846,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2996⟩,⟨⟨(R u76 Z610 76),Z4694,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u93 Z1552 93),Z6725,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2503 49),Z7574,(R u49 Z2503 49),(R u49 Z2503 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u84 Z1033 84),(R Z5174 u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1856,Z6969,Z1856,Z1856⟩,⟨Z2665,(R (R Z7704 u64 64) u128 128),Z2665,Z2665⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1173 23),Z5754,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u8 Z2068 8),(R (R Z7264 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2872⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4463,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u27 Z1365 27),Z5864,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2299 45),Z7426,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3067⟩,⟨⟨(R Z697 u16 16),Z4715,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z6828 u64 64) u128 128),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2520 113),Z7618,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3322⟩,⟨⟨Z1097,(R Z5190 u78 78),Z1097,Z1097⟩,⟨Z1886,Z6995,Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3680⟩⟩,⟨⟨⟨Z87,(R Z4150 u78 78),Z87,Z87⟩,⟨(R Z1279 u29 29),Z5777,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4574,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1454 84),Z6086,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2330 45),(R (R Z7460 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3105⟩,⟨⟨Z883,(R Z5096 u78 78),Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6905,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z7644,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3413⟩,⟨⟨Z1113,Z5478,Z1113,Z1113⟩,⟨(R u38 Z1955 38),(R (R Z7026 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2771,Z7782,Z2771,Z2771⟩,Z3758⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4180 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1319,Z5806,Z1319,Z1319⟩,⟨Z2205,(R Z7336 u16 16),Z2205,Z2205⟩,Z2975⟩,⟨⟨(R u76 Z489 76),Z4620,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1519,(R (R Z6530 u64 64) u128 128),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7525,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3176⟩,⟨⟨(R u84 Z1016 84),(R Z5150 u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1784,Z6934,Z1784,Z1784⟩,⟨(R u113 Z2617 113),Z7674,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3517⟩,⟨⟨Z1135,Z5508,Z1135,Z1135⟩,⟨Z2023,Z7112,Z2023,Z2023⟩,⟨Z2808,(R (R Z7831 u64 64) u128 128),Z2808,Z2808⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1156 23),Z5641,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u8 Z2056 8),(R (R Z7226 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2850⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z4445,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨Z1347,Z5852,Z1347,Z1347⟩,⟨(R u43 Z2248 43),(R Z7388 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z4700,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1572,Z6742,Z1572,Z1572⟩,⟨(R u113 Z2508 113),Z7584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z1037 84),(R Z5178 u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1864,Z6973,Z1864,Z1864⟩,⟨(R u84 Z2670 84),Z7718,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5758,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2083,(R (R Z7292 u64 64) u128 128),Z2083,Z2083⟩,Z2885⟩,⟨⟨(R u8 Z354 8),Z4555,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1382 27),Z5868,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2309 45),Z7434,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u111 111),Z4721,(R (R u79 (R Z775 u75 75) 79) u111 111),(R (R u79 (R Z775 u75 75) 79) u111 111)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6855 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7625,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3327⟩,⟨⟨Z1101,Z5438,Z1101,Z1101⟩,⟨Z1890,Z7003,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4164 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,Z5781,Z1307,Z1307⟩,⟨Z2176,(R Z7320 u16 16),Z2176,Z2176⟩,Z2947⟩,⟨⟨(R u1 Z417 1),Z4581,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z6230 u64 64) u128 128),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7478 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u84 Z920 84),(R Z5100 u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1745,(R Z6918 u16 16),Z1745,Z1745⟩,⟨(R u113 Z2557 113),Z7648,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩,⟨⟨Z1123,Z5496,Z1123,Z1123⟩,⟨(R u38 Z1964 38),(R (R Z7035 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R Z2781 u102 102),(R (R Z7793 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨Z194,(R Z4188 u78 78),Z194,Z194⟩,⟨Z1323,Z5810,Z1323,Z1323⟩,⟨(R u43 Z2214 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨(R u76 Z501 76),Z4664,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1533,(R (R Z6598 u64 64) u128 128),Z1533,Z1533⟩,⟨(R (R Z2458 u16 16) u64 64),Z7547,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z1020 84),(R Z5154 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1818 107),(R (R Z6945 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,Z7679,Z2645,Z2645⟩,Z3540⟩,⟨⟨Z1139,Z5612,Z1139,Z1139⟩,⟨Z2034,Z7152,Z2034,Z2034⟩,⟨Z2819,(R (R Z7836 u64 64) u128 128),Z2819,Z2819⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1160 23),Z5645,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2060 38),Z7234,(R u38 Z2060 38),(R u38 Z2060 38)⟩,Z2859⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4452,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1353,Z5856,Z1353,Z1353⟩,⟨(R u107 Z2271 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R (R Z639 u15 15) u29 29),Z4706,(R (R Z639 u15 15) u29 29),(R (R Z639 u15 15) u29 29)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6766 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2512 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u84 Z1041 84),(R Z5182 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1874,Z6978,Z1874,Z1874⟩,⟨(R u84 Z2674 84),(R (R Z7729 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1216,Z5769,Z1216,Z1216⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z7298 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u8 Z360 8),Z4565,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1413,Z5872,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7444,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3093⟩,⟨⟨(R u76 Z822 76),Z4726,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R Z1673 u128 128),(R (R Z6880 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7632 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3352⟩,⟨⟨Z1105,Z5464,Z1105,Z1105⟩,⟨(R u45 Z1904 45),(R (R Z7015 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u38 Z2748 38),(R (R Z7758 u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4170 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1311,Z5785,Z1311,Z1311⟩,⟨Z2197,(R Z7325 u16 16),Z2197,Z2197⟩,Z2959⟩,⟨⟨Z466,Z4585,Z466,Z466⟩,⟨(R u93 Z1499 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7488 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z926,(R Z5120 u78 78),Z926,Z926⟩,⟨Z1771,(R Z6922 u16 16),Z1771,Z1771⟩,⟨(R u49 Z2587 49),Z7656,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3456⟩,⟨⟨Z1127,Z5500,Z1127,Z1127⟩,⟨(R u38 Z1968 38),(R Z7054 u16 16),(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R Z2786 u102 102),Z7806,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5814,Z1327,Z1327⟩,⟨(R u107 Z2226 107),(R Z7353 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2987⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4684,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1537,Z6630,Z1537,Z1537⟩,⟨Z2479,(R (R Z7560 u64 64) u128 128),Z2479,Z2479⟩,Z3201⟩,⟨⟨(R u84 Z1024 84),(R Z5159 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u107 Z1830 107),(R (R Z6958 u64 64) u128 128),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2653 u20 20),(R (R Z7684 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3581⟩,⟨⟨Z1143,Z5616,Z1143,Z1143⟩,⟨(R Z2043 u111 111),(R (R Z7172 u64 64) u128 128),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2834,(R (R Z7842 u64 64) u128 128),Z2834,Z2834⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1166 23),Z5649,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R Z7247 u64 64) u128 128),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,(R Z2866 u64 64)⟩,⟨⟨Z300,Z4458,Z300,Z300⟩,⟨Z1358,Z5860,Z1358,Z1358⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7417,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z693 u16 16),Z4711,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1625,(R Z6777 u16 16),Z1625,Z1625⟩,⟨(R u113 Z2516 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u93 Z1077 93),(R Z5186 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1880,Z6988,Z1880,Z1880⟩,⟨(R u49 Z2694 49),Z7735,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1240 84),Z5773,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u8 Z369 8),Z4569,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1426,Z6066,Z1426,Z1426⟩,⟨(R u109 Z2323 109),(R (R Z7452 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5089 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6895,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z7638,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3393⟩,⟨⟨Z1109,Z5469,Z1109,Z1109⟩,⟨(R u109 Z1936 109),Z7022,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2756,(R (R Z7767 u64 64) u128 128),Z2756,Z2756⟩,Z3719⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4176 u78 78),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1315,Z5796,Z1315,Z1315⟩,⟨Z2201,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2201,Z2201⟩,Z2965⟩,⟨⟨(R Z481 u12 12),Z4596,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z6478,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u109 Z2361 109),Z7508,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R Z5124 u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R Z1779 u102 102),(R Z6928 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩,⟨⟨Z1131,Z5504,Z1131,Z1131⟩,⟨Z2018,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2018,Z2018⟩,⟨(R u23 Z2797 23),Z7819,(R u23 Z2797 23),(R u23 Z2797 23)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4357,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1338,Z5842,Z1338,Z1338⟩,⟨(R u107 Z2233 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2991⟩,⟨⟨(R u76 Z606 76),Z4690,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1546 93),(R (R Z6698 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R (R Z2485 u111 111) u128 128),Z7568,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u84 Z1029 84),(R Z5163 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1841,Z6962,Z1841,Z1841⟩,⟨(R u84 Z2661 84),Z7691,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3614⟩,⟨⟨Z1147,Z5623,Z1147,Z1147⟩,⟨(R Z2048 u111 111),(R Z7184 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2838 u87 87),(R (R Z7848 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1153 23),Z5638,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u38 (R u8 Z2053 8) 38),(R (R Z7201 u64 64) u128 128),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,Z2844⟩,⟨⟨(R u8 Z258 8),Z4430,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1344,Z5848,Z1344,Z1344⟩,⟨(R u43 Z2244 43),(R Z7384 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2997⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z4695,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u93 Z1554 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2505 49),Z7576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨(R u84 Z1034 84),(R Z5175 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1858,(R (R Z6970 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2666,(R (R Z7711 u64 64) u128 128),Z2666,Z2666⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1201,Z5755,Z1201,Z1201⟩,⟨(R u8 Z2069 8),(R (R Z7271 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2876⟩,⟨⟨(R u79 Z341 79),Z4464,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u27 Z1368 27),Z5865,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2300 45),Z7428,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u79 Z758 79),Z4716,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6839,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z7619,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3324⟩,⟨⟨Z1098,(R Z5191 u78 78),Z1098,Z1098⟩,⟨Z1887,Z6996,Z1887,Z1887⟩,⟨(R u113 Z2718 113),Z7748,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4152 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z5778,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7316 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4576,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u76 Z1455 76),(R (R Z6098 u64 64) u128 128),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7467 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z904 u20 20),(R Z5097 u78 78),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1731,Z6913,Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7645,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩,⟨⟨Z1114,Z5479,Z1114,Z1114⟩,⟨(R u38 Z1956 38),(R (R Z7030 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2773,(R (R Z7786 u64 64) u128 128),Z2773,Z2773⟩,Z3759⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4182 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1320,Z5807,Z1320,Z1320⟩,⟨Z2206,(R Z7338 u16 16),Z2206,Z2206⟩,Z2976⟩,⟨⟨Z495,Z4652,Z495,Z495⟩,⟨Z1530,Z6546,Z1530,Z1530⟩,⟨Z2435,(R (R Z7530 u64 64) u128 128),Z2435,Z2435⟩,(R Z3179 u64 64)⟩,⟨⟨(R u84 Z1017 84),(R Z5151 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u43 Z1789 43),Z6937,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,Z7675,Z2626,Z2626⟩,Z3521⟩,⟨⟨Z1136,Z5608,Z1136,Z1136⟩,⟨Z2026,(R (R Z7117 u64 64) u128 128),Z2026,Z2026⟩,⟨Z2815,(R (R Z7832 u64 64) u128 128),Z2815,Z2815⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1157 23),Z5642,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2057,Z7229,Z2057,Z2057⟩,Z2852⟩,⟨⟨(R u38 Z267 38),Z4448,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1350,Z5853,Z1350,Z1350⟩,⟨(R u43 Z2250 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z4702,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z6747 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2509 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u84 Z1038 84),(R Z5179 u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1866,Z6974,Z1866,Z1866⟩,⟨Z2671,(R (R Z7722 u64 64) u128 128),Z2671,Z2671⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1210 23),Z5759,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2092,(R Z7293 u16 16),Z2092,Z2092⟩,(R Z2887 u128 128)⟩,⟨⟨(R u8 Z356 8),Z4556,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1383 27),Z5869,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2310 45),Z7435,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),Z4722,(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111),(R (R u79 (R (R Z776 u75 75) u77 77) 79) u111 111)⟩,⟨Z1657,Z6857,Z1657,Z1657⟩,⟨(R u49 Z2526 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨Z1102,Z5440,Z1102,Z1102⟩,⟨(R u45 (R u38 Z1892 38) 45),Z7005,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2731,Z7754,Z2731,Z2731⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4166 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1308,Z5782,Z1308,Z1308⟩,⟨Z2177,(R Z7321 u16 16),Z2177,Z2177⟩,Z2949⟩,⟨⟨(R u65 Z440 65),Z4582,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z6270 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z7484,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u84 Z922 84),(R Z5101 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1746,(R Z6919 u16 16),Z1746,Z1746⟩,⟨(R u113 Z2558 113),(R (R Z7651 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩,⟨⟨Z1124,Z5497,Z1124,Z1124⟩,⟨(R u38 Z1965 38),(R (R Z7036 u64 64) u128 128),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R Z2783 u102 102),(R (R Z7795 u64 64) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4329,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1324,Z5811,Z1324,Z1324⟩,⟨(R u43 Z2222 43),(R Z7348 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨Z505,Z4668,Z505,Z505⟩,⟨Z1534,(R (R Z6599 u64 64) u128 128),Z1534,Z1534⟩,⟨(R (R Z2459 u16 16) u64 64),Z7554,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u84 Z1021 84),(R Z5155 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u107 Z1819 107),Z6946,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2650 u20 20),(R (R Z7681 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3553⟩,⟨⟨Z1140,Z5613,Z1140,Z1140⟩,⟨Z2035,Z7158,Z2035,Z2035⟩,⟨Z2821,Z7837,Z2821,Z2821⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1161 23),Z5646,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2061 38),(R (R Z7237 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R Z2861 u64 64)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4453,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1354,Z5857,Z1354,Z1354⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7410 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z677,Z4707,Z677,Z677⟩,⟨(R u93 (R u79 Z1601 79) 93),(R Z6767 u16 16),(R u93 (R u79 Z1601 79) 93),(R u93 (R u79 Z1601 79) 93)⟩,⟨(R u113 Z2513 113),Z7599,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z1042,(R Z5183 u78 78),Z1042,Z1042⟩,⟨Z1875,Z6980,Z1875,Z1875⟩,⟨Z2675,(R (R Z7731 u64 64) u128 128),Z2675,Z2675⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1217 8),Z5770,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z7300 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u8 Z363 8),Z4566,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1414 27),Z6030,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),Z7447,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3094⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4728,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1674 u128 128),(R (R Z6882 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2530 49),Z7633,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩,⟨⟨Z1106,Z5466,Z1106,Z1106⟩,⟨(R u45 Z1905 45),Z7016,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2749,Z7760,Z2749,Z2749⟩,Z3713⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4171 u78 78),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1312,Z5786,Z1312,Z1312⟩,⟨Z2198,(R Z7327 u16 16),Z2198,Z2198⟩,Z2960⟩,⟨⟨Z476,Z4586,Z476,Z476⟩,⟨(R u93 Z1501 93),Z6458,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2339 45),Z7489,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z927,(R Z5121 u78 78),Z927,Z927⟩,⟨Z1772,(R Z6925 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R (R Z7659 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3458⟩,⟨⟨Z1128,Z5501,Z1128,Z1128⟩,⟨(R u38 Z1969 38),(R Z7055 u16 16),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2787,(R (R Z7807 u64 64) u128 128),Z2787,Z2787⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4344,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1334,Z5815,Z1334,Z1334⟩,⟨(R u107 Z2228 107),(R Z7357 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2988⟩,⟨⟨(R u76 Z602 76),Z4686,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1538,Z6638,Z1538,Z1538⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z7563 u64 64) u128 128),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3202⟩,⟨⟨(R u84 Z1026 84),(R Z5160 u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1833,Z6959,Z1833,Z1833⟩,⟨(R Z2654 u20 20),(R (R Z7686 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3601⟩,⟨⟨Z1144,Z5620,Z1144,Z1144⟩,⟨(R Z2044 u111 111),(R Z7174 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R Z2835 u87 87),Z7843,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1167 23),Z5650,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u38 (R u8 Z2065 8) 38),(R (R Z7256 u64 64) u128 128),(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,Z2867⟩,⟨⟨(R u23 (R u8 Z303 8) 23),Z4459,(R u23 (R u8 Z303 8) 23),(R u23 (R u8 Z303 8) 23)⟩,⟨Z1359,Z5861,Z1359,Z1359⟩,⟨(R u107 Z2276 107),Z7419,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z694 u16 16),Z4712,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1626,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1626,Z1626⟩,⟨(R u113 Z2517 113),Z7613,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R Z1091 u87 87),(R Z5187 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,(R (R Z6991 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7737,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4132 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1245 84),Z5774,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7308 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2916⟩,⟨⟨(R u8 Z372 8),Z4570,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6070,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2325 109),Z7455,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3102⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5092 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6898,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z7639,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3395⟩,⟨⟨Z1110,Z5470,Z1110,Z1110⟩,⟨(R Z1939 u102 102),Z7023,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2762,(R (R Z7768 u64 64) u128 128),Z2762,Z2762⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4177 u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1316,Z5797,Z1316,Z1316⟩,⟨Z2202,(R Z7332 u16 16),Z2202,Z2202⟩,Z2968⟩,⟨⟨(R Z483 u12 12),Z4601,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R (R Z6490 u64 64) u128 128),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7511 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z5125 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R Z1780 u102 102),(R Z6930 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2613 113),Z7669,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3493⟩,⟨⟨Z1132,Z5505,Z1132,Z1132⟩,⟨Z2020,(R (R Z7081 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u23 Z2802 23),(R (R Z7822 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4359,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,Z5843,Z1340,Z1340⟩,⟨(R u107 Z2238 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2993⟩,⟨⟨(R u76 Z607 76),Z4691,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1547 93),Z6713,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R (R Z2486 u111 111) u128 128),Z7569,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u84 Z1030 84),(R Z5164 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,Z6963,Z1847,Z1847⟩,⟨Z2662,Z7695,Z2662,Z2662⟩,Z3615⟩,⟨⟨(R u23 Z1149 23),Z5624,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2049,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R (R Z7850 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30041 ok30041)
