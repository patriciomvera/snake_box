import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s38332 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 1324114368157466630) (lf 8265006123018195828766) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162573) (lf 8560226073697495678984) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 7010564478907416199204) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004101) (lf 864780749256523806) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 9371864829330008408128) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9002839847275296391180) (lf 1744981) (lf 1744981)) (node (lf 1693418338057388088) (lf 140750106214442) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14027071625) (lf 1144026468625399884) (lf 14027071625) (lf 14027071625)) (node (lf 9224227824150619963546) (lf 116010826072120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007709) (lf 9002776801278559600660) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 855787295641944120) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 774706000279355420) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 112713432342661) (lf 140751649833016) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 129753110380592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326271))) (node (node (node (lf 1335443) (lf 774708756306296856) (lf 1335443) (lf 1335443)) (node (lf 10994736873683535806474) (lf 9371954882630858309662) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886822541) (lf 8707529812508821061644) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 1062952877159186468) (lf 8523735147) (lf 8523735147))) (node (node (lf 11476787339) (lf 864785690750451747) (lf 11476787339) (lf 11476787339)) (node (lf 7852040213) (lf 7822347340931912024140) (lf 7852040213) (lf 7852040213)) (node (lf 9002984002601856041108) (lf 8707908114877520871436) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 140749434142768) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944596496403) (lf 918817891967795224) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953575611) (lf 950357388916310052) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 9002839851673342902292) (lf 1728715) (lf 1728715)) (node (lf 3326221) (lf 9003074058645175894072) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 1144008871808172060) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15503794375) (lf 1071984268823871592) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 107764757299268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 1008895936929988632) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 8265060173910305767468) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 9002749775282748817420) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315529777) (lf 1062942977795899430) (lf 7315529777) (lf 7315529777))) (node (node (lf 11610988683) (lf 954865381221621818) (lf 11610988683) (lf 11610988683)) (node (lf 135252682358934) (lf 1004417075240370184) (lf 135252682358934) (lf 135252682358934)) (node (lf 2023641) (lf 140747018207246) (lf 2023641) (lf 2023641)) (node (lf 15906611389) (lf 936853181466918960) (lf 15906611389) (lf 15906611389))) (node (node (lf 1237015) (lf 7379472332187444281368) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 950357389318963242) (lf 17114325151) (lf 17114325151)) (node (lf 1843421) (lf 1153052356423565332) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 140753059151976) (lf 3359007) (lf 3359007))) (node (node (lf 8191075032088930599054) (lf 954873077803057180) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527523827993837576) (lf 87970057420808) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 140751448309840) (lf 15906676901) (lf 15906676901)) (lf 3539285))) (node (node (node (lf 891795199122014343) (lf 112161125400604) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 846771849111306380) (lf 7822338323837052616762) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912858317001) (lf 801717702841729036) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443547861) (lf 140748897255466) (lf 16443547861) (lf 16443547861))) (node (node (lf 13892706439) (lf 1008913531800387648) (lf 13892706439) (lf 13892706439)) (node (lf 11585104749883086422042) (lf 140751649472524) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288969) (lf 1071944682177413140) (lf 6510288969) (lf 6510288969)) (node (lf 141304358953151) (lf 140753461166128) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 13745439023113) (lf 9371810764144247308312) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197695649) (lf 14966816816) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348688) (lf 104464342564902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244331) (lf 1153051260133146692) (lf 3244331) (lf 3244331))) (node (node (lf 303139) (lf 7527046288075924013086) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 103363220209672) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860233) (lf 7674611236765148987428) (lf 860233) (lf 860233)) (lf 3228003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 7822320294045380313118) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939109294114947084) (lf 1153035862943596552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564993069) (lf 8781451909986754379812) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13490135177) (lf 918823944785068062) (lf 13490135177) (lf 13490135177)) (node (lf 16308920467) (lf 8265096213702441074752) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 936852085981970444) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523833451) (lf 1153035865225297962) (lf 8523833451) (lf 8523833451))) (node (node (lf 114359947870348) (lf 1008922871206674467) (lf 114359947870348) (lf 114359947870348)) (node (lf 12953559227) (lf 116011631378500) (lf 12953559227) (lf 12953559227)) (node (lf 1007691) (lf 103364025516052) (lf 1007691) (lf 1007691)) (node (lf 3482023) (lf 1071960077756121144) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 918821190502694940) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 117111747289221) (lf 116012436914256) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 828760198708920370) (lf 1876163) (lf 1876163)) (lf 3440961))) (node (node (node (lf 872488965) (lf 878304192119652376) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 8264979109117012951084) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 765699906978791436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 7674728330355460833316) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 918828887084204067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1387172460260261908) (lf 9371900864724097204300) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 974937) (lf 1153051256375050252) (lf 974937) (lf 974937)) (node (lf 16846332141) (lf 1044936275599491120) (lf 16846332141) (lf 16846332141))) (node (node (lf 46731190542357) (lf 1143997876691763224) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114341567) (lf 122608164306980) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1071960075340202004) (lf 1663131) (lf 1663131)) (node (lf 3375385) (lf 1062953978281427006) (lf 3375385) (lf 3375385))) (node (node (lf 1279072873654468620) (lf 927843783054671900) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503777927) (lf 140753461993582) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 130854501482606) (lf 7047258149) (lf 7047258149)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 1143997876692082712) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 9371900847131911159852) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 103363488563212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385142991847472) (lf 114361826410534) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 13758734477) (lf 1144021520219095098) (lf 13758734477) (lf 13758734477)) (node (lf 466969) (lf 116009215295500) (lf 466969) (lf 466969)) (node (lf 1728663) (lf 1062952875682791438) (lf 1728663) (lf 1728663)) (node (lf 1153058959399813308) (lf 1062957271447273520) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 2080563219) (lf 9371720692151699734552) (lf 2080563219) (lf 2080563219)) (node (lf 175926223028280) (lf 122608164356138) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 90170691289124) (lf 794719) (lf 794719)) (node (lf 3522847) (lf 1099009163579523182) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140077751713934) (lf 954875276826345500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128107132035271) (lf 1062937482117349384) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 1071986464424575084) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 9740205143286557491204) (lf 116553869975580) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 9371873833230728282170) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448521) (lf 1044912086343614476) (lf 14027448521) (lf 14027448521)) (node (lf 1040503) (lf 1153019372550635562) (lf 1040503) (lf 1040503))) (node (node (lf 10671480967) (lf 927851487487967304) (lf 10671480967) (lf 10671480967)) (node (lf 103916399648923) (lf 950352989795991572) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 738671705970737172) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 9002839868166017318962) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10330573011789929414664) (lf 8265042148516679974936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1153027620231119008) (lf 134155384815664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345441489) (lf 828755800662409258) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211569) (lf 8781713142954398154832) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 9371720695450234617886) (lf 1351843) (lf 1351843)) (node (lf 7181295691) (lf 140746615554056) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 801730896981262372) (lf 1925227) (lf 1925227)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 15570763940) (lf 7822338308443889827870) (lf 15570763940) (lf 15570763940)) (node (lf 112713566560397) (lf 720657313635139596) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 7674674287159932289060) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1006739467) (lf 954849988058832926) (lf 1006739467) (lf 1006739467)) (node (lf 3825623061) (lf 7822338331533634011208) (lf 3825623061) (lf 3825623061)) (node (lf 119311307415701) (lf 1098981672567603212) (lf 119311307415701) (lf 119311307415701)) (node (lf 2089211) (lf 1153051258388316202) (lf 2089211) (lf 2089211))) (node (node (lf 3422724115) (lf 1144030866671910996) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 129757338665068) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 140747420860436) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 1153025970560024632) (lf 3211529) (lf 3211529))) (node (node (lf 1946378251) (lf 1144001175226662940) (lf 1946378251) (lf 1946378251)) (node (lf 8412670170696942895236) (lf 129756533588076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 140749435043890) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 878307490654584856) (lf 2483134469) (lf 2483134469)) (node (lf 12550758539) (lf 7600923344060025405484) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 140748226920460) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 8707800041680603316260) (lf 7449976937) (lf 7449976937))) (node (node (lf 42333143932933) (lf 1008913530458210348) (lf 42333143932933) (lf 42333143932933)) (node (lf 16577405107) (lf 9371954912317672259668) (lf 16577405107) (lf 16577405107)) (node (lf 778263) (lf 87970460073998) (lf 778263) (lf 778263)) (node (lf 17248985309) (lf 104466221613104) (lf 17248985309) (lf 17248985309))) (node (node (lf 5704491029) (lf 7379409281792660979736) (lf 5704491029) (lf 5704491029)) (node (lf 12819325087) (lf 1099000915631702052) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1153025968144105492) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 1062957276816310340) (lf 3490073) (lf 3490073))) (node (node (lf 10551960965571011592206) (lf 900825483422728220) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 630578717843881992) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 140750240350270) (lf 7852564517) (lf 7852564517)) (lf 3440975))) (node (node (node (lf 1105927) (lf 94568939094044) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 7600923351756606799930) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465229) (lf 6567806579146423091212) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 140753326932006) (lf 16577880243) (lf 16577880243))) (node (node (lf 43432789794823) (lf 918841539252813888) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515673) (lf 950352989259120652) (lf 1515673) (lf 1515673)) (node (lf 1630359) (lf 1153051256509267982) (lf 1630359) (lf 1630359)) (node (lf 14093884496544902529118) (lf 1071971067906097200) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893319) (lf 7822257240352062128152) (lf 10268893319) (lf 10268893319)) (node (lf 106115691421857) (lf 1098994318964588586) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843423) (lf 882795697656070180) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 8707800055974254477374) (lf 3309861) (lf 3309861))) (node (node (lf 12953329823) (lf 1008919572671741980) (lf 12953329823) (lf 12953329823)) (node (lf 128107668906181) (lf 846766899026231304) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 140753864228980) (lf 16040927463) (lf 16040927463)) (lf 3375457))) (node (node (node (lf 10268778631) (lf 123156241842204) (lf 10268778631) (lf 10268778631)) (node (lf 16040583311) (lf 7527172407557188288576) (lf 16040583311) (lf 16040583311)) (node (lf 15101206733) (lf 140746883989516) (lf 15101206733) (lf 15101206733)) (node (lf 17114783975) (lf 9002839863767970807850) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805698701) (lf 1008916280780783688) (lf 10805698701) (lf 10805698701)) (node (lf 105015911276715) (lf 1062965520469164052) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 8707601874500905631764) (lf 14564368537) (lf 14564368537)) (node (lf 17249067201) (lf 140750106279986) (lf 17249067201) (lf 17249067201))) (node (node (lf 10330573028832560971784) (lf 8265060162915189489688) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630403) (lf 1062965522482430002) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 1098971778305130538) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391797) (lf 8781713156148537688168) (lf 3391797) (lf 3391797))) (node (node (lf 10773348923200854310916) (lf 7600896314765679738910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980235) (lf 936852085713534984) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 882795691481890852) (lf 16040960235) (lf 16040960235)) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 107212584484888) (lf 1597575) (lf 1597575)) (node (lf 127555698196616) (lf 8265069173412979130398) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306960662733) (lf 6567707499954620760076) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906676909) (lf 855787294299766820) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 1144001175226703902) (lf 10403029131) (lf 10403029131)) (node (lf 7852154901) (lf 8265069196502723313736) (lf 7852154901) (lf 7852154901)) (node (lf 134704470204565) (lf 8707745985290935238668) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 103366038798384) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013723795) (lf 774702701744455704) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 950352990869733412) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 9002812830075578630164) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 8781587028970692018232) (lf 3178765) (lf 3178765))) (node (node (lf 10671579275) (lf 918828887084204060) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 134154580099188) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 1062950677867495480) (lf 1925283) (lf 1925283)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 954846689523687448) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 7527172396562072010796) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 6789140486433576091660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944113) (lf 9003074047650059616292) (lf 7449944113) (lf 7449944113))) (node (node (lf 9887797121270128132100) (lf 878307492936286266) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135252682408114) (lf 74772361117704) (lf 135252682408114) (lf 135252682408114)) (node (lf 103367511432038938879508502) (lf 7674584203072756809742) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248788669) (lf 129754989428784) (lf 17248788669) (lf 17248788669))) (node (node (lf 954846693886673028) (lf 8264852997332330070040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551866527) (lf 14161510438) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 9003056024455457079316) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 1071971073140834384) (lf 3440925) (lf 3440925))) (node (node (lf 88521357615255) (lf 1008911876090232860) (lf 88521357615255) (lf 88521357615255)) (node (lf 44535120437257) (lf 1152998479547695112) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 140750643003460) (lf 15638241477) (lf 15638241477)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 105564055535644) (lf 2617368583) (lf 2617368583)) (node (lf 103915460010125) (lf 7527172404258653405242) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 8560054939110678544396) (lf 53331750395977) (lf 53331750395977)) (node (lf 958579) (lf 882798990016774186) (lf 958579) (lf 958579))) (node (node (lf 1171595) (lf 954870336271843392) (lf 1171595) (lf 1171595)) (node (lf 67624193450035) (lf 122608164110348) (lf 67624193450035) (lf 67624193450035)) (node (lf 6510288981) (lf 828750302298963988) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 140753058463792) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671546503) (lf 7527136356769936703512) (lf 10671546503) (lf 10671546503)) (node (lf 141300197744801) (lf 116010422517808) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843297) (lf 1098968479770247204) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 8560226106682844512324) (lf 3227943) (lf 3227943))) (node (node (lf 15100813465) (lf 1144037459110920220) (lf 15100813465) (lf 15100813465)) (node (lf 8560262142083443769540) (lf 765686706665242632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1108016365787996358) (lf 6567806592340562624548) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3490145))) (node (node (node (lf 110511187370119) (lf 774708756708950046) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635782286) (lf 9371846814931498893376) (lf 130854635782286) (lf 130854635782286)) (node (lf 1745107) (lf 9002812825677532119052) (lf 1745107) (lf 1745107)) (node (lf 1693418338862825560) (lf 1044938479052324906) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 14027071631) (lf 1008918479804039244) (lf 14027071631) (lf 14027071631)) (node (lf 138001260109995) (lf 122606553661476) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008925627771322520) (lf 6789167512429386874900) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3162371) (lf 9003074055346641010738) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 9371873814539030609944) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 140752455090226) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 12617777200) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 1153055660864077932) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565637) (lf 7379562407478526738462) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 140750105935880) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1098968476816900132) (lf 16846282987) (lf 16846282987)) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 1324114368157466630) (lf 9371810767442782191646) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928551661581) (lf 8707800026287440527368) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 7231925407792333471780) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370117) (lf 878307491057238046) (lf 110511187370117) (lf 110511187370117)) (node (lf 11289920815357025861650) (lf 7822347334334842257472) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995510293) (lf 1153022669072302092) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693417238545760312) (lf 9002866885365735079978) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 87970460827784) (lf 954876383787122766) (lf 87970460827784) (lf 87970460827784)) (node (lf 9224218816401005428890) (lf 122607895838776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761883) (lf 1153014973027663892) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 882808893406216248) (lf 3252619) (lf 3252619))) (node (node (lf 7969714099905612644488) (lf 837756396002066460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377215173) (lf 140752455139384) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 130852622024752) (lf 1892581) (lf 1892581)) (lf 3350935))) (node (node (node (lf 1597587) (lf 774702703288090648) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 7084387488397454164012) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306960629901) (lf 9002677717688710758412) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523735119) (lf 1098981674178215972) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 1387139474911428628) (lf 8265069198701746569292) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 9003002017000365523092) (lf 1153049057351761932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249034485) (lf 103366441500720) (lf 17249034485) (lf 17249034485))) (node (node (lf 1677893651) (lf 927825091356753944) (lf 1677893651) (lf 1677893651)) (node (lf 106115691405471) (lf 1004400584444756004) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 1153022669609173012) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1153051259327840312) (lf 3162383) (lf 3162383))) (node (node (lf 1279038238836817932) (lf 864793387331960860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490512007) (lf 1099008065611399276) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 114361827065936) (lf 1876069) (lf 1876069)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 1008913529116033048) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 9371864818334892130348) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 1153011673955860492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7047094321) (lf 12616859686) (lf 7047094321) (lf 7047094321))) (node (node (lf 13758472331) (lf 954870335869190202) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 140751649439752) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 9002812826777043746830) (lf 1777815) (lf 1777815)) (node (lf 1153058959936815324) (lf 1062953972912341040) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1677910035) (lf 7527046284777389129752) (lf 1677910035) (lf 1677910035)) (node (lf 1581121) (lf 950360687853895722) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1153055654958497812) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 1071986466303623276) (lf 3440927) (lf 3440927))) (node (node (lf 8191210140627843104918) (lf 1008916274136809500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 103364831543304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1062977066146562152) (lf 16443547845) (lf 16443547845)) (lf 3359063))) (node (node (node (lf 1122313) (lf 112163272884252) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 8265060181606887161914) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085573325) (lf 828739301008605196) (lf 123709085573325) (lf 123709085573325)) (node (lf 134706416615636) (lf 846774597889441834) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302671) (lf 1144019869408149568) (lf 1302671) (lf 1302671)) (node (lf 105016045559987) (lf 140752454778892) (lf 105016045559987) (lf 105016045559987)) (node (lf 794713) (lf 1098966279941685268) (lf 794713) (lf 794713)) (node (lf 141304358887615) (lf 140753863868464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 31337759301641) (lf 7527172385566955733016) (lf 31337759301641) (lf 31337759301641)) (node (lf 869299194305118368) (lf 116011630624816) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457315920) (lf 129753110380582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309867) (lf 8707908152260916215888) (lf 3309867) (lf 3309867))) (node (node (lf 319523) (lf 7600833264370896437278) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 936823494652854280) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 8707628904894762926116) (lf 15638257865) (lf 15638257865)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 8265042151815214858270) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323595) (lf 1153051256106614792) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693645) (lf 9002812838871671652388) (lf 7315693645) (lf 7315693645))) (node (node (lf 1646729) (lf 918841536971112478) (lf 1646729) (lf 1646729)) (node (lf 133603213598867) (lf 9371900858127027437632) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 1044938477039058956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8523833403) (lf 8707908131370195288106) (lf 8523833403) (lf 8523833403))) (node (node (lf 114359947870344) (lf 1008922875703066708) (lf 114359947870344) (lf 114359947870344)) (node (lf 12685107373) (lf 114359947386960) (lf 12685107373) (lf 12685107373)) (node (lf 614427) (lf 855765297221992468) (lf 614427) (lf 614427)) (node (lf 3514795) (lf 1098981675520393272) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161560200) (lf 927828389891653660) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412670172896167502018) (lf 122609506680912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 103366039699506) (lf 1876131) (lf 1876131)) (lf 3473729))) (node (node (node (lf 2483101701) (lf 864774695634100248) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 9371783753541599313964) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898132620) (lf 87970325856268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 8707745998485074772004) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 1387172460662915092) (lf 9371954907919625748556) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 729111) (lf 1153052355886694412) (lf 729111) (lf 729111)) (node (lf 16846332093) (lf 1062950674377408560) (lf 16846332093) (lf 16846332093))) (node (node (lf 1677893637) (lf 6346391613663047041048) (lf 1677893637) (lf 1677893637)) (node (lf 12953575583) (lf 1062965521542905892) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 1098981673104474132) (lf 2056347) (lf 2056347)) (node (lf 3408153) (lf 140750240579646) (lf 3408153) (lf 3408153))) (node (node (lf 10478164980977407000588) (lf 954865381221548060) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 140753864646772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 134153036365940) (lf 7315693637) (lf 7315693637)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1062926485121449996) (lf 1712209) (lf 1712209)) (node (lf 1657384043480219696) (lf 129754989428774) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 918828891447050372) (lf 900825489529700416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362543129) (lf 950349690724188172) (lf 4362543129) (lf 4362543129)) (node (lf 2023647) (lf 140750105985038) (lf 2023647) (lf 2023647)) (node (lf 1126034063100707004) (lf 140750642249776) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2080563207) (lf 7084387477402337886232) (lf 2080563207) (lf 2080563207)) (node (lf 175926223028272) (lf 950367284923760682) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 801730904363253796) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 140753461805166) (lf 3178789) (lf 3178789))) (node (node (lf 10805829785) (lf 1008918473160097820) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147913) (lf 140748226887688) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 1099008062188847212) (lf 7449944167) (lf 7449944167)) (lf 3391835))) (node (node (node (lf 1188989884648439812) (lf 116559171977244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12819193999) (lf 8265096210403906191418) (lf 12819193999) (lf 12819193999)) (node (lf 15101206735) (lf 1062926485121531916) (lf 15101206735) (lf 15101206735)) (node (lf 974951) (lf 846777896424374314) (lf 974951) (lf 974951))) (node (node (lf 13892706439) (lf 954873085252239432) (lf 13892706439) (lf 13892706439)) (node (lf 138001394393267) (lf 116008409235476) (lf 138001394393267) (lf 138001394393267)) (node (lf 729113) (lf 6567779561946705330196) (lf 729113) (lf 729113)) (node (lf 9445881518900173848766) (lf 1153022671622438962) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10330573028832560988180) (lf 9371846792941266337816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620096901280) (lf 17181597744) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 123709622460577) (lf 103365502828586) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244337) (lf 1153051260938453072) (lf 3244337) (lf 3244337))) (node (node (lf 1400995) (lf 7084387480700872769566) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 7674647250169005228040) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 828752495148138532) (lf 7449976939) (lf 7449976939)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 15570600072) (lf 8265060166213724373022) (lf 15570600072) (lf 15570600072)) (node (lf 130305886871693) (lf 6051198665889813790732) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 8707691955289546227748) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885787659) (lf 954870333990141982) (lf 2885787659) (lf 2885787659)) (node (lf 7852204083) (lf 8265060189303468556360) (lf 7852204083) (lf 7852204083)) (node (lf 134704738771093) (lf 140750105968652) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056435) (lf 1153052357899960362) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 1144037461594194016) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244511) (lf 134154579869812) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 6789203541226405904404) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 1153029269094957112) (lf 3227913) (lf 3227913))) (node (node (lf 3959660571) (lf 837764092583575580) (lf 3959660571) (lf 3959660571)) (node (lf 8412670172895966150788) (lf 129757338894444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 103366442352696) (lf 1892515) (lf 1892515)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 7822284272944942678060) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 6272631652368769122316) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976913) (lf 9002947946860493013028) (lf 7449976913) (lf 7449976913))) (node (node (lf 42334217805837) (lf 1144008874291871788) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819308695) (lf 950336496316022792) (lf 12819308695) (lf 12819308695)) (node (lf 974919) (lf 103364831592462) (lf 974919) (lf 974919)) (node (lf 17248985277) (lf 107764756545584) (lf 17248985277) (lf 17248985277))) (node (node (lf 117108257235091) (lf 7526983234382605828120) (lf 117108257235091) (lf 117108257235091)) (node (lf 17114325179) (lf 140751649669156) (lf 17114325179) (lf 17114325179)) (node (lf 6510321741) (lf 8560226080294565445652) (lf 6510321741) (lf 6510321741)) (node (lf 3522841) (lf 140750643232836) (lf 3522841) (lf 3522841))) (node (node (lf 10551960982613777399830) (lf 918839882200645660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 846753704886501384) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 936856485370658884) (lf 6778560549) (lf 6778560549)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 107213926793244) (lf 1006706695) (lf 1006706695)) (node (lf 103915460059277) (lf 7822284280641524072506) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 6789167508031340363788) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315699) (lf 801734195516145706) (lf 16846315699) (lf 16846315699))) (node (node (lf 1215988393071165446) (lf 927847087293972544) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953526425) (lf 950360685840629772) (lf 12953526425) (lf 12953526425)) (node (lf 2023575) (lf 738678309751390228) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902398014) (lf 140751447654448) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253527) (lf 8264979098121896673304) (lf 1253527) (lf 1253527)) (node (lf 141300197744829) (lf 1099000916034355242) (lf 141300197744829) (lf 141300197744829)) (node (lf 1827023) (lf 936838893184614436) (lf 1827023) (lf 1827023)) (node (lf 3326245) (lf 9003074061943710777406) (lf 3326245) (lf 3326245))) (node (node (lf 15100813471) (lf 1144027563506122780) (lf 15100813471) (lf 15100813471)) (node (lf 128106595131529) (lf 7674584199774221926408) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 801730896981180452) (lf 16577798375) (lf 16577798375)) (lf 3408225))) (node (node (node (lf 1122439) (lf 123158389325852) (lf 1122439) (lf 1122439)) (node (lf 12752076942) (lf 7600959383852160712768) (lf 12752076942) (lf 12752076942)) (node (lf 15101206729) (lf 6789203536828359393292) (lf 15101206729) (lf 15101206729)) (node (lf 2089207) (lf 1153022671085568042) (lf 2089207) (lf 2089207))) (node (node (lf 14026924173) (lf 1144024269602144328) (lf 14026924173) (lf 14026924173)) (node (lf 105015911211163) (lf 140751649538068) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272265) (lf 9002749779680795328532) (lf 15101272265) (lf 15101272265)) (node (lf 141304358772929) (lf 8707718984583891894322) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101715094462613) (lf 9371864807339775852568) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 1098994319501459506) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 140748898172970) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424565) (lf 1153051262549065832) (lf 3424565) (lf 3424565))) (node (node (lf 11611185285) (lf 7822257243650597011486) (lf 11611185285) (lf 11611185285)) (node (lf 15772278987) (lf 1044938476770623496) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 936838887815643172) (lf 16846266603) (lf 16846266603)) (lf 3252619)))) (node (node (node (node (lf 1204363) (lf 734173610880778264) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 9371873817837565493278) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 6789068428839538032652) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 882808892064038948) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 1144003926154002462) (lf 11476770955) (lf 11476770955)) (node (lf 3825508373) (lf 8265096218100487585864) (lf 3825508373) (lf 3825508373)) (node (lf 9003002018649834406084) (lf 1153029266142167052) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 855781789896425520) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013756563) (lf 837753097467166744) (lf 12013756563) (lf 12013756563)) (node (lf 1432213955031851066) (lf 1004396186398179364) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1827019) (lf 1153019371074240532) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 9002947957855609290808) (lf 3195149) (lf 3195149))) (node (node (lf 12550660251) (lf 927836086473162780) (lf 12550660251) (lf 12550660251)) (node (lf 5302181895) (lf 17181597884) (lf 5302181895) (lf 5302181895)) (node (lf 1990851) (lf 1098979474886524984) (lf 1990851) (lf 1990851)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 954852741401444376) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 7822320301741961707564) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364644900102929432590) (lf 846766899294666764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449747505) (lf 1153051257985663012) (lf 7449747505) (lf 7449747505))) (node (node (lf 9887797121271134789642) (lf 900827140340645946) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1107989974287270038) (lf 116011094310920) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1777875) (lf 1153011674090078222) (lf 1777875) (lf 1777875)) (node (lf 16443613405) (lf 130854501072944) (lf 16443613405) (lf 16443613405))) (node (node (lf 116558434312338) (lf 9371657641756916432920) (lf 116558434312338) (lf 116558434312338)) (node (lf 1564831) (lf 17181597734) (lf 1564831) (lf 1564831)) (node (lf 6241755165) (lf 1153049057888632852) (lf 6241755165) (lf 6241755165)) (node (lf 3473693) (lf 140751448539216) (lf 3473693) (lf 3473693))) (node (node (lf 88521357615247) (lf 1144019866924613660) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 7674485120582419595272) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1044949473497514064) (lf 15638241445) (lf 15638241445)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 7822320309438543102010) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 8707628891700623392780) (lf 5436448841) (lf 5436448841)) (node (lf 958565) (lf 1044928579018031146) (lf 958565) (lf 958565))) (node (node (lf 13892706443) (lf 1008911876090232867) (lf 13892706443) (lf 13892706443)) (node (lf 67624193450027) (lf 950367282910494732) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 103364831641620) (lf 5973385289) (lf 5973385289)) (node (lf 141304358985975) (lf 1071986461069115440) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1302679) (lf 7600923333064909127704) (lf 1302679) (lf 1302679)) (node (lf 106115557171361) (lf 116010825220144) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600517712) (lf 140748495519780) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 1153035866970128452) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454617) (lf 6862963501421172195358) (lf 123708011454617) (lf 123708011454617)) (node (lf 7969930299079227113608) (lf 846770197561163784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 6789167521225479897124) (lf 1908841) (lf 1908841)) (lf 3514795))) (node (node (node (lf 13490004103) (lf 878296495940796446) (lf 13490004103) (lf 13490004103)) (node (lf 15973466254) (lf 7600977398250670227520) (lf 15973466254) (lf 15973466254)) (node (lf 1728707) (lf 1153019370537369612) (lf 1728707) (lf 1728707)) (node (lf 1693418338862825528) (lf 1062952877561839658) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10805682313) (lf 1144026463994478627) (lf 10805682313) (lf 10805682313)) (node (lf 7010609527555859234970) (lf 14966587440) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778333) (lf 846770198366470164) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 1153051258925187122) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 8265096191712208519192) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681115941660810297348) (lf 116011094704184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 107762877497392) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 1026915284114751620) (lf 7527136360068471586846) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 7674701293364533772296) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 140748494602276) (lf 16040943819) (lf 16040943819)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 1324114368157466630) (lf 7527172388865490616350) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 100344827939109294114947140) (lf 8781587002582412951560) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 7674647265562168016932) (lf 1941613) (lf 1941613))) (node (node (lf 13490004101) (lf 900809546275553310) (lf 13490004101) (lf 13490004101)) (node (lf 12550824083) (lf 8265069192104676802624) (lf 12550824083) (lf 12550824083)) (node (lf 64327135043605) (lf 855787292689154060) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 1153025969620500522) (lf 2056315) (lf 2056315))) (node (node (lf 936836692953890952) (lf 1008919579315667022) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 9224227823600260169882) (lf 14161510560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 680011) (lf 801722100888240148) (lf 680011) (lf 680011)) (node (lf 3293443) (lf 936852088934760504) (lf 3293443) (lf 3293443))) (node (node (lf 7969822190145161576596) (lf 864777994168942620) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111478853765) (lf 116011631607876) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 134151156957232) (lf 1925349) (lf 1925349)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 878296495538143256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 7379535393577343860780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854109071898132676) (lf 1153002877862707212) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718443) (lf 140750106165284) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476885643) (lf 864785690951942188) (lf 11476885643) (lf 11476885643)) (node (lf 1387172460663029796) (lf 9371873843126332932172) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 778329) (lf 8781713105571002810380) (lf 778329) (lf 778329)) (node (lf 17249034477) (lf 855785088431358000) (lf 17249034477) (lf 17249034477))) (node (node (lf 1946329107) (lf 954846689523630104) (lf 1946329107) (lf 1946329107)) (node (lf 1581247) (lf 950360687451242532) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 1044938477575929876) (lf 1728667) (lf 1728667)) (node (lf 3244303) (lf 1153055657374416952) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 900822184887795740) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 140753327874156) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 127555966599272) (lf 7852597349) (lf 7852597349)) (lf 3539273))) (node (node (node (lf 11074117765) (lf 1143997876691820568) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 8265069181109560524844) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 765688905285812236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657385143260479568) (lf 129749620228134) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988677) (lf 1008908582051905594) (lf 11610988677) (lf 11610988677)) (node (lf 4362543129) (lf 950340894631034892) (lf 4362543129) (lf 4362543129)) (node (lf 1728711) (lf 936852086116188174) (lf 1728711) (lf 1728711)) (node (lf 1153058959936815292) (lf 1098982770468175920) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 2080579607) (lf 7822194189957278826520) (lf 2080579607) (lf 2080579607)) (node (lf 35738356228145) (lf 1004403883382341674) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810645) (lf 90170691207204) (lf 1810645) (lf 1810645)) (node (lf 3473695) (lf 1099008064067895404) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140627843104910) (lf 1144024264971190300) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 855771899257929736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 1071984265401319528) (lf 16443547813) (lf 16443547813)) (lf 3424599))) (node (node (node (lf 40133852209157) (lf 113260637044764) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062944631225090188) (lf 9371864826031473524794) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448525) (lf 103363488645132) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 8707664936990316838954) (lf 2023543) (lf 2023543))) (node (node (lf 13892837519) (lf 1144021520621748288) (lf 13892837519) (lf 13892837519)) (node (lf 105016045559979) (lf 116009215361044) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288921) (lf 140748226986004) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 846777896961245234) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31337759285257) (lf 7600959361861928157208) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 129756532932656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474257) (lf 17181179942) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326251) (lf 8781695128555888640080) (lf 3326251) (lf 3326251))) (node (node (lf 352291) (lf 7822194193255813709854) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1062924286098276360) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 9002776810074652622884) (lf 15638241481) (lf 15638241481)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 9371846796239801221150) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082829) (lf 1153055654153191432) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1153019372147982372) (lf 7315693613) (lf 7315693613))) (node (node (lf 13490135177) (lf 927848736225869854) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376418857106) (lf 9371954901322555981888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974708232082422267924) (lf 1062952875548573708) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8255332411) (lf 1153049059365027882) (lf 8255332411) (lf 8255332411))) (node (node (lf 114359947853960) (lf 1008922871206674499) (lf 114359947853960) (lf 114359947853960)) (node (lf 12953559213) (lf 127558315409512) (lf 12953559213) (lf 12953559213)) (node (lf 1007643) (lf 1062930883168043028) (lf 1007643) (lf 1007643)) (node (lf 3547567) (lf 140750106329144) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 954849988058529820) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 127557510332520) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1062947379332612146) (lf 1925351) (lf 1925351)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 864780748853870616) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431499) (lf 7379562415175108132908) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854107422429315212) (lf 103364831576076) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718415) (lf 1153029267752779812) (lf 17114718415) (lf 17114718415))) (node (node (lf 24740957888523) (lf 918828887084392492) (lf 24740957888523) (lf 24740957888523)) (node (lf 12819308723) (lf 8265096221399022469198) (lf 12819308723) (lf 12819308723)) (node (lf 680007) (lf 1153055654421626892) (lf 680007) (lf 680007)) (node (lf 16846266557) (lf 1098979471933243440) (lf 16846266557) (lf 16846266557))) (node (node (lf 5704458261) (lf 6862900447727854010392) (lf 5704458261) (lf 5704458261)) (node (lf 140200686117023) (lf 1062972118612672548) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 140750106034196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3424537) (lf 936856487249707076) (lf 3424537) (lf 3424537))) (node (node (lf 1279072873654419468) (lf 1008908577555300380) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 140753864745076) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 17181409440) (lf 7315693605) (lf 7315693605)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 89620801110044) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 7379562422871689527354) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523156041) (lf 140746883907596) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 17181409318) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 1581241) (lf 1004392886252634124) (lf 1581241) (lf 1581241)) (node (lf 1826967) (lf 8560226076996030562318) (lf 1826967) (lf 1826967)) (node (lf 1153055660864929980) (lf 1044949469739221040) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10268893331) (lf 7379535382582227583000) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047669808) (lf 1044951123436044330) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 828752502127525924) (lf 1040479) (lf 1040479)) (node (lf 3195173) (lf 140753864458356) (lf 3195173) (lf 3195173))) (node (node (lf 106113677910169) (lf 1144026463994478620) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035269) (lf 738665108900970504) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 140753327358060) (lf 7047274535) (lf 7047274535)) (lf 3490139))) (node (node (node (lf 1188989885655097350) (lf 116553870237724) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 16040583339) (lf 9371900854828492554298) (lf 16040583339) (lf 16040583339)) (node (lf 123709085556937) (lf 1071933684510490636) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 7010591503803715354666) (lf 17114783987) (lf 17114783987))) (node (node (lf 13892837519) (lf 1008916274136809507) (lf 13892837519) (lf 13892837519)) (node (lf 103916399583387) (lf 116011094409236) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 6789140490831622602772) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1062952878098710578) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84628054252196339615170568) (lf 7600977376260437671960) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 565315) (lf 17181696048) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 1044928582776586282) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309873) (lf 1153052360450097232) (lf 3309873) (lf 3309873))) (node (node (lf 1466531) (lf 7379535385880762466334) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 7674674271766769500168) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 103365099257892) (lf 7315742763) (lf 7315742763)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 127555698196616) (lf 9371864810638310735902) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323589) (lf 6272559594774731063308) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 9002839860469435924516) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 1008895937332641822) (lf 2885804043) (lf 2885804043)) (node (lf 3422855189) (lf 9371864833728054919240) (lf 3422855189) (lf 3422855189)) (node (lf 121510330671253) (lf 9002866868873060663308) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 1153055656434892842) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 1144037463741677664) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 134155385176180) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 846774596413046804) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 8560226100085774745656) (lf 3293449) (lf 3293449))) (node (node (lf 3959676955) (lf 864785690750451740) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 130856045215854) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 936849888300892216) (lf 1990891) (lf 1990891)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 918841536568459288) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 8265006130714777223212) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 738667307924226060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976881) (lf 1153035864822644772) (lf 7449976881) (lf 7449976881))) (node (node (lf 9887652997285959254020) (lf 1144021519279570988) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16577454259) (lf 1004379691844468744) (lf 16577454259) (lf 16577454259)) (node (lf 581655) (lf 738668407435853838) (lf 581655) (lf 581655)) (node (lf 17248919773) (lf 114361826410544) (lf 17248919773) (lf 17248919773))) (node (node (lf 117108257235077) (lf 7600770210677578252312) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 140752454975524) (lf 12819325087) (lf 12819325087)) (node (lf 6510321693) (lf 9002947938064399990804) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 1044949475376562256) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613777399822) (lf 927847081589604380) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 7674476113383164837896) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 1044942876427747396) (lf 15906709733) (lf 15906709733)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 102265520603164) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884139) (lf 8265006138411358617658) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465225) (lf 846770197829599244) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 828755793683021866) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1216014781350232070) (lf 927848738507571264) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1531963) (lf 1004403881369075724) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 87970862727188) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544365527102) (lf 1062977062656868400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671546515) (lf 9371783742546483036184) (lf 10671546515) (lf 10671546515)) (node (lf 106115691389089) (lf 140751649718314) (lf 106115691389089) (lf 106115691389089)) (node (lf 2089183) (lf 1044925284241702948) (lf 2089183) (lf 2089183)) (node (lf 3162407) (lf 1153051259730493502) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454623) (lf 1008922871206674460) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668971721) (lf 1153011673687425032) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 936838887815561252) (lf 15638257863) (lf 15638257863)) (lf 3440993))) (node (node (node (lf 13490004103) (lf 139648916504604) (lf 13490004103) (lf 13490004103)) (node (lf 15973466282) (lf 7822320312737077985344) (lf 15973466282) (lf 15973466282)) (node (lf 1008921229322191048) (lf 846774595876175884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023655) (lf 882808892466692138) (lf 2023655) (lf 2023655))) (node (node (lf 10805698697) (lf 954875282128011340) (lf 10805698697) (lf 10805698697)) (node (lf 138001528610987) (lf 140752454844436) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101272217) (lf 1153011674492731412) (lf 15101272217) (lf 15101272217)) (node (lf 17248821441) (lf 9002947954557074407474) (lf 17248821441) (lf 17248821441))) (node (node (lf 88520954912905) (lf 7822347312344609701912) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 1099000916571226162) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 97867272699952) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3506485) (lf 1153052362060709992) (lf 3506485) (lf 3506485))) (node (node (lf 15369347237) (lf 8264979101420431556638) (lf 15369347237) (lf 15369347237)) (node (lf 13893197963) (lf 1062952875280138248) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062939679261065252) (lf 15906726091) (lf 15906726091)) (lf 3375481)))) (node (node (node (node (lf 1335435) (lf 878288798956634136) (lf 1335435) (lf 1335435)) (node (lf 10994520700901422022666) (lf 8265096195010743402526) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323533) (lf 846758103201513484) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 936852087592583204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624254603) (lf 1144001175226966046) (lf 13624254603) (lf 13624254603)) (node (lf 7852204069) (lf 9371900862525073948744) (lf 7852204069) (lf 7852204069)) (node (lf 8117540287063797563540) (lf 8560226075896518934540) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816699) (lf 1062947375842476080) (lf 17114816699) (lf 17114816699))) (node (node (lf 7748434236364146507923) (lf 864774695634042904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432213954964701214) (lf 116009482977316) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 2056415) (lf 846777894947979284) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 8707908139066776682552) (lf 3244301) (lf 3244301))) (node (node (lf 12550627475) (lf 954857684640038940) (lf 12550627475) (lf 12550627475)) (node (lf 98531217785703672605851654) (lf 17181696188) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 140749837697080) (lf 1990819) (lf 1990819)) (lf 3375433))) (node (node (node (lf 10000343173) (lf 954846689523949592) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 8265042159511796252716) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405666967695) (lf 7674584201973245181964) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315726417) (lf 1153055656032239652) (lf 7315726417) (lf 7315726417))) (node (node (lf 81000834017453136196747268) (lf 927848738104918074) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135252279705750) (lf 122608164077576) (lf 135252279705750) (lf 135252279705750)) (node (lf 1827033) (lf 103363622780942) (lf 1827033) (lf 1827033)) (node (lf 16443613373) (lf 134153036005424) (lf 16443613373) (lf 16443613373))) (node (node (lf 116558232961156) (lf 6862963498122637312024) (lf 116558232961156) (lf 116558232961156)) (node (lf 2089151) (lf 17181696038) (lf 2089151) (lf 2089151)) (node (lf 15101305045) (lf 9003074038853966594068) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 1062977068025610344) (lf 3490077) (lf 3490077))) (node (node (lf 105014166282395) (lf 918844280247222300) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874249) (lf 7674512142180183867400) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1062963872007028816) (lf 16443613413) (lf 16443613413)) (lf 3424597))) (node (node (node (lf 13355786375) (lf 109962102112284) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 8265042167208377647162) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 9002776796880513089548) (lf 6510223437) (lf 6510223437)) (node (lf 958549) (lf 1062942977795948586) (lf 958549) (lf 958549))) (node (node (lf 10671480967) (lf 1008911880586788928) (lf 10671480967) (lf 10671480967)) (node (lf 11585104751532957909018) (lf 1044951121422778380) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729173) (lf 855771900063236116) (lf 729173) (lf 729173)) (node (lf 141304358985967) (lf 1099008059235991600) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1237127) (lf 7822284261949826400280) (lf 1237127) (lf 1237127)) (node (lf 141300197728441) (lf 122607894986800) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 10737811494) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162411) (lf 9003056050843736145988) (lf 3162411) (lf 3162411))) (node (node (lf 15101075617) (lf 7084324430306089467934) (lf 15101075617) (lf 15101075617)) (node (lf 8560226109437932765320) (lf 7674611221371986198536) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 860263) (lf 846770199440212004) (lf 860263) (lf 860263)) (lf 3539297))) (node (node (node (lf 10268778629) (lf 837759151492251678) (lf 10268778629) (lf 10268778629)) (node (lf 4362477613) (lf 7822338327135587500096) (lf 4362477613) (lf 4362477613)) (node (lf 1990867) (lf 846777894411108364) (lf 1990867) (lf 1990867)) (node (lf 1693418338862694456) (lf 1071960076816597034) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14026907785) (lf 1144026466477916236) (lf 14026907785) (lf 14026907785)) (node (lf 9224227824150620029098) (lf 116010423418930) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761939) (lf 7010528441314304147476) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 9003083062545895768114) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349897) (lf 9371900836136794882072) (lf 101715631349897) (lf 101715631349897)) (node (lf 97926681115943859833552900) (lf 1062965522885083192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 114359947362352) (lf 876647) (lf 876647)) (lf 3506491)) (node (node (lf 161630826807302) (lf 7600923336363444011038) (lf 161630826807302) (lf 161630826807302)) (node (lf 59928820162629) (lf 7674728314962298044424) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 6789203550022498926628) (lf 16040943787) (lf 16040943787)) (lf 3473785))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 90119) (lf 90119)) (node (lf 12416491657) (lf 7600959365160463040542) (lf 12416491657) (lf 12416491657)) (node (lf 100344237589254090412032012) (lf 9002947931467330224136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742797) (lf 8707664933691781955620) (lf 7315742797) (lf 7315742797))) (node (node (lf 1253513) (lf 900827138461597726) (lf 1253513) (lf 1253513)) (node (lf 16308986035) (lf 9371873836529263165504) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632900) (lf 882808890453426188) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833459) (lf 8707746001783609655338) (lf 8523833459) (lf 8523833459))) (node (node (lf 114358739894408) (lf 1144027568137027662) (lf 114358739894408) (lf 114358739894408)) (node (lf 106115557187757) (lf 14966816928) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007699) (lf 828743699055116308) (lf 1007699) (lf 1007699)) (node (lf 3350935) (lf 1062952878501363768) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 900806791724777500) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125908377247941) (lf 122608701374532) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 17181179952) (lf 1990885) (lf 1990885)) (lf 3408193))) (node (node (node (lf 1089541) (lf 837759151089598488) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 7822257251347178405932) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 738678309214519308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943823) (lf 1153025969217847332) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 878307491996762156) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460663029780) (lf 8265096220299510841420) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 729159) (lf 9003074034455920082956) (lf 729159) (lf 729159)) (node (lf 17249034429) (lf 936849882931986480) (lf 17249034429) (lf 17249034429))) (node (node (lf 1946361877) (lf 1008889885857382424) (lf 1946361877) (lf 1946361877)) (node (lf 12953575583) (lf 116011094540324) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1062952876085444628) (lf 2056395) (lf 2056395)) (node (lf 3293455) (lf 1044939579771912254) (lf 3293455) (lf 3293455))) (node (node (lf 1279072873654468628) (lf 918836583665713180) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893165191) (lf 140753461166163) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 129754989854828) (lf 7047258181) (lf 7047258181)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 1144003925751349272) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 76969035481100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1657385143260282928) (lf 17180262438) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 13758472325) (lf 1008913531397734458) (lf 13758472325) (lf 13758472325)) (node (lf 532537) (lf 1004384090159480844) (lf 532537) (lf 532537)) (node (lf 2023635) (lf 1044938477173276686) (lf 2023635) (lf 2023635)) (node (lf 1153058959936684220) (lf 140750239547440) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1677910023) (lf 8264916047727113371672) (lf 1677910023) (lf 1677910023)) (node (lf 1441187619047669808) (lf 116011094589482) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810637) (lf 765702107344224292) (lf 1810637) (lf 1810637)) (node (lf 3490079) (lf 140753327587436) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627843072142) (lf 927853678659469340) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128106595147973) (lf 936836692550746120) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 140753058922600) (lf 15369543845) (lf 15369543845)) (lf 3473751))) (node (node (node (lf 1188963496369373188) (lf 113262784528412) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877763674252) (lf 7822347331036307374138) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085573321) (lf 882782497342357516) (lf 123709085573321) (lf 123709085573321)) (node (lf 974963) (lf 9002812842170206535722) (lf 974963) (lf 974963))) (node (node (lf 1695887) (lf 918844288233209928) (lf 1695887) (lf 1695887)) (node (lf 103916399648939) (lf 122606285127700) (lf 103916399648939) (lf 103916399648939)) (node (lf 729161) (lf 6272631656766815633428) (lf 729161) (lf 729161)) (node (lf 9445881521099733975230) (lf 8707691962986127622194) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10330428896601853558792) (lf 7822320290746845429784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231151776) (lf 134154579509296) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345474209) (lf 93469226172458) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178801) (lf 1153049061915164752) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 1071931485487235080) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 1153014974101405732) (lf 128108541542600) (lf 128108541542600)) (lf 3342701)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 12349374600) (lf 7600977379558972555294) (lf 12349374600) (lf 12349374600)) (node (lf 130305886871749) (lf 846754804666581004) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 846777896021721124) (lf 7315497005) (lf 7315497005))) (node (node (lf 1138699) (lf 954849988058570782) (lf 1138699) (lf 1138699)) (node (lf 3825623077) (lf 7600977402648716738632) (lf 3825623077) (lf 3825623077)) (node (lf 134704738771141) (lf 1071960074803331084) (lf 134704738771141) (lf 134704738771141)) (node (lf 8255266875) (lf 9003074050948594499626) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 1008922877850550356) (lf 1204243) (lf 1204243)) (node (lf 105565801365676) (lf 129756533358700) (lf 105565801365676) (lf 105565801365676)) (node (lf 104576584825608356753915930) (lf 1098959680723877908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 8707718987882426777656) (lf 3178761) (lf 3178761))) (node (node (lf 2080612379) (lf 1008893184392282140) (lf 2080612379) (lf 2080612379)) (node (lf 8412634141899923931268) (lf 127558315638888) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1098976176351641650) (lf 1990887) (lf 1990887)) (lf 3522881))) (node (node (node (lf 1409392645) (lf 864774695835664408) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 7527136367765052981292) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 1062937482385784844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 8560226089090658467876) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 42333143932939) (lf 1008900885470511148) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416606359) (lf 9371900865823608832078) (lf 12416606359) (lf 12416606359)) (node (lf 679959) (lf 738678309348737038) (lf 679959) (lf 679959)) (node (lf 17248985325) (lf 140749836845104) (lf 17248985325) (lf 17248985325))) (node (node (lf 1946329093) (lf 7084261376612771282968) (lf 1946329093) (lf 1946329093)) (node (lf 1564859) (lf 1098994318561935396) (lf 1564859) (lf 1564859)) (node (lf 1810525) (lf 8707718968091217477652) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 1044942878306795588) (lf 3473689) (lf 3473689))) (node (node (lf 1302559) (lf 1144016568389681180) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 6272523563778688778248) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1062953976402378814) (lf 7852564549) (lf 7852564549)) (lf 3408207))) (node (node (node (lf 7231862348606289805445) (lf 107212987154460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 7527136375461634375738) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 765688905688498188) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662515) (lf 140753058463782) (lf 16443662515) (lf 16443662515))) (node (node (lf 43432789794827) (lf 918839888039215168) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953526425) (lf 116007872282636) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 1153049057485979662) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 1062963868517138480) (lf 2089087) (lf 2089087))) (node (node (lf 10671562903) (lf 7527109335172172431384) (lf 10671562903) (lf 10671562903)) (node (lf 175926222979120) (lf 1062965521945559082) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 103365100175396) (lf 778271) (lf 778271)) (node (lf 3227941) (lf 8560226103384309628990) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954585) (lf 954876376337989660) (lf 123705863954585) (lf 123705863954585)) (node (lf 114912455598217) (lf 6567779555349635563528) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 140753461575790) (lf 7449927719) (lf 7449927719)) (lf 3318163))) (node (node (node (lf 1188989885655097348) (lf 116561319460892) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16040419471) (lf 9371954898024021098554) (lf 16040419471) (lf 16040419471)) (node (lf 14027432137) (lf 1098955282677366796) (lf 14027432137) (lf 14027432137)) (node (lf 2023667) (lf 8707691958588081111082) (lf 2023667) (lf 2023667))) (node (node (lf 9597722761) (lf 1008916274136809539) (lf 9597722761) (lf 9597722761)) (node (lf 138001394393259) (lf 936830091924209684) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564368585) (lf 846766899831537684) (lf 14564368585) (lf 14564368585)) (node (lf 17249067233) (lf 1098981675117740082) (lf 17249067233) (lf 17249067233))) (node (node (lf 10330573028832560988168) (lf 7822338305145354944536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1614019) (lf 950360688390766642) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 1062942981286101034) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195187) (lf 1153055658985029712) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 7527109338470707314718) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 882808890184990728) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 855774093315014692) (lf 7449960491) (lf 7449960491)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 89620398440472) (lf 1204359) (lf 1204359)) (node (lf 15570763912) (lf 7822347315643144585246) (lf 15570763912) (lf 15570763912)) (node (lf 114912724033677) (lf 666609713886167052) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1153022670682914852) (lf 15906676941) (lf 15906676941))) (node (node (lf 9597722763) (lf 1008913529518686238) (lf 9597722763) (lf 9597722763)) (node (lf 7852154917) (lf 7822347338732888768584) (lf 7852154917) (lf 7852154917)) (node (lf 134705007206549) (lf 1153025967607234572) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056379) (lf 828760191729549360) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 711652306021744664) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956063) (lf 17181696160) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 8707664924895688933396) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 8707800052675719594040) (lf 3326217) (lf 3326217))) (node (node (lf 10671579283) (lf 900814488306286620) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 130856850522222) (lf 5302198343) (lf 5302198343)) (node (lf 1925315) (lf 1044936279357980728) (lf 1925315) (lf 1925315)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9371810775139363586092) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 6567779557548658819084) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449944145) (lf 1153049058962374692) (lf 7449944145) (lf 7449944145))) (node (node (lf 9887797112474035109892) (lf 864793393975787578) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 104465954128022) (lf 950352988990685192) (lf 104465954128022) (lf 104465954128022)) (node (lf 974871) (lf 6567779558648170446862) (lf 974871) (lf 974871)) (node (lf 17248919741) (lf 127555966140464) (lf 17248919741) (lf 17248919741))) (node (node (lf 83572884127876) (lf 7822131139562495524888) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114325179) (lf 116009885581350) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 1153035863748902932) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 1062963873886077008) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777367054) (lf 954868679756480540) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 8707493781512778776584) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1062957274937262148) (lf 16443580645) (lf 16443580645)) (lf 3539279))) (node (node (node (lf 4764803079) (lf 107214866432028) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 9371810782835944980538) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223439) (lf 7231889365801174908940) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 103365501911082) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 954868685058244672) (lf 10671480971) (lf 10671480971)) (node (lf 34638576115755) (lf 116011094343692) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 801728704534691860) (lf 1777753) (lf 1777753)) (node (lf 14093884494345342271550) (lf 1071984262045827120) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237139) (lf 7379562404179991855128) (lf 1237139) (lf 1237139)) (node (lf 141300197744825) (lf 140752455024682) (lf 141300197744825) (lf 141300197744825)) (node (lf 1826975) (lf 1062939682751217700) (lf 1826975) (lf 1826975)) (node (lf 3211559) (lf 1153052359242137662) (lf 3211559) (lf 3211559))) (node (node (lf 12953329817) (lf 1144030862041055260) (lf 12953329817) (lf 12953329817)) (node (lf 128107132035209) (lf 936823494652772360) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 765702099828031524) (lf 16040911047) (lf 16040911047)) (lf 3473761))) (node (node (node (lf 10268778631) (lf 139651063988252) (lf 10268778631) (lf 10268778631)) (node (lf 15973302414) (lf 8265042170506912530496) (lf 15973302414) (lf 15973302414)) (node (lf 696403) (lf 8707664920497642422284) (lf 696403) (lf 696403)) (node (lf 7852597305) (lf 936852087995236394) (lf 7852597305) (lf 7852597305))) (node (node (lf 14026924169) (lf 954875284275494988) (lf 14026924169) (lf 14026924169)) (node (lf 102816351084699) (lf 116009483894820) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 765693303735009300) (lf 14564270233) (lf 14564270233)) (node (lf 141304291655872) (lf 1153035865762168882) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 101715631349909) (lf 8265069170114444247064) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 140751649783858) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 101165807632432) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522869) (lf 1153052362329145452) (lf 3522869) (lf 3522869))) (node (node (lf 15369281669) (lf 9371783745845017919518) (lf 15369281669) (lf 15369281669)) (node (lf 8634004080183119200394) (lf 1071960074534895624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1071946878650023972) (lf 15906726059) (lf 15906726059)) (lf 3408249)))) (node (node (node (node (lf 1597579) (lf 774702701744513048) (lf 1597579) (lf 1597579)) (node (lf 10994736881380184383522) (lf 9371900839435329765406) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629957) (lf 7010429357724455305228) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1044938478649671716) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 1144021518340046878) (lf 10403045515) (lf 10403045515)) (node (lf 7852204053) (lf 9371954905720602493000) (lf 7852204053) (lf 7852204053)) (node (lf 9003002018649834406036) (lf 1153035863212032012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 1098976173398310960) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 900803493189877784) (lf 1220629) (lf 1220629)) (node (lf 12953575611) (lf 122606552743972) (lf 12953575611) (lf 12953575611)) (node (lf 1826971) (lf 8707691946493453205524) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1153049060304551992) (lf 3293453) (lf 3293453))) (node (node (lf 12550627467) (lf 1008900880973791260) (lf 12550627467) (lf 12550627467)) (node (lf 13893181639) (lf 1071984262045827155) (lf 13893181639) (lf 13893181639)) (node (lf 1597603) (lf 104466222415934) (lf 1597603) (lf 1597603)) (lf 3408201))) (node (node (node (lf 11074084997) (lf 954870333587488792) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 9371846803936382615596) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 8707601870102859120652) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315726385) (lf 93461709930534) (lf 7315726385) (lf 7315726385))) (node (node (lf 9887797121271134789636) (lf 954865381221548067) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135252682408086) (lf 950373879711924232) (lf 135252682408086) (lf 135252682408086)) (node (lf 1777863) (lf 103363622862862) (lf 1777863) (lf 1777863)) (node (lf 16443482301) (lf 17181409328) (lf 16443482301) (lf 16443482301))) (node (node (lf 116558434312324) (lf 7084324427007554584600) (lf 116558434312324) (lf 116558434312324)) (node (lf 17114325151) (lf 116009885630506) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1153051256911921172) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 1071984267280367720) (lf 3522845) (lf 3522845))) (node (node (lf 105014166282383) (lf 927851479636181020) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 1153002877594271752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 1098992669026058320) (lf 15906676933) (lf 15906676933)) (lf 3473749))) (node (node (node (lf 13355835527) (lf 109964249595932) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884109) (lf 9371846811632964010042) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223433) (lf 1153014972490792972) (lf 6510223433) (lf 6510223433)) (node (lf 16443662549) (lf 1098971775351783466) (lf 16443662549) (lf 16443662549))) (node (node (lf 1171591) (lf 1008911876090257472) (lf 1171591) (lf 1171591)) (node (lf 11585104751532957843482) (lf 1098994316951322636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385241) (lf 1062937482922655764) (lf 5973385241) (lf 5973385241)) (node (lf 141304358953199) (lf 140753326932016) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 141300197728417) (lf 14161510448) (lf 141300197728417) (lf 141300197728417)) (node (lf 1585320401457348696) (lf 12617777190) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195179) (lf 1153049061109858372) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079192) (lf 7379472335485979164702) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262138234951729288) (lf 8707628889501600137224) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 7231889378995314442276) (lf 860261) (lf 860261)) (lf 3195235))) (node (node (node (lf 1122437) (lf 878304192522305566) (lf 1122437) (lf 1122437)) (node (lf 167130062790700) (lf 8265060184905422045248) (lf 167130062790700) (lf 167130062790700)) (node (lf 1728659) (lf 8707691942095406694412) (lf 1728659) (lf 1728659)) (node (lf 13872483031964266987576) (lf 1098981674580869162) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 14027071629) (lf 1144026463994478659) (lf 14027071629) (lf 14027071629)) (node (lf 9224227824150620029082) (lf 122607493185586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761931) (lf 8707628896098669903892) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 1153055656971763762) (lf 3219847) (lf 3219847))) (node (node (lf 119309428072601) (lf 9371954879332323426328) (lf 119309428072601) (lf 119309428072601)) (node (lf 117111747322053) (lf 1098994319904112696) (lf 117111747322053) (lf 117111747322053)) (node (lf 843843) (lf 127554087092272) (lf 843843) (lf 843843)) (lf 3244351)) (node (node (lf 161635054706722) (lf 7822284265248361283614) (lf 161635054706722) (lf 161635054706722)) (node (lf 44535388872717) (lf 1153029265873731592) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 846774597486788644) (lf 16846250155) (lf 16846250155)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p38332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45c09e41ff97ae07fc5f147e7812202d20ffc75d0eaa00145e981e103fe07f42be85cf000e01646028bbb115208843f348a9800a2f4c11c87e784de2f720ffc00517a607840ff8bd68fcb16b47bd476f89de13523b2c04b1f691d7e0cf819d00491c6e402871a83f707a40fd47598a8e1b1a399c7610506080237cc6f900111c360ce82fe8e0f1d5440187038ece09fa37ec6fd00111bfe06586fb8d821ab47be439386de10841c946cd86da16bc242837c8d8b07a402481fa883f107c207852c8c131c3439945eb8a4e10aa0f3c6c50a2e1b32028c36f072500160f3800505aa07a402885eb17da22b45f5864d180e0a7c304464d83d23f822f5c5eb17e118265de8049022e07ec2c3828c8bd701440f3800505aa0b34187405183ce08dc8078bdd00a22fb45f8825904b62ed460180930bda17aa028c0512012300a028c60917d6403c5ee823703ce001416a85ed17e209645da80930c9a301c14f8bbd00a20882326d00517e118260f38237201e00145ee8bf104b22ed4049825b18060b5c5fd8bdd0bda2f5c110875f0dfe1d5c0ff81fd0b9e01646028271177517ae5ee820917ae30042e681ff200208822d1c7070fcd088e401875483cf07945ee900f03ce2fac0f2900d17b900161118beb000a2fb41499006800b00148079003000b00141118beb0b46011402681f700922ef414c8bf1180e1af45fe8bb5180610a420188a88b4708246008be303d23f7a141c7030eb1044610f85ed0eca160438387e4800b2f8c0f48237000a402c5ee4005846e08246008bd70b9a088c5f581e9000a301408881fb0b4617042e385c518062ff460385eb06da19342c08ff90fbd04461118beb17c601140248bb5177a092414c8ffb1805001611b8bd704462fac0f4826f177601640fe87550eae1bec37f87930dfa1dbc3ef800503f6009c022804d00922ed45fe8bbd01220db40888008800b08246008bd70b9a088c5f585a30b82171c2e28c0317fa301c1b6864d0b020a0c32e8609000a0df2456c1e905220a4c5de8c07009217140fd422397c607a47ee8bbd0092088c0fd85bb0b8222b46004fe39fc62f7210fc5ed043d17ce2f985f50a59088e111830b17e1088e8078bdd046e3f745de8bf104b2096c5da8c03012617b411180518ebe1bfc3ab811703d20a34329859b00922afc5608bd703fa014402c80251776028c04f852d0a8a04f2801cbdd046e400c5f150158eaa200c3b350138b42009433a901182ba0afa7eecfdd17ba4034807c24d17e140360f4900d0b0a161c5f882e7051a006c11a500d83d207ec006800f1fc60a342ca82349fe30b9c7f8500b847608f45da8c03008a17040fd500984b62fc27eecbe31fba08dc8048bed200708245eb8c010b9a07fc3ab86ff0ebe400c10f8bb50bda09746015009853e401e5f88c07200b1acc6044fdda00a2fb414f8fdd180d40165f181e904122f5c60085cd03fe1d5c37f875f20062ed402281fb0b82300c2f6823d043d400e049823b04393f765f181e90b8a193c0fd8013004e01140268bb517fa024c11d821d0eba1d7c37d86ff0eae2f5c1b681ff0af217242e78fdd0b42301420185f1180540063ab8fff900a1d7a7fec6bd18053fee60386bd17e13fe637f875703fd3fde7f687189feb0dbc02685c7071d3fce37186f687230dbc02685c707213fc62fb82349fdf078c0ff4fed90061d727f5c5f70c3910be26182be885310bc28a84288e3f1f3c38f4fe98e3a1e5e3f987969157193c146420583c608123a7c7f30e9d22a64558291052a2fb45e981fb17c608244548c009fcf180405382349fcb045c32782e705193f8e1738bf09fc31714327828d001e07ea7efc1fb0b8222b631f8c0291532f5c2e688a9115a009c022804d00922ed40838bfd177a169c7ef8bdd04de18e46024fdf81263f7437d875503fd3f7638c8793017a04c41be47e18e061f842c04fdb8a7a13b42b9420183ca01641004fd990161d027ebc5d11f153f562dc85e69fa716fc3614fd18c9e198a7e7c45b0bc23d8a101c05504053f3610b820f1f9716ec2f347a3814e14b2385c7f90ff61e222b5c5510ada15ac372852708811c263fe87ff0e121c2c3d18731078612d40b64fc98fde1e8a7e3c55109e611cc2b94fc58bc224c27e1c0190016170c1c84fc18aa211e427684d49f7f154423183ed08853ef66fa83fd1be53c761e883c709a93aa675486430c823c72754cea90c7a3aaa7ddc5f90c5d3ee6350869f0b413ede7c681c907c7066401242038b9a080a1eec3e3097e0f727dac36f0932170c1c946e18dc21bda2fcc5fb0bf214b27d9c4f7030d3ec627b81889f5f1f4c7d6c8070f753eae3de87fb0e713ea629a81a50aba3e9e39b88070fa53e961f384068f6b1c2c3da44b1896e12c43694fa38aa60e7c1f6846108853e8611382789f3f1a5c113830b06013e761cf855108ce110a7cdc69d0dd13e662a8846d0a7e15c27cbc6970d953e562aa86730d3a1bb413783009f271d0440587289f231b4c3a387db10253e3e33a85a08317180429641818316130c0c042fd85da029411a42fb85fa14ac17d4f8d82aa065c0e44f8b8b6e179a7c4c2c706913e1e30986170b413e1630a86190b413e0e0cd81c289f718dc3198f3c894b11dc25284fb09153e062a484d90a62157a7bfc1c3032e04da7bec099013a14b27bdc1e103e1) (ReplayFast.packedGroup 6 0x4a480350ad8a9e42b2886c54f069a1e143c4880b0ff61d043fc81b3221712dc34051099ff21e1a883c3771ebd441629c90c8a2070e5c1e151018c9643fe3fc87fb0fd543f60ec8fc6a1f704c40d350f988ba117c22b8a2f145a3e8c51847bd82621ef2382c0090f9e1c1287bc535031e41fe2a7907ea1eb05140b5449f88f2151424f4bd38aaa2f4a39bc7d3100e1cdc0d450f382a63ec2878c66521df054c26a50ed878643ae7e4872ea1d31fe4869c7fb21a5439e0738f9c8f5b202c3d650e58bf205c62e8862e82cf05c42558166a1c7143428081a6a1c30a640d350df82d6437683b8788a1b711dc26e81310cba14e4245505d88f241725f6c47917d943662a49093205340a47c447ed8fde1fb286bc5470d8543561c1849aa1a71e241a750d1866243360ad90cca19f06340d350cd8336432e2ab80e30391425626f9094a19304a40d34fe18a9e3f827a8c6310c6e3d427efc313028a0d247ef900ea18f411c0b550c58d16430e18c8f918a9a3e4285ac4eb21694306852867ca037153480d50bf8aae056c0cd81c8a17b17841e150bb8326420a85cc3ed0a5942de09980249fe3138c7c0865d1fe142d60b5875d0cf942ce39a81a8857304c429c865d0f790ade15b84d305713e467c881b2a12f19cc2aa86f1212d42c606f810a97a70ccc5e950af8cd20c5480d50ad83663f7c1a650ab823e069a7fdc5491ff6424a854c8070e6e069a853c0891f6142967d687f680e301f40388024a1470b1c850c65d0cf91dee403877aa13f189484d509da04a1fd23e1c80b0f8612e284dc66d0ce2168224fc4f1093d365e2f08d968f1f1e443c7509990221ece3f787b2a12f1a443735095825205aa849c4e30a6a157a848c6f521193e0e2ab83391f05423e377908d8a8215d2845c4e72113178434050219f7240822adc4e108be156a843c0e51f45408619782ff06020a1c81050859efa0092841c127034d42062ab908097fb155c1938bfd00b6071a5fec557064e40bc5fe8197004942061918f82a077039c7d1501d8a6a40723ecc7850f1a202c3ed87410fb240ec0d94bfb88f22fea83fd01d028a1f740d987498f221d2283ec53f08e215ca83dc53509ca40740b590798faa41de3fd872ca0eb112c1e1507389721ca440587c2a0e31e143c6880b0fb61d043ec81b30a06157a7f0cfe103653f6e7ed8808a0df155c19a8f829813155c19a8c08a0db155419681c30a561b9a818d0310e8141ae2728549032a41140d950698d361a642d05067808604dc00d80caa0cb11f434c8654a0c70394221506188f2150c24f505f88f2127a82ec37f0935416e23283ed084d41661f2842ca0af02ac0d450558352414e0558102a0a311e424d504f8fb61f62826c5f1157d412e0c981a6a093069c823cff90e553ed60c781451f6a06ca822cf9302d5410e0a2900ea08305641d184d4a07f15541a086e6a07b0cf4795503b8956157a81cc6250c52168281bc33d0dcd40d609487bd88ee1ef2819c0cd1f2a10ec0c684b5036140162a69004a063202c3e8502f8aae0c9c0ad81c2a00b157c3e8880b0e822024802473d8fb61cf40d3502d8332035c0e047bb858a1eea803c4df08ee401a815c34920531f643ed878c8f7711dc26f8145025a05ac394872b1016201c3a087bb0366140c24550238a62408a813c7d1204b202c4045023825a402a80fc3310aae407a810c2330b41407e0ad8f82a03b13942af501b8da6202440590198f0a0d2280bc39f07c1403e2a78313032a06ca806c7bb0f3f201c3cf500b88ee136424590099f5e3e02803c48b02d61eec403872aa00b06cc25b86d2a0070ccc37347bd89161ef43fd8739034d3ff62e886e48e8f1f6c3a34ffb9f4e069a7fcc8070e6d3fc633e8fe38fb21f6c3ff4fe186923f7e3a08fdb90161e127dac1a70e82202c39a4c09829e3e0a603c5511fb52ff60cc81c283e300e40f84bed8a860dfc24e4beb859613ac0b74be380d61d563aa88030e1d2f4e34e8bbd8ce61b9a560c5950b32046c14647818086032a3aec7ff0e631f6c398403586361e643c18780800b302401a8beb000a2f4c14b875d180d2afe2da861c915307ac04d825304691d763598bf08dff097c37f4035806a3f7a10fc5f70136095c11a40359fc62fc416a82eb05d22f8c0028bd3047200d45f681e105360a745de8c0711522afc0f8874b10061d7410f8ffc957f00145e98abf15822ff2601c0a50a592ff62d985ad17fa300c025841f1f693f7e01a8bed000a2f4c14d829d177a301c602c1ed18093f762f78c008ad712fc260856a980b045c4554c01812a08825fdc53d093d1bfe02186fe882314b47be841101952f767f6874a97af088c3a54bbb81962ed620984230a5922b61d083e08ca3045c308c043026d1256208852c83ff17b4308417b8ba616820b9c3a30049017e1b6848506f500d65eb8be303da00145e981e1157e2b040ff88030e962fc45dd88ad03e2009c0008003007200d40188bfd177a2ed41b78117026e04f40bd817302ee12545ee85870ca619447be84d5004a0e8c02f838f082214b417481a1055a071a5eec11703da00145e981e1051a0b5417381fd17ba1d5c7ff821c915b00145e985b1115a301a5ddc1ed000a2f4c11b82450472091c5da8bdd1806026c7f848ad800a2f4c2d68ffc915300145e98027007200d45fe8bbd0932)) (q (ReplayFast.packedGroup 6 0x24fc164893f1142074c4ee8145132a13f4275816f0e621ffc8d08a3309da3e543778a370cd21a042f08005011628b28d0c1d313ba063c49f85390252451a452d04b1445228649f8a35059224fc4ca90930faa41dc27e8621824e059a27ec995127e46840e989dd05920e768d28a3309da3e543778a370cd224fc0a2818f0a9e018c27588a51142049c0b590b50e521cc482c865b0cb23f6481287ff0a0213f40d886810da21f0c02985dd0bc2188c310839d0b01469649f814500c614e40949059059242528bdc6ef22f541660c79058a3471bbc5e951a1a32e28cc49f8995146a018c164918ea33f16e41c7519d8ba21bb28c7d0930faa41dc3e287d30f521f443d6853509d6049c0b584b5096e19f434086570bb617848c78a2d06ea13bc82e915f145e28c41f38405233718c421a519989de417a8cbc995127e28d484991958fa6464e7d690daa32341dc3e284eb221642528c7c5db0bc20f74516518d81ea01fc3f7518b8c3e09ea8a9d1530785462604d80caa2eb45d433c50598e521cac7ec8ff920b1461e2f083c4a30b176c10b51618f8a45848b983752307195c25151818bfa08d28bfc04d22fb171c0fd517b8ce645e634886e6a2ef3f8c2b1517589660efa8b9c5e10d0545c63ea8562a2df3f643e88562a2c31e843e285e1077e454e2598680a2a313ac2b151258d221b92869c3e70869424e29a9150a0f7012c1c74fb79f6e02e2838c3ed088541660d881a5019a02ac0835041881614b281ac4350a16069a819c6230869402e2dc838a9f6f002438e4fb580d61bf637e87109f5300f4020849c9f2b14f42b84f7f82ae0092600c32f20652ff62a590589017152c8b0480789e2454a24dc4790935079616290d28223079408847bd8a721ef2402c15b17f9200e2a4907a8ff7152483847f98a9e3ed23f9c53920691f662a487d88e1313a438447ef8aae3eda3f1c5491f511f7e2ab8f7e8fb7065489247cf8a62402a3ddc54f0f751f361978f9483e316cc0f847cb8a92424a3e4c55720811e460f18c00836b153c0da41fd83c607f22b1c5490ac508860f28220843b079410e422583ca08921bcc36d06f10dee1b6837a86fb0db41be448d88ee123221bc54b086d122e23b848a890f11dc24345618a921582369c54d0da506c62a781b0836f153c0db46d58a9a1b52368c54d0da11b662a686d88877152c21d44358a9610d221cc54b08711dde3c887768a1f1f6c28740098fe60022389c7f30e251f1e40287c68dfb201437e4795900a1e523a6c8050e991eae3f787aa8e031fec38047c58ff61fe23b9c7fb0ee51e6e403879a8f53201c3d44771900e1dc23ccc80b0f891de640587788f071e0c3cc439d8f9e0e72393c7cf0e4d1c563e787148df3200c37c472390061c8a2c0c7e30b011f1e3ef85808a1f1f3428747c58f92143a3cdc7cb0a1d12e63e384b88e031f1425c439d8f360e72004c701001145b633490c38d160654861516b8b9a08122adc5490ab506ce2a781b2a2a313942aec5490ab9435600d828ca0bb13bc2a1905c8daf153436b50bf8a8a43527fec5551ff941f62a8907ca11f155484750918aa24242366c0370d993f760f28fdc9fa317147e848ab83da22aa7cdc5551f350e2e1b7838a8cab11f432a42fd83d60bf208ec47f023915de2a885768aeb15442ba45738aa215ca2b8c5510ae1128e23c84a2893b11e424e44a188f212821fbc37307ed0e361b7838c871f0dbc1c744438aa6110a1d5c371075508d60f58234888b154c22244418aa61102223c553088d11262a984488ddb155437646e58aaa1b92374c5550dd10a360f6828c838f155c0e341c18aae07020e1c557038507162ab81c48dcf155437346eb8aaa1baa84bc4f322a1419619890be86530ca484b466d8cda419210fc1eb043d3f9e0f58fe69f3313cc7cc4f8d8aae3e328b4c14d0305459e0738fbea2cb056c19d81c98aae07228b1c3a109a945860d8850b086d457e1cf846907c143e622b90f901ce28c28aec3ed085541ae0a2906aa2b71abc214515988de0f6a88ac68b0da6056c88a50d588f2198486a4ffd8ce23ff2888c12d2221455e2a9839f09a9455614f82a11c1d454e0c28189026601c2816c557205942ce2428b668e831d0440590b2a2a3154429f846d0ae5453e0a98fb28f3f1e7c3d4514d831e069a801c5550d3a400a806d00d077d40762a4901ca297429433f514981ae0374012455f8a92157a8a3d04902cd45160b7875d0d01450e1f6853f08c610928a0c54f028a06ca89fc5390252412a89ec453220544ee22f86489fb73f6c1a346958d2a1a4c2d0513988ca109289bc5190a561b2a3d0c7fb0f4144d683c81668e7f1e4439f51338a7204a40b39047209544c6071810aa15f153434590aea25f1a043fa88099016153440486d2a11b1544846512d8a6a1a2c0c98319200b4014895c4ab225312a47c851278ce6155430f833d0dd9416632284350c0a416281bc6910aaa19cc81b512589c61a2c18c9004a247053c0e590dea0c7155c1cf846920c5437e2ab833f21bd44762ab911ca2431a445dec557067e2ef288fc0ab081144761a081c2a2370e9c88cc0c70049122623b8488a22f155c2a084f5039e15d288ac5570622437e07181c68937126c82e83830c39434e09390df069d1cb60b790d30e59444e093853922231974803510f8a72) (q (ReplayFast.packedGroup 6 0x28c2915c5e109ce19a42a683e7072e188c21a87b10f66486c40885070da1489e0b082d1244d48a60b09221042a13d483e5207831e06ca519c1311a592656519922102c2085427a908f146e137433489950cba436c7d687f70cf2481c2f08a2d011a487a913d22102c202348795225890e488e8528678a37b1ec440791bca4371f143d087010d020f0c0a082c32435488610a81d902c1480690081b0a43b45348fecfa70abd45c63ff90f1a09e157a51ac7c50cf9277634e86ec842b28d40b091fd22e2265429a84f109c6157c3ea87c50f42085432b849913ba481c8788a2d08be178433c84b324420f0a90dc063031143c6903816109e211e404690f11f61277651a816122e2265429a84e30abe1f4c7fc811f243508560b091fd22e2265451a853509c6157c3ea87a10fa6047c2a284f120a20dd410a8a2f08ba48744ee8a2d0bc2481c1e2922180c6487e0a9818893bb28d40b09171023e265429a84e30abe1f4c90e8ff9011a481c7d8814f13b948767fc853502c2486e0e589dc88830e7c220421582c247f4278854520a20dd48b88995146a14d4271855f0faa1e8409a847920ba0e1c51681fb08be178490383c5077e018c1ca83971462054c2a984d50cea179c10a517182c247f42a284f1146a127482f83750cae138c90e8a2d08be178490d9170a43b05848a7c08d05a2453a830c54320c2127432b837522e9486e3e287a122e948661f38798a42f134c0c25215872e434a909d1490391484619986eca41f0374030520d810e0602905c2870ca948262e38050a40f0b440b052058f661f5a901c14f0311480625a8436a3ff113c86951fd946a28cc29884d9132a46542af49dda29a2772878c4cd09a243c41ef85db0cf147ee311843b087212d428581b0a3f3187c37651f78be218728fac3750cae41428f9c6ef224147c62678448a3df149c36551ed8f66204436b51eba182122a8f4c047071d426621a90990da1479e26981c2a3cb056c8f1c33b038547860ad8673067e0aea8efc5270859477633a85d8a3b702ac21651d98ce60cfc37651d78f561cea81fc691207d471e33491c6a3ab005c09b51d38d3a1b9a8e8c7b30e89473e34a852ca39b1394096850ea3970b240b591c9896e19f28e3c6230da147162ed83dea3870fbc2d051c1a1b6197486051bf9f0e0fbc21251bd886a46ee28486d0a373143436951b784620c028dac085070a0f6a8d9c6ef206d46c6164865d025a42d27cac4ed1f2946be33486d0a35b066c0e451ab803604da8d2c62d0889459e3028646a2371a2c82cc6690da540361ba84289eff17e421f83f694470e7c221493f87e2109a451c397086d0ece1f7852c82c3058480683b3145e228c2a08fc708b628b2453c0970195228e1d98a2f201a265429d893f03a627740a281610896116c516808b09d6049c82c82c902d50f060ae8f7e876740340b083b320fa12fc84b8a2d08aa459c51843b3927e40340e989dd028a265429f8161089646b451883ed235628b427485e10766018c07a80fb1f7e109c1ca837507821e94093860902d10ece0b0844b201a14fc8d58a2d235a28c41f681d313ba26540c78551127e228c45391a5146611e427681271f2a1bbc51b866907660c64511869701ce14b47df81070132067488d43b389d205142a781b31f221d0c28390770e020ecc0b451ad82c211548d58a2ca2b741741bf915aa35740347cc808b03a627744ca893f028a1bbc51b8669234a28cc82e91a9824e195c16490b4a34b24fc275900d03a627740a2899502c2112c29c91a5025241640b451a781ce042a8c7c145031e06c27d7cfaf090d4456356852ca1f314d42af818f0fa23f640d8500d946a43e40b048a5a04e157a3f8c0e7020d1f8e1bb8489080a15263d587be8a1f14c432e862082c324fc1648160873b14dc3f8416182c215241ce8471145e11cc516846b146224fc27485e10fc6469c1cb854b07ce05ac25784b7028a277480f8a23132a14ec0c987f1146613b48478a370d021a2c28787fe8fe30ddc80684888fc70e5c1f387290e5e1eb47e48435077e188c1bb8a37146613b484747b5886a19143da87f08f3f0efc3cf84048a93058449f8a3509ca45443e887d50f5a409483b91a90a9205a403187e28a93050425a84b7028a277480f8a230a9228dc19f8673038e070c06680e50a5628c48c786ec8a93152488a47e3a35224fc51a91510fa63fe43e88fd909ca05844ca85350fc622928d4c93f234f049c4ca51a182aa00928cbc52908911f8e0c781b10fc6414e0669052914b277480f88a4a31f187c21d51318bc236ea1cec93f05920e725e3c5c3071d0e760b0839d178d43b61f684409b2b187c066839708750e7603181611b2a26541ce913113b936568768161178f36545e3820d011636ec2f08a2ca1db28d48cb8a3300c624fc8c78994914316a47bd46218aba3ebc24544fd82aa04720b0c93f0592058427e8995127e13ac31081d308e611ac4ee8a2d146205142f0839721da05ba310c93f146a424c3ea90770c41058649f82c909fa265449f84eb02c2074c2b7847108e611ac4ee8a2f145a28c40c7814507ce0e5c093816b0e523f643d681b3086a0c4430f8623146e1a44374416189fa03e44ca893f146a077c29a90930fa63fe4450816120ca2292450d0930faa41dc275812702d51606382858089fb) (ReplayFast.packedGroup 6 0x41929a4c1d706c52a3e22e8a8e9527114422a8a92951f115c22f8a8ea68f33946ad829b1b394d161c38424a39f151c8e75343822a027c012534189c2158a818c95720ba2562253c4a7096a157481881b2a67b115c311933d0da212a4259855d267f481421a533d9022204c3d9904f086a129c2ae533b8a6a3c5e815855e9e2b31946f6824b1d710f4e02085b907a60e3a753cf171d4e18fc78a53398bee1704128861c9b0737246c1863f1b894cde127804501954cd62f0885ea13b19a484e53338fda1f5a998c5450a8e0142997c3ad0bcd4cb62df85c303cd4cae75f8e25048a324a70fce791c3e08e475b53299c3e322c1228eb6a64f002c00b8138a64b138c22e9276a647007c00980caa6431784478531fa63a117c22e88e6a63b23c422a89048c431364310531b839a070a98cc4630ae14c5e2f08f40a62b076c84842ab8cba0aaa989ce1d1912091475a4fd39d423abc1498291051e3b8c68892851bf51dde2a286611fa64142155d0db02621f043bb82aaa623379471c823d1bf14c3e6208e39049237e2986c2971a854c2e6fd8c43049238ea984c28f1ab53a16739828f1bcd325e7428ec7047208f411d8e271eaa427c64b5275a4ea1a02921d24321753ba67508e0d048e3bea6eccdd91dd2090411f8c769dd3381c1218c369bb339946ec824b18a11cf632b82a70e7a1dd2689cd131dd23a7411c8e069dd308f41208de89a27399472982471bb133ae6898ee91c160a7c6754ee9853a0a6c68c4d139dd2344c1508dfca60f4c1c61b823918c14c1e11f823b1bd14c166288e53048a37628a5c65d22954c0e021813ca60314ec05981aaa5ff4a447bd41ad8a7a13b42ba41a38346140c0d652fd89c6157a97dc11f17d94be6299855ca5ef14cc22e855ca5eb012425152f38092013424e51779da603fc638508989c6117c8bb9088a5e313ac0b552ef8a1210d2976c7c521154bae276853d25cf4144973905ea5d3417c828811725cf012c09b52e58a2e1464180509d8cfa427436852e3888e1114268852903912fb62778beca5c317d41fb52df8b1a179a96ec043008e127296dc5e11ee94b6696181c487c716d410941c5a292056696181c7038a05641f152d7a1361baa96ac0d901be009293fc07f00e6009284fc04524fd41a683486e98dce427c37452d389ca157a953c1d1254d4b463459258a59f149c21252cd83360712965c5fd0c5d4b2623783dc81c30e9c0708442a58f022c1ed4bd78b523dec5eb8204a4fb1654331435586aa49f2962c35b1de14b0e0cb815503854b063a9837889fb065c27e52bf828a498295ec22704cd4aee2a3861b0d914ae60cb852ca18f431c85d52b7889e4ad61f38438a567195c85a51c189ba4702958c4dd05714abe11382faa55b1a5c17f52ab8a4e1ba28d0c6230dad466e0ac91a0a067116c1f3839720651f8e22d83e723361f8a94fc53f253d4aa623585768de713742738966865b1bcc19652a7865641b607181c6865b0cb42ba84c1098641b28f3c4f308e60f82196c5190a2e0cb48f3832d0dcd4a96239808b09e60f828a5c4dd2296122a951c5e11b8d49b6183926c8e830334055874103614a863e28680a53f11c42bb50c1a182121a94ec5950c394a6e1fb852ca53304b467152978cba0eba94ad28918de08fc72f52939ede3bdc14b8e34a5231d3c38e528ba5164a4c9488e56a52708e41228c54a52308fc632528b9bda4a2c6ee528f8472091c73d528d84823ae2945c23b18754a2611c824518b94a16024906b8b8a07ea822c31920d512962719284875f11dc1d787b90f823eb43e186090fee05b41da867e876305148229140875f11dc252848d076205b439486090f8620041d743b187620eec3e187f50cfd4a1e280855ea50b1374275897a87930f541e484d4a50717542e984d4a503171433145498a6e10242a4848aa48b16dc922526f9e9a3bc414b8e249b5749bc6d55259a4b2157293fc5c104ba07ea93ec3571b5949ee26e92798cba14dc8f552778cfa49d67f1855ca4e713ac3e290770d0212dc0b55271812a0872937cd8b052e353a936c321044e0c02935c22704c149a611785a0a4cf13cc2ba4fff9ffe1da2932c53524c7138c8fe514d8a6a4532920c53524821f2a879c08d05a243ca930c1271005497e0c981a8a4bb0c2491d50c58cd205140c790c4a4b741240b4525990121f4292bc7db127904fe0c982b8827704fc007813aa4ab14e49208f80a4a703348c552518612493e18f9249859a0d924cac16103ba26540b09249148e493c0e889e4a49f2514926c1452497049c1648802a49326549249195128d49260b081d1132a05841949249232b46547c0524993ce292c0a29232a48f028401252458b6a079a921cfa7203949063e98ff9229948fe1648ff0a47b0dcc29643af875e19fa91dc32106c948e6298855c932b05840ee8994a46f134c0e45235864a0afa4cac995133d48ce33491b0932b26544ce85311f021f4c7d6899d123248cc096848aa46719744ce52318b8248be02281faa45b19a433e522b842e01ec0428024a453178c2f285a0a44f17c42d052218c5a09ea51bc69d05fd28c60ad82be945f08cc1804a2d864a0d924cac995128a1394523499589be13644a347538f061d4a10ac5bf071d05869148a2f02c2265410a9221180e13d4225908f146e489c516922b08d6)))) (q (q (ReplayFast.packedGroup 6 0x366466f81651791529615b82bf02ae0a32028c04700a1528e25e852ca9430334139549f8b7a16fc251549d89ba139c54d549b87460f82a4cc44f25f1525e2e081faa92b08b418054938e6243d2a48c6910d91523e1928f2aa91b19a4a2a548b8aa60e7c3b75279859249e2a44c22704e9521e16682b6a90b028413d54838b8e48baa40c529088551fe27185330cba3ebaa37c66f0b3a51baa3ec2391ab551ee03194798bb651a2217c4c1085d51de18c911aa8eb0c941b1547389c6157c3ea87c520ee472aa38c39f01b53ebe22c83771f5e1572a37c39f22ae036c1e0546d8a5a17e431683f6a8a30b24a28527d8b0a49f2a35c65d091551a61668216a8cf13ac0b7868100c64612a32c2330462404a24dc6cb09de126a915c1eb046608c4914922aa8c714cc96952d186324b42a30c6570d95517e16693b0a8bb130426193b0a8b73ea40c154598c92515e3f6878aa8ab051486154538bc2486a1a6c6770699514693c84b72159513e2798467202d47468e88436a2034404340544ba8963b7a80cc31720321f1e7ec90250f8d513618b8fe10a1a406aa25cd810ade3b3aa24d4471b4d444614682c0a0330b2c80c50ad8a6e44427e0c675074a3f02404c669062e0d3485687850a1a20223e3c3170c17416428691408c0f182c30387c69fb70c547ed93f8a88f3d1c2b78f36836b3f6481281b50a1a4162a22c4eb05961a028a2c4eb22894896273853706ee197491254438dde45e2a20c3e7072e5022a1fc573097e111a776cf291cf60b5c776543d9cde19dc747543b846a16140fd543986e211ec26a54378c1e191aa1ac5330ab550ce2aa84790a8a1a447be543181820314012516989e204cc8b4542f84120f34027542d897613240c15311a62250b412382391d1d50b676e82411cbd396672c824904763a1a72ccec904863962a15c14d0239485e2609216a8530544030542781be507aa12cc211826091c60b5423898e11f414682bca7d3054c9f48188a8433acc75e84851a11507e1d18060a83b16e402850a189ba4282a0dc4770a6e1e6a037c86b10de0092036c06d000201ba33dc67b09521a0aa0cc7f5204a4fe2a0bc153010e50561688188a8270cf4a08c67302a60b4415f50c189ce14dc1bb865d2181503e19a92cca81b4234260903ea817039c511c46914455026334868b0c464262a03c3970f69501627984670ae549e6275812d24f147e61cb83e708ee14dc1bb83bf0f3a1eb43cc84350d0a47e2a01c15b0676071aa00c0e70c5a111a9ffc62308a2191a9fec46b0ae612fc26184430a5207029fdc59303d6166431782749d53139c3e287a10d021a0c25986570cba0efc4be837527cd3a9e7548ea69eff14547bf450f89c6143a8b9c4e122e54d6e11d934e9527115c54946218a62188299bc29f26b54a3611c928ca36b13bc8da53198a7e4c6298dc14f2635447604d93368de713ac37941f182b644720f0c1e103e13f960f68fe4a103053c84053b389da4eca98ac4f526290cb60ea832ca17f13bc85f53f98d160c5482c5255826249529e8c2dd0efa1dec3a3880d27a14fde2ad845f0fae1fb432541db83b606b2840c1cd21011dbe23c876ea7eb114c1cb8434a7e714b47bfc0a31efd4fc60cd85570d2e151c29653ef8396053c0c4902d00e14cf6345933ca7db11a49dd53eb81ce11d2963c36f06e213bc96353e989820af29f3c4ed0a7a41429f2c37306e211ac0738442a7c70dbc1b9853f08e210929f0c36f06e213cc23992c6a7bf11bc9dd53d5811a4f529eecf631d9a18d47b253db99d634841478cf2a7b314ac36453d78bc220ca992c53326494f561b7837109ee0f7a9e9c6bf0a594f460ca93cf86324f3636993cb896e06ca1b5c30d06d54f26179852ca78f0a3c9e2d3c31cde091c72a53c3847209047554367864a0d9a9e0c6970d914efe2aa847b06e243be33990eea77b1a5c29653bb86de0dc404484f707b531fe6318c7f047a314a39bc5310e6e48e29dcd0931f4e42ea9dbccd7052e334a9dac90111e60ddc48847e385964bc2244c669247d036e06d83f508850e761cb853b09d20ddc0948489073a1ee43d687e2a76714f424e53b1865e0afa3f9c4df0fe541fe27a908e96931404286907e96532d845948b48a75f0c8410f4393808e16fc1c953ad80e6083a9d5c4151fe9080e0f18202965308e459453a98022032a5c9cb9316c2091c59453a7a6e61b229d2c317062625529d1cb57047e2b8a9bdd37b0ec12b6656c8b29048a2d829d0c7130ec14e7e5b68ae304762d5a9cec19522814e6e03593998e2a1d429cbc58d0c394e5639180d49473100c51c539382ee077a9c8c6f70d8d4e3e4ff837713f13f763a58fed1fb94e362f68220a7171e848815145828a45129c4c05300cd4e1e1d68474a70b021c1075383a52202d29c0c71f01694dfe29887daa6fb1dac9bdc2831fdd4de602a9362a6ef0254110537580aa08129b9c5550aa21bda9b8c5ef04414dbe02c9362a6db01640fe536b80b208129b4c74b26cf088c0fe53658ba2154c2aa85f10c5d4d8e2e78204a2d701648b55361831e14d40d2535f89c6158a91cc4d924714d7604a8fff9ffe09fa5eecbdd044115d627a8574a6b70a6c711535984724d5e0158f7aa6ab00c47bd5353879e3fd27ffcfff04414d463c18716a69f024c110534d89ea076483e534b81da) (ReplayFast.packedGroup 6 0xe1433d85db0dee084c0fd95b5861636b2ab4c4e30d2e55a4a3187cb1f02158c43284572b71219622592c708ae531c85f862d0c4a18a44e388650b42197c82e55698596138c0a287d10fa61f547ec8ff920ee05bc031956909c60b2c3ea87c520ee43d408f95bf0fba1e3c3e887ad1fb204b419b86970a9e55cca63899d0c3e18b418582272b6a273aadfc3370d2e42fc2a284ef20be127432b865f06de19f433290030dda1acc81c95bd83da07ac17d55bb8f963e044eb55b9aa9e273aab4c18f0a6a55a2ad9c2cb1fbe2d2416581452b6649844d755b38d220b2c0a284e324c2215442b94c70c5a26a422b8563239a1f544d59077217e151427790f52072047cad955b7a07256ce32f905eab63553c53355638cbe555a8ccc46f2ac525a62a2919892cb56c44b28969028a0b2c7ef901914ba2a7c19989c3031e049c0f290f504fa1ca451e8fd92b5f089ca5081b092cb56c42a782c72b5e56cc4a68697123e1f2c86c87d10fba0c4418b8fd90f5a1e3c4b59573298e250430f862d0616089c4b295b584e6115c60055b3a676247aad7c2c7028a2d24ad79261138956be163814524c256c416395af0d2e19cc19986ed2b66158c22b862d137d56ce339869706661bb430f81450a9e1f443ea87dd1fb21eb483b878f02de018c31689bf08ae56ccab98997061603246008102ab6726fc4de8475256a033408555af828a4984ad755b189c613ac4b455af9fbe2692ad6c0e10ebd56aead184a2ab531f4c7fc914cab4f187c87f55a58b7e16f482855a3823e4532875d1ff136905b60b690eb2205568616191d6ab3f010c09c559da08e43d2838c46520e1566e5e989baab33195c2504a9788be115c54b55978f8a19e2acac5f705f9564e96a8102ab23181463f824304923952ac7c389084d563626191d6ab17178448f5059a50e4162ac4c0d90205561e8849582ab0b11c460355838a7602cc0d4533b86264ceaac0c19527a15466a8c8348aaff1ca45f5557d870e128aabdc3ed08ca10aaabcc11f24e555de19e897eaaeb504c4eb557384fa0d3aab8c9c1089a273aab7c3851f524b74979804eaadb089c139556b889a4852aabd039298d475e339833d057d101e1f391d7080d2d2627183170cd205143e38b490fa2555c7c855698352414c0d852c986fe02249645567819210a2ab2c2cb0761558e064810caac31c2c845555f88c615caaaec473180d556e27a8572aab30e1c9f355578a06157a99fc39708a64cfa93bc4e324ed555632e867aa8230ccca085457a8ae1922a49d4930cf5554e33982c0a95711c4a5551c989564722a8cd5191fc1554627a9416aa9f18b4a63554d8ee61ce2aa5c4f1282d4a8625b92a0aa9305140d850a9a1521fdaa8cc78909565462a81c18f09da0b1c7c48fe10f0e1e2425b8ff90f8a19f4a8181a6aa1b178427387c50d0612cc8454a358a76063c1638669062e28d4a868f892036196432d814902961e143c387890d1240947fc87c50dae069c0d486810b9604bcaa447bf88b61efaaa4c0af0b011ef626e865d031e1ef2aa3c3131f11551627395438bc254923dfc53706ee17843df554190021e3c1a454b982a252e2a9fc4b50365458e33a9162aa7b11f433784d4aa773ea40c355398ce654de19989dcaa6b504c54655338b7e0e2a3dfc4e70f7d54c60a982d1030d54be0668102946b0c5c334944d069212ac51a8788aa5b0b44906552b858e0654189952909563f82a94c313032a0b1c7c48fe12a321e22a93c6570cf55496334819506321a2ca649059101a203c3bd87c50cf20a4c16e552385061c72a90c2c7215d50de13e9436aa3f195c33c5511aa2a257288fc26304c2181488f51759fea54441c747bf890e1efc7d68fc90fee45d2a8ec3010c0318041fb551b8f420efaa8cc7c52391545e1ba83beaa2b0ddc6d94bfb89da2feaa89c4f3073e119c1ed417386e205ca1dac3b50e0154462df8262a9d31a54a74550f8fea422aa2bd457069d5436334944c8f6f188c95a87b70f661d2440881b10a1a46baa85c063228947d638d87108d071f143d0868323ea0efaa84c527298f19cc19e86eca0170b2c2758669062e531a6d9cdb3201636ea256c4ad0f35541e33986e4aa0b11ac0705503823e195c5fd550188d6301aa7fc5e114e553f63399124a9f708e471254f98b6a179a5f1c20300aa2f8aa7bc71100d553d6330905ea9e7198430c86caa9e30cbc13d460b9fb2409430554ef80da01549b3d3670e1d53b61d38060a9d749cc3f554e98d921b1c32f8f84a1ff19ec87f8644a9cf0f9c3d68799095a434aa72c5e1072e183c3da54e3a9c6295418b8a6ea9c70c4c18c8a8ca9c3257c1898952a9bf0b2c7ef54dd858e536e164895ea9b3383c77282951a3934e66878d3d0c7e34e2a6bc58b0b26179aa6ac5890b22179aa69d2830bcd53461679474a3d713748f554cf8622446aa66c2bf056e19bc14654cba04a1b5a904c04d24115326334868b063244baa63c67d0fea3f6481291b92281469e23491a6a98b022c10b54c38092525aa60c117051952fe33a866f1f0952f62768bfb178e4ecaa5dc69706060bfc9d783570d9152e61d1876ea53b161c94e54b79fce14b2a5ac5f7046952ce0f481eb04c1467e1e6919ea927524c3ff54b1822e0bfaa57c2cd06c552b60a290b4a95711ac1fb54a9828a0b2433490b4a94f)) (q (ReplayFast.packedGroup 6 0x361c6b28bcb1ab609f47f0802b00aa0c5c0fe87570eb61d3438a8f7b03c2019c32d81271b7205149308dd12b12126467249779ffa53e47c586c2868f46cc16388270bc204440c784e71fc2209c08886910ce60d1c2f0831106261bb430f9171108621044a9862d0c5225dcaec845520aa251a8b8c827022205142f0818f09ce049c87a92730e5e18243a187391f9220040d881a3288a41d606680ab0966040c084806320e94156ab9827d28b11f1e27f8434868f17840c784e70a6a1f2c22f90890fa21f4c3ea84b709663f647fc87a103620f0c066806320a9044641381110f8e504c16395510bc2139c4ec92a10cd20c5c84587f5100240943c786d7068e187c31189d101ce53226b0c33713b90d1e6b0834693bb0c2c95747c7858e1f1a405c67324211f1e088882709ce1784844845f2baa12cc33487d50f8a1f1c8b9865d2ae91f1e273854509e21a0a088c2c713ba044441384e70f8e24a42f08669062e45c484589270fea1504a1f94ca8f8f139c3e385e1233227642a0880b139a11c460389d72b821974a49480b8f8e0514a28845b13ae13b4603950d08d61d0c3c487b113a655cc1cb880b21a60cbc4d080cd0c3e3e828ccc5e109ce117caea91cd0faa275c9398545023e45824eec2c713b9403e13e834a93bb044441384e713ba17848cc49dd8f8e5742088c827058e403c8d181111032205c493908908be19949a087dd06661e3c4ee9573123218a4aec411182221784339833313ba187c43888730c5218b44e884552bb23584a2b55d986163e7c113819d05f609cc14395c981be3e14a1882668223178422f93410faa49cc22f93410faa047c88587c522e6422425985e109ce1e841df84850b5e0db43eb87ed0cce19ac33282d5066e277430f86450c9209f4088899d0616089c6b5510b88be139caec500f89ce403c48d85e12b91403e7ef900f236626b2807c4e7201e246c2f0910aa01f139c0a285e12112117c25993410fa21f547ec87c50f4249cc80791732bb70efc08f8485135657662a29160abaf092c6c047bb8cba1eeaaeac45f0ac51d763ae908aaba712fc2215015a02a07f2ae8cfdf135d573e2f08fe0a277178489d55cd823e412aae5c49d178e417aae4c19506263f82885c45f032a0c4c8859340ab8f0e5c9a087d10f5a47faa64c32f1f41442e3e887d51fb21f1488581b2a5432764a6489ac9fc33e247f092a10f1145c6334912f0d0214048b8512f8cd244baabdc313062e26baa87c5470192186cabd543f8c3e188c491846b01ce50fa3e3c6690f8e543a1dac2cb028a139c2a786690f8e0c5c7c887f50e524504283868117d60ed43a15059a0b20d228ccc9292992246a413c8272aa24662ac4c7bd156141662719058a86750ccac455b389ee04d4ab755af861649aa82cc7850f1a40948279058a33346644139577a82e0b44a2e4ff18cd23fc2ab4c2850279540e0f682c0892b151423c86970d660ba424a9050a9df040c08680cd089610daa70c78729bb3fe48715199904e43cc16394e123325374271933b215e27128ccd19914ba43644d254e1a826209aa6ed0af153d510e3ec8348a3330c4c18b8a5ea05740ac2b14827904e15047e39199058e510c4a6896512d619a418b891f031e1ef47f0901b12ce12ac2809502a887466441385411f8e0b1c8d990af12d5466641385411f8e46cc80c82cb09d6271409387bd031e43d454e872b180e3fe423881a70a762a525e2c18f1fc1259619b908f0982510a457c65717f521960c781270761209e413896510ca1a5c45788431082249c3de897b217e0cbc5e2831712fe19cca6390391163197c90548af904e259427582cb115e40640a289d9024e063c87a87290e563f647fc81b1034e068c066853b01562aac2378108915f219419b88270d2e259433994c717a61894314808b2b6622bc5e08d5d00aa07f43ad871500d6009c016802b1af635241b781e90b8e1d7c7cf81fa915f22bc6af8bc300aa07f43ad871500d6009c016802b1b42353c1b781e90b8e1d7c81048af8d2e0c2c3598d61241609f445788b10f7a168485f8a469ac309f44cf4865904e259443284eb05963f7c0a289ad031e049c0f290f504fa1cac0458a291ff246640d3853b14c52196a6e895329c242bcabb8bc4904f209cab4896510ca358419786f71b61358618883171252063c29a87cb0f7a0b1c3e887d30faa25f49208fd91ff21f142a284ef023e06a45f6905f12e6195c05991c92b5e25225e2c08b178a53bc6b048658d2e21943ee878f058e571a432c4e30f963e04432855eab8f1f4c7d6808b2b8e2f0ca778d5eab8f0d3c185869717a619cca6386b3241609f448c88251042436c81c90bf1289571637b8dacaa530d146bc4827aad2259441395292b861f2cadbd521125154a6163869106260654271933b1f1254a43c687d90cba413c432c533124a21942b148279052246c41390d90f7a490418893a512a219cc08f8691217e151427795b70dd9570e3ee878f2a8d56ee045810aa8030e7ca0055b980ea56ce0ae9426aad32594ad9956909c60b2c5a495b928c61f2c2b195bb139a112c82e8bed06fe195c08f90f50c12200433d85db01160f72adcc4e305962d240a287d520ee43d4adc92612b8304b44eb55b989c60b2c0a287d520ee05bc03190f5023e1f14ad990bf0a8a13bc82f849d0cae) (q (ReplayFast.packedGroup 6 0x17844b090db0cba19a49114035863604443db894b0d2e05b41fc82d9031e257c27185350abe1f443e987d50fae3f647fc8fad0f8a1e843f690db12ba20ac2f0845f0fc212dc25981b3077e0f0c016866912962584405861f0c8a16ac01a482b905a20c487589568fc31a0433c829f034d1ede18d811102da151c3db8fc7253e56144ab86f30dde1784a9289608f6f0b6418d811102da063c4af84e30a6a157c89692550fa61f544b0895d1ff21f143d09211034e255c08f85e108be442c83082c32b191d7619782c0863705b42a382d902220c6c7e3929f08e21bbc603866707d220ac545466787d229d218dc2d9028a044418d866702762c1409486f719c9199e18d82d902da0444333924d10562a32335c0ab0345199e0a2924b14ee2a3482e82c9024e19a48b843e9828a2f2a18dc11105b21edc34884eb031e359416a880b249a0b2409385e10eba43d41d89273096619ac33386090f62200433d865b11be236c30f86cf0c5a0c6c542877f08aa10d41f487e09acb19cc08882d90f6e1a44275818f20a62954164812721ea0ec43ae87290e560c4425987ad1ff21bb485d861f0c5a13fc542845508691ede0a282d902221edc5828bcb8592444a582d24b15111ede16c816d02221edc2378bed258e43ac417c011004204da3dbc145249629da253c11f094505b608884a70a823f1c0b6895912ae116c2f087b712c220bc4ad846b180e5442417c66909ce178422d83e7072e188c81994410f6a42643d8894b0c0a183c34287c502c219e418594608f6f15047e389570bc2116c34886ef211e06b42bb84c112ba11ac37287bf12b6187c32b83e7072e1b0c30287b482db129c0888145236605b43db8a81246629f23dbc11105b2129c2a08fc7236605b43db85e11056116c5458377073a36cc2358a868f6f29d4a288a7082db0b6425391b302221edc0b68a81105719a43aec4eb0592049c3ae90f482db1edc25391b3022205142758c0708d60b642a08fc702da53fc54382c9024e19a487a882b228905b660382d90896178427581450592049c87a816d1057018c58247b7894e301c235844b08f246cc0a285411f8e044453c93e914e229cc34b87b7019a29c42a8832f29e209cc118822704660fdc0b0862f0a5a183c2c182ed0c3a5122253c1111b7e2564253811105b2257c4b084e30cd214ec2af87d50f8a1f4c7fc87d10f5a3f6441585e1211619e414f914c905725844af895701161bdc22e8bcb1b8201b4234870f12b6088c8fd80d11ac9129e6df811105b2257c27189590a76157c3e98fad094e436c4ae44a785b204446df895f12b2138c29d855f0faa1e843e98ff90fa21eb47ec882b105e063c908895708b24abc0d984a7029605240d480af01621be4387806721794abe339869106221bb431692af12b548462a28691105a20c427790bf298e40e432f92e90cd946fe96e80caa2a73df40654dbf85b236fc27581450222493453f82c9024e43d43978609160a3f2440080630bc2116c8a94dbf9b7e0b62829c14524960b626dfc4eb028a04449268a7f14ee022c164812721ea2c1629d818f0e521cac7ec8ff90362414c0d243878cae48b21becff921750b66088854f123a051427582d90a8e0df47e3929f08e226c43778c07137626dc33482c924210df608882d9123a216c42c89b906fa26ec33493a5136e43ac4d882c921110df608889b905b224741be93a5136d0df634886cf02220fe4275814510b6216424090eb1362178422f95d50fa21f543eb8fd90f5a1e843f691bf160a0b54405861f070e11944da839727ea440c1df850b00ca16ac0d98035806a0df21c3c9b10bc2151c6dd85d10bce3e2c1c385bb094636fc6a9811f053a49ca8dfc85910b643ac4d88691134606540d981b10622033413994c70c5a18944da910300c6040ca1980c9046943ae2a3846f011641741bf865f07ba178c8df922885b3044448e84eb028a153c4d982d9137619a487585411f8e26c42f0845b233226d42358c072a2a26da8ccc45b2066188c1f383970f6242642838700a1d719a448e84eb1372518c3ea90770592122487a9089264a26dc08f89b10cae25a23cfd05f094613bc7fa42d9822226cc48e84eb0d220b642a08fc70dde26c40d685770bc2116c4db846b0a6e0ddc3df89b50cae0f9c1cb86c30c0a1e7a16cc691022226cc48e89b928c61f4422e82d921d651444db50eb88ba518c3ea90770f8a13ac2a282c921ea047c8b095bf13612c168cc864485b31eb47ec89b30a6615540a2854f134606549ce81b10622033433990eb298e09cc30f86250c5a26d41cb94e713620b6404595bb02064474454820f04262c146c582af079150fe066827aa7d329e48b68a4ca74b14c4096865d28e54abe893956aa543117c22e8a70a52f1dec16f5211825a4a5a8ccc61f101543aea63861f0c5a43aa8b8c657295904460888087282e54b42788ffca0eb406ca7083489ffb0b449f4820f1d53045c413c04902790d1e1bb88f882230b1c7fe83470222063c41384e72b9e0c4418b85e120ea4e94423884b0f7a45c44be8949180e55cc2258ea90f1141d62f0818f09ce051409390f524e61cbc30487430e723f2440081b1034641d484551718616089caec8da520ab174413a4ffd868e044441384e70bc21bdc1638ffc9acb07f46b24ffd9b8e063c6ce820d0412) (ReplayFast.packedGroup 6 0x58ca878c4a921e128c619e867314610ece1d985a0ac670cd47cf444588c611128dcc1cf09ea56ec02d81c2914b10e43e847d989c622949fc44b18f0a12c43ec9025095246e27d8c15100f23ec2b18c6690596406a895d12b2c5f4f3c3e8502b858a13948155237a46e1bb2b16c2cb215d58ae34b830b0d91431e09382c5218d58a67d495caac4f056c8655219889e4be490c87d0aa53367ca948d92ac4b0c8411a47338e661e42a4fd49f0946417c21084ef23d14dde2f69376ac470ff41dc8378ac4308dc30e561f852a0a646ac561d9b3e0b5c6b540518b720142b0dcdcd1b0e18d46e74eef9dde33bc71182991bfd3bbe7778d15052e34aa777c2a1052a3bba9ccc02d273201aab0cc0d50e4e1d8ab0bc15b2b9e14ac0e4561588e613cc2b8457583b215d29f7c4f702e6009403c83da8313053c0c493ef2c2703dcad9c1970381101e29d8bfb27ce047c1ba840703454ff623593fc927f022427b854306fe2fb423795b307b604cc0b980c3127d5846b08829b052a3baab08cd23051e346ab07cce5052a3642b06ce251a5a0a54778560b97f20eec79956098c1e0de2b03c6390c7e3dda3dbc4510f6d581608a81a0860f0c8418356038fa258063118438ab7f054cadf55ff8a6214cc29a89c8ab7f075cadf55fd8a6649d29ccd39903c149d62719274a6f73fe43e98560a0a7138c829534383a63f1a7f1d37b0439061627185e10ab63f8c33c405b8312061402d803d268557ee23f8479027944563609114abf357e476c86371da557e631d86391ecd57de2cd8013051a04f490b82baa8b713c409a945aabeb053c95355f380a657c6014806aabdf169c10183790f2a1d5aaf0d0db02621f0439f81a29e2b3c54af05485a90a08d2ab7c4ef2add57b62ff8234abd73bbc711828f1e1557a69af902727f110e63d690250871579e27582cb0cf922be08f88aeabcb093417395a9051a006ca1d55e399da0a6470a4f15abc63c541228c8cabc7092c1238c64abc3388461d8f14abbf1a442a086ef0d8d4af618592bc860f0c1c1b152198a9614cc90c4d439a863c9414d8e3cabbb045409b55d986860442ae7c6730dd910e621d8439096646ea9fec0e527fa074c28a8519088613440e055bf859e429aaddc14f039e071aad4c00f001a0b9c12682352b1b1654146557d87760de2abbc251292d55d60988c1caaa3075ca0b5535839a054c1678fb101062012a4ec5350abd44ae0ca868b2256158a534ca6906320c4c5434a6994a20c5c534516fa2de4e72a06c6ef28194ff60e993fc9eff14a47bf52af833a4aba243c4d9090d482e337920aa437138ca4e51f189ce486a600c54b180141862739060875f13a41d7516189ce45828e5c4eb23950e76228839c8dd747c4375552d87de180a9e7c195204a3f6434593cea7970c5c31187faa50f18ac22447fb9fb2409436a86d70a1a4f2a258c3170f0a1e343fd9025209e4a1c2584c3b849230eaa8bc5bb0d8941e683c8168aa2b4a14a6186caaa230b8c15f54ffa0d655f40fd54e186e60dbc21654cb8c5a488aa49c23101512f2e22f8bcaa8e3413c3a392d30a0645020dbc145036d48462719210a8d719cc19e95032aad50062349400a8cb11a4a38518786ee461aa31c4e32179518619792d5041e0adc10b8273050e16eca32545989860b0291ec47b2479515e0ba8216a8a71d3c9aa54338bc219129f4cde71c76090c62153b19e8a39fc11e8ebca6c316242cd8662a64b01dca9852d185a24ec2959c47d0cc54abe142942aa493545c5fe522381ce1194222c3ed0889487630d86caa42314c4a3551ef885210ac24c91eea40305143f144878a62121a095c12b0b0142e62a990b8a3fb1eb47ec850d0a1248028fdc389093947b65f6905d023e4aca8dec4e30bc2575422f87d52af245828dbc049041d459e1f68461236e10ac30f9166a36f0fb42308440a2e30cdc3745113864a492285ec2c921e942b61ca876ea0670b24856480b8cba436c852867a86370a1408e4111822200d418d934d2066202c544865d10561784273952d023e26e429c848b0cd254d2829c5352b521572819c82b09ce0eb418d8547006a0444a0b952d097e13c408f90531b6602ac2f0845f206611941f690ed1b7610ac842c5d129f140ce22f853509ce157c3eb87ed0faa1e843e887ad1b6602ac8ca9032a0a726dc287c45f0a1d40ce2738547150617841cb83bf06ea2ff430f86231aca2a2a6dfd297101936ce29a91fd26c1359634894c68917488c245482b806a43cc088880b14ea00d418d934d105629da5e5c45714e520ae8ca89b0863700d4088854f1056202c18d84e7179629fc53e854109ea41fc2b984771502112c235866914f60e5c311945323792f2e01a95510636202c415811115122c1632e87be863700d4aa8831a91bf13240a8908491b70e9426a482b901604444158a7d232a26ca415c111006a156418d880b09c61164299947f136e20ac545866925a255dc529482b831e138c29984590aba1f543e287d31ff21f443d68fd928fe1a4433985e10fc212dc0d983110dda187cab5862d1505202eaa580348f6f188c8f690d28637044418d8a7721e600d21e1c53524390c6e01a811121e6505ca9684f1023e4a842878a7485b31d7c8db802482db188c4da403582220b640b68547063600d47e3929f2b0a255c37986ef12ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2464b5081612c2624ac18b87bd128a55844a090eb12865a8c1618a3509562f12ab0d28d2d42584c334892b02c20c5cab056a3a51a2464b50961312561ef44a284ed02c21504b51808b217e083c97981faad47250c40f88231282139c51a56a1a51a150437a961503ba25040d6929f0bc225144a1866924495a7e14282feab031a2cac0569d8bc23712b42c33b2d095a6e98a88fead3319a41639074aac33e241639560ad2f063c1da56958a521092095c1272299048e091812aa43f0b3c90f5691829e072c837568f81da500ab46c623235e12b6a0484ad101928ee946968d14760444b4789dead0718b4b41568fad1a250451d81610596503480f8a3f215e2892b46c5411f8d28ee51d84f3212128ee4a0899721221bd42768a3b025204ec672565f858a04b487a5619a5e641aa823c1a7208e4802b04c31122f555f60c787f2a97b004441794bca57311fc95c556583160c12a41c32506d14a7682381688eb31a4c3ac929ca55300b4abe5211803e008c0d0923ca29704c48a547df825a484233fc7090cfd0e16277905120be0e143ef514b8a72452a6bdc1dd255135c60ea901e9adb137cb2f43b1831e0ec2100c0590402034c393875a9ad3105c8cf4411808e10425e0c52d0d223eea219c5b923d1089604a84332c32089247dcbc111f6090c11e9691046e35a26a9c63d1aa535a66a48d7b290630aa5e0c8fb048608f4b4882371782352461596931afd01a6029802d0b560ee403496229a8f15142514cb1846e5a4a5e0c8fb047a5a4465883bb1a8e35241038bc09acf04f409b8d5d89e241426a3d6911aba5a3c6a396912d19357647d823d0c0a58246b34d478cee3562658c8fb2d2232c4013802d047a08dc6a48bc120d6081c6b34cb191f608f465885cd1ab932c647d823d1a8e32c46ae4d479a8e23ec11e82011ab9359e6bb86771b09351e2d595650ead32c652188fb048608f45e08c2b01de32c2521c3bb005a183caf748fb91f635a4b488d471ada359a47dd6911a8e181411b8a1511f601148358d71245e16ec521405f806e017a8bec04d046e45f2b49c5bb245d35b6104863f1ad95a4612382411acd5a3e6a682411ad15a366a786b31ab5582611b85c5245e285447d55658f2a582299dc04104293ed61748ac09853088c1014aa59b860eec6db4a65985a08ec6b54a438cee35b2175c2eb0ca60a3250aca150492090c6b34a159ade08ec6c048fb985630bc11e8c28900727340c4c189142a200c3de8aa89007200c4b98189142a0d0c47d88ff83b2044247dc8fb06861bda47dc189142a200c4b982c709e2151447d8aab09c61f2c920933b0faa047c53287c520be195c33e866525a123ee40189730a8a15d2401c189142a063c16584eb028a049c90095650e5241dc18883131fb21e2453281b1019a09cc11395731485062647d88ff031225cc16584eb139a584c55585350f961f4c7fc968d100644d40d181a7154a050c0a3802903223ed2b46c18912e6049c4e64aa5831225ccb098aab139a1f2c3ea87d31ff21f443d6853509d60b2c401913524e6412c0d384b5077a29942859065019a039421b8aa4ac27074cb404189831227328b4d1490fdd23f6825811f20be1274a98914f00822f1a0c4c1cb03122aac3e587d31f5a053c48088fd21b2436c1888aa9152b4b642a2945a831327340e7854109ea15cc0a7890111fa43f4816961303122a5416185e110162aa4a2d9169004a0374a01568b858a4982b44c1cb2d015a1e0e9901ead0b0b448dc52d182a64b42b2fc313032a597a3fdc3170ff51d4e2d9837b0ea607821fac3f514453f6e1658fda8cd7047c33552f5809a4bd2b41c1f10a564762b40c0e3280559fe0438102914b229491c4ba18c6a18fc5d046d3a1c61b4a8ddd1bb27e959f62a3861b2c5559ee0ef8034acf30c5c87b56778a6a412ab3ac1d1203d3e460a2818f062e3e42b39c1d106c51f8e16591c90fc543761a790dd02cd15262858548a5c7187c97152ab8c5a1bae95586eaace3047cab7566f8a7204a40d2566d8dea15dab35c11705f559a60ea9090accf151429656658336053c0e581c2acc709246cc56618c36099ab09c14f039640b4b098070acbf0b14b2ec12d076120260a282cb101117ee2fd83f6acb759645f6893f2bb95966294851908de0e04b2bc0c7084d46e60a791b8acab07b415b557d8b4e55f23c8c2231fda08042be8790aca719a436b5651868203b437685270a56112426881c8ac9f4a2c1308160a26b44d42af564d8cba0b248f5564b8dea07740d64c039fce17dc6018234ac93039c13d5647851e3be25eec5ed2c7a024c5ee56458b9a17b439956439fee0882b20c1ed03d60c12a36c47d051910162028631077d44062739100a82f053c0e040698f061c5c03450ef8aaa43ba46fc2431bad05360a688de8dbb155436e946ca51f19a4850528d89ea37b60ec941689f737b427d8f350c623cda6f6cf391e7e18f47a14ddd9bba4a3c9468e569bbb37b4710823d1bb945560cc81c09e173c2c68e4ee59dca0a4c14e8dfe9dcb383c14b8ee49e1745547855495804a1d7ca4a50fb8a7243eab1fc2e7051958f62d6824b26a958ee3d6902521a612cc36841858cd20612b1cc2cd060d557e29f955eac6f0d846bc531b89d644ba02dd31b038e016c26082bea7a3065418c93d0ac6b0b3479256338336) (ReplayFast.packedGroup 6 0x101622b92390faa1e843e987a90a6213841cb83e706ee1014ae3434d869a154416a888c89f70dbc009802309f522362a086910dde3eba27dc13727650d362cb85910c5e535401a82d503b6008c00f834d034213ec311888d2c5a15441b9847b27ae1504ad0852c911b076447f969d110d13ee44f94df11fe212a1a6c0350b2e1644317855129aa076c1b9847b0a820d34296818d09f61a2c9fc8623101a074cb4e8db5111a373a6dac1d31b5122362a5836f0d6e1acc9f193e7111a239a27dd4d511e6178427d81d31b8d13ee47985e103b61154a6a836f09f61adc35993e706de074c9f193b51b693d263d48fa489f7445c79a434d869a23cc2f08f490d4e1a9427d91178ade36927a4c87706de004c01191171e82212c35593e7122204e40948d3a869b0c549fc8623102a1e3c0e995a11b9e1a9c35286a31e863d2431f834cab433dd43538f3eab3b38ec654823f1d2151ce3489210a873074c94f541b84822d5a9ecce811d7e08f47a342798682038c13c53b988f60dc427890eea40f151424e51bf89ee43ba01ac03510624a3447091bf2d12220a8dfc85b225a504c472518383a65612415c68b235d00d60ed882b08aa00d4b0988e121ba216a01ac883006a523447240359106057c01a815f11a246cc47050aba7664a149f348d18ab2077a415c4eb02be23349f088d12156220c0ef882a91a3076c9f088e108ae165c2c888e50c5e1bdc3458623235e3db4409846f209e4be446850ab82b6155c0ed93e111c2115c85583710ce61dbc42d88d9212604a43ea95a124e542ae0ed836f06e2176c2f088cd27c2022c47083df08ae13bc8e688d8a0930cfcb0b4faf977a4842772c4d91f5d34660098023003e00649dc806e99d734646758293052e578a70ac4751ed5241e77295ea920714ac361439d90ee24441ce88f291d33fdc9c648d5862a20da45ed3bb11e522361f3941b11d520de34586230da9076e41b888d03b6241c8f988e890cf063c82490f4906f06bc0ed890711d215442a086912422076c48391a311d1076e4748e15106e076c46a89030e5222f44469201237e219a45ec8e90a82241445e89030e6a1fd470a883703b623541b782cb0cd213ac33e865727ce460a481c8e90a82076c46a90251206223448293f91179241634b90aa92073f6470a883703b623540a28317240e219a474c8e9120e385441b81db11aa2414433901d2cf21f4444690251206434445e490383b64fe446a48e9920a385441b81db11aa50e4433901d27b21f4c3ea84b71ff21f14a22867324a20cfc2f0962711d2066c27788bd227e240aa1cc905111a385441b814510ce4f6670a924b106d460e481913f10cd385670a890503b2076c8c181111119460e8c189071c2a24140ed88d5039e407ca9088bca307385448284f5277d38560ed88d510ce1f2c3e890251c2a22f49fc9413120d385643386971c2a42ac446836f0f7a4904481811f09e21272855c557033648f270ac8670f961f4c7d6854521b6240a0edc1db0a8215144828867232a240a0edc1db06de385441b9081262a223448284e310ce14d48ca818f293a240c3e984f11ff242ac24e4e1583b60ca4483815f19e62414334836f0026008c4338137024e14d441294732306240a679c3090d2e0dbc009859b0046162437a86c7026e4ecc33141db917a0dbc009802319e6240c70a89050dea076a70ace150652241c2a2865706de4f6441b84f1093a219c08f93db832614d47fd53d989c619a4164867d0ffe413c80e88669c2b0dbc00980230a8a414425184f1026d33ce011859b051a33ca68ccceb27b60a4414a8e1499e70b3424093610cba004c011858910ce04f40988d191a4234ac147830d03f633ca977c1d12d01076e9d981db026d49462ab815b287146fe1b7811f02524ecc481513d89c244f23bfc51927b10026004877ea1bb14d49dc502fab3a068a7c7c54520a1314e29f8570947f15042b84a3b8ce61bda515c5a50776017a512c64f115652940118f8e93d30934173943a93c717b49ad49df98c630e411c8c5292ef188c6e7494183324602459c6232c75229622b862311490fd62f0912e83130fd40c448238d2225da40fc12721b90626b0991b31342207c1a189e9031223fc4a44189831e207c8d988b3116a0b2c0a28fdf14560cbc09387bd24022924394872b0c123f647fc88010362069c0d180cd0a7602ac1398189046243ac2388a3f020e01cc03f83c1004a422c14286650eb9207e8d98161103e27a40ee931512921bd40d683e91491207e98a894909d659a40ea902f09da063415c8a4887eb207c16483f502c21bd416681dd1b390fd6b09882307ea207c857894113b65a5c5124941865e250480c89de928319a484587f50fee1eb48128ff910f22504073827b0c3e46bc4f0c50d0a02420a4a0d01913c521e61cb84550c464bbc8d74823ac26260440f866928aa264c80c81610dea49421fac81f075a28ec1fa961303ba260480c816087eb0eb451d83f503ba05821fac4f30cd2207c2a0962d10460c4418b8127104a25044f2887910f6276c239808b21d627841fa89e30c4611448df80cd08724ad439a87b321c6558640891aea37f09cc4a1c107046246fa1fac08b01ce0e7c1fa8107236a032a4a0c3ad03a628ea412c1270a725932411c81f1043049cb4c481fa51a208c412881f1042)) (q (ReplayFast.packedGroup 6 0xca444182c7006a21fc194888303b6329444b845709c614d42ae87dd0f1e55cc43d83371f3e06349dc82b91125222e652888b03ae34eea0986f6911734ec0ed8ca5112e115c2cb84e30a6a15743e890250f5a00d443f859103be0ca41b08359113e18bc334862308722e7c78c80cd110e11bc7d0888a9a7734ec164881c9a77075c1638882994b350444f803510fe34642a081db0b2e164469d862f0c4636d42b78dc11e7211546524dc186de0dcc35b830b084a222a6dacda90d6e0c2c1768dc911f621ea69dc03510fe150469d93610aea13ea6a0c035234621fa69dcd19031a213c1b793e72562224a652d3e1110d222e445884f0b2e162443d861d2646183c0598ca4974f2e9c4494d198aa20dcc23d8541277912a62278533095212cc2ae920521a52e9e09c81291a811ea627087a8973f188c8dd4aa58252188c6a04a9781e24192475c0c90c364af21cec6af1e29058e2428d26806b00d40ed8163073a115c47589018fa24d7a475d025068e0ca443b439d83b600d40b184e30a6a115c2ae87d10fa640947fc8347073a42ec194884a917b14d4864439d806a56fc1ce44838652227a1cec1db006a058c29a84e308ae15743e89025068e0ca4479816303b614d416a803509c6115c2ae87d50f42178489e839d0ab211d42a394d503ae0dbc2cb85910c5e57d46e38dc5161a35fc90886350d4a2a921cec03503ae076c0b1853509c6115c2ae87d1204a0d1c9dd94d52262075c45e86f11b810d1e34591c682c7058c0ed8035068e4c541ce85970b22120c31788eb12221bd4334862328aa373c0ea889291d700d441ad31509f5120e01a82d506590e7627d883e868f00d40ed89010326004c240802311d604e401a82d503b6165c2c886f5065a18bc1ce848309e63e64b348835068e222a241d4d5090604a442593d7222d120e69d8d410bc2188c479439d85aa0cb40098481004604e424183e708a222d49f0839d10950cb62a08551065a51ca480c6f51202218c9f0836f29aa217c99a910692033e64a6a885f266a11542388f6689070dbc29b853910c61bd47cc94d5266a34ec2418f5e91d74c5401a416382c600d419488eb121e23c6278955091d721cc0ed89150d16471c8c9880c82c721cc2cb803503b6164442183290c5e245434586690c46471c40781631032209448741638f421f1427581db0a965354990931d11e22e7c8818681072e058c38048b58a961a2cb46481989de10262a2836f0026008c09b849c868f218c862890084f31bdc4bb403584f200d40ed847b06e210241a38457116a206427b90ef2bd221da45ac0130046076c01a827908120d1c00f801908ae138c1b885632bd21f4443b8fd90aaa19cc821884f02b61dbc8e6806e8f37176cafe434789c6064c15c85350fb211ec1b883470f3646fc488479b8a6a0d1c41f84571a310d1e29a81930f961f4c7fc81a7023e0dbc1a34409806a09e49f081db10e6064c45a890f09de4b1c23788f907ce14ec3cd93b91086537c20488968f3700d40ed854b0b2e164431789150dee1a2c9fc8623101a2e9c3cd48b590e6064c2a584770a7222d448a868b27f258b440688430f364f7c1f388f8916b21cc0c988b509ee210c32e87f2916b22d49df8842916b0dbc1b882cb227e04a4899873924e6018c8e244098ce649421a6c5db27a90d1e277920684f3076c01a82790a8a0dbc1a384f120a2195c1a68457081222d42f093b92bd223ca45ac2c70cf510263fa87ff204a413c9fc87cb277221da1a6c279068e0d34a6a9321277256821a3c035069a09e42a294d505aa0dbc1a39321108656842aa869110e64844204849d0946130481f81270d663492204c013004604da1a3c1db09c6115c2b181db08ae1f4c7fc8347023e1024b3b88188813151416591bd2cee217a1a3c7d50a8a0dbc2518657068e0b2c8b087d520ee1f143f1812710bd0d1e41982c7221509e61a68279006a22d43489127152e4c7c23a921b29aa076c1b784090bc23d647b286e30dbe3d3c18983470f5236d444547a9a5ee4814ab54347868e243a204ca97263e11d4a6a81db11e223ac47392390a620f9c3e887ad23fe4ad425a84b3019a10247668f6524ea1b8c1a28f4e881323c447592390faa41dc3e987a90a62102431f8ed10dc61b7c76083131b6a221a54bd31f08ea53540ed8f672642178447588e7247214c41f387d10fa61f543d687a920ee57e48ff92b5096a0334769863f08131024055810700c6021c5f593d6916b4c7c23a81db06de165c2c8862f0dee3db47ad8623276909e61a694d503b6165c2c888b511d6178413c862f0dee445c4884279806a0d342a388b5121e2a5c7d7855711d6178416a836f00260dcc011801f00321b3c348923d00de06343e585350fa61f5c7fc87ed035209e48ed4faf921e0b544498313225624442aa9472916b00d41a681db116a23c422b92390fa240949fc88f30fa63fe442f913f282620ca45ac34d006a486c0ed8faf2b8e14c4229855d0fa21f5c3f695e3204a4fe40ed84530a8e0b541b783730bc209e4216842501fe5a0213cc597003e181430d93f70c8a08d413e861f04f222d2af1c035069a076cae38453243615743ee878f2a8e213aae3c34d10e53ebe1a68faeab43165c2c881db122a18bc37b91178c463dd27d7c19324360ae26dad251282613e2446c1cb20d9) (q (ReplayFast.packedGroup 6 0x4f220bdc66f02f5277e4ef8f911bd608ec6ed4f91848a08fc72a4a37833628da1bdc3bb06f512c618b84b09eff1a748b84f65805a57ba670c45b19c13d7e189912a91cf00e44734f5b80524e22468c1af11a13d6603b94288ea700e43a94f5783ae59fa7a7c5ab2c4530ee1238c3a9e3309149aa4ee58a663b925d3c47f174d27a611e9376916356a44f4405f8b5e017a34fc69f11613b069f280349b9314847bf4dc584aa5652300c0a70c011a0e27386829b8311348fc4db59ffa04ea6c1c2cd245535feb2a90128937151424d4d418a9a4662699c47d28dd346622f916099e715148f74ce189ba461a245c4dd091532962a594e698730c24a5d4c1b88a2510260cc20d285d2f062a194fe974f1324a114aa589c2575254ac073216122c633788b08ebb19d43ae4977809204da4b2d4bf057d24460a78a9491e71a7c90548e78b664b040f048cd919a4a44b1e48cd8062100405c48c985d2046c45548c39f6a17e245ec2470492309a45dc295053238f245cc54323f5224e70982491871070e2ab852d0992070a446c4c128b121fe9868cf4810b083c10880850bcd20ce60d8c2305263062414c2cd06d120766c1881d0c6a18e46e1481d9b0218c46bf4807850607f2375cf7b0af24daa36dc15b2999120e19180e525990ae6316965084f30d0431680ed0dd6594436d923683b7133c8cb4151812203447db4139827a00940a8880682570b3c9064035806a0ca40958111057100d609582b92bb2165c2c8862f027204ac0ed803504f2239201ac03502560c2419094ae827304ac0ed85970b22120c317881d0272216c43b86f512ed04e601a82b903b604e498a811082731504009802309f604e467988e510622364311812919c12076aec82b8890704ac4b28034865b1304892412b806a0ae4095832d09062f4c0d786ef10e6077c9dc87bd121d120e2cb85910c5e120c196812b006a0ae40ed881d0c462454414856f27c20ae41b794d511e617847af88ff08e213ec9da482983b60ae401a812b065a120c2cb85910c5e2074311891510ee004c01193e129aa23cc22a85e111fe13ec4258139122204a4699481d90522454419856f103a4f844794833a7c2535496d88f2905319a418b91a110261d1c414832f1ead20a633486f70ade346440e818d0366450425a87b727c220cc9a688e689070cb4095803503b6165c2c888e1234623943178623090615bc40e93e1119920761d684550bc253547b24483a7c22334a6a92da865b0ae40958559035e0cb446886f7282200d2196c12b006a2f4c15c81af11a200d42cb85910c5e0cbc009858905a2021c107948903f504ae01a81db0b2e1644194862f02560cb415c8483065221dc0eb924d1095120e09585970b220ca4317848303ba2452241c03503b60cb631183091e9504ae1b085970b2200d4194862f06de0dc4a78945d01ea03e41ed8fcc806b00d424188c9065a04ac0ed85970b221bd4463862f09c6115c31185630fa210e43b7c325287d120e09586f1065b04ac15c81af006a22e408884830aa223fc2b3882910ae4844342832d0cd23e42241c111035e231c69d88d0865b1bbc464412b806a215c01a832d118e04ac15c88b911fe20a40c793e111760ed48d988c8865b00d409588b9057206bc0ed811111a2215c3e587d127962072095c035065a04ac0ee8482825700d419688bb03b61154095811f0572231c8298856865b00d442b93e1057204ac08f803503b6231c22b9052825700d415c832d118e1dbc2718857293a1f4c7fc81d7025620a23b7c0350b2e076c2c88329119218bc4bb432d806a0cb442b448391765354951432d803e008c15c81af034200d41b793b3118615440ed837308f616442a09315065a2f044148aa511910ae643f8035090620a442b876f118e13ec46181290026008c09c81db057247cc46485970b2218bc31181d319c1120e3b7887f111a210c15c837308f64fc424188f928a2243a446c2b903363462445c7b1101e21e23b7c2b925de1dba443c361057d1dbe15c84e3006a076c1b7837121a222e443f88290596221c4458063111a157c3ea876f0cae224c46184ef07be12842ed95789127434401a88b91052138c165888d0abe1f5483b87d31ff2215c84a814110ae20a419d90cb031a22f23b7c4e3006a0b2c446855f0faa1f142ab83712bce4724332815b0ede230c8878856911b14d442b488b90ae0b2c271836f0a6a1f2c89a87d5023e04a43e2907711862fac27795992391221e45c882911761784165885708a64d043ea812724e521feb4482b890f7053c446481da8262322269c4c32195120e2a28904869b134c86542b9994a225c0ed845705720d3440e887b110e53542f0884f21261f446e387ad204a077c43c848290f70d3440e82b903b6165c01a887f0026008c2c88bd3113e18bc311884f10322e9a1a6c2b903b6329444b8457006a21fc1a68bd3113e188c33484e3109e14d42ae92750fa21f543eb90250f8a1fb436b86790c8a19241a286570c0a220c18481e685730ae4427434d8bc20d3444342b9857220740ed8ca5112e115c27185350aba1f4c7d6803510fe21ec2a284091032221c8de82c328b921ee86d88928573222c0ed8ca5112e115c27185350aba1f4481287ad006a21fc15c889f0dee19a43118b9f0dae0c244438311069a49d416183628573) (ReplayFast.packedGroup 6 0x87c5a252c5a07e2b4a94bc35b06120c3460189df0df71bec90892c517692e061ad835f06120c345c08e171d5e2e0c11c92971ce61b043568c02a68b05d496dc03d026d2d6e1248b5aa2572b448954e8583260a7414f8ce919e2068c11e8e850e69224e96d9345112637aa9a2c2a11a0e0914a1253378542341c11c8cf898470a6c6878245048e08e46118d3d043e34026a1cd431a47348c96dc29d053e33d2691cd230542385a96bc5850b0e435411a4c97992e3a92962c1d12c094a5e79182471c2d3a6e2e2922e992f3b141498e9a8f9f1a2c0ca831928ee325c406821b252d128696092c506520c344d0835b09421f3c08b92db02be0b2409b804313bd1f3e194835f06b64b5c25087cf0a8a2fec82f89d909e213bc49489c5259b0b248de47cf93ae19746a144a1a5ae0ca418489af061a0d6c1a8917f0f9e53041468157057e130425092cc8f9f0c348bf92d706520d6c1a885870cde1b1415f84c30f9e12844eb47cf86520c243e789aea58b0c3496092c5061a0c249608ad11fce0d6c1a89337003602949a29115099a53329a2c309061a4b041af835106b60ca496b9337003658fc3378653001a26bc361854513ae04f415f87cf82a61f3a99bc2350bfa083c99ac0f504f54b5e1948309061a26841ad83510d7e1aac35e92d7266a091c11c9337056e4c7e7f38ad11192193c98f533783de39bc14d828f19ce3014689533593420d6c1a882b706b60d445688c051192193c98e8fe7263f14b42659092a63b395414d8cf7261b09046864e55a786395296bc329061a0d6c18492c10c9a4b5c6f582c925b7075c49452d7861a0c241a8835b06521af435f86ab258222ac0ab88c90c9a301456889af13420afc26084cb0a5a3f9c6f18411093a4b360eb87cf13ad4b061a8835b056d44ae464852c99cf33fc67b824719cd33b66838d1f047a33e23e7c32909020c341a189950f9e075449447cf86b60c24186812d05922d5468386bd0c9a347c1238cec83ab075c1ad835106be44ac96081d51e220c643e752c1890204ec1ad835f25814b16af295a90b0e07ea698cd111fa60a6c14f8dfb0c9a3b8a0eac68b03aa0a449e887cf83a2245a0eac481027634c418c81d50f9e249a0eac481027607548958917258304b41648d22a05f0b2409384eb205d48d61669234a5474c2c123824519514a6e88395dd253519c631486712a6d0cb6196908ca43b06b409e41818a8e487203ec1d700fa0602948c46f0c3610a2928c5252c0a3df404f8102a2730fb489c52438cd2138c93b923d8a02427272ecde31bea397411f8c6aa46f31ec706823f1cd148ae14782931c79489eaec8a1ca14b2a4c54242fd85fa52da246c65d2142429424648cd8496233290dc115027948467be8780a4174fcc0e451fba3f6482c74f828f1bf1482e14e82931bd1481e630829318dd47ee7568deb052e3a5a8fcc54529e947be0ca831328851f3e32e87cea3b74f9c83d8bfaa3ab0d741ad8d86946f0ce451b51c58b5600cc1bc475580ce1d549bc51bf88ba249a8ddc583272d3e46049823f1f2146ae2a3842a97c700a45f151998b723c742f3519791f630bc6b7823f1aad464e2a0940486371d7c1e0831aa0d300d4834862ea30f170412d86c4a2e314d49bd81a2a2c34b9c09d51418a4e145c9a2469b82b6072234cc6990d3640e496b4e858ef20b8216bc2d71d0944fe78594c1120d44f627692e69b1758746c5513383d609d2898c00b23a944ae0c992b0a22f385c1488e0ca21f04c4093895ca20f00348d550f1859a0842849c2cd29493c46788835b1e55414e31f8ebe9a4304b44db4b55859204b432e8d2096a316e42db9050969f056c1604b4da58a3baa5a5c4ff21752d1e16492f0968714d49214b4183be36b2038c07103052cfe09689268baf175c1d54b37824e345416b8cfa87c717041f14b19867e056caa94ae985020b02568c47f28d92ade043821894730cec8dc478d8d160c541a4901b21e21e32519c13b14651be629084790a2648241c883cd085515fe02c81e304461be42bf936a9457548c8b541bf837e077a3c9cb5516321e4c1058b5516321e4c1038b55163228ac8298b50945711f423c92808f272d1c59f8b5516321e4c5aa8b19168208245a14793969a441c5a6909316aa2c645a38ab7098a12ec8bf8b4b07be0eec51586bd29862d443c98ae894572d2c5688b3f0a42144c5a7842d049228e23c9cab716aa2c648bf8b4b14562cdc3c95093967e2d5458c909f2125441e12d909296832d5458c882715d20b0c5a3910705222d02883c47d08fe131c2649511051943be2378106904f11e423f8826a0a7414c5a150c9890a1b3402f845913a93d9607e826488f7174423d4c2987763d925d3c33506092cde6148b3696ab2d1c5d38b5516a12e9e5d38b4308f20a8457490c585a204ea858c05503f911ee23e847b0b6a489a84ac05300d5424e31f8b4ea0a719dc5a64b558d662d5281fc0432bf52e9e161903f051e2e9c5a382e3168140fe16184c709920afa809caed02ca2aea800c4bb29453ff611b823d0d8a30527dbceb918ca090c72b4c7fab2231fc11d8e6e9d5756447554de39f6e0914124823b1bc53ede6198c3f0472316a619c23d048e30ca7dac24504922caa7d7c29d2c8d3e864018a809e173c2c99b8cef053a34aa7c8c5ef26f2400411042f585ea)))) (q (q (ReplayFast.packedGroup 6 0x313c5a9891a98bb13c42504c4f8efa245c5a9c153056e533415f8117242d1df6345819506322d4c3be877b0e8e20349e64b5385be0b741408b52984723ec6178c231b0130d601d80ca985f23ec6b74c238472355a45ecc23117a355c1228c2e98473524aeb8c2a98434b0c18486da8bff378c2ff4b5d81da00d256ac6f5253d12862a28351a2fe2d72034c30d061201a41a88c4f25810d4618684a100d245fc1ad835106120d0c56a81d713292b562a28ad4894307540eb832909420c34034917f06124b043268c4f1a8e307c5e6835b184200fca4b8c2319d9308619484a1061a01a48bf8309258219346278d47183e2f341ad8c21184633e2610c32909420c34034917f06124b043268c4f1a8e307c5e6835128d209d42dd85d1245e129c2f88c2098470b244be84dd027d3086194835104e609d4073862e827f25f409f8954983f04c4093897c982f09247294b8185262da672f8c5d04923a3a253c4a70476090c68644a7982e08f461041d580d20d6c1a88309061a07542538b69056e19345e68e83053e39b25b4c2b7179a313c67e44a780d20d6c1a88309061a129c61a8b69189e2e02253c06906b60d44184830d258219346118351094e0a7c60f4c4f8d8a161ca604c358476090c68591871d85308e11d8ea5053e3b12253cec5192a08f484f8f5283ab0754186830906a20d6c034917f03a2075c0ee8c1f0592246c4968953031e14d415b92b125fa19344a887d30a8a3fe4ad541d583a2075c0ee8319061a01a48bf835b06a20c246118939122e14d497e81d50fa624dc7fc8545056e412c32684a698470b2460fc35b03d20d441af82b7179a09cc13a80f101ea039c5dd94690b8217c42e89068979b4b5cad481fa977731fc7554b81a50a461c5a9cc97047a2d4a5b4cd0b183e08f484f8d2e96bb58648284b539de63c3c1498f52969b03d4a344ad58946193415b4ac78236068246fc239047a38ea37dc239048a317a356d3891bf517fe72e843f887e092c46f443f986a090462742d7a78a1bea034c35b06be17fc0348ac705ae39cc70b96350d7a3c8c5ee889319050b5e56a829b05ae0d6c356830905ae2b442ff832906b60d441af8d4315ea10fa56acac706120b5c56885ff06520d441af8b351c7a10fe35f86ab0c9e44ac849827304ea19d421f88c30c5d2b1e16b835b06be348c356c117268a083a034c5ff06b601a456386ad15aa277c5ae8deb272e4cda56ac6ad158e0d7c14e8dfa8d5b2b1c03486ad0d7a1b0418482d715a20d6c7568df916d24a546114ac780d21af42ff835b06122d3411c8ac71ce22d4c611939725112b1e5a68245047201a435686bd0d820a8414e8ad5158d2d3603486bd06b60d7c5a68d4306be2cd49cb4b4d8bfe0d7c5a2493d988208ec6f248c5801e046c5dd40698bfe0d6c0348de3112703ec10746fb9bb608f470942db99ce08f4678406985ae17fc1ad830900d24f1498e829d180a4c42034c2d7050217fc49e88c506b60d441848def1bd637d46eb824305b6318c0eb86fb00d21aac349931129823a1237dc2d7050217fc49e88c5061a151c35f90671d0a4c42034cb1f1bea0c2416b8ad1127a0d7c18686c3180a23246748411024e03ec07880ff1be22f3465a80691be50b5e44985ff118a0d6c1a8835f119a0b5c6898b7716f248dc36086fa912717fc462835b06a20d7c1868fd305ae38345a68e69053a3bfc35e88930c823bdc5ee80ff18f50b5e16b8e2705ae0a3c78848cdac22445c67a48939e460a3c77d45ff97020d6c1a8835f06120c3415b90f115a2083c2ff8d0120ae34c43608545027643542ca88a9046a224c047930f0202308c78d8f21119a320286ac20f056e0a3400d82350bfa4cd282bc69321aa57b2698c6c3180617dc9b294849a030c2418686bf0d564c7a2ffc35b06a20d7c184830d068626542a28d010bfe17dc98f86c29a034b5c0f58235144a441c6a14b8186120c347f3835b06a20d7c15b815315a2533415f801b022e046c26595ed27a6350a49ec1d7118a12841a8835f061a24f448c81d10f9e245a49ec4a10cd2231416481d109420c345c094551301231618488c503ae246c1868309118a4efc4c948c782ea083a462c1d70612074446288c70a6a24f497e8b810fa60b247fc914d1259231e462853503a224f41ad835f06120c3408f812703ae24b40c792fd1702350c69887d30d7a4a8c7fc9056918b34041ad83510612498c0ee854508f22314463895309e2054c15b90f116a2083c15f94cd011a05d4b1484cb0cea05ec08d83ef239d498e1648b81127b07441868189061228a429a89db24c645340eb81271279498e0c4926314513406184830d068634040c489951452289c92a81cd13b534061848d01277204c40eb8950a7734eec0eb813a9a030d6c1af815f024e4ef2563c35b06120c3436086bd0d5a33ac56893b9048a08e4680821f158e300a9ddc35f06b64eea680ccf9053a34029dfc2c917014ef609d93bb9a22350c67a86bd048e34fa9dccd07053a343a631cc3518c60a3c14e829b18c231bc6028c16a76b1514ab753978d8240fc37d53899cc208fc63853779dbe092c63853618a6a4b1693181a8a52f026c3c0529586be1b0c184830d0d5a300c37d929496430a4c5904b45988637ec11d8de68df71ab4184830d0df52b561ad92c506be0c24361929715aa) (q (ReplayFast.packedGroup 6 0xb4496882b728ba133c33a8285010e54c47e6813d00964562436c2cf063e3c42434c449006906460249568819f23d40c889ab019e43442ac81df02222632067d675019d048e6c189c0819f0ca44eb866906122494435886f10da21a44c682c92112270406780d1a076273a067c2c9028a151c272862308ae490c2b186570cb619643e887d511e63e5c812843920ee3e1c8d780d1019e4bc42e486890245120e2ac81df022227ca0c8caa90322294c3e587d31ff2120c29a812721b2492c92081a7062205044e489f2863b0c444e481a6832343442ac8aa903be120c09d8191063a1b3c1998008863b156437b8ef2832349344ff4009a03a1f5483b87d31ff2139429a8127058a33740d1816b226a43d40d3831d0052050c0a38891111e06440044ef3824e3392775c45708712aa6241901d0faa139429a8127154f0b24939947b22692a8609382c91a392a467e882628907254424190d114fb15640ef8111126d120e47a89510a6a25bc53e906509064d2c06685612c0625d253ec5350ab229f42b08aa508ae259c81d897494fb24dc0c78a91033e067453e4a9186121a5c18f82ff06020a141188a7d8faa1f143e98ff9107e20ec93f9469094a176c33487e094c3030c88c4a39882e09a2241c45712ea07442414a11ac6e3afa4e4c18d219525be194897c91eb2a8447a92ef142123d647a8aa714722aa44b78a61225a27224b7c9c915223bac7798a7d063e3c3c4b782cf1de629f4788c30926913c3e47a924d154d3bce5488f0f1dd7407c5084a9195222a8653e8a39155223d455389c91dd64362548c8f5154e27240e881d7142249344b74a3994722844779832914f928e651c88f5154e23dc5308b43139123de19c90cc91eb3c9450888f714fa1bd447a896f028a3c44554854d0a8235ec0ee961515424234548862308aa0e5c26b866911161c04282c5070a093c9679288f5059225ba792cf11155219a42a08f2491eb3c44554931511ea29f2792d3fd26862a845488f1ba5da222a788c3290d221bbc53e8f0f177a2842787c9c911ee2a9c7798aa9062e4362779ca3911ee23445534a39a82625ba47bc8f723662aa247bd01911ed23460af834311a2044247ac8f512de4064b098a1091ef25bc47ac34311ea23fc50848f585a223d447b8a389dd70c5418b8a6121a22842762c5412cd93b0e19282b692db139c6a045058a0a42624b1c66912da258c27385e12b2e222a41bc319106d3ab617686010a5912b62a6868b0a760d1c1f384ac9d5714fc85c4ea5804200440bb81369a43443c690891c9d2f57fc2af4d079a0e3ab414c8e969d0b1a5c5d34e8389ca44d273cccb5260539c67118ebd048a3242736c47925ba454a6facdf51c39311e6238eeb1c1a0a7477f4e5f85423a7a634cc371bd20924703412b83ae04aa633cdd105423392623d22b1c2e0a5c79249dfa60e4c1249ec9df23f60a3c149893c97632ec46238c67148631a272ed49720d6079a72ac00b002a032a729c697060538ee11d8e789c4f0eec5f14e139d7e33b66768e809beb39dc11c8eb49be7353c6b582391af137be74094fb1d7d37ae7518c7d04923c1a6f2c09b043e378eaf686c89bb7040410b4dd7813608d26c0c309278117be2a286930cbe1b1a112c5ef044935be833949e9a6303e413d4d2f816640ba691c01d2751343675e8c91047639fa680cd011d45342e03491129a0334241488e9899db08ec6494c559f6e3154676823b191933b673d8c55849208f462a4cb58036003c06542db85b633a264bc29f1ab1325623c966698c71674337802505121952627c58f0cea4442610ce61048e3a42581cde711be37ea580c011004204f250ac13121b63eac98042d785ae325209fc35d06a601a41848b53142a1df41ae86a70d6e1bc41a986f50d661ae40348309061a2c0409f8c2112fd04fe29a818f1842138c3e5813f0fa63fe48a681a9023e02ac6a3917f11792c0649482c91602366464b88fa942b1df41ae86b70de20d4c37a80690612318c510899113ee2c0c50a893a96070b2486e8d770c82366250ac5352b7e28342ad87d31f5a436caa58a1e8efb1a9c35b86f50d661ae40348309061a313c581835306ba19a43be8b53184228544a94c21859240bcb318d76942b063c29a919509c6527468587d305923fe44a881a9056e32d450a4b039842313c1ae86a70d6e0d4c37a86b30d7201a4184830d16061a2c6768b53056e0a0413a861f235e20343b88d011272049c16493c5054534064068fad21b6204c827853509c6340497b855b126e24cc82e893099db19a45a98ced059224e429a82b7196a2f3410889370bb604c467c4ced9a1a20946918ced1439348e29a8d0a9a1b0adc65a8bcd042224dc2ed914a9a1735dc6cc863f0c8249d2581c35d0d4e0d4c37a86b900d20c2418689f50a6a138c6858fe716a624b409382c919b244d45818b0100c649442964d0b86120d7435b835300d234045a9892c9a030b2447d8d9899fb04c40938950984301a41a9835d184133e632e848a992b39546f54c4f86ba1adc1a986b30d7201a41848c4f02be318c64a82b7085e4ba2676c2b7196b3f9c97484c32002046ca664c979fce2c0c15b852d15820bf264ac15f02762d544c6877d135531fe021804519d5313e1ae835300d20c246278c63a5861b6a627c35d0d6e0d4c35980690612) (ReplayFast.packedGroup 6 0x3064109448395361a448ec861f0a7618b4556956b06fa1eba044c08900b62d0c241405d80ba033c1d5d0d10111017606786d512f629acb168ab105963f7c50e88f5067e0174485890f02b6589c07195b92cb21fba02ec0cf0daa25ec535962d156223d402e94cb155901760678a9b0bc213e436a897b14d658b455882cb1fbe287419f815b0d22476433985550862589c07186290c4a14940cb819909aa0eac160932700ba0a34093858704e6179c1098235049a349236ac76f0daa016c8d18a8b0cd22574b4389ff065e20ec3e18a8312ce29d487385291f3e34bc0b0496780b6257416484eb21161ffc3988d2121e91f0e02d895d2d0e27fc33482c9028a15342758d4114ea11cc228853b00b62574b4389ff028a063c275813b1a4243d457787290e5618243e18ff91002022c1ca89670fc120ee02d968713fe468c54585410aa21a5c46c88d711ea11c4554883b1506039c1f68fbf01c21314296819d0ebe49fc06381069077016c4ae84eb1a4242f43bec7290e5640947fc90e3238d1b563b790d10da91dbe02d8a530ede016c52991b300b62574545866928aa584c4ff476f80b625745a18a888dab016cb3d89fe83ab114495a4123acb21d7a044c05b1512077c913405b8112048c0ea805b1319075609181d506120b3c18f876f06c5075604489ab0112048c98a89d503aa23d422e853309c615743e8902506521b52044c089063e048c18490570edf075c09140d195223e5a044c0892bea048a044c12301123c4409193150112075447a853b0ede287422e9315143a075c16780d08edf0224091912d262a075c167832528ea0da4186877d148d022619481d5024620ec536931506522ac447a845d0a76075c3b78089153a13842ae87d31ff2403c1678a49155f0c34a3a476f83ae4c54adf8329155e23d4558845d143e11d454e8b0b09c21ea4a4c861f0fa248643b791fc816302c42c040898112469a4b7cd7d1b7a18fc6dd49678bb6479a091c86f024522d61f388b490df077484884c3098248d241dc18f032627ca091c83b0d2e0c244b7832303360c0417f896713aa249414282870652275c33482c910de4224091496f92ce0ca44eb8669124a275427281d5131a3a5c0a287d50f8a41dc164868128f605ba4b3c83b2cea3d4c4bd81d511ea11744b7853b126e063c2b087d30faa3fe43e284a50cd21f842ed85e112ce433e16694c49ea720ecb3a8f531076075447a901d0faa41dc3e98ff90d2e14ec22e812721ba443c867926ca21f518c4f250dd816645c27a9c83b0642049c50e8145031e075447a8b470e521cac7ec8ff9231e4c04066956d148d33f6293852905fd2a9e22d845115365004556483b894a075447a883b0a663d4c4d58951203a1f5467e8aa69ea7075447a883b0a663d4c19489d70fb64bbc4c6500f8326560a41dc83b14d5342e26184c128bd2a86293852924d907560ea8ad503aa1bd468541d595420fe406781d514d6403c190830920af0b3c1b1500f83ae2a861fc80cf154227540ea8a6b027625ec093830919b53d7e31b8eb695430fe406781d514d60c247af836107f2033c4ea897b02762a827afc3f9019e07549278a6a933b4e2c44541d583aa26740348ad483ab0fe4067899d03aa0c3452341d59ebe0b3c1fc80cf133a0b548078ab1064a07545a9500fa8263d7e1fc80cf1075289e22a9432933b267437a9112933b0fe4067883b11a3075ca68483b90760ca4558483ba5de25eca468a1c906f0c64a4746d5a8ee275a068c66909c61a2c16a925906222d4a067c8f5019e1e3436a941301a11b5636a89b7124a234406882d502b60cfc339886b10de589c07185470a52065c0cc90490c521894139927f046a0b0430d80c9051a10ac216858708de0e4482b46d58652034606886d52d12249202dc2cf064e053c0e6886f10d6016a36ac4e513ae1a2c41b89b7062a20ec36a8813209e2a9451385629077187c3119223139d20de97780d193ae263418c80d1106e26dc9e78f5f0f0a115c807883a906f56fc4e084e12b7e550c4e040d1931a0c644929471279e204c3e88837154a0342468c8d1131920ee4e7950f13391e3641d96890f194356115952c928b4b0c8a481c68f1b033c41d894528261e32866c5170a4e109a849c26f020d1e3629a9093058e47bc3c68a1ea12727fc7d5d12d15152516067883b0f961f4c7fc85350326069c08f812a9077033c5a1883a907f287cb1689fe90773eac06781930a6a0b542ac88f5107620fc4ae8f0f0ce60cf4252855f0fa61f747fc878f035202ac53e815b2c4e151c3488529032e0664ae7862923ae0b04161957311560a344a285870c36038c139927f0d9610ac126846f20af179c1094fb783be576449b4fab819e3d4e1948b4312fa44b497789369e1f14d44ae87d912f9299e1b08d9e911f2d0c4be40cf91ea223c4d580cf136e0b1c53387dd0f1e55cc475899c94cf4d7c5528a2788ae034606889c0819f033c447886d1355223e06788f5111e3eac7a98a531e1e289cb4489f2944f14d418b84b10ff6403c3e88a270ac2543c22b8a669f573c447a9d41314d93c964498f149e230c9416781d726920da4186877d144d3c3e30f86232446299a779c32f05a2517415b8087050a3376a3091b72a612aa606183f1033e0364a4949c9858e0d3a448c2411dbd223e06788f5065e))) (q (ReplayFast.packedGroup 6 0x3c3a788c4ed1a92178427384fb1276211c0c78f1112f2543c0c4827d221a416c34b8d749e233c443c495472ae6255488cc8eb03112d2e5a5911788aa0e5c4519253086944462d083a125060f62887c3ed11b6473a54ec6751539253e40190af129d1c2e1a4870b2bcd34ce2cd8d32986703249484bdd84822f7221fc43f0b4f0924619437b8b4e0dea884c2c3120d1dbe34e876ea1db094c94b432d8dde0cb2450c02b1141437620191c495ab077456a4f4f805a3d3a78cc5a91e3126de02d89b6917313c445c4d69808e35a26e4c51b1b91370601195f689b7136c6e042d9ab7a0b6285ec4df2cb90536266814c9a6711a469946ffa07e1bfa100c09504011d663ac81e6a15704b4b264387862e0e1a838c19d25aa09ea82dc955062624ea82bc53d09da154423c92e9227a23ccaac819d02ae2ac2755c53d227a06740ab8eaaa08f1ecc2265039862e0b1c1c3d6991f122f1408f878909562fec3e28386954f2a9c7a0503596a2534a807d5472a561e1c32b8ff92b9a2fea7dfc7c524e622bc33d4fb78c7e3d027a9d17f21553c4629e84ed08aa5432787d5730311291e8cd8a469d8f0c4439e466b9f3211b43354eab8a7a13b423c85512ab24ba45774e9786160622335cbed0cd6456a6dec6730571361609992ae9afb1cf40c480278166009cab9473d93ba3e7c14092e9031a1cf24a1c32f04e6022cab689429aeb11c429e847907da3aaca82819d14c2563c3af4d498dde129246dc5530cea236a697d2dd25e60992226c3e7089901c60a781cb205a01c2692c2d1010e5182434c37106e621a2374c6910a8a47e4ab1905e8d331a643744ca5856e51749744c53a6f6560a585cfa925e6083a577c8f3065e2ac63ae8aad9f7255942d04aa78ade3cd254ec53d17f644f4974811305792a6e91189f0952350c40834a838f0a1e1c3d68ff9206929f60ec950094db35d46c282971a91113622688a2917304d445c4a6b8d1e54da52dc1452d15291e0cd8335148d2926336868e948f590490943b39f720eca50fc44f143e4ada51ad5dd111d287e9028560942f110c01a4a098986070232dc65b0ae527ce066844691830b1413e95730c4623040f249e5806a4b524f0c5190a564e4215dc2e505ce0aea4bec0872a6125ee29281c892eb01241344967858a0d3a4a8c19321f524de0559660921f412c4fb490b8a8e416a231c46321d9230625b87850f0e40947fc90e30da122fe2389566911f0cecb13487b83d2083a432c227107f039c139483d83360cd4865483b9e560d14786483988c645720e2c3412d064b0c01a81c4903f1a4437647e1a24a185484d47c381c609ca3b7c33903360c1236ac40d083614b2347c62d006a40e2346c3411289196e28c81c08c8f186c86b460781ca41c2252c47118a5120e1628864888b0b1440f405d8a8215ca004c05d251a002202ec05d0012033c222853b03225a2450e941313e61f6450f444580120174067844503230cbc04392d105a2130415b820f032254c2222d413088a138c24188bf118228d45364483ab861f2a222ca6b2a422ac2067c05d0012016c47a80cf28261bdc22296891439111655883172a4229ac475832f148e09f4763405d80ba002402d844513fe236446b9684888b016c00488ff00b90eae18580d080bb016c54480cf00ba2a2c27192f70fa2409400483ab2d2221eca678a528757016c54480cf1516138c97b87d50f8a1f4c7fc85350cd227fc0c787e10737176c1ccc2d10103021c10b405da8260022013d1090345002600486d5004e01744a880812d0e24da040d1a312fa0b1c18b8839107a3e245e2878509561fec9e581b5146a187c4ba80cd088a23d202ec2c7215e46cc4be40278012009cb4380270daa0024760805d11ea1504197839909e656e4239839b061627747cf82272b7a0a1414380d10ebe50c47c2808124d60e8490483da87370b2c0c4957301661e1c7fc812703450e6602e88f523460e64197839b03120c2c4ee82272b7a0a1413980df25aa50c40f9926a873719a4165827d2ae620243c492ed14110e6629d8a1f031e049c8234089ab0e55ca02ed1a309d60b2c475818904fa55cc3c287870f1240947fc87c5011240ec02e8809142e27848e3408985960224334880921162822044c4eb00bb287c0a281e4804f0024b0986d50012016c16591b3004e27cc80c8a6c804f3f7c41f40098daa009c00490d100b63eda004c02721a21b54165805b00ba40743ee878f2ae6009c0ef811113ca0c2cae286d505aa1b3c199813b001101761d5802780b6017429d84a5004e20f441c897b12a211743e581931e1e1f443e987d514fa1a4433991d90f5a3fe43e2815b0c3e0ae482581a912ea00bc05791d7095247fc65282c30cfa0e6c1cc868d0d1e196c0928580804f02240ad86d50596009c241901d0faa1f143038a6d0cd2422c52d833b2c4e038c294819704e609ec8318c4f2595181eb16888e890729acb168ab0804f1b54044805d0d22476430f8027168640743e887ad2b6247fc25a924a804f14ec535819309060eb4487890d1212056c339833f2a061a448ec861f05962a9c07195b90c5a1fbc55680270ede0d3c3c287890f161eb465290770fda434c3468647096a0e6c1cc860729ee2faa3b7c0e3121e0cfc0ad86732a0656e43f780812c4e065c13e8a47286207cc8eb813b020e) (q (ReplayFast.packedGroup 6 0x1f6442581df2bb256d4496484b81a219a440d85350fb21b3c0ad888f067643440718529032e09cc13d8c4f045618bc163906321122532423c6231dd5206e04483431036077caec89389037022406890d12a42254a068c84701a202241a1884b0a6a1f2c3e98ff9110a077caec892d2096047c40d8691298e18b401a87cb0fa63eb43ea82c721b6002488586e909de24c2442c84b0f961f4c7fc8535108e19cc348855501a2056c19f8d652a06223c6de86290a3206342928199032e00d40d480ab0d1a06ec93f82730582041c455828d0b0e0f2410981f3116255dc36543c98792179a346cdbd006a0cfc339815b2a061a445de81c70d1a09bc0f982610d6e0992425c0890686212c43ec1df022224e2425c08901a2254c0c988431082211c339815b067e359444786290a3206640cb92b10012038c93f82c111560a349748587097e13bc2f38061042607cc8b4484781a202244aa897f10fa14d43e5893b0fa63fe48258089111e065c28c833b023e25fc3e587d502b6211c42582c7183e34644b595b92ade45a2068c88506160cccade95390d3a19c46b082270c5a0a1c97280352aae3e147cb866101a122160448343061658cc0ef95c490fb02241a18879835e59ea411c823262d219e29c853b11e91ebe161833b2caa1eba236c45508d920863e2888a88db178423647afab762d748dc470b8a721c2a3a3c30b2c5656f47c2470b82520b2c80384b723d519f6874867c81130224385873d8f7a0022385c2c701121c2c004813121b6202c8e087c10bc212dc3048b47251a150439e893b12621bbcb0a473d8a82074c7e391f312d51c2e16380890cd247040044659839e5a022efc14f0bbd17a68238744874f0e9c7ac45df867625120d9c31723421edc40984b50e8e06ca2eec4ed06de00d49f18f8f0d5e4c62236c6230c921fa43d6902510f102269468088870f1a5c6498c430d7a32a41208ead18bd02c611380b085b356e4197822705b202c64ee8f9f25d257743578d2e815f49a4180408988da42fc1c384fb09da14f416389ed2c2a1bbc044812708e602bc05890192c5a27bc43e808b080e27c41cf90e7289e46d41f985e31a661682203c6690f5d02c609384eb058e200c29d88670a7611cc09384eb058e13b44fb904b218e022c39a87391ff212d43d68fbf0f0e176c4e490170c8618e48698a1a815f0224093853d08da27b4b0a82c7070e13ec27680af10420c4438580b0804f0b1c01340b190420c4480c84730a7a3f1c09384eb09da2224adc894305b203c40738a0f1182062418582271f3e0984024875e815f11b42398089024e13ac29e89ed2c2a1bbc16390bf070e13ec27684790aa2221440187c520ee3efc3f190f502ce4bc42ed85dd0bbe195c32c889b1132227403181410286051c34f901722c6286c2d08451080e17a405780b0811314f423689ed2c2a1bbc16383870112253c29d873d20725484496473d9276403c4aa40898a7a11b41c389ed2c2a0b1c27d84ed011240e440d89330a760cbcadc82d9023e35f216cc32f0d2e417cab786b30ebe5a7c16c40898d2e14f4236838713da585437782c709f613b449d88471006063c29d808903120c2c113832f2b720c0439e96710ebd27b6236853d26851ebe1f3862308a21df497884b521a64264a6e87ae8e13039c2b8c22709070cbc139446d88da0b2c1c381272c26120c33490192c5a15c44f689ef0bc2422c22d8fbf0e121ce44458063034627c4055846b0fe115c6236848310420c4480c9613024e0b2c1c384ed0a7a15c4502870b8a7635f22b8c4830cd211b409384eb05960e1ca5e84fb09da14f423c85510bc2422c7df87fd0ffe1e2439c880f1f921cc4ab989c921c62d1c0c486d1028212d4185863b0c6a0efca2483750c2a56947c7869f0b421abc9418f408907584c236838709da14f450686ef0d2215c43bb8a5f089611ac8ed86572346296429d86910dde049c27582cb2a0e45ec30f831109061c2c1a48a0709662a0a52cca5929be2812506d61308da049c1658387100614ec5068739110a42ec0d3818f13ed283627590771f7e43d42f08a0c910b0e1c401853b024e0b2c276853d0f1255cc7c48ec7031121963c4830b1e1d11b6b09846d207254844968669058e40e4498908b10021f143c7888b2ae63e2449a818906222192236d613070e52f427d84ed08da1bbc348877723b6195c4428a5f126254ac4a64a5f89da14f4377857108960b1ca8687892c123e22442c6ef1efd11b6b0982c7070e13b429e893b100625ac0c795d90a76116c2f08089201e54340c489550f120c2c7c48aa706222d442f385d1291110ae3d990d2870f13ec276853d08f215441c38f9908da42fc5f6905d06fe456c8839131105e197c357842525ba00941f7811322210e1e163838709d6460c27d812708e210ac80c962d14be22144f6869711d635d40c488c1140d297e334812709d617848458fbf0ffa1ffc3c48739101e3f2439895731392068c8718b47031202ac36884b50c3618ec80683be885713b41c384eb230635242158a0d028a537c0f28a5f04fa4462215c4ed08e2049c1a18d490a7a17847df87890e721ec4ab98f890346062418880ab0c36543c21583e511d63c4488b8a689e23445c50d4387a30613b46a48f1112d60e1c4984f119e2219a41c390af211624b440088eb0f1e) (ReplayFast.packedGroup 6 0x176ca3a832528d243c415b81751fa234aa154c2cf02a60c3444b889508f213c42a28325145a0aa415b8143299a0afc00781330512046c26594bf093e47e424e914f0b4217e435190d5178d0aa62a284f102a6361411389dd1f3e2594140819f257a3e5c6978263004a02ac32b81ef264a047c0d1954d05510736840814f039a196402d8539064e0b3cb2a8dc12a6a2abc5258a3d0cd2111232cc1cd029e13c42a2945b064e0b3c90f81c72caa2d7440245df83ca03ac0139689140112b69588a8883cb03ac0f28938874f4ac402d41e5804e4bbc4af40eb8312009c0f293150cb2280c0759315004e27ac0c984f50a8207642b9844b074e27e48c9909713fa12b44fd43a789ea15cc2258027096e11ac4fe40eb804e4c5433480eb13fe14e4098865d2382122c16185db0bc2054c4fc914f1096429a075c027262a22044418541031215440ec832f02a627747cf945b0ebe03ac4fc8fb1056252e2075c4f50a8215cc2258027262a12dc4fe80eb074d16062f09035154d141601388e311ca5a12074c1cf029e1504a2d9315004e03a40e7814f28b610c401a81cf0676177c168965481d30ceca0192c301da03a401a88d322d112de3348623096e0e5c28244b78cd215342f0888b072e47c2222c1310cba178424541e583ca0cae37a831d861a444a0f2c0272c2624ba0e2c4e721161784149867881130cac044416b867624420b3c325059e2d4a044c2cd0db500be519805a804f0224017815f068621e4013414798fa3a8c1228e0e828719d415f4027805e009c3e587d5038a0b2c9d290d9024e00241888166804f05ac3488343038a009c187802f02be022409394c70c5a189401a814703be279c44a8cdb04fa04ec0a1868d0935051ea63862d006a189430f833d0ce600bc09381c5059602240ad888f2a0614640c692b100121a34365849b0c0a0c7413e8143805e049c27582cb01120d3c22281e50f0e1e2425b8143028e3fe43e281a3005202b4845806b11da23bc37e431d948a28f42f094eb144d05ae013816b005e02242c0416b863a0d0c0e2830f111e1464295827d02d50c760e2802f0112292cb168a2882d700bc27582cb01120d0c18e867d0cae4e42013c1c5005e13ac165808921a2279c44b8895024e55cc13e80270f0e1e240f28a131f5a1f1425b90db211600248758a0a82cf13ac3b9907724e605ac0b385db0282018c10981ef09420a8c2608ae88d130cbc652450b8d22531c31680350c520cf41858f9f0d3e56f47c2868d226d07162858089005e057c1a181c503be044401781270d121a44a63862d006a19cc19e81c50596057c0448895143222644fa8193256200242a2868d121a050416092e909de282c2f092730e721ec45a5490d805e07140448689112a049c44c89f503264ac40048691298e18b450c8035067a13ac8638b4709fe14ec3948a130f5a43ac88b8a0a91331a44a63862d006a18a419e822706163584ab68287050a5722385c3c129151a26344850b8f961f4c7fc87d10f5a14d4044802f02be0d0c0e281df0596498452d90d9024e2d0c44c84b506223a0c0d1818d0a16018c0558f9f29de040c07389f08d130224017815f068607140ef95c5061604442c0ca212c5a27d21c4c3110b010c7601784eb096e07920e2c31d011200bc0af8689038a0e24004865d0e150e2644781bb0ce60ae401a815b0676540c0cb81990a5614641c4868d25ce12fc2778475100749fc0308a908d1b1984ab14389837619cc15c803502b60ceca8181970a52146430d80c9085a46ac1c4810122d2577403084bf0dd107160ad833b0ce6540c6b2802f111e065c0c690d105961a340e280ab0076011c02280430582084c45585db1a8e00248c887392cdd1a26044802f111e065c294818d067643440ad82cb01c62434b16812704e609ec627822b0c5e543c8318803153e14ec2f08689034d2436044802f05964344071888f032e14a40c6833b02b629bc093866904e609ec627822b0c5e543c8318a6314ba14ec854908a9213155c90548998f961f4c7fc8535210600ba444c155032e432a344d2730e710c763e587d31ff214d401782cb24c24364093814106390526031807f00e605bc96c8141231903460a984f10bde1ddc0a4402f805e436418887cb0fa63eb486d868901a200240a982d1056e169408b94cc8d130344343c32f05a24b44b2a8675010e3bcc7e693ed0069172e0fa82688b4b13c44be45818cae052e18589e11f3d00be16380d1113200bc444414991b61682017c317031e19a4044901b0692513483a95190a021a2434387850f0e12ac0a4814b023e195c3fd81b51ff23f842e581a90b4a00bc048849f0f7a242448685809183581429648899132222404488c101a2022444482c7113219a48e08a1d09e2225c44a82d11b0a021c66e48c1aa4227d244cc8992826034244cc89901a20224ac48089010e0b4410b85db041e2454489818f068613c42a2897d25e60b1c0998d2529c62f142558fe0913b3a8414a8dfa9133022444480d128262882444d68901a1221611b82390476353c9188c2c90fb0854134484b82ee515a068c3430112212c0ef887d0222034449587cb0fba1e3c163957290fb02241a1887d1097034407190d1111e0cec139894104f5206e3128199046a09ca3ecc6912a9d0346044834301a21b3c37b881b0a6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15040ec85730012112c1aa838913f604c426e865d01662854307854887130214068968905450d562a084f501d207642b9844b0012009c84b955f06aa19a43d791c081d313d401381d9180e112c53e955d01d10dfe78a928b2b4a3faa074c0e906ab27f425b89f8854708dc013892f0cd20a8c4ae813b1a4214e432e90db09161ee481281d3203e0c3c4a58d2d1a561a2c35786d10c62349a151c541004e074c603844b27fa460c9a1895b12b2255c31183e729c903ae2f9861c81a3021406880eb12fe009c54682a306aa0b3c0438db524190d560428027151a08dc27884a105a64e12151c02703ae2a32075c0eb262a03ac37a964b00b600bc184835481a302140688027151a2884afa897e83ab4a1471240d183aa0344151805b262a0d564aa8193142a2b544b942a381a24c5406884ed2cd224ea0eac0d1262a35c449d40d1804e258401385051405021604280d103aa0a8c0c48127004e05840a2818f09d60b242ef902f0cd22d1c02d80ab0e521cac39786090a8a40947fc87ed1002069c87186810a761b442f086230c6e18e45208a3d22ce2912151c1891495075604280d103aa049c0a282c90cd22d1c1be87290e560c447ec90251ff2463c87180cd23161b420eac08501a207541958127028a063c164902f168e0d54055872b06220c347fc8771034e14ec555861b04d207bc1518281290d0d5627583b083ab021406881d506aa049c01382c9291a52a41be838914a90df60a2818f0ff20ec4280912886ab0d541f4800886ab0d540938145031e009c164948d25e21cac3be8ff914a2069ca87853b149d0d560af84ed0a7a049c19789dd25d2195ca5441d581a202140138a8d024e05140c7802709d60b241f4902f25e20ec454580ab0e521cac18885411fb21eb47fc918f034e033427f853b1502186c41c866b150e29e41cb8455231610d2068c0d103aa02141aa8a4b128e21b451482cf0632063c3459477101a1dec1be82dc86ab034404283550f7a016a1aac0d103aa02141bf88f106a90df61408ec286ab25fc4a9868b031e0c64a3b880d0ef60b7c10d82dd061a3fe41aa83fb06fa0a4429d81a3126e25c21bfc0d1080e0dfa1aac3550cb1101e16781d7060d0fee6c98f0d06b23c021bfc0d103aa21044218545063e089c4ee8285059a51741398b0b25a903460ea8027010a063c256808503aa009c546866902c2257c0688a55218612ac1cd952481a3009c4af81530a8a13c423c88e111ba1a5c185869f06fe1bdc3648b9d0c2a3e140689163214a11d479d437f8dee59f20eac08503120cac0c488ff03a90df6a3b880f0f8a20347fc818f22da4384825829123910b6623c8551075a16020eac0eb031e009c33492b112ba13b40ea894b063245b49e7958109561fd439a9525038a176c4ab84730cd6022c4ac90170a761b4c4ad41d5804e063c07592b112ba13b441688310a820c2c47581d512ae0b64b0a41d592b213b423c81110cd215441d684e70bc2116c5538b510bce476c94185d50ba2195c0a086791a821fd44ad8fd908d627cc0d840eb804e23fc4b040b18c460752042c0eb06fa0fec20389e7061a0dfc16682c9061a225c093815f1a3a441c89880b1064a0adca608c050b0e163c3498c6300920212058c2c9061a049c68e8a210bbe016c2a2815f28ba02c2222c5db2989101e977837c87f71bd418e818886ff0b241668f0c86fb009c0b080eb07f628045468407088a0b0c0138a8d06fe29fc3cc853b14aa12bc542880506fa11a453b437d8cd20df4845480581ca1a2c33490bb0e6a409488d86d106224b8a257c68b0a761534257437f804e15141bf8a8c888b009c54684070592009c546844514fe1e6452a853b0326049c85d91470e72018c8c292728f33155c34b819b06160cc48328c950602039430044458a8a009c1bfc61b0192543c542844514ee0dfc619444589d6009c22282a9235610b422583750db7222c2f0951a880f177c54443fb824e009c0b083fb2c26280c36d80271102220c161855109da1e6485f90eb08e6022c4fd853b080e27f41cf915f236a176c2f18d331f7e168434a873907e6069c0c68c948f3319a42768479058615044fc84e90bc2422c3cc87ff0f8a27ac398888b061627f4a87846b13f615cc22d8aa725e22d440a088db0bcd1e6634582c30cd21784845912f0fea1f141889025111646bc4fe87878c3e59221bec37d0fed12be1f384ae8da7114445a43fb804e05842a0812702be1b4cb098a030a9a13ac16485df1e1a34744ff910709da1e1c4f596050d161e64a87846b13f615cc782853b08b612bc4fc83e507f63e740788c7c8f33009c2768b7b140615444fe86231e1242747dd865715391e1e276854101630cbc05846d3804e0c2cb098a0313d61b4c36dc5df13fd1b4e345854d0a82009c36996151f2a27e4238846b13f6306c4fe46d3804e057c44088830a82154435986a727ce44f45fd82c90096005c00d811518c61b4c64a83e50db627ec29d84ae8ee7177c00446fda7ce2fec8ed804b0b0a4a6a257c193024e42ec39a87390f3241dc25792f08db755648e146d389da2a7232cca671e5502be7dc80ae8bbf19a44124323864659ca222c395072e181c54242a98a52223a0f2c11325cd073639c880f0da503ae07581e50bbe07344f38a21061a19a416782a9143a14e4098865d0916) (ReplayFast.packedGroup 6 0x7360e6846d03a636b20b6c16d1375126eb058f4088db07344d68dad03a2072c4dc8927224258b44ec43a795262a6422d8aa2873b268c1d3891c839b07348898b410a8258541ce91b307f6075423694df076b26bc4d296310a1a0ed2236c91b124224a448f8c1b08b6248c2358f3a87f7245c4c1899107d20c5434582cb26350fa62f08986873b1504b0a891d130a268c1ce83a7a91a26ea1cec541104626c21c4c1e11c490dfe4e68377138907360e685410ae90df6560852c83ab55ec4d18319137507360e681d505b726b44ec9521137107368d981d5135a263c0e689b883ab07541949315135a20dc4ec41d5a62a263a0e6c313207906ae1248cd481d30b6c6738239261902169c789fa805f03a4068802f02be021411b81271a5a04ec2a281ab039a010c09b8e5d2bba045c7128ef1051e3c3461c8de51bdd06ae04280d101d200bc0af81271a5a04ec0d5882f22622e6c5ce8237004e2a3447081cd20ce010c53090eb1cba5774089811714ee3894778926f09d20a3c14b84930cc248b488787c511162a120e6c23719260734a61932a839b08dc7a381e704960752075c2371f2e1b2caf68ddc81d3021401780d101d203ac0af813b0a8a08dc37b81cd0d4a1abc1be8d6f0086108420995dd20023e3a1bec0eb010a08dc01780d101d21bdc0e694c30d5e1a940af813b0a8a441c56c928b0bee52d4b12849b06aa003c01e92e70982130c1be837f08ea46ec07394f902060d8410c437f8d5e1a942058c9505ee241c1b08daa86fb221c0864355826e5774a5841cd805e057c09d8545220e0344042823706fe419c02181372bba045c0e695150d8a1a5c8a0943b01fe0b7647d8da6839b08dc5c98ddd039a0df464a41cd87de3f9cb128cfc81d7021401780d1024e03ac684812700120b74693839d048e092411e854719de0734aba40eb846e15146848355046e091c1248cef183a45fc74d8d4681d3057c11b85410dea0e2409d910701d60dfc05590672306049c0d1873920ee1f1401382c9205e49cc8e585e10cae03a21c4c541024e34241c4800905ba0e7611b8d27048e092411e8cef2aea33ec0228e9b01363e5ca1d4389846e3d4c5fd8cef0d5e091c69343879af230b41228d4e86ff08dc62a8f152a2a0df634b95ec86ab349c3578d47293e45fc60e824519dd0b76357865d1a5503ae27684790a82154435286af2b4a4f9c89e8115083e03aa0d5c2371ea613b429e8f95035a129407f81aa839b447467d41c5ad0e0c3a068c0d100d2021409f82cd005e0b246ce40d1805e02140688237061e057c01390d12cf62802068c0d105921dcc11b830f0a82154434b802708f213b47a981c52c2a42347ca8777094a11ac07f91db070e1af405992a314e211b453d41c5846e1acc9f3855108f21504187869717f6057c89e81150822008427692e90d6e5a1c27d8f53004e073481783550c1e071482b89fa839b19a411b86b327ce154423c8541061e1a5c5fd815f227a04542088113004213b497486b72d0e1a7c27d8f53004e02cc0e28ab120ae42fc5a889fb14e2084c2f0950a838b19a4093802706220b941be81cd1bb227ec3e281c501d341744fc40d1846e0c3c093815f004e238c47284eb05925a1c50183e9205e0ec454580b3062213b454090570d661292017c0e9005e075ca6880e9005e0b3c042813f03ae520a017c37f01d200bc06882dd01090b7e193967285bb254c345819325de0c9449c831928ee1f3c406877b027e0b7416f8eb10502086c11d8239047a321470c909f1dd90dfe074830911a203a401796751272063c1d380e9010a08dc1bf8d0b09410dfe07482cd0a8a03a4042831f06120d8c92e8893073a1a220d5c23706fd05ae278917f2c323572074c02f01a20214013895f035629fc0748a01031e009c47088dd2b061cd49e78ef314a903a60138a7f0166072c013816b01d22a220d5c02f004e06ac5008111035600bc0138a01031e23744af80d125622a2449f8a7709ce0e24aa18a548713009c46e893f14ee22e427884790a8e238434b82d9150a0e5c2f0888b08aa1f143d0868320c20b0c0ba813328c10b6623283ed2b5a42e20d5c02f004e5a244af416b826214e401390db0f821cfc80f81ab03262952074c02711c223740b5402f81a20214074802f0dea4c542a0818f15aa592c02d96151af6285432e8962805f1bd498a854115aa592c02d802f10ce04c4034909124ce130c9538fc50cd233e2074c0d1010a03a40c782d90712002447f8027142a25621c4c8ff046e3d4c27684790a82063c2a8802712b2183c29d80b303521cd49e7894b0d2e39b41c48c93191a1abcad2861d0be6067489e438989da15041aa96150eee32a435e91da86ab1acc35b92e9194e30fc14b8c7685b31cf411b80271ea64d341aa8389018e030c1fd894b0d2e0b621fdc669004e0c649e795810fea1cd40e2866b12ad0b66276907d004e4d3441685dd08f215042a88d7512b61a7c1e082d912ae42fcb2d916307650b66276845505b10e269a6882d08e213b425285dd22b6255c27385e12a4a252c34b8d7512b611b422a8c89048a38721aac027269a20b423884ed094a177411b8f5308f20fe42a08551061e1a9c35986b71aea2fec89e955920ba40c44ad811329a6178423684551c5e091c7b142a3822e4c0a074c0d1010a009c15184f501d2)) (q (ReplayFast.packedGroup 6 0x73420e8c93082a3ccc016841907f218e47a08e4d00aa4de43ab875b0e361c5405b8067011e52d434b86c7250a34b40b282091e190dbe0e6846d17f21524649802907f202fc38e82830e323fb41b78e81269e15f49ba8e4c86df11b40e68bf906de1524649802907f202fc38e8283212620e45fc454997f20dbc79d81cd095b0fe42108f33077200b4726805500d61c3c38882230f2a0de42bc820486df07341fc8415083a3ccc649802d017e1c7438c82831fda393402a93791e960dbc740934f0afa0812236cbf91d7e3d1c2368c93049200a40e683f9017e1c6438e82831fda278c74086351e960dbe137836e88db3d1c1e88ebf08da5a4c7db448f9d7e20ec1b2816088db03240e643ff8ba23f2a1e8cbf91d7e07341fc8e2500560f441ff8c932656160479980bf082a1c7438c8f3b0e9e0a0c7f693570af215ec31d8f4b0f3209bc665936b1c990ffe712802b07f210742108f3b1e6616cc1dc83790f061c5c36943d187a23d1a1b7cccb00a60dba1e8ce251d7e091c5fc802b0fca1d2c11190b11c990dbe0fe8e4c839b3afc1e88f41039a190c79d41cd87a23d041b784ad0b823afc2ef81cd06de4d4c79980fd19260f447a082370ef50f461b7820b03990dbe75f81cd06de3cec1e88c9326560ffc79983d310450ffe712803107fe02fc200c71d0e9e0e221e8c68303990dbe7128ebf039a03f4649932b00620dbc1eb877d1e810dbe0e684ad01fa4cec2008f32843b00ac9c188a0839b3afc0e68f3b1046073479d8ebf095a0f445fc821d091e324c0e68f3b0a923afc01484ad03d208dc128846d0cfa3a0438c8f3301263fb41b7920926e23d2c2e885ef1f0915267fa8f3307fe0ee44de41cd97f2123c649821d095a07341d693391c2615220e6cbf9091e324c01481cd0439177e8fb87f888db08dc12880b501263a020e6cc93095a07342ac933908ea3a047098093016a1c647f693711e9610f4236448f843a427c25643d1a09a219a10ecebf17f22e6c5ce8e25043a0eb42478c93265619ac4068f330ea23c649aa8f410b620f441e38f4d0eca34b4b06829b1e1a14161578504891f2fe410e848f075a38943448f4107ba011c2ef8237231237ba2efc02b0bbe2282344c48f1d7e12b42da8735075a3894015886d10963ccc1b785df26ae16c47a687652c1a07b432785e31f09177e3a887150bbd123e1d68ebf1c4a00ac256848f19264cac3358f33079a3d0478c87730ea21c743e7448f9c4a00ac0798ccb212a1c3c38882230e9a123c3d78f40891f38946b488411e6608dc0f0421d843a3cec0e6848f08be0732247c45d137908765fc8ebf1c4a00ac25681cd0ab20874649932b091e3d0444a8f18891f07342ac84ad043a4cac6498bf91c4a00ac5cd8b9d0b6a22549aa81e10b623ccc7a6953320f6123cb0685b529a60abc107421d97f208740798ccb0d12210c7a0468980a608747998e25108211d411b825708620784740874b012a4e5232cc3cd1fe912b67a38ebf106e12b432c8bf8895b112c3448c931e8e3afc1248897095a0eb42a4c887100a332a256c68919263d1c2a484ac912f324c0148f471d7e0924712963d112b1d4438f87e71996221e07c8dac8d133afc7a38689106d177e84a85de90db16d479d91f710cf18ec7a5484ba732014c2ef48439c4a2fe4015960b212a1c3c11187ae9083389475f85b51ad218748fb8f330bee3d2c2d98e811bde3f749ac4735846e1cd241ccf4b26f2393241bc6411e75208e3218f40901b00a438f87ce900b00a43f391f521291f3e38a80b5000e01aa3bdc7cf0ef51fe631c8f4a8f9f00cc3dcc7e70e3a0a0c3d7d16b1c991e669a78e80895f3d2c2578e808efb3c643a8871f0fce1dee07b8cca8ee71c4c369c06b00aa393233ec3ad0cfa3d1c0198f3b07fe02fc38e87190f2e3fb41bc857b269e4ce4740467d8066092420190dd1fd202fa335cc930066389499581e127321d4400393808803324c0198e25265607843a8871f0fce332c20080f71e75100620080be8cb304046d64581992600a4712932b0b664bfc05f45499e7600a40e685590492100c05f87190e4618d47a58475086210f466580530122035210ec5bf23d1073610e85810d123cec0458bf90b020eb475f821d039a0b5432086430c763d1c7a08f4b0b6a47dc11b825704ba3a04712802b0a92177e66580f11b59160632c821d1396270c22d86891e7508762ef808b19262fe401486591396073410e85808bbf324c32c866b1d7e177c4cf8e132656092401f95771e8d100620083ff1e8e4cec7994581933e183c7098581265519ae32c89c31926272c0e6866b133e183c7a3867d265a16d424d466b97f200a410e46598cb21b4c045866a8da7196475f81cd17362e742a086970d8e062436485bd0c3a17cc2fb819f186a33b2335c6590cd6324c341c0fb1b5919ae32c85df9d7e07342ef86828cb3196433586d319251cd630e85f71bdd1b4e75f86830d1303fc6d646839e76190c31d86411e823d2c8428f468cd70734055866b0a821a5c36386c9031216f433ecfeb1c2519ae5fc8029043a073232cc5412c29177e11380ab043a098401993531e65177610586391e81160699c8f468a9342549d09270843b08dc16a82271d02024c10e8ff7016914e6334867c8a0b0ac426a44af84de332a256cff51e6511b666587911c99) (q (ReplayFast.packedGroup 6 0xc5ca26891b0692406c25587850a1a1fec7f0832f1ea1089683b87c5004e08944eb43b5804e42bc916865d13550e2601388092b8248021b6c02706860fec0ea8fdf076904160718104844b197409687e2840b054ca0a41e3801226da090c4eb05960514396405380a60892056c02b077a4e6c450408f835e077a01cc039015a3cec4118ebe807300e42da80ad1e761c0c75f911317f2023c0138e4d0c763d2c25681610a9201540478027007209fc102876b0ece15e42be874f1fda4d649ad8e2504ba324a056c7031d7e2fe401c8e4d00aa02b47a082130b9a04841c493388243023c0138707040902b65fc8e4d00aa078c01c83e30e063afc889808f004e10f47a585cf26f208143ad82370e2a1c1c2fb80a10c3a08d420e841508321a5c649932b1e66105c36380ad06da1c140339285024234b2383c0f319d910f62e8843d04de09c43e780f32c9d1c0e3818f411d7e2fe46658053011e009c01c8e4d07c6190c2e686391e7608147a58237071247da381c7591d7e332c7a580390b6a2fe40299113011e009c5ce8b9b1c9a4dbc31d85cf0eb63cec10287150e4e08dc3dc87030bee18742a3841d0816324c13d80911eb60c4417a80d501a643dc60186230d222a32381c0391d021c0c04a841d0e0d1d6672685d1007217c42da8ebf17f2332c02987e506e6201c0f588050b4241343ac8f8b1f46177c317480780723afc04780271d021c0c403909f1bdd201e102857d26b91f9675f85d1007216d45fc87e50bcd20160478027007208dc12b8251040a09fc6498e250af2514c3b547f9828a139487c470781aa10c423a42058e0e08123f2c3ad011e009c01c83cd0f723ccc38787110e2a00b411187950eda4dac13f8579046e0de41fc904c895b3afc01c823704de47dc2568cec87130fe420a83888f730eb41e69095005a3cca381c08f004e3a0467687028cfb19f43dc437b805a0dea3cbc79710e1177e316803503d6177a3f0ce7519f6121473f47cf8be207a42e090688f733cd45f883bb1e591ebe34a86551f090e9e54783a68f3308ec6444797804e23720aac1552b650dce1b88373142d1df617a827a8ef72c9c5af824515ad1dce60e8c87090a32423abcc1d052231d239ac6190fc1177607f81c0882f00b40148c868443077c6d340399c9a088439a80391e8e3afc64985dd19963d1c75f826f082d1776124808f004e12be02c901504fd00e675f8f471f6e026c75f8f470c6a19047a58f3b0bfa177401c8209095d177675f8237048e58942ee8e248e6b3afc04780271e8e3a049ec85ed0e6a324c0498ffe8e6b3afc7a386411e761d5c39a42219e8e08848298f408eaf3afc04780271e8e3a049ec85ed26b9088604780271e8e3afc3ab8c93049208843b5827e8443023c0138ebf1c9a3d1c3ab8c9304920584134820b17f218d47a585d100aa08241108fcc8eaf3afc04780271e8e18d43208f4b1e7617446b48f330072082c1048bf91f9a0eb439a802d0b56425438887150f2a1db41bc860f04fd00e66b480388e071e44381473581e6332a399c5192d291c8e02a95f08bd7145c2f546d38a2e477a344d01316f51a0e7358f070482383a33ec67d1e5e0ef45f7467d876e0ee45f9466b8cd637fc1488cee8cd70a3c14d8d148bdf07b451245df84da1a622eec20906c9118e8cd81c880bf1e5c02f40bf88c612fc98c40bb808a013421640038176000c05f458197322e142428aec8af7353c1238da6891f0eb41c74433875a0ee42198f30880303fc6d343d18bda090c399438998523cca110c3ad0e2657c20e6c05301a9023e75f82211e76208c0e6820b011d07361108f3b1d7e208c71283d1071217c40e68b9b173a16d42e88401265637bc13784130846087c0f582f50d2e41a43638fa31f15100675f81cd07a20e241fc84011d02123c6498031017e1c7438c874f1fda3dec2bd935a891f17441fc84211e66239c1d694f888030e241e8808f039a0fe42008c93006202fc38e874f050609bc66586eb1c9910065cd8b9d0826108c10f825705ea0834247438984423cec4338ebe84430f440478ebf039a0fe420a841d1e66324c0198389044233b41058f411c9a10047a5826f199602448b59523016d08861e881cd083a324c20a8f3300660fe42c08e81012602f438e871905063fb4110857d1fde39322c0c08f071210047a5820b1e820f440e6841d19261054799803304de1ee466544018712023c2ee8ebe87130f440e6841d082a3ccc995840107123d2c1e881cd083a4cac64984151e6600cc1fc87e7017a332c049854887130f440e6841d2656324c20a8f3300660fe41c4874b0ea2088c38f80bd000e4d8c72643d19d7e3d1c1e88fb68a9309bc74044af849e09b424743d1811e082c1e8446d8f2e432220bc6351e950f467a38ebf106e3d1c71283d1192600c475f82470fca1d2c3a88fed0e3e278c3f38635095d0f460e6841700733ccc71280391e8e3afc1238e4d0fca1d2c1118fed0c6a3d2c1e88e81271a001c9b443d184de4db4665436f80520244af991f5016d023e5fc81cd1d7e0f44236836f011e3cec2568c93005233b41fc8e4d00aa18ec7a5826f1996024405b88070e39023e11b85c103d207341fc8415083a3ccc6498ced005a17dc0478f4b04de332c0298091016e1c7438c87970e464aa47a085d101aa10c41369068811f) (ReplayFast.packedGroup 6 0x136a246c4dd09191a8635095648b4f3ff42d347e58a66287a3f1c59b18c51ef6076803522911eee3508a2e8f7309ec8c082728f0b115c22e89792a1e25ca26cc4d909ca2492286c3170a191dde19d918a8e871d0c22f8a4c8e87115c22e8a51210e293a21ed2f7087912c618b84b08e5752344c7470390e6009c47046fb9322009c50146d990f22612356c027135d17ae95193772615177e35686fb1689153e62f824b1bcd14e65008027131d14361a584b18f0a12c47ec90250a0614049e644d79242247c81d8922887b256421e8956894b077c6d84477a37e248221ec55d08ae421c4ad43058f720c1401a43fb91f637321dec0e725550ec66418eaf04923c8a1b6c65d136d0c1631694fc817f46cc05f4105865e0c1205fc70b06da02fc0828069035a016c32e854124ce4c546bd83b1139a1efc4e243b18cba19a41d892790f7e247a1d8c9210242271a1b6c0bf020a584c2a085752c2a0ef47ca84ed089611ac1d889bb138a1c0c494950d10ca0db21d8c0bf0cd20ec44d98985136224744da814512d90ec60828f95089613b405f82c707620fec34b830b0eee06248ed860f04fa1af4a2543bd877a3e844eb945112510ef633483bd136626dc93c891c877b19a416383b1077a0c5c80d944d0a1a0514a8c865d12490ef64c390c113190ec64c4901912410ebe275812705920ec20eec195134502fe08280bf0a7e15d205fc0bf020a4a7c0e981dd08e23e541d7802700121ef449743af817e041494f81d303ba11c47ca8917123a249432e83af125210f4a95891a875f0b1c18b9541251d02fe082929f03a607742388f95017e009c00483af061e186c06485eb0c8e195cabe87f3032627aa1d7c1050ab22f4c06840bf820a1294260929f03a607742388f951f320ebc187861b019210a42f583910c8e170c29c83bd03c611dc05f43bd877a135a29cc0c90c3644942ef826489af26bc4eb8d6d13210ebe08284711f2a129426b84c309824a7c0e981dd1f3259f40c4853903c626144d8812d0cba0b242a78145075e19a4acd4539a00614e436c8701a032275a36cc65d0596402cae087bb2cbe0c443958771054f2ba4153453985961e244c8865d04fa14e205fd29f03a607744c281450a9e3e644d889a3094a135c0ea89bb273a19a434587430e921c0440a83970db226d430f80be887b041421e84a48f9f009c13f47b9867a1a62396c0932c85137e2e883c8895b063c0a284de82430b243118120887b130480143fb804e42bc21e412189d619a4855865d2479041637796130d721a9c35b86b3095a009c09087b9020a1544426884f122e0fec185818904fa0cbc396847909da3e3c7d48bfb25d24b9c75583d3220e5774ab2815713122bbc296860f217e52ac7e789868e5b245c09d898d0cba04b468744ad82421ee437a810500c612b448e898509d61ae437789bb27fa4d0c4da81c513610d262388428838b178422a899c82431bbc39681af020a018c0e2812107f609f474b41c58d6e1ee439681af038a11c41a4472d8dde1ee437a872d123a041403189bb0cd20b248a285e1011626c226fc4df220a04a494e47b9810e04123c5c8cf004e21823c4c9ff004e26323acc027130515264fc8027130d0e76494813b16a9041637781050dea1cb44dd839d0d721d3c0ec85488e9f0b2448e472d8dde1c2e2ac802e8e0f063c4f547058586083a381c2c912511bf6b0f8d8f0542352a379c58525bd173e04988e88af31a2c6df456792960c64497439d8dde173c2b3856d0ade041437a84ad137615e448e885910b6154427586690d661adc1ce86f308f24b9c5fd92e9033a044c08f81d3130a43d4394860911e6182c400831121162ac485f89b08de719a427581e30de61bf21cec39d03a6261237ec1e30276348432e8d3d1a6a18cc84e45cf895a041437a85790b9e044480f89848de7140485545cf873a584c4c2457dabba47922bcc1050dea12b435c86ef03b226ec2a4c4f50ae6112c87e846b136212dc4da44ad8ab21bbc06843f589ce0fd2255d4650e15105e0ad94d2876b188c491422581c6040a082c10509ea08940e782d12405089637786b9020a13d401383b50616062411289910cd209f4163934d03b243f44c48573130e0fa4307844b220108961128104876b1bbc35c8105004e08944c889830cd20b1c9fc880f0f8a422c87e8986844b0d0c47f4105820a089435986a70d721bbc20b83b4887b26bc4d289a90cd23c6a1dad34327fa15441da84790df9105e0e982248713009c1a18fa1215e269a112c1050d661bbc0e283fb0616062413e82cb004e0d3c3c4878b20ee08943f68bfb023e480493989891322176c1f4860f27fe513c4c541c58dde1adc0138929122e248418b81c512360c2c1a481890ade183c1978dae838b4fe440a878f1f11041635986b70dde009c1a18389212e5614088813b082e10f42388343020a03240e243b58686044420b813b004e0ed44eb95c10cba338a1dad3fd05961bccb4390af004e26941da8821135110f64c6865d2531105e0138929122e247c4928669058e4ff4850882112450e26238802703a60d2416583fb0616062413e834f0f1241dc112905d17f6047c90083e924e5089683b87c50596009c1128389251e26321fdc2cb004e0ef4ae88990877b0b2c01390af2032260a1a4c0271252245c33482c72a42)))) (q (q (ReplayFast.packedGroup 6 0xca4166807d045a0c1c02d8867045a0b34184831f06c6075cade807d056e0a141438fd1073a0c34118831b28d216ec0fd80131b060ffca7880cd01ce22949d289228637040407a837324fd0c361668309063e0d8c34b92e5114209cc13a86cb01ce17c40b84307a8ba1282116c2cd06120c7c1b181d72b7a01f41a1822d132a083c18380f504e50c1e15b945d041e08c4142840924fd08b61668309063e0d8c0eb8365045a083a16fc103051309bc40e413986c204e2116c69701f6218478a86af1e1506ae0d58c1082a30a746e840af89e202ba09cc57b108504d61218e60825f356c6e6824b1861049627284e1123d02be09a953a80fb0ca4057807d005d02be09780af065601f418682cd135a249c19489d905be1caa057c32b00fa21c4439830d015e263c19489d9059a04bc4938669028a497418f83072362049402d412f80fa0c34166931503ae0dacadf83630de2270c4ec8407135a5514193898e815f0b34191407d825e23cc03e80af10ce15142718139064a1f2c3ea87c520ee0544164828882a31f2c3e890250cd210f4496868b068e1b443c38934827301f42718669025e23cc05788670a8a14d4166912d249a52743ea87c5064a0adc21792e90cae061433c8445129904be18682cd025e48ea092c69f0d2e0494357822d063603c407d8807099e4042092c69f0d2e15140928f96825f02bc43388f3061a0b3418f8139060d04967c2822f0986050a03ec31d08ee01f405788670a8a14d421e830d059a1bc43e585710e121f443e987d50156064c5a188e71ff2069c08f812f024a0c940a888ef0cc21abc13382b7045617ba0a8c11f0f0a21244228779015608dc1fc861b2a1e2fb4133897912d6086c0a8910b23fa0a441704709887a255492689f68ae31f2c3e98ff90a6a15c4093925f12a915c63e587d31ff2138c29a843d1b66243a23bc30d059a48ecb1c80af10ce01f418682cd06b204e64758887044e067409c86af257a0d56078827282731a5c2a28f9711de23441aa92f52b5d01f605788670a8a0c3416681d706d60d8c37895bf08ee04e403e88cf1aba1abc133826b1ead01f627882cd00fa572a09cc4f1018a572c099813888ef0c340eb85450192186c45c94e1296604ac04389328273047c21e80ab018204e42718db28273226c44f8138815f02bc27188e50cd20c3416682df11e611dc2b882c921122694a4689868ae3245c48d958b2a4911de05788e50cd20c3416682df11e611dc16493a500b620642b8884d011643ac4c4853308ba51e493a45718cd252340a291ed134e24c4045879b28d111de271830d059a0b7c48b891b10ca5492057c30d059a0c1c472866911e602bc23b82c9211223ac2b889bd01f211747824477923e117c9a087d10f5a40945cf8709124502be34b830d063e1c34ade82cd060e497447288f308ee4e9402d8545103242fc27789370d5e23fc1e081432b7202ba23bc4e30ab223ac5508571124211dca0580cd25ee580c49149378a8a1a5c3638359045d2396479830d059a0ca416f892913224e94164805b0a8a46f44e284ef11ca1ffc045832528d20adc2ed952725d123ce0eb88f2926704ccac9493188ba269a322c4511046188c3f48644922b039c4f2491388d24b1a488c45f28650c6eb2a8911063608b2488c355018a25d2486d42b27dd212e2a294e8851319a419282cd056e5954186922d0d02519c32b85db028243c4a66814303ea008c1448f85109523fe97992dd04d123ce1668aae91df1e7c78548c5824e13ac16488c491db33bc70d84851c4523a631e8eb68b9701eca4d40af9f721d7c01282ff051602ba116c5cb0459122e08f848a91cf2d0c49d48e589c6413c39892f728c64bec4e644d788ae135a470c329005d234e21e802e91a3031409b949e919f012c41b48c5a1ea3e4c8c748b5981a2ffc2428bbe9167105451c4899a136474a430c03d06a91c3600f8015001a006c44c422fa5d21c34973422dab7a099c134822d045e07cc43048a1969a09ca44cd5bd2929225e272814520f24b4a44ac2491d69221e34b926c90fb495c4a4431b818a030418d943090db0a74669436b83ae0daa433d19500b521962ed90ce82cf075c0b348618b420f040a1484b8d2a1b2a0b9c02502e6483a21ed6890879210e8ea8a1090774c246c8400b8016005c09c48398c623b42418cf8d05191d0e7c692e6887b434441d869123b2187c339815b25de009c21e8127203a2d0c3e887d30faa1eb47d687c520ee0b2492587df239612d4529865708f215143a191bd149a41742779157149e434c528443d90764bbc013894b032610f46de895a887b4bbc01384e30a6a20ec21e87d31f5a436c4ae85450fae1fb43ea87a11ff21f443d6869123b2187c19f815b0ce6540c2ab8457106207240d480ab107225643d490d3215a255a41cd65b12ae0e5c2f09248906320c430f815b2a06033441c843b12b243ac1cb89569083151c30384c5217120ee447818d107640743e98ff90a6a420a41dc0e3004e4bbc4b0853521a20cec4a5868b25fa1f44812918b235d20e606680e5256e256a41bcff510f910f62ad843c904711444594821817e2a9a2d3c2490b4d203605f9446901300a43f3480782ba01823c4c05b0f11201605f95de827304e409b4801a26641c23f9d65512c901ce039918c89bb006c46244db8a96) (q (ReplayFast.packedGroup 6 0xc0e0f581ed031a0654181885480df007446e82e1075e2204377806e875f007446e80bf05c207ac0f68517075e13ec18882fb116d145e27a81d9211d13ee00e885903d6008400881ed105a04dc59b83af803a20b41d7885880df074c0d680bf03d2008400881ed027a01bc7774373804e21d2194c8bb10fd0b86194801d0b3a07ac0f4858b03da1e5c05f80b305c23bbc35781cf0cc60d4e05f835304c50b8605f826303d207ac059801d0b320084008858b1d4a4874580882f180e1074170861c86530dc405f81e903d602cc0f685410652241c35783730aea20ba1b9c1e903da19aa194c0bf03d215040f6890729b20ca44174371803a1e5a1a9c0ff1f290ca60f481eb01661abc2ba426383d607a4a59928b02c102ce1318ddd02c101be2ce858b0cc500760098599004201bc059835d002200742c5859d06a635fa059c2cd00fa21ec05980fb03d205840f58308816707a403e816103d6177a037c0b300dd073e2ce858b035a198a059c07d02c207ac0f48ddd1bde07a40f68357016501be0f5806e81671abc483406f865220fc9fd40358a2e4b3a011c01303d6491a00fceaf1ce608f4791400b802600540054019842e545c1074013802600642cd801301122384009c0130046007c0138883087a1c0c27d81cf20fe234a00fc0230026151401a837110b6213c48288570c0e4ff400f88630e06217ca1a87d1204a4fe42bd8876804706bc2c88589003e044476085e70732077a00fc013122600d200cc835002700640138ec100261c0c8ca88d88027006476080130046167c03e816110ce0dcc01a85970b221624232846911f2187499185e72642183c0598ca080333b042bc80130046007c00c887700de21cc2718f810faa02243e2840910b5166e04488728af7166c2cf85890d1e004c011859f0f7a21a22bcc6912a9e00d22b8c40311e914c60748d1305324c421b9c91506e5099e62a826702c114766f48df9053233a2270c2572311135e47d8da71ad622146bc44b189620c5c7c44445ac1e356a204c66921450fc6197814320410c6630587292401062631f8f1e82c306240138161065206240178189004e0fc2167c3190af2446a0c4c2cf088a10244c0818910f11026868844502c210241888993062a2684071888f10364122222c08910de267a167c409062211140b08089059e267c05f9348888b11144d08409062e0c544c0969113251116222912313011116204832902c2214c42883131de6264a204c44501121024222c189133d10260b0840913420b1c82c4409881211142ac8477a82621e2222c98108ae117422f899b1332421c4cb440982c2138c8148562880f1a44893913a87e302240b042318462291a1d4c60f073b29fc01389ca86d7009c4e3436991c6237442c88b7087a44b4440432b8a8a53ca18dc43d10b10b862a286f721fa0b82183c1eb24d10b862a286af0c360e3c6ae413387e246aa040c2d1010219d40a982bf0b1e0af417194c10b4902060408c5d05a24e12040c08100fa1514099851d274d04ce23c84f102a64a0c1cc40af815e04cc7668ed50c663b5a099c1330c7a18dc76d413390723b3a057c0af27ba18ec3208f70815f18fc31c86431ed10206278847902a619d42e4861b015e4ce412e82d106360af4357813325060202099c23715c62d5c59e80931fc60b5460285a4815f186c03e80af02a613c42a2847905c2095c0998d5d060e45d2099c2e10c3619d42c98591015e054c278854508f21abc5ce916309aa572c1d4813328610b8630d826105c20c6e30d807d02a613c42a28479093e35744678307a2c614749b986c685c302bc2a286af0d522e74278847902a6236c30086750b2616448b184d50a5a572c1d480a5216d02be2a2815305a202ba13dd2652b05075e9d18b3482cf21b466c4089859a075c034911303ae01a40b3886711e20c6c0448329060e01f41ac82b7085e0b8413d88e713ed0b8614085450a6a09ec19581930d161f2c3e887d30ef23fe417081a9034e086c055811f2516193482f432b925a40743e887d3204a3fe409381a321c602cc8d791c713de187c54d427b8a8a14d40c787cb0fa63fe48a681a9023e02ac82f86af0c9a3c520ebc3230635059e183832902ce26bc0448991032a075c494814506d253142f1827b019a039c0d889d31fb2115c480427b864a09ec139832b0bfa5194317436986360c1c194808902ce075c1918069064a26444948145135e06544e285e1154a1f443eb8fd90fda06c4066827b04e60cac30f809b2276244461d824907fe322a0ebc1d70635059e18d816703af075c191416782ce0c1c0448983123605143348369274a016a1b4c4e506d21f543e290770592519a1b4c85510ae2a9497b89a521d6269a0b3c30702ce02243458369122e19a4044832506d64bf43e890250da2471c30f964913150dae19296550112213c29785330a62262402d90eb259a261a1b4d48d0fb64f3c29987d126be2a9426b4323864a0c8c1b1431b81120ca4183807d064a10bcaa8831b1342264c4c0948d12310c6e03e8089064a10bcaa88329060e14d418d8b43249a276a1a3c063112d02260e88088865701f43dc4089860e0222191c13f06d1022619392c301110c762a284792516377459480c30d5e1a9420988c1293d0c6e43e892a861b0a5c6a643099ab6361c11c8d72860f) (ReplayFast.packedGroup 6 0x7ca4aac95513a211544e1495588be115c4df49538c9625369998562917f151c45f93430ded04960928562917f253445f86f6929f2da476e824318dd1776187819b015e03cc2ee41c190ae07024a3c9b7087a2a2245fc54703a611c42b984c3205a22fc352894f152a251a4a7c4c30a52478a45fc8bf08e202fc2148035120a21da45fc61b117d25361c891830ded21162c683ef10892526022803f020d251e2ab92b9128b07a4012885f009a109a4a1cc7b184a0a6465648759a223a8414c8ee2890f40242434237846e21d24a0c2371bad0cae11b8bcc82c30cac0b0484b90960582183c30702c10d4611b8350917f22fc0b048b391660582386c70d02c101f603e8160906f20dc0b047af8f5e058249fc23720991b1611b86c482d708dc0b5493d846e317249dc2371cd91d1e3a381608297052c0b0480390060582285c50b02c124e669781608e6b1cd40b043ab87560582323c64702c124de95d8160926b08dc8a948a7846e229a499c2371cb924c611b8e78925b08dc65a492b846e348a48cc2371ca9245611b92d6922708dc8dd490f846e4842486c2372a2d241611b8e9a9203543c0b044a1846e128226ec23709b90bf611b82fc91ff08dc60148f99eca0582479c237296923c695e81608fe71fcc0b048ef846e2afa475c23723ed104611b841091cf447c0b048e5acfa0582470c237245d236611b962491af08dcaf648d1846e2f02467c23720d52306a648160917327740b048a1846e525a44fc237298521364268160909321240b0489b846e50ea44cc2371fa5225e11b9284910f08dc8334781846e1e02442c2371fcd193611b864c91073e7c0b0454f8a9e058230ac61502c1096e12d816084bb09740b041f383e605820fdc23703f5097e12f816084b309640b0430b86160582127c24f02c1094e129816084af095c0b0425584aa0582128c25102c109361268160845708ac0b0422984520582065c237019508d611b823484d309a40b0426584ca058230cc61902c107d60fa816083f307e40b0426184c20582187c237061d03060608160818b03140b041818302058230dc61b02c121fe0ad9162819303240b0487da2aa009243dc79316be08e459340eb81d6026c05948778a821b2a0b1d4210fc208f40b18f3090eb52d46f147739a1a50843b9823b19f6121473a4873a8421dcc1248d271e6212147a2487180fa21b40b0486f9e6e38741238eb4859f0654167486d9b4e353c1238d7886bf0d7c61143f18bfa0b4a009c01307e108c6009823090d7004c48648698026291a425c01310950c1e009830690cf004c44c4173802605ca255c01309551ebe00987ae85b3004c16c44638026118a0a4c01302911a36009868c8e8f004c3a3486580263bca401c01310050ece00983b290c7004c556480180262002038c01300e11ba600986e890c3004c8b4473580261cd2091c0130245217e0098a6080e7004c039469980261a620bdc01302f51fce00987f290b7004c93f48578026466a0a6c0130299214e009955690a3004ca35484f802643aa426c013297d212600994308783004c1e048458026473a3afc0130ebd20fe00992d882b3004c0ac4839802648a234ac0130d2920d6009909a905f004c7dc47ef80261fba2d0c0131f0d153e0098f8485a7004c2d0402580260092095d59d27d209042a7401985a6021c095807d0031206e98882d70526344a40cc1370276012c7c7480789a2130c8ac4227844e05823dec9fb004e26223dccbcb14ee1154542479b83be4d1a0b3c1670f360a6c64b479b9b360a846a6416782ce338a3b7c76f17051e1e3c28b2516fe0a5c5b747858f0a2c845974785851e0a745b9477997062cd41478b788edf2cd414e8bac82a336740a88d5a8e571cac640829718e51cae147829d18f11ca65b190b315d51c266568c9b090a3092381c79316d608ec570423f9c7a08fc656437d95a20df2368cbbb0cea08f412192068d8f0b9447d461d8532366a2d3c61d0cea0a442d38cf68ceb305c628461d894e08f4121829118c1181e5dc824917d118063038bba8b932eec30082910b91167e2cf861d1dce0a64790461d8b3e0a7c1488ef88c0f18041498edd194e08ec74746019d3a31dc11d8e64827f01f409f81608b93129c67f459f9a7a345c1498d1e8b3b138c97b459b853e4c422cbcb1b165a08f458f4591966a0a5457a458b963a3ed456545899c0a38cc1498e1086470b3403e8069064605822bdc93d13bd0da671f824918890c6e72c8c5685c339cc79182431905008611f8e16803b00741708021063620b41648859087a4afc440431b803a0b84010831b05c20074440802110b246543e588d70fa63fe42bd865728260da22bdd5a3093d0da6170801d00421564471836910b21f2c3ea87c509c648b4161832f2ca915e627282c51e2d145e6b98d5b047e30c227dc02710a90ebe6ad8d91052e37421a9c6b7188d0b861a982e1004e008443a84b110990d4e01381eb03da0d4c42a819b1d090d4e17080272a4221d2170c353004e01bc42694df05c10d4e01080270ab200740f581ed10aa1dbc23b884c860735840b042e1a826205a0e7c02710990086010837080df19cc0f6833f169d0086010801100de009c1d78817058a07b405f81e9026e3bbc17086910dde47cc0e7917b109a0c4418190bd06a621aa1d7d41305c1))) (q (ReplayFast.packedGroup 6 0x2c125866f18d1002e00e80ff0016173c87686ff1a25173e061841b081a107442f8d13022a14b42d6c2ef11ad12be12591090586036470384af0b9e094c8fd86410b1223e438244afa21203640558265058644248fd824b01b2381c31a8e0904de32dc1368e011ba60d14257424ba2120b0c14e828f049603647d785ad0e56173c018877f1cce47ec31a93551dfa1d443a6826f0e3e1da466187cf0fcd1dfe16185cf221203645ee8fae8e570a74147824b221203647d782c323f6190477a80ff1b1d092e147829d05861e14884824b18fe47ec12382391df2399c2708dc5043e0bbc5da47218d86435c37ec545126119be161866e84970a3c14e91090586173c12583531df11b36366829d051e2dd2366cb3105262c8a2e7c72b0b9d19be1a989068c5720ec6ce45dd817e009c1a1898f122e408c3c445d98bb218ec3208f768bb33dac31a8f6c8b9f30dc1498c408b57155c43f451d8a3a16ac68282971a1d16ae14a8e5e8b471af435b81508b234e0c7bd44199bce340c1508e9487af37ec68882a11dc50f5637e93b719c50ca65688786861b366c1868d88817b00cc03e86cd090a1e0c39080bd004e1e34544430596f22cd414b8bac84bf106482040d98c36036212dc0bf2725095644e8d1082ff05dc1d74151865238342e78efe81b305442d1830504aa096c12f801d017e01f435e86190d6e311c949884d0f5e0f54315847501b209cc159808b0206077c0bb85dd02fe164445d8af322c5036612d85a30d7a0c2c35b801d060a4a4c13880f90b56132406c43d584b6054435e86b7003a186442687af060a4a4c12a80bf07aa09dc2ec83a127d50f5612d830502a21af435b9293188e007430c825504be0f542a7866f0f5d0f5605f905504ee0acc9f580f907ae0f5458b91630f262cec5d48ae116663e4456141518efe0c2c2d1825504b61af435b815115a20ab4139827501b3372435b86bd1ab62c5c6e882a1222a339406c96048eff168c12d80bf00fa1af435b81df0efe0ab44638d428eff054c16887f28e5b319c6ad471d9c6a34dc14a8ef68e3338d47b782a11a6d17766238eff1c1a05dc2e7c2a11a35168e07185a28b57213416045a384aa0cec139455d906a54da182c44b04be01f4182855d0b4616ac185861b0bba039c2e781068bbb009c21e8a4f150244b43de45cf88be022c4de45ab8b4602fc03e861b0739168e2ae830508ba116c05f807d01a226e44e1834328160aa429c455d860a186c03e855d0733117422b836b0731157605f839d01a211444e84509868626e2182c6b70609140692a878c88db1ee401389548733117422b8a7a860b186400e830486df02fc3dc8343017e0e641b7845514150e6622f8457140d0dbe05f8a19150a0d0e1a183990bb611b41b7819506260b1c2718fe088db0dbc01380bf08da537c27fd413124d11b61b78027017e54844ec440baa220af21b7c3430d0e0dbca09834286df0dbc01384b1135d0d0e1a180bf10f10dbe01380bf135908de0138928845313948b7417394aa009c4d6415990ae483c01240b7816e000c1a080e31f1a07a42a38691046e03240c0861b03e607d4133868f0452197c42d846310ae00940b985291f86056211bc0030d22151c31481e9046e1b2c2e2868f03f6241432780bb04ce28dc442423780061a442a3834101c607a42ab85a108fa22844a4840b27e207fe47f827282b3000c1a080e303d202ec212842d01fe056205bc0b7030b434418740b780060d04071824d04e5000e45f9439016e22fc11b89010192186c0c280270a8e0fe40ff846d06de31c476f85cf00050dbe01384ff1952000c1b7871889ff18d42f6863f09fe32ac396800289ff038c27f8ca3199e000c7fb89e889ff038c2ab86f9041617441398225037a3eea236ce611d22190431f86351d123a34749846f07fd07fe064855707f210b4290852908da07fc7308e910c7e18d474690e51d2507fe01380030e323fb404981ff271a3d82236c5290a4231c4654863f0c6a328c8728caa83ff000c38c87210b4607fc1b7c0e31ca21e4466841ff8b5607fa05bc185004e08dc2a392ef117e0fe413e917d06de0c3c34b855d1cc231c45b58ecb048600cc04993f11dbe02dc205889f11421af438e8ed31a223b8c97a846c86df22fc11b8331926601147094185a5de061446989b8830b08dc97788bf07f210f44dd84ff0a021424342868b1346066c472884122fa26d422b855d030a227c450803f0662351c4a3896d114a22d41d6846f06de327a198c19b0d7a0cc41804185887a26ec2a384290d8611bc32b818513611576482909f21ad13fe2a392ef117e07a42ae917d09fe030c06388e1213e215c49985830b0a16ec89c862f0bb913fe21e890b09fd1576977843d120207a427fc4e3137605b44da91af08ae204440987b3209e48e42ae89b709fe213c9fa89b0846f4bbc2a380e30efe08dc45f830f017e5a440cd8335219613249f883e5155207a423184c325e622244bb8949089645f442d88070d2e2104469896d12c625946888b3f13a908de45f854701c61dfc499800d20ca08da3bfc8bf0c3609343bf888e917f4bbc45f4967939e2d54491496591a604943ee878f12d625944b3891e92cb234c3e887dd0f5a1e3c9fa862312c925b64a389b9136a26c40b6933f247125ae4b3892292cb259c494496384fa) (q (ReplayFast.packedGroup 6 0x96c6c38b171b9a18fc31a8dc71b9e534c2fc8838825f08cc0c28177114a0c2c44b86b30d7a04bc81f80431262486c1fd86b30d7a0c2c35584cb0daa042c13785d91dbe3b843198ed289972e945b68247166904be35986bd025e0c2a119c01d0d66198432f818502ee0c2c35e808105a608cc1fd41858616225c35986bd0d7e360400e813b08f2198432f832f099618440c2825b025d132e08a8113022e0b043ae84cb10c52296355801d02f24b6c09d8113022e198432f88a504661d7416948a5822a04122d9c9370c361b4a2d8c5b10b663d7244ecea305263a6243fc1e903d602ca43bd51d0a5908fe11f8e94908b26cc22889b48df3256c22889588dcf03ec10945f19f361b9c2f888348dcb1abc13446898dde5242335c69711ad15760f582330ab9191e41a86e48b5f0b9c18742fd86fa0bf22c4cefb053234fa2c0ce691a060a6474a45238cd65362289ceb317c23adc6148e42881717f42f880b288131f442ce4369a83210220acc5250a4614842898adb0b1216bc56e407586d211fc23c815900ea01348be813d08fa0c2c146920904b2036437c807d017e171c0f485230cc6191c20186f70d1e2e821b4c47f08f2056403a804d22fa04f423e830b051a2bac5ac829916ce1acc5b5415982b201d423c85c72565056603a84792412148c8be8180817b4a940ef4075908a209c05e803f00ea233c450820701530da443f8877158a0a7c56f407583d2211405e803f098a12ec10583d902b20934292852108fe01d407b80a90049056623e84792502209c05e8479040e05642c081e282b30b1c5bd40bd817a12ec26283db07be209c422840b113902f64138159108a1a2405f80d9049a1e4c05e84bb098a0f7c2dd83a68d1312ec26283df0b7611f423c8663104e056425d84c507be0824a168688913b12ec26283df0b760f6c413884508fa11e426481fb18323ecc331868882b312ec26283df0b7611f423c8663104e132444e8fb302b21a2623c85810d12210a44ec4bb098a08241ef4159897613141ef83db104e211405f840b049a01f40f485250a4211fc26284c903e608247d981df02b203e4054440b8b76131c26481fb18320c8c205830e90ff0da4578829f174521de302824906d22bac14f8b6688072bc45d1829916e102f65648b0f1612100c05e4845a13e131425d887707be16ec470825908f211f44224877898a12ec10580fd07b1211633185230a261b2a05ec47915922c245898ae5012602f2421c05b12ba009c49243a788f24aca1b3c339000501a603e832300d20d9a06dcc8b0c72323a034c3a700d2036a0a3cb33166a14b206dc3a70bee036c03e93392c4216d42de81468cef19dc71b414780fa39c4994867726560d840a347999bfa2c8c00543a780fa0e9c99c832301b60e1a354c6a91929135e73b87991d690e9e03e832306cf036c1308e1306bf170435a86af03f6098403e92f5009a01243b9805a81b70d7c07d80fd0646368c045807d06be00ec07d80fd1d8a24ac191892d074e036c2a984c509ae0d9a1afc07d06be011445385c1223a23ac13b43b5876a24a21afc2cd041d036e225885b01b6030c1d3431d86be1abc18e48418d6a17ccb1086a517691f86130959f0fc1135e35a86a512690c7600c813f04c201f426b835910821844b35831c90830d7c09f86b510810c761308887063a04ea420c261293e1f86130807d00b60e4ca1087e1047223b21afc07d06be02ca41dc47f022a107a417c8fb294d1fce5848ae5090a2c4a2d3c4c9098a11fc2d3472b8bee1caa198c3311bdd1eee2fb962080e701fc039883e8f5f270c4b489d48f1b1614422423183d608c23c3c8431aed1e1606f82728eff007434a435383d60d4a3a8c0bf10ed0cae195824c8bff17fc132472b91b201f2130d28b04c11bf619795bd105e0bfc3dd828705a51a360f6864f05a5052e03e814a89bb11fc26e466f8d221a322f4c8f5139e2704ab89214836f17a40db464d828a0c5c305957e84d33c54134460794e6009c4df45c9801226aa2d3c061004912f605f8f0b120e04ec08b92ea88532c9c5c8824716bd0ec60f98268864b186c21441438b4e0ec41618905112e1af40a183250b91050e35f86b30d561af42d383b10586233c05f88970b8a07a4327864d11920b8c7e88479094255bc25e84c32002050c16983b307e60e9c70a45a78b4e0ec4192c8cf001a22c416182b705ca0c9418745a78c0a0ec41618905112e17142d3864d05c610bc2508fd08407080c3ad871500aa0eec035457b97ca3b247228e271da90ec635986bd120a233c01f83b10412181c76f866f120a233c01f86bd07620824359860722fa3b642bd8eca8cdf2414467803f0d7a0ec410486b317d2181e3378607181519be8be866f195239447b98e271ec119be1248ca3193609242e7ca43189916be5218ace8b132acc55a852c86f71e541bd457b9486391a257cc5f047a32a21d8c6b3120a1af41d8436995a62d6c5be431b847a0da418d8c5914862eba1f8c19b061d0d4e2e883f084971bf4487400b8496002c1a980fb1a95002e161824b001616245e784af1c1633ac88491fb0af616bc3208e068b5f1bfc1fc84211c0616bc01683b906f21e0c38b9095196e03c46a5457b858616248fd857b020e09bc31d8e0886a70b0c257824b22120d4c634400b858644243c28ceb095e) (ReplayFast.packedGroup 6 0x38c4aa818b26be1f5483b814904e60934109418b8c3e13ac005801d017e1ebc4e885e1072e0efc3ce87a50f5a1824ab589cb016e0524109413d8d7204cc05f89b90316417c277813c831702fc35c86d902660cfc0ad9553017e26e408b85dd027b46f44d8412b923a10f44af411b80ee1af418785b7074e002c2f5813d0d7a1afc355811b0256007458182d7278e0a6c77480e91192193c15186510f0202041d9413d861e02fc1739385051504ae0cf8f7d0a5a029c095411b8ef22e9459a82e7283501de05f800b00fa046c185813d180a01dc14588c70616301431540778016046c185813d180a1de435586bf00fa00742538077008640fc7be8857270a04ec09984810932124c1679283075a3e2a03bc3290016046c185813d180a1de435586bf01b20074107803d2bf60f2c42b818b004a01dc09b418b980a1aac35f801d022a062c15e44a7a3c2234a194c0d904c904f608d800b188e045c06c830b2982194c3618545027a00f410741dd83ba064c38341dd83ba26120c5c5b7098e062c0bd42cf9c2e1d4c789428b83be18aa08dc00b1a8601f408d85b70016193c33185a5017e1e6c08d88c9111d046e00588cc802f005400b958d0469028e6f88e2b047a377a027c9bb13460b3c4c2400b8b360ca409f80bf0dee1a4400582ad2b9d002e051813f0d6e02fc35c86f70d22166c145830b15a24dcc194800b079617442f386df0d66007436e811b0342504c15784df094e3c7402780e3097e200a36ec0bf027e1bdc05186b70d721a442cd828b06162b449b9832900160f2c10685d10bce1b7406485ff04de43ba145c13f017e1ae437b869126e61adc2cd83290146002c00e830f05ce0ba417187a32a72174446182d307f61e142ff828b10be4fca3d1c30f05ce0b8c05f847d05a217fc61181df01e21dc2253c13b094e177423c8f8f02263c7213dc501031e09ea3ccc0bf0f310ca6359832887973df4419404f8aae13543e483cb10920994083804f00451776253916086531fdc35b859b01460ca418582e705ad0ca635386b90d6e166c051813f003a0c3c19493ad10161e8c2ee8557041e20c4424885b1067029413248318236223a26fc5570dee28ec26f91d89017028c9c247f78b36028c09f87f710164e1409988d30bb9202e9c287a28fef166c051813f017e504c09982c70f46177421e94da8f47045c96d820e8e9f29242ae4231911208c2253c4f709de04ea186c30d05ad0afe29c845d0f79028e05f813f01461bda099c2c70e9d028e6b286e30dbe129c0f982090b36096406c820b07fe1acc35c80a3057e007426184d10782054c1ed92e902664822051c00b003a35942e88555094e04fc05f86b907fe01d437186df0d2207cc12683c90782028c296809f07f5028e05182728f3326ec4db8ff113711cf605f86f68d9b167c4c289bb26fe26da2cfc1930b3e27fc7c08fa721f5167e92a8faa8b3704fc05f86f70d660074353800b0cda214a253c00b041224340fd88e102861adc006835d11620aee2cf82bb049221a4683435d82862eec01b84a6861b166c07442bb8f4620ca005c13f00150a9e00c813a8017002c1ae85b90b6e0a9c0138d470e7a2292153c2a706ba28c4469400b86ba0a9c2db85b50b76161c05f88bf0576077c46c830d0f32356414786cd00150aee0ad88d323c219cc15d435d917e0d741638343054e16e42db85b50b76161c05f86f714761ae43fb813b1f1e42fc26182bb23c2152429c91bd122d1fde2db85bb146217723b8d0651061177605f81df02cd173e4c1952113210aeea608651057617fa1aec8bf123a0b2405f89b90d72173c4d8845f239a46f44db42a785a2239416185db101602fc1ae8a3b0dee0b0c32e95550fee1ffc3b8904f1aca3fcc7c089b9090202fc7c085dd167e056c15348e586ba16e42db85b50b76161c05f86f7147622fc35c85e5067a0b0c05f88e503c600241a189c113aa1e240ad8aa505821f743c795730616222414648e58946414444688d9a9820b9c32885fe917f02fc69d45cf8b0e161400e8838876303141d844afa546235c2578ca91926050c8be8cad117e326c0fd85870b7657946518c7b0526320c10385cf1771235e124823b1e8e3a440a18f7911ae0124ad4858891af09247a3917d1ec2050c7bc823b1d2207ec2c385bb2bca3dcc77d82931e46081c6058e271ca122fe02495a9128522ee11e8de08f330a74149879890d321a414f82911d3d21a668782931a09129e4a7829f094e33da33acbbb0c02481c11e8b810ce91e8e3d18c79052232023d1c29f053231ca18dc4fd10d100de8be81430f460c6c253823d1932329c01b829f1776081c5db8c4b04060824650431b82861e8c8be8c5b16d2305414f8bbb040e082418d47a3847609243d148b58a5a051c1508af28e3b0dbc38e48a5817e28044c291950f111e8e74788a519fe2434745943d22fa1e8c74348a5a2fa3a1c14f8e6f0f47081c5ef803304123a2c1018e408bb3050c4828266882f0f04aa940a5814a1e8a1fdc2771fe609ca119c26b04de207a0c2c6610cbe0204169412f825e0b3418786b30d7a02fc00e8233049a08ac86284790cc2124c32f82d1030a00f410983531072586c9c98557082d08ce862812f059a0c3c24986bd0d7e24e416881858cbe124c3308479059a1afc35986bd003a441caee83c1111e))))) (q (q (q (ReplayFast.packedGroup 6 0x5f408941498d661ae435386b7027e00dc068826502ee04f416386730aaa002c05f93a502b24bd40a495dd220e325414081df030f009c00e91bd0532207482e84ab0bf505669d28158827b1adc359800b014e04f4240865d027634e209ec027017e0d0c4c7833f027e1a9c35c86b304f62752068c0a702ee1adc01b8265027e1acc00580d1123a061c09e813b06da34e20c3c2430d721acc09f80bf137224744dd8669247e26dc97a8187146a1e7a121c037027e247418589a3017e26e44c281ef137604cc82241ef827e247405f89b90d6604f49d281e281a300dc185813f017e03440b9894b087a49344f540d182ee1adc01b826503de04fc35386b90d6602fc1218b4301a20b241558a8904b60a0619f827ba5ea11e40ad91d901462424aee879e84b705dc12180bf027e2d0c06886b70016077c29c881d118a1b8ca504243827e02fc095892f2482257a0bbc6b7006e099409f86b90d6602fc08f80a702ee34843cf8187024e04ac43c892e830f1acc09f80bf123a04f400186d882ef02fc0138177167e04b40bec027006e0c2c48d8343122e120426c81ef058e19741b4892902b619cc19f82c105020a947c0904f0ee905de0138113017e047c09f86f7029205661a18789067e1f0a0a4c6b30d7200dc18581590f3e417405f813f0dee0d0c01386b302ee05244c74177817e04fc37b8027058a1ae435991bd02920a620acc027017e26b448d89ab058a1e7c82e91bd1349044e09f86b903162492074c0bf136e294c54488d30b3d02a609f873c814f04fc45f40a3816e573c0014037814e044c09f86b70d4e1ae4359800b061e02a401b85ff030e028c2988a9704b5028e35986b90d4e1adc09f80a70016044c0548037030e4c442ff833902ee03a41508243093e05640be82a10bfe02fc051848503961e2407f834307ba26dc5448a750a0211641448e308487029c35b8037022617fc09f830f017e2a5c0ef417782ee19420c3d3110bfe0c3440d82d706720bf414e81598b2e104201bc13f014e044c35b86a70d721acc8be803700920a8c0c3824304f605dc0ac427b861e25dc08b8ba6848702fc12d81df02b324f475481590c01061e01b86b30d7204fc00586b70226029c05486a701e203ec13d825b042d00de00586b30d721adc09f8113014e02a4353801d017e00dc02280f104f6077c07d814d0486061c09f945d061d0a5e171827284f70114187801d0aae0fc47be893506ce118a121c13f017e044c16881de806f45f401b835d129e081c13d8bb10486396471f8e5b059e2f6213dc57b18d502a613d81ef104e0a5c01b80a916c90a5e41384bb061e02fc078906512fa077a13dc7930bfe4c4481f80e905422cac11e8b1c814f04fc08980a7061e0b9417386b303ef06440bb82b6832302fc0ef888904f620f2053c13f061e0a5c19581ef0d6e1ae4359800b0322029c0548402814f0a5c359832b05da0b9435386b9003a0aec2aa852d014e1d3c0fb841685770a5c35986b70656064415d917d1a8e04fc17682bd8586223c101c0bf04061e641a185390df63fc43c4419185da0b94359829722fa351c089813f003a02fc04d804501e2118c0c881de852f044c09f86b70d4e1ae4359800b061e0b9c28e8297048e09241d3863f0c8203fc717427b89862062101c027005e09ec45241ab8f061c5c03641598da22eec33a82930492253a089c13f02260c3a054c52108f2162c8be842d104e02a4103815904921ca42b88b628227044c10186b70d721acc1be88fb05ce06ac45e917d05be04ec446905083571acc35386b70406044c47d82e706f61ae40d5851d04920e9a0d5d01f0226080c09f86b322fa351c16f81ab1a42009c15e42df8d6e080c08988fb0016021c16f437d8d8e080a14cc549068626c2144c3fd11763ef2089c13f061e1ae4353820306f60df447d86b300160bb40898d5515ee2be41ea890f0daa354a089c20311f60bb435c86a706f60df435b86b3003a002c8be88e1223a160c2c29139051240fc14c8a9510be044c10188fb05ca1adc005881d2aa618ba14cc6d515f618fc5864289a23a0bb41728289087e0f2c08586d516262bf414c8ae4887f2bfc573829916290f2e10382b68767362430e8cd886fb23ec19582e711522be4442837c86570b9c19543a798822b342c5843f18260a640cf8c3686f704fc1018247048207bc35b86b314da0c3c1738c2e86730ba4187429786720a5c77c82951a790a5e15082971a2d0ce671c8cf10532381a151d5dd1aba486a101c203027e1adc35386b90d66372c5888b0f1aae0a8414b8cdf1b1a0ce48cb8f7d05460bf43c0830f0922125219cc13f0b5d0bf61518d5d0ca1080e35b86b90d66002c8be8dc31b6e0bf46cc82071792080c6b142fd9b9645f414f829319be363402481171acd0b3e1dd87230cba0dec3884203805a080a15ec343122e04b43c4419f85ce221417e418b8d6624741a189170316417c9738115111d062e005891d017e1acc35386f7124e04cc0c5830f0686245c35b84c109de247c0cf86ed0c3e134c29482b912461ea455289210faa032421684912215067e1a1833f122d062e05f89270686245c185833904fa062c26184ef1f0646b448f958b01f2117c766418b867222249734149817e1ae482f84ef1a8e0dd4275848100161a44099801d05aa0c3c8ec833f1b7a) (ReplayFast.packedGroup 6 0x2c0ac89bb111e056c19d866904b6065c91f819f01d1056602788d30322029c115830b01b200740058159274a275c447815b067607da0acc04f11a60644053822b0616036400e800b02b21224447815b067626ac0fbc25b032e067e62781a282b3013c4698191014e01f40998315055205620c8c0a700fa013c18580bf123656dc0954159814e0c2c06c82530af240ac299844b23560e22027c0a70616093406c807d0016013c09d854502b204bc3618693298205fa0acc0a7009e02fc03e824d001601dc10c92db022e0a2a027c0bf014e01f40ef824d00164d1c0c880bf014e01f40ef830b0436002c15682b122f205240278ce5094a00bc093856702b10646053807d017e077c12682a4830b0b7c7ba8f730c6a3b620a8c0310b21046e0058bad028e0a8457a40a7814e1af4053814302360a62053c323014d046e191811b014f029c187411b830a0c8c1878151028604ec09782e52cca046c55b4185830a0c8c187418582860b9c14a815105ca0c8c00581430d7a49f426586bf05da0b9c04d85ad082214b40c290b9081a0644222832305da0b9c04d801d001602fc0ef80c710d61c720c8c2e7013616b400e80c70635061600583f7077a233412a827d05861e64469820282a305440a1832300161af4330865f0d7e132c23c809b0b5a067c00e830f05ca0bb44318411093a130c3ae415188f2050c04d85ad0646002c0218fe5092e1af418782e505da132c3508231025e0c8c005801d028602fc0c2828a817722148be80bb085a026c44d40a785de002c0a881f7014e461c86b40a783ee06440a8824d22fa0bbc17682e705ca007400590d71a8e17042f882bd014d07de0a8933903ee054412681910016235c6c341f782a244740058c3103230b9c17281f705e206440a8824d05ce002c99c88d710e90bc60a882ef05ca007400580bf21ae170434c88650007000c0ef419182a20bbc173800b0322435c84f894283230544173800b223a250a0bfc00b017e077c1d7415180160b9c0a882e502fe06441d7417f80160b9c0bf815085bf581c76f86310c7e3b8214ac00b16ee2ccc14a8af285af163c2c3869503010b3e75a8f5f1d750b062398471071d0aee2578ebe8557371c31f8d86854b002c2224299801617aa0bfc17f188d0a46654863f19450a2600585888503002c396425b8a32240a121c6c10be507c64a0826883df18c475d41c39d7a092464841a38cbe198416940dd99fa221204bc09701ba00920c5c18b0c8223a20c5cf350c7e3ad20c3ceb91e7a18e47a1417d991638ec75b40db81b608ec31c8e7c82ef0b34005947482cf4d9c035413f94ca35e2068cda71af209246164089a412425c1c840138026427c00c401380fa00648be800b03da17040688113027e1abc44f8d47059a016c37886f50112004c0a08153005e249c91989d8827f01f400c80d1027323cc00688a081a301f4005835f0033002c00c86e500321abc005887106c2224a034c21f05f22ed200cc01903a204e4068831d027e01f408980690a8611e40058421081e2b64352852c827f04e406880690a86414400c836106b210ba00cc0d100d204e400c807d001604fc2108386827f150c25181170c220e1a09cc0d1001604e409f816706c64ebc193831c82cf0344034813f0842104c211813900b6006403e800b02ce0c7410f82f902262c1c26e852d2b3e1fca0b3c35701a201a409f8413084604e400c807d00164b0c3f08113043e0be40e1413f827201f40058386827300641b0800b02763c2a089c52b0a3e149428c82f711fd0346005807d0272002c05980d105e2002c1b18f2500f9034600580b304d201f44a08595227d02a601f88a0814f0ecc0538ce30522363a053c293053e335a01bc0bf0a1214e2005c1130152002ca0981ee8017059c089803701a2094c09f86b70d721acc0058343058e029c05f898f03be245c40e93a504de1e240818109237a0a6427783cf20a1059e09f873d006e0344126800b003a056c19f80730425044e01b80d1061604fc35b86b90d66002c08988d3282602fc013843d02e6064c9588a8911a60cfc0b38177015e207c07c84c10e8505de05f843d02e6234c013812b024e0cfc164819325622a2430f826f0c5a3e3454292e709de29dc3dc85e1072e49cc39c87b10f8e42ea0b3c81d258609bc97384c3038d044e09f80370226009c1858167125e049c0984167817e59ea089d413022504c601380bf14024f6c4f54113804e00dc185813f0d6604c40178535006e0c2c013813f03ba3fea068c0d10226059c0bb80ab02fa504c01b830b027e07749b0802e8263047c098849f01d105f6a0988d282ef05dcb44816682ef04fc089803702ce0344a0989850616268c05f89b913761f6c29980c91365059e08980d1015600dc185813f0d721acc00580a903de059c21e853503ba4b120b3c259015602fc4af81270592578481781a31512280439c833f20ee49cc5a385e1028229dc373838482b3258452b8b431375044e06880a7022602a20a4c343004e173a09ec85b0425044e01b825900161b9c01b80c9018a030416386730aaa0d0c0138259027e1adc35386b90d66002c05f8113207e577409d81f10a5a062c0c38538822700740b383d5055a20fc10985390f7a03f4045845d07d236ea068c0a9014e1adc01b826502ee034409e8149004e)) (q (ReplayFast.packedGroup 6 0x1a543a840eb8002369c0008f3d01d62fd475c8101029105ae1a2826d1e5103ae0008eb9028e33248b5875b0e4e1c5402c80631b4e05ac646810704d20244af98e271eb6034c1d68f3102be06bc7fa847101d505ae000816a8293190c79b4147800205e40a3405580aa1d520a3c001029203c41338f371d7209bc0a3417f804e26f20bcc0f91b4d056600080fd26a609a20a4c0011b4d03ae000822101ab052437880eb029205dc1ac803d01aa03c407d820f223a09ca06ac00101a903ae00080eb01ab052475c803d02ee0d64646826701aa3d0c31d8d311e6d03560008eb904de17f46648e4b012201649b6875b0e4e0354218862f0ba23cf43218ddb1e6d03ae00081491d7205dc0758f430c760562075c00102923ae40bb80eb1e7a05ae321815981fe3cda075c14902ee0d642e880eb0c5e17f41aa40eb8002174403e8159083611847c583ff01d505662e881490a8e0fb40bb84250b7203c451185e6829300047a341478c763d0a0a1c00103863d1209ac001262504c6000932a825f000433e411b8002026c04c8b2910f62ed208bc0011bdd03a6000847d10f607ac2fb82d281b30c740e88176817f00042a28c9520020d4459440b580022e2204ac0011e75017e07f805e81270004658917d1e5e427c79e80951e6a024c07880fb198e19f45f9802d1e9e4d4484a40a78002369204ac001196203fc6d24093800232c484f8d791b4a18fc6d3407780020b7202fc0011be5013e00093d8807b0d840bb4039800221b2010c0010071007e00082ba801713c496e814c80030004027833b0f850006000807d0016007c0108985061640dc0a44037889e12a493b4021800201f400f803700160d0c18589a3004240dc3664021800201f41a180bf003e0c2c4d18879006e138ca0989bb2a4a1f6c9e785db0a661f444d9935f12024b241b7401f800201f405f8027003e00bc23b8a00803f009c000807d0f961f4c7d690db003e27fc18589eb02622d0c08f85a5125d007e3e587d31f5a436c00484e30786047c000807d017e169443c4003a40a50d2000c04f00160c8c18780010006007c02f8021007a1af444f81d7030a311c14e82e91666090c477867680bf000c0748323017e007c02f93930006013c005889f0a2d017e00f800300020c8c18786970aae0fc402f81cb220e04ec64a906501ca4b84074405f8646407c1874021809e002c1708c831ce6227c010401f86460c3c00f82e900060004027800b007a1c0c9cf85df04861704b10403d800603a200fc00301d21af401e40038006007c02f890500ee024c005887502f208f414440938646017c0008045114e0c3c027829680ef007c191805f120a45f46a38001008a229c005800304b60c3c02785811d2a340c171829f0d362f4c101405f800604d200fc00300022464191830f0d2e013c00e800b207e010c1258931110e1d7c288851b16ae2e940b58241028d000e0008323001602fc84f86bd00061bfc2ab876f27262c5a001c3230d7a1b0484f8001061e1a5c027800b0b46007c20c949f06720e4c001809d25c210c403b809301e203fc38c83d7047232ec7168cf5012a07341dc805f0e49024e84f86bd050101de84f86bd009e002c20c8e3d04720f5a001c00b0236024c296400186460c3c34b800b0a8e0004001909f08261af403b85a30672046c5da8093916a2eaa03bc0010006108419186bd213e031c2a3830f0d2e002c81f82fd05460c145da400380020c8c18786970016435c4828134800304bc191800b061e1a5c000804f003a02fc0748703273e050c30b8613113e00f417482e304be219c0868687000500f6027800b014d007e000800b17aa2efc1508c0c8003024c00f803d00ee000407d80d9001602d2049c01f000203ec0ac401f800200f4027800b04b2427c00f800104b2427c48281790416013c005829f022e024c31f823d1d19024e000909f04b2241401e800b1a22024c44c41178002096484f890502f20a7c149800b1a7e3bec049c11705d61c82000c001001605fc01f820b18e2024c06c829082ff000401e800b1906310c14d828f184a31ec08b9345186105e6027800b1d2a3de411e8ee2826b013c0058b03026a308201ec189007a002c103817901f611120bcc18901de013c156827282b3013c0058308825f013c0058158807b06240bc86510322081c07d803d025e05fa01ec179007a15f20c8c2c3009e002c03e835b040e35cca3e87868313013c005820702b3177c1944001809e02ac0ac80d9000209920c2c04f001608fa0acc00b0002013c05585de816b0aac6e64001815600fc04980d90416013c00580011d1a3a4431f8e60800302ac01f800101272284074400180160004723820b1db2173406c8edf07a218f466080f71da50006055820702b2082c005823b01b206240c28001012617349be827e812708ec06c809300163dcc2f68ffe800308ec06c80930016009c1a1834503223dcc4f187610ec60a0c38f81fd000202d20c8c63f0b9a3d54100827119a1062611d80d90416002c727863f1ca10566027800b1d5e39cc11d80d904ca3c8c1058188826b013c0058b0311be2242074c04f001612bc76f813518e1029e2c08943047621d2027c04f014e093416880770421013e027800b2242029c03e804f061602fc46982db009e234c0c880a7045601f418580d9003a) (q (ReplayFast.packedGroup 6 0x503a193c23503a20ee415e41478026051a150c341069a1bb212dc01303be0db202dc25b0542016a16dc8ab063505e616d817907720252190c013075d0a9600989b3087a0e720bfc0132542117422f817e845b004c2364177802605dc43c41ef80260c9a0bbc087004100fe01f8385026104de12081ef18d500fe00985c504c6233c01f813702ee150c1a884c100421abc37b865f14d602ea0bbc8cf007e00848be81370a8e1714357842d0176198c009864f0dee0cdc1994137826e01f63578266803307a40f5808e80270064009822c803301f400c832102ee03eca34407d845a32c403e422d845a00620bbc1771051050e0a1828c807b00f415240dd8d3a17c2000c00101b90b5e00082d6859f0004167418b8002062a0f8c00103e1036e00080da83df00040f7413f800204fa068c00101a10ebe0008b4082fb00040be43a7800221fa1c7c00108510e2600084d6870f000443b438580021b921bec0010b650dee000840a86df0004a48436d80020e1a1b4c0010df90d9e000887a86cb00043b943638002126a1b0c00110dd0d7e000887286bb0004956418180020602131c00104c50586000816086b70004425422f800208ba1acc00111650d5e000870c86ab000441b434380021dea19cc001226d0cce0008cfc86630004709432b800237aa194c0011ca50c9e00095c484cf00041334323800237d218fc0011b150c7600088e686370004b06430f80023e5a134c00104d10c360008cf286170004a944309800256f2182c00115b10c060008b2885ff00045c942fd80024ca217dc0011c3d0be600092e485ef000492242f380023002178c0010f990bbe0008c4885db000456b42eb80022ce2174c00119150b9e0008b8e85cb00045c642e380023c9a170c001170d0b7e0008c8685bb000478142db80023cca166c0011ce90af60008eb2857700046d042b180023cba155c00117090aa600086ca83cf00040f342a780021b22152c0011e6d0a8e0008cc4853b00045ca429b80023ce214cc0011d750a5e0008bf6852b000479f4293800234a2148c0011b510a3e0008b96851b0004712428b8002386a144c00117a10a060008cda84e300045af426d80022d82132c0011d6109860008b8a84b7000469642598002367a12ac0011575094e0008b06849b000455e424b80020c02121c00105fd09060008eb6847f0004721423580023ad2110c0011c91086e0008c88843300045d94211800230b2101c001197908060008d5e83fb00046bc41f780022f0a0ebc00118c907460008be0839b000460741c3800239da0cfc0011cad06460008bda830f00046594185800232fa0bcc00117f1016e0008f4c80270004166807d00b62284006801306ca1cac1984013859a004c02dc0010032099c166805b05ee0bcc15b405b8002006434b807d22fa0c7c17f81791d52016a0bcd45d0941016e000807d00b63f444394163849200aa0a1c247005504de000833081ab00040158cfb047a3422059c0011cd608f4751401b800200ac307801b0c7e144a01ec001112a322200dc0011916092475b4019800204dc8898001003a01f401e8177003602cc1348429172600642918907013625043c082a70f1a03fc24c87328037000401e80d500fa45f40bc81fb119e161c0a194c1051a245400d82672762032c0b188d100b5050e000817903f61614467814312824ec444e823d1cd60a4c7314143800237ac0a1889d0526092463a41798002003400780450092099c6f582350b2a0a3468082490ead04de09b803d0027004c15b835902ed05ae0008f34828f29dc21e89b0827b0004130411b804e10f454240d38d1e034a06cc0010165023e000813d01b2025c04781470ab24d34017813302361a0c35784bc823700049a6808f0aa2007413080b310f6031c35786a5176a046caee885f1dde0ab43c24147828e04f20b3c0011b45051e06c80970ded04f608b808e81b3000406c8def011d04de00091128237000426e81151ddd025e000801d04c2023c05986910236031c1e080970c2e21ec2aa8bb5026e0ccca9c82fb033a0a1c2d085d1027904de00080b30d222b1c6f786af0cda214204bc00104c202cc047887b0aaa1a445da801d032e0cfc063809704e5043e377857681d718f401540d3906a207a047c0010c3602ca034c11300d101ae19e841680cf00042a0868880b30b54455402b800200ac7a18eb900b209a431d84011e6d01660008e4b0002051c66480591d7200ac7a1936f0eb61c54393863b030e000479b820b080200045fa81471992323408180911eb6035440680d302be023a015c0011c9600046d38001028e332402c9367000201ac075802b01fe09a42dd8c8d02022fd401481471992016403382091e0e05943628d2680d7000401580ff191a04045fa80291d72051c664809104ce09a4075805900d6019c0af820907623c1c0b28d2702ce09fc3b3857f021e04da0b3c00102d501ae38887150e361db43e788088057000407581470056041c10582688057000479b80eb028e332475c80fb17ea059c0648179005638841278e7b0f221c3c3b3806d04fe08241628f0680570164015806b0e1e1c44111874d0dd505e6000843282cf000479b8179000203ec5fa8e21005603ac2e88147199201640c28166831316dc346418580020eb41dc8fd51e6105e665880ea8293) (ReplayFast.packedGroup 6 0xc1c18b8118800300041d6849d021a038c05088f30b6a09bc2ae80e701be088447985b50bee15642a896210a8e19ac2078179016a04d420f819d128905e613e8455023300bc1fe40018b6a17dcb1083ad093a0c9c08680a111e616d4137855d01ce09ac2ed8605094215642a8934d0a7e109c13e852107ca00042f381790ba61754357856d09aa4f9c08c82af22c200bc4b3816d08aa501a250c3ad093a0434071826f01ce08860ef822d02be088414d821b0052015224ec0a111e616d4137855d0bee588423884998632008224bc5470cd60aa2049c0f301fe084c24b80930931126e34882a88127011445080930c7e00aa24cc0ff03f9125e127825d0056125c120823f033e59140c244978c7e029a15dc1f7014e0eec15d446d83a211b4120424983a2092410c4495848208fc5f181d6892717345eb44918b6a1eea244c4910c821222248c2350c6a0a6a244c63305311206088844488fb053c231447787720a2a00bc017063111b61dd82bc88c7055443e4089980e0222230cfc7028e178448994f905f901ee03d8146889f0e7c0a342158cf2181410a43f7858e55521f4c4f3028d0c1e1f48027131507e62a7826904ce07e4183431fa932113c7a487d283db07b40f58309063e21521e8c921004e0f4215fc9d3004e0fda009c013057d077600981dc8267004c099412b802604aa1fdc01307f502f600980bc88b3004c422445380261be20b9c01302e5111600987bc887f004c29c40b7802602da1ccc01307310e76009839c8753004c1d4443b80261bea0b6c01302d910ce00988788863004c3c541bf802606fa0eac01303a902160098084885f004c7f9442980263e82212c0131475108e00993728833004c370441780262162208c0131101102e00988dc83bf004c0ef4407802620b2201c01314f510060098a7e87fb004c4da43f780262a1a1f8c01312b50fa600989fc87bb004c54243d7802625721eac01315110f4600989588797004c4af43c3802625821dec01313450ece0098a4e8763004c4a543af802622da1c8c01313710d3e00989b2869b004c48e4345802626ea18cc0130ded0b8e00988e28573004c4c24297802627aa13dc013125d09e60098a568453074414482390321045608a959e83ff004c0ef8038839307440c0c63b052d01d623c8075072104be097812587ba051a08dc0131352009c528408d811a051a040c0132826020437b835a8147201403386ef0b7a1a6204bd1771b0d01ce2f0834c802f47cc00b81470bc21a4409282d50aaa0cfc6b2861f1b7a08b408d83971112223c58c85190a4a22ac19c860528661ed43f483e70f5a0a9421d8181019a07fa00bd1f3004e08a427f801323e608a40a38125004e01cc4ea83411aca19cc0ad85e10d220b542aa815f09f2038c7c681c9031a149426a8dbd13a2175c26d8b19073a22ac0518181002e025a114c341028e17840a3845f045209e491c87d70fda1f543d087d10f5a139c0138dbd2826223c49186731aca14640c683970c3e136c1df864912420dd413e80c917f909e60399413108508a60a3807308be139c013869105964224552866509661f443ea87dd0dda1eb43e287a124e61e3c30f9173077e0d3c32b848504fa06046de85e880e7051c0398341045209e4203845f09ce253213cc45f0a8a1a441a28aa521121f543eb86651a3254343f686ed0926187c1548605122108a611483410d220b8ca6b86f304ca09f40b08835233a179a039c01323e61e5c2a2869102b60cfc6b29413219619bc3148072845317840a3412591ee08a401381251b7a26a2092c0130452009c13c81cb12360b2c0a391f302e6139c2298397024a1f543e287a10bc245ccaed927284f3448c114802723e609e4b4189a884f3004c1148173004e051c22981250fa21eb40ad833f1aca36540e3422980264344114411b8026046c4da4229934610f48f98172842b195c3a841db862608a20a3c013028e076c2a48215004e271442e8279100a037432b952b134909e60098215028e009c4e281db08ee15220edc147042a009c4e2831901c609ec15c82790c5a076a18cc147042a009c8f989c4842b08540a38027134a54840a3425988ae23548139150842b004c10a8147203e152418b832f04b108560a383af0026051c01381d303b2152480c891e828f004c0a3831913f1051e0a3969b04290c6600981470ab226c40e9940d005d051e00983b1063226c40a3854911960ecc53c912d10ca29321d9d4130761085600983b3149a255c4d8866700260ec434b89b112ae232c06e8a790cd20ef43a8855109da3e3c5fd804b042a20ec97543bd828a46a206ec3370dde019c40285bd01b90ece00983b112ae52348d98a788763004c0a3967b0a9104460098110875f004c1d78027063254844d29691096215221d7c0130762009c4d28879075d0ec6013891f06324fe4af4880f0f8a19a47ed864328890ebe86885488633004c53b802713850bc618b831884f7056c01383af13860ecc3e883b1138a0cfc13d89a503360bc48d6427b8026009c1d789c307661f441d889c5067e1f4c7d6885d02b60b543488d65282618a448f888f11122c643ef851911562704039c27b067201cca7c82128767009c4e1822d26bd0ec60139025108e2354066906513490ebe009860686a31bbc51f434d88aa05aa199c21f01fe)))) (q (q (ReplayFast.packedGroup 6 0x482438440438a8e1aec35891770286010c25740858a9610ac25c407188ce051a035c22b00d5016e02d828c80db13dc0a3406b86f604f403580ef04ed01ae2ca858d0b320364000854e80d317542e8844680bf026c02ac027122d007e088801280371bb418c40018002007c00d8047084216fc1c9892b0196138404c809d12261a5405f404587be051a00dc01f0002427c10980450042007c35786a500021ad400d81eb0922107402f805526ca09b4130863b051d017e13880b508f618ec14e40558826031c2fb821f03d616d40348bb505ea0b643a781711001006e00f85b5008a008400083670602023c420893f0a52017c04780450646006c0a3844100a70e641ce8451009f0f7401389d0808b013c09780450aa2007c000811900a6164c48985d1018e030c209808f043e19ac02a80f104d641f4400900080ab169c3be4053809e007c08c812f0b6a01142a8800101d253e427995132c2a43f49a18fc707b61a94357884101e20e8c7be9051003a014c0478123043d014e0008115003e24b449f8491034208a419182d500aa0a640c28053033d015613e863b08b2078c22981290525013e0228551003e000407980ff083a11cc4898147023253e42f0811108da0d8c15882fb04fa15a4352833312760212022c001213e007a00dc32704520c8c00d83b904720a2a00fc02b002e007c244818b0ba23f5401580170316015400fc01700560e9c000804f00e2031c244818b0ba217942118045003e151c34a806b21fa053418c86df00da1904482836080db0eb411a827103a23c7403682bd0e221e547a7406b802e013c022806b063210cca00809b004e09f4493892308ae08d204dc12b04f501ae03880010056005c0c583a7109e12242e885e5003e13cc84b8d4901e23e8c93e8170803f1a5400f404580e2011401580170002062c2f28489207632c41d380d906f607c41a98171050e1d3a022c0010056005c038818b0912174406180c7074e01142fe903b02e20624035404581b2225c104804480e3005c0008071009d0116015804501aa0594059407180e200ac1d48319012650041cc4093805608d41b0823d223a070a038c02b074e1544279860f0912062c03385410ba21794214934321fa1a5422283d10ea224ec80c865703c655f41a7404f804213cc51f404583a208f40c84043a23a013a00bc0db0002010c07f802b0c1e011400b80cb220e01c200bc0011ad2010c23784710042028400b81fe80e30f44065809b01b2082441740458002011401c4043800203fc079802b074e024c23784f7123224b43078111088a11f402180708127000404980011ad202841c782ff01b2026c05b80c708361034335852d0de6007c4a08fd705ea200206dc093000102de07f80f30056183c3798941281e1202050c00100aa03fc0fe802b0c6a000402a80ff07fe0a4202ac14700560c9c02a8641000901560158147064e091c02a847706c1015601583ff0911006e16683b90385000602a8001016e006c369803f003f151c154401b8002015400f801b002e0004015860f00aa0ea40688269088a077c49e88f5014249541a740a180aa000401583a90c1e006c050847501a2077c134893d11ea11140a3844b26821f743c780f9016e009c13e82bd06961434188922106fd015605080b7000200ac1a4860f003e15bc081811101c6111200dc00100aa02dc000826901b6082400d40db800200ac307860d08e611bc22580b704920cac10b83ad04d216ec36281fb276a23d41af86570752121c310802d06f205940d540b7800245f413440a180020156133802b020e09bc244404983be040a000c001027a012405093ab0142051c000805502fa11b409c83bb02250286000804908de04f42e088eb075a01540be80db092a074202ac04900020284024805508e6008400083fa80ab01240008055014303e409f4055800204f41ff82768093000409e8049009a2282024c049000205e40a380a1021a04f42a380550d5e456c05b81d903a61bbc44f83650f12210c0f180090e0102de09e85c104c6184c083810d100e43341048319106a227c7d981df037e02dc376417987120c9c09c83b90227086411d81908093028449f80010712044c0248147064e07241dc813985be08ec16640498226028449f8001071204f42e096210bea110408c80550d5e07ec02483650f3e23d40048451139d04662a086b50041044e000917d02790286000817d0712190c2f081d703a22f8c11f400180020284097917d042502860008263014204640c0841508de00fc0a381790b821a941108139045a044c12f422d85ce0b841dd824c8443095415583bb05c9060699c81798002084a08cc56f08e2159499c8460814300842388029a67204c2000c00103a216d42fb9621005211c4083800504de0602014c5f70002095412685b52c42151c0e88219048a0a2401086a511fe12642fb85b504c620d42ae823307fe00a408340018bee098c00081470052041c05088f304d6037c248812306ba098c143883880ab585401040298b6a11bcb1040018b6a17dc1d68001020e040cb10854708e2008435281190bce1744338855511fe4124176829d05d600a402a815f03bd04662fb85b52c4211c418c411382261d3c18c4001875a16d4050826f11e609ac073855d01c61274000823504ca08b42ac8455057e) (q (ReplayFast.packedGroup 6 0x22e209cc017110504de00b854e826b005c0b04131802e1852095c0170c35048e00b8618823b0eb41c5411987c2051a08bc3d9028d04561ed814682270f340a34111879e051a082c381028d03f6237814681f311a40a340ef878e051a045c08b028d03a62f1814681b70e0c0a340d98bca051a03cc079028d020e041814681ab13bc0a340d18746051a065c3a1028d015602a827a818f0ecc01389a681870ec4013891a817f1d6414b40bd87e2009c49140bb846e0f0a05bc6ad04f102a62038027102d02860e78410813f13ec1d7409986e60b8a04bc0170755024e22a84b6811f005c0a54089874a4a1a040c0170e6a0dba03fc227020901360268559065e0c2402f843280ef005c285404d89c6013202fc0170d2e0584040404d8ab214d42af87d31ff2009c1978411002e1a5c4418161031a069c093808104f500ee9a18146807311cc0a340358cd20e5c2f084e7111642643da87c50d0a0852011c0170a8e186c24d401b802e1a54044401980fe00d400c855703be094a00cc03b002e00d4904804d0b8e4cc41048ff509de01d40f4802900321e7c32f80230d2a068c2a780770036172ca0f80f3011d006e01481e9009a01d49048ff50b8e4cc401a803b0412005c03f80230d2a00643cf81a30cbe153c03b835b06ea00e4267839f011e02ac7be80250866006c21f805f088a0c1c2728533063d006e0cb84fd0bf20ab400d403989de00e203bc4d102ba01da011d209009a171c99880190f3e00ec10480351fea13bc03a81e900520e8445691dd0b56458c05e83c1056605740ab80930206008c6e4809f0d51024e00b824f01e609ca03fc03b006a482402685c7266208247fa84ef00ea07a4014855100fe00643cf8093074216ac8b180bd2c2a05740ab86af0045024e32f80170126068a00cd209009a171c99880351fea13bc03a81e9002e1d9488391310032458c34a87e30113153c154407f8b8e013401d8209002e0974160818b0055010e01389af2016260a01dc03524123fd4277804d0b8e4cc403a81e90052005c02185db0cb20f1c03f86570cbe178c2a782d30efe0d6c2118097049e026426a8665014202a40c685291582180c30f86df0632156404482b700760c44313803d0cf61fd47ec87ad204a1b5c21482bf08760f9c228953f086902a601481e9009a3fd4021807f0bc6005c904865f0b8e0b4c3bf835b012e093c998809900ea108c7be87650bf209d49048ff509de0f1c03a842309aa196402681e908320ad4044811d004a03c4a0f40a181420ca415a824a8143509c3af409980ea108c2e3877f1efa07a402683c0812f482403f8ff50086171c0f480170bc6197c16980938a9e023e115826680ff010c02685c726623fd40f480170bc61a54154861502f601347fa85c7241207a400b85e306b6108c998803509de01d400c8f1c80ef13341e0815702b63df405e8022808700a410b403f802e213201ec02f026500ee01f81bb283d008e1338023020500d601a92090b8e076400b81e9010100d68798ff480530104014808b071900a601a83d30082005c045835502b203ec603802912dd00e621284d4806b022c99d401983ca1e7a00bc03b008600d40988039007616d401a813d0bee588400b83050686098c00c86a50d5e23fc01e820f058601dc09a8107019a09bc071826b01ce037c2ae83190ada01fc41c8123050e090a03fc5db028e534c273845502820c1c15f86690d021fd47ec81b503620c5c0c783fc80ef11c423780d4807b0834043807f097a01da01dc019007a023c0a3803b017d023e045803b042501de09e825b066a08c201fc1b9016d00ee0548039807600d413480390032051c7fa8097007e010c049403f876e028201dc08b000100e601a826704d2005c01c830f017500e6134917d069200fa01ac03d0033006403b801901a200d488e8038806b03440638019018600d401d8496806b034400c801701b217648be82a9013200d201dc8cf0071006606880010076030c04788f30cd6006423f819d04a62ed200cc0c30032216a047c03b01a2427c047403b81a2000401d80cb09c2427c00b830106ce3df435281168033006449540d181a20db4054c0a90001035609883190ce209a40a394f9017f178417e40b7837606f43f740b5899225ea059c62d06a215ac196409d86d6100a00bc5150a8e150400b8053281600a204bc2df02c60af2049c24102c60ba2021c20b000100f607d80008053051c0bf845b0739005e00b8029007a000408080ab01a100a600b80ab005100f60218017015600f200bc0170126025a04cc0fd0001024e2a380170d6a000407e8092812f000407e809480871ad404a40178052151c2a28541002e00ac1d4860f054a11141a788f5031e1cda014c5470d6a00a41984017808609f404b809906c203f400b409984fa151c88e823501fe01da04bc6b5012d010e021827d1855010e28c888f0a82010c0ef81750001010e2a085450086026404e8027087a0f5204ec099039615142a3804311ea15044ea89b709b20272050c03d0202005a04ec52f0ac21f5c3f6860f04fa50dc04e8952813315142a3804311ea1504297809913aa26dc2b087d70fda183c13e94370c96027604b861f0bb61ad409b40998a8a1e242a388f50a8214bc013818f18a60f52021c0430a8a151c04c86b504d248241af40998262) (ReplayFast.packedGroup 6 0xe5c1df83750da610b40a68bfd07ca14a418c861f1146033415080488157000407e820b040e021c08081331b2d008e2388022810704ac00b80828137089c45540758a8e04ac29080750859020e0648266805f013c8a880bc804704ac004c1e700460c62000c00900021564041865f0cc200bc00e80010dde019c3478162810700042ac8805005d002600480010ab200bc86d87c10e7e007406e895100090136041804c80f70cdc002407981ce4694316950880e7188c01a406583a615cc28a80e50886134432d406190ae3e343f7807b00c1013603c8024804f089c0024001804e504c000402b8a2a149c1544027805e465401540018002009c0159195079500ae015802700020f2c04d83d7009a001489683c3080e151434881350f961f5c3f694c70cde553c30f8a4900460aa41cc92e90c0a50cc06a402b8056504c0174057a1a20012015c02b09e20022016c017025603240b0402b805a00ac002402d805a00242a287cb0fa63fe429a88fc805b0fe4067804d000a1f2c3e98ff90a6a412c08f85a4800300040168b43000900b6000815f087a077c026802d025204ec140402d800200ae02680088003009c000843f21a200140c9840b02be038c01583411b7a22241ee815b111e313c58c851925621dc445583d50b0e056497380d5270e4cbc039402b8002234c21f4001802e009c0008063095a0f540af81af03be05140c781fd011613a4093828102d2496c397853b1f921004064815d08ca04ac22583dd005618fc88140018002009c0af81af03be0514016810d01b6032429d8400805b057c0d781df03ee05140138001005a01940fe827f0ed21c6c3b58283031e112c02b80f3030e4db410040578002084408180cd01ce06c41ee8745072e1ecc226843707d602e2016c001004e07f413f876b0e2607dc0c780d1080214ec06d844b01f20f741f3802d042257ccaf881b100ae4742016c44b0a7602ac07981a9030e1cec84a87ab005a3e9206dc18f021a1d0408540d181fa067a065c0cb0231031e00b82508187105424740bf8116043205bd5390009027e19780048087113c07c8114807f045c0148118800b00140b9803f154a1f543d087c508be010c06184e50596422c2f09173096649cc1df811f090a442c2e4403f800a010c063811b007e02fc0b980c308ae45443e893cb016e1f5483b809f24024e9408f85c901aa1ba2063c44f007e02fc021800502e6039c07c81bb0886187c31683ed016e031c3fd8408807f00fc08d844f01f203b201fc0050186010c447852b0a4a14640ad855702e6027c22b91510faa1f1406d80d109aa1994af38657007e0aa2068c0050186223c29580ef02e6115c8a887d10f5a14a428c833b1112056c04f839501a2218486980c7020a03f4b2b40ef8c3e188c8ec80b681b700140b980c301aa4e942e440a383be059a021c3bd0086049c0614043800a05cc21e80bf0a6a030c272815f068e0682002c0db014602dc02180c3025a001408d844f01da02fc32680ef077903b60c080ed290103be051870a800b030c16480ef0146036c1f4812d00ba02dc33480c309d6010c2a6814103a6022c05f800502320514321839502de2ae48394141814602dc06d83e9025a017433480c3008645140e980be81df176c05180b70c4619a406184eb008615640af817b0fea1ffc81287310dae0c4401e816f228a050407780be82f7176c05180b70cd2030c0a5c4eb05921a02096c03901b7036c063845b0259036e06d80a3016e010c06184eb038a046c1f68142825b028c05b80c30cd204b47e487fd0592422a096c5e10086030c27583c506ea036c05180b70cd215640af8121018e33842e493e72766195c08f803d0cfd048600b80c90295036e05180b7089611c423580c70236188c1f3803480d70fa40c54043808617240318001014602dc061866900d60ef41658121025a49ec246811b018e0dd430d914280d72094061404380c60004061806b018e11c406481ab020e02fc02180cd118a0ef2035c0db077a584c021c0a3016e030c05f8043115e0bc200dc01900d6006a06dc0a3016e19a406184ed0a7a15640af80db2766414408f8657007a42d4a568141017e0cec077c1d320d9036e1fc80190a76009c05180b700c6000404f80c300d6036c08d846b01ce301c08381d30156031406080bf03ba0f047e081a317f6047c0d287390e0a065a06dc3f90032018c000806b06ea028c05b84ed0a7a154404f81b90037036c23c8213041e03bc074817b0a0a068c00d86950ca9065e27587c520ee48b445790f4824b022c092410f8a82043a051c09f067a028a061c197018506ee22780f9088d06e61cb845509ce1b6a0dac471233d06ae0e982248343030c0b9843d034202fc0ef80ab2a5e1fe20d3c29f05b9068621e8db3017d067e064810c832f021c0cb819d8042504c18c4197833a065c01c419d83b21504aad419783b213d48478541016e15cc049846b0235050e00b80c90285035e06b84628323053c86f418b807215ca0c2cdbd01ce0122030c857004a0344030418181da45920bfc119283a04520bec44f0885004600881f8806f14cc01b4179802e1d1a0b2c01706b5058e00b873482c3005c478415d82560c32026c43d0099056600b82d682af16a42d8414d802e0df20a5c0170649051e00b8302828704ac8d5413f802e))) (q (ReplayFast.packedGroup 6 0x5403f86cf011203f406780ad01a60f9c01a803881a700541f38a3f006a0fa2056c01509d6022406783e70d9e03f403f80d1001e15bc2b68035007e02b4069813102e20a6a069c68b0d0a176c00b86690ea2195c33c87f5204a580436b80cd0622031e0138272815b00542ed866909d6208c32287f50c0a19e432b80e901b20522044c00f0112074c0164089828a45b40738017012d01fe00a800f02be112c22d810b03a60fa40168145002e15040c9866922da044c044852907e6039c034807f24f2062497481e28113005422d844b01ce05f2041c01508b6042c1f480e70105003e007802d028a45b400a809f0112057c00b85410276009c334927903c606b42768c0725d2002403e86512765022600a800f005a1b3c055853308ba139497c87db0fa2027c7ec80ad023a02240c680cd2a91022604f811d0276146429480ff01120c640a640ad802a1b3c055845d01fa033c21c8017013b033404bc02702c5003eb47800e810701c42b9851502f9019607280830a5211acae98064801f003c34586cf01fa033c00a9403019a02c43d99560810711ac0728a0900c901de0c78166802b0054041405180da05fa00ac01500a25a240bc405180a200540c3818502be01dc0b982cb01c60d047c6888f0a324e940bd91bd01aa19bc9734077802a01dc028818700ae038c12c809d030203e4294817c80ef01440c382cb0cd24222028c01500ee01440bc8541059601ac2f0806302e619a484587f5204a05b203bc1d3002b00540b7406380ce2014087832d0c0a195c22595a680671a2c1fa4015802a061c0288179006604cc80c817280a315040ec955b09ea01ac83f846b02e6024c04e4033a0861d2440a8313002a061c88d8050802b156400a815f02de077c019801f03b500ce00a816f028a057c2ac81df030a005c5a48173016e01ec00f91510faa41dc5f5806300ee051c013862501fe04ac04b83e301a500560bc801502f63e043ea87c507360fda00ac1850ab2017ca09952102e50036006814f002900c60a781cb027100ae0458042800f005c01985a9000e024412b80ad0436002416f81e10e96088c8b582ee800f00ac06d80f7006616a400b8257039a00c408d80070926080a015c0c70bb603b401540c7815a03bc151403381b600a400b8257018e02b40758c3d1c52375407a8033197103d605680eb01b603be07a816681d7036c0808029018e354406d8101002e095c06380eb1a8a00cc61340eb818e036c08080f7195d036e2ed80ea806700cc51580da81d7031c10940918122046a056c643024a02b401482bc815b03ac00b8257018e190c31b844b01da31b46fb8be701de001c05640ed802e03b2092c3b70896176c1ba812483270fa4038819281af01b406b419781aa068c7c74193889e00fa028d1b302e5008e0118050831f008c9c3403f804600fa0bfc02302fd00a601180288037008c00d418b8046507200fc023003d014e01180528027008c0094169804605a2085c0230215061e011839c830b008c218417b804623d20bcc02307a10276011809c8107008c0414173804610a20b7c023088905b69fc805682bb027c0ae40e18a520382053c08d014d000e001844c81db095c849404185aa03b2002c0410009017e02f800480ff01fc0024011802200120b5c2d503b905a61c3800482c7120c002416186d200120a3c147000901de03b800482bb22e40024159845e00120a8c357000905360bc8004811f023c0024097812e00120a1cc09000905064608004827f1a7c002413b827e001209cd06f000904ce8d18004825b1d7c002412b85f20012094c2f30009049e8328004823b04e400241138d2e0012088c19b000903fe143800481870a1400240bfa8260122053c1df017d026e036808d0229016e1f48114809703a40d140478116041a020c75f0271003e80f80048013002408881130032084a004c0190136002407f8359027a089c07f82690186012c00785bf023a04049c3805b0d5e0c6424f8184801317840208009233e029a004c0410136030c093800880830104023809b00320d6408180e7270d016e16d805a818716fc061409b80320d64014809b04d203140da821281db03b4016409b80320d642df848f023a003c023804b027a2fec1c2809b0635049e2e18023091d032e07480ca805700ac16786430c760a5206bc08d040900660118018802b005406b412180da0fa40ef4001800207b208dc00102a1045e00081328217000422c410580020ed207ec00102d903be000821c81db00040ea40dd800246fa06dc0010fcd03460008416819f00041fe40c98002273a05cc00113a902be0008926815700041c840a58002275a041c001069d01d6000834c809300041a2402f80022762016c001057100ae167816b0c720a6a011c0230256005c064814302420fbc01585c3005a099c134802f020e09bc13580af041217bc15b402f800209a4103820b010e04cc7534023804604ac00b80c904d1008e05584710042008c32b8083002e093c23880fd0bc207cc03a8547003a1a8c2118319014a00bc33d82c30782475a017c083002e093c01184710632112c32b80fd08ca02ac01785c5003a0124081822b106a08ca024c0010ffe413c27381cb0ac60e4421f952b004d00be00085e109ce151c09581330cf61fd43fe87ff0f5a3f243f6904f005e) (q (ReplayFast.packedGroup 6 0x53b40124041829e072c02080e5282e071c28c85290a562a943eb87ed005a021c036861f085e50cc30282a680db112425f8204808300b40e58076803f005c038843f154a1f5400f87890082143c036809b060e002c00482d1034d01c6046819c803303e4005401580320054a098070802b01d4421801900e602f405780450fa2021405d8691298e187c08b865d002901d600b801900e602f405780450fa2021405d8053035e077c0b38009031e02a42a280d50cde4142039c0190fb201c618c81768033006427a803700e1006600c807308d637b4038c019005a00740384073805a00742a0800b0ae60764038c0bb006702f401f80728033005c00e854107d201c401c806b03b202ec08280bd0cd2003c0478033007e02c404187a70a0606541ca808b004e045400c8090803b00741f4803906a100762a086ef0aea02a403381310d22048c323861f0c0a201432b802d00ea50cc42187eb09da0072038c071001500de235800a8007076c0014015806e0052059c1b7002902c600a81b3000502b606e8014815712a400a40a78f52005204dc4050029024618e8014811f1fec0014089a086000a042d3cb0005020e3db801480f30c2c00140758f7e0052036cee5002901a6a3f801480bb306c00a405ba9be000a028d4510029012ea908002809340640014047a7f2000a021d2b5002901061bb8014807f0f9c00a403d8a66005201dc313000500ce2288014805b116c00a402988ba0052011c2c50005006e18a8002801f0c5c001400b802a003c00581d30036116c07385e100f20c647b382f70091002e001800f0036039c00b800b0046077c02a85e1016610ec33494450fea40949fc8096804700540ec843f286a1f5400f947f0f11007e2a284f1003b0054001845b058e5432007c015001e006e073817d0a2a006c01d801d0212010400f401d81ce05f428a801b0076007402380fb0041007600d80e702fa145401d81bb0c5a0c6200dc0e702fa145422780170016154c050801d03260fa4045804700b6006c011401d81ce06ec22780470c5a0c6400e401f801610fc00b80c5018201940aa8371004a03840e0400b802a007c22d800b0ab200a40b381d901e202cc01f802d00060c5c00b8141007a00ca01fc0030016007c059861f007e1fec33487f5058e422a01fc0150052002c00f845b02ce03c40ec802d817600ae001801729be025a00fc00b0052154c22783e90116005c08c8351147e010c06285410032062c02e81d901e206ec0be861f06f6149c00f86af293e047c0158813005a026400d402d80060c5cb29402b8006005c39892010152006a00fc3a700961d42005c029035e00ac227800b003b022c00b80c5064201b404d8051005a032c2dc801d02c9002e22781af002e002c01f802d0242007c051400b8116005c06283190d22113c0d7855301b203a403480a302ce01b404d805101e24cc423c81bb003a1b7c00584d480d3005400b80c50d22113c0d7855308ba007c1b881df01e2026c02881bb266211e400586df233100ae00a845b035e028c168801508b6059c00a8029002e06bc22d80a3010e03c410781f50032012409740298052039c02340298056039c00a845b04d2048c09e8007002e041c01480491ece38bc64e8ccd0d5e055c048404980d24cba015c019002a06bc0248015000600ac03a93b303b2020c582884329be406409980a48107113c045805a80eb06bc0ef80870fe100ae0d780750056077c0ba87f0805700ac03a87f1002a178422d820b104100ae03a81af024200aa03ac015035e0126086816708b6029c1f4805c808b167400a4041802a11740b3400f88b6059a001c015001e012402080ab08ba14cc00180d1002e1a446b2954f0c3e189431480cf0ac21ea43e881670f5a00248ff8197282612d40f1903300e9000e0078049000646cc0554003802a0214022800f009215640ef80032092187c3d480828007005406680e50006033a042c00f017d011600a804101561174022806d01aa01d48e681e2808b0104055800f00921a443398555008a0cfc8ec815b0c3e0134041cdbd019d013600a859d0fa21eb422e87e521a603341ca80b509a90116020800f0092504c0ef4041801e46cc0244035818a041a016c06d011a00d2007c0150d9e01343458045015614cc007802d008205ac802400f801e01d40a7804d008a02ac03f80cf0106113c036855301a254f40c085190a4a14ac46d84d5026e10941534083809a0114055807f019e003c03a8083005a072cb474083802a013402280ab0a6658bc2ad40458a82011203fc0150a660f9c99e404d81a201fc04281430106013402f807f010a050c041804d0a8a0112041c083003d0136367807f010a078c33480d1011213d400a85370226005c0a9809f02ba0e6c0a880c3244a013432e848b0305022600a801702ce00240f183191b720ddc06b4085801e01d203fc00f00ea076400a80ab0b3a1f543e2800f00ea1b3c04f866909c60e6ca8f808e808b003c03a84f503b201ac2b9809308d6033a01ac11900120112007c015001e057c01a80ab03be117427292f90fa21eb4812807f0eee20ac093407f802a033407280b1019d00d600a86cf0aa201fc04480fd019e0f9c01a8395098a434c3d98811002e15042758669281246bc3db81130a0e0c440428151028a05a4088802c806b) (ReplayFast.packedGroup 5 0x15000a003400080510149000600680070006004c0048001002e002c02d8113004e027c0ac807d01e2058a003c005002a001c21d4005802e002c003800d001e001400480190142022c065804b00a2044c0138789026a058c0b0813f01e2037c008812c803301240064001801e00040048a3e802b003c000800906a1003e00280390001002e002800300d60002004c00507d20002002c009000e003400285e10cd2052c3fa87c511160c1c007860a800b001c004800d005a17840028015001610ea00ac0010006003400380230dde201403386570c0a19ec87f87f50c3e3f6404080890141002601b8000800b00040998017012e001c00b800d087602640138009019a03c407380df027a0afc0f980b306220012004c0070002005c006802d00461784031843b02ce002423582bf002a009c00c80cd01e603dc059813d06220aec10480788033005c04b8015800e000400680230bc2018c21d802d02ce11ac005c2bf007602cc066802a800f584c00040038a8200060008319000600a40108095020207ba001c00300ae0034000802f00361a2c0118001063200841fa808a8007004c0ef81ef0003004c00b800b000e028c00481df0d220054000954f031d000600c800d008a1f443d68fd90d220cf4a6386250c52000430f819700a21e240648003025200aa00ac013002e003400580070146002434883710fb2531c3128629031e065c02880b8800f0034009800b0d22476419f861f002a553c447805701c62224139804f0a322c6401f805100b202e419c92e70c0a001ca0380d4802b003434891d90c3e056c19f8023008a1f543eb87c50fda005448891730c0a195c19c90ca802b005c34891d900de056c19f86730aaa022c44780e30c520054292819901b20f2401a8060802b005c045888f01c6084c0cc81f300c1002e225800b00a5004e0af800d801a004c05680af007a005402a801d003202f402b807f017615843ea87c50682155c0ad8d650ce6187c02680ab01aa045c8508842803b003400980af002a015400e80bb1aca187c0538dbd017900760068013015e2a943e89025002a015402380568027003400a80550a8200740e9806b017601940168032801b005400681d9003a5a0400681d90a82556c235806b09ea10ec0498306801b0034018843f0142004c02f80690f11004e0068031087e004c00c8307007a15843e887ad003e10ec01280cd0086187c05b4025802e01ec063401f802e00f42b087d1013a5802006c071003e072c020800d009e01740c8802e801b072c0208371001a053c0728155002e0dc40438103018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38332 : (runProg 6 (evenMask 217) (s38332,get4 s38332 0) p38332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h56 h60 h64 h72 h78 h84 h87 h90 h91 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u87 (R u84 (R u72 Z1233 72) 84) 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38332 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z959 u20 20) u23 23),Z5272,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1959,Z6869,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z7436,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4214,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1254,Z5767,Z1254,Z1254⟩,⟨Z2155,Z6999,Z2155,Z2155⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7604 u30 30) u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u72 Z397 72),Z4648,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1516,(R Z6254 u16 16),Z1516,Z1516⟩,⟨(R u45 Z2300 45),Z7225,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,(R Z7733 u30 30),Z3321,Z3321⟩⟩,⟨⟨Z612,(R Z5058 u78 78),Z612,Z612⟩,⟨Z1770,(R Z6566 u64 64),Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1065 u23 23),Z5306,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1988,Z6913,Z1988,Z1988⟩,⟨(R u56 Z2789 56),(R Z7457 u30 30),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4329,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),Z5817,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2205,Z7027,Z2205,Z2205⟩,⟨(R u109 Z3151 109),(R (R Z7642 u64 64) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z460,(R Z4913 u78 78),Z460,Z460⟩,⟨(R u87 Z1600 87),Z6306,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2322 109),Z7255,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3380,Z7764,Z3380,Z3380⟩⟩,⟨⟨(R Z665 u78 78),(R Z5101 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1818 107),Z6678,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4102,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,Z5483,Z1102,Z1102⟩,⟨Z2043,Z6944,Z2043,Z2043⟩,⟨(R u56 Z2856 56),(R Z7497 u83 83),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u72 Z276 72),Z4531,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 (R Z1412 u83 83) 91),Z6008,(R u91 (R Z1412 u83 83) 91),(R u91 (R Z1412 u83 83) 91)⟩,⟨(R u107 Z2229 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3204 126),(R Z7661 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,Z4957,Z512,Z512⟩,⟨(R u87 Z1618 87),Z6406,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7291 u64 64),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3460,(R (R Z7790 u30 30) u64 64),Z3460,Z3460⟩⟩,⟨⟨Z772,(R Z5159 u78 78),Z772,Z772⟩,⟨Z1861,(R (R Z6767 u16 16) u88 88),Z1861,Z1861⟩,⟨(R u113 Z2555 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3715⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4158 u78 78),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1142 u88 88),Z5726,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2076,(R Z6971 u88 88),Z2076,Z2076⟩,⟨(R u126 Z2989 126),(R (R Z7577 u64 64) u88 88),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u72 Z333 72),Z4572,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1491 u30 30),(R Z6098 u64 64),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7185 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3244,(R (R Z7686 u64 64) u88 88),Z3244,Z3244⟩⟩,⟨⟨Z567,Z5020,Z567,Z567⟩,⟨Z1670,(R (R Z6460 u30 30) u88 88),Z1670,Z1670⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7312 u16 16) u83 83),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3521,(R Z7829 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5214,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,(R (R Z6820 u30 30) u88 88),Z1888,Z1888⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7417,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),Z5279,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1967,(R Z6873 u64 64),Z1967,Z1967⟩,⟨Z2744,Z7441,Z2744,Z2744⟩⟩,⟨⟨(R u72 Z185 72),Z4222,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1296 91),Z5774,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2177,(R Z7003 u30 30),Z2177,Z2177⟩,⟨(R u45 Z3119 45),(R Z7622 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4673,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u126 Z1549 126),(R Z6266 u16 16),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2309 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3335,(R Z7738 u30 30),Z3335,Z3335⟩⟩,⟨⟨Z616,(R Z5065 u78 78),Z616,Z616⟩,⟨Z1775,(R Z6578 u30 30),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z7343 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4080,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1071 87),Z5459,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1992,(R Z6919 u16 16),Z1992,Z1992⟩,⟨(R u87 Z2831 87),Z7468,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z244,Z4337,Z244,Z244⟩,⟨(R (R u26 Z1332 26) u30 30),Z5827,(R (R u26 Z1332 26) u30 30),(R (R u26 Z1332 26) u30 30)⟩,⟨(R u43 Z2213 43),(R Z7033 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3189 126),(R Z7647 u88 88),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z472,(R Z4920 u78 78),Z472,Z472⟩,⟨(R u91 Z1605 91),(R Z6316 u30 30),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2326 109),(R Z7262 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3432,(R Z7772 u30 30),Z3432,Z3432⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5141 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1830 107),(R Z6706 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z5498,Z1111,Z1111⟩,⟨Z2048,(R (R Z6950 u30 30) u83 83),Z2048,Z2048⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7533 u30 30) u83 83),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),Z4552,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z6038 u16 16),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2234 107),(R Z7141 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3208 126),(R Z7669 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u43 Z525 43),Z4965,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6416 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3467,(R Z7794 u30 30),Z3467,Z3467⟩⟩,⟨⟨Z776,(R Z5166 u78 78),Z776,Z776⟩,⟨Z1869,(R Z6775 u16 16),Z1869,Z1869⟩,⟨Z2575,(R Z7392 u16 16),Z2575,Z2575⟩,Z3733⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4165 u78 78),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1147 u88 88),Z5737,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2082 72),(R Z6977 u88 88),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7587 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4596,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1498,Z6182,Z1498,Z1498⟩,⟨(R u43 Z2251 43),(R Z7190 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,Z7695,Z3261,Z3261⟩⟩,⟨⟨(R Z587 u16 16),Z5024,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1676 u88 88),(R Z6488 u88 88),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2478,(R Z7322 u16 16),Z2478,Z2478⟩,⟨Z3546,Z7837,Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5221,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1904 45),(R (R Z6828 u64 64) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2681,(R Z7423 u88 88),Z2681,Z2681⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1037 u83 83) 84) u88 88),Z5286,(R (R u84 (R Z1037 u83 83) 84) u88 88),(R (R u84 (R Z1037 u83 83) 84) u88 88)⟩,⟨Z1976,(R Z6901 u16 16),Z1976,Z1976⟩,⟨(R Z2759 u62 62),Z7447,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u1 Z195 1),Z4231,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1310 26),Z5790,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2196,(R Z7007 u30 30),Z2196,Z2196⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7629 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,(R Z6280 u16 16),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R Z7747 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u45 Z627 45),(R Z5072 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1781,(R Z6586 u30 30),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R Z7352 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4084,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1082 87),Z5466,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,(R (R Z6931 u16 16) u64 64),Z1996,Z1996⟩,⟨(R u56 Z2841 56),Z7475,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z265,Z4352,Z265,Z265⟩,⟨(R u91 Z1390 91),Z5856,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2221 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 Z3196 126),(R (R Z7652 u30 30) u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u26 Z478 26),Z4928,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u91 Z1610 91),Z6344,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2330 45),(R Z7271 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,(R Z7778 u30 30),Z3437,Z3437⟩⟩,⟨⟨(R Z746 u16 16),(R Z5148 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1841,(R Z6719 u88 88),Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3683⟩⟩,⟨⟨⟨Z88,(R Z4130 u78 78),Z88,Z88⟩,⟨Z1128,Z5710,Z1128,Z1128⟩,⟨(R u56 Z2052 56),Z6960,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2934 113),(R (R Z7563 u64 64) u83 83),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z318,Z4560,Z318,Z318⟩,⟨(R u91 (R u84 Z1447 84) 91),Z6050,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u107 Z2239 107),(R Z7169 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3232 u64 64),(R Z7675 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z5006,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1654,Z6442,Z1654,Z1654⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7300 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3495,Z7804,Z3495,Z3495⟩⟩,⟨⟨(R u72 Z811 72),(R Z5173 u78 78),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1877,(R Z6784 u30 30),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4170 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u87 Z1194 87),Z5753,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u72 Z2090 72),(R (R Z6981 u64 64) u88 88),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R u107 Z3042 107),Z7595,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z381 72),Z4604,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1503,Z6218,Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z7198,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3294 126),(R (R Z7704 u30 30) u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z591 u16 16),Z5031,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6518,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,(R Z7330 u16 16),Z2482,Z2482⟩,⟨Z3564,Z7843,Z3564,Z3564⟩⟩,⟨⟨(R Z906 u20 20),Z5261,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u109 Z1925 109),(R Z6850 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R Z7427 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4052 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5293,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1983,Z6906,Z1983,Z1983⟩,⟨(R u126 Z2778 126),(R Z7453 u30 30),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4249,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1317 26),Z5797,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2201,Z7018,Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R (R Z7634 u30 30) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4906 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1588,Z6298,Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z7246,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z7756,Z3372,Z3372⟩⟩,⟨⟨(R u109 Z659 109),(R Z5094 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),(R Z6594 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),(R Z7358 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4097,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,Z5473,Z1096,Z1096⟩,⟨Z2020,Z6936,Z2020,Z2020⟩,⟨(R u56 Z2847 56),Z7484,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z270 u8 8),Z4516,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u91 (R Z1408 u83 83) 91),(R Z5981 u88 88),(R u91 (R Z1408 u83 83) 91),(R u91 (R Z1408 u83 83) 91)⟩,⟨(R u43 Z2225 43),Z7076,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3200 126),(R (R Z7656 u30 30) u88 88),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4932,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1614,(R (R Z6366 u30 30) u83 83),Z1614,Z1614⟩,⟨(R u45 Z2336 45),Z7285,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3454,(R Z7784 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z751,(R Z5152 u78 78),Z751,Z751⟩,⟨Z1850,(R Z6730 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4150 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1138,Z5717,Z1138,Z1138⟩,⟨Z2060,Z6966,Z2060,Z2060⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7571 u88 88),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z4568,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1479,(R Z6068 u30 30),Z1479,Z1479⟩,⟨(R u43 Z2243 43),(R Z7178 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3237,(R (R Z7681 u64 64) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z556 107),Z5013,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1661,(R Z6450 u88 88),Z1661,Z1661⟩,⟨Z2435,(R Z7305 u16 16),Z2435,Z2435⟩,⟨Z3501,Z7818,Z3501,Z3501⟩⟩,⟨⟨(R u72 Z821 72),(R Z5186 u78 78),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1884,(R Z6806 u88 88),Z1884,Z1884⟩,⟨(R Z2626 u83 83),Z7412,(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3762⟩⟩,⟨⟨⟨Z176,Z4194,Z176,Z176⟩,⟨(R (R u87 Z1198 87) u88 88),Z5760,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6990,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7600 u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u72 Z388 72),Z4632,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1510,(R Z6236 u16 16),Z1510,Z1510⟩,⟨(R Z2294 u124 124),Z7217,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3317,Z7728,Z3317,Z3317⟩⟩,⟨⟨Z605,Z5041,Z605,Z605⟩,⟨Z1754,(R Z6532 u64 64),Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R Z7851 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z928,Z5268,Z928,Z928⟩,⟨Z1943,(R (R Z6855 u30 30) u64 64),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7432 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z960 u20 20) u27 27),Z5276,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨Z1962,Z6870,Z1962,Z1962⟩,⟨Z2731,Z7437,Z2731,Z2731⟩⟩,⟨⟨Z182,Z4216,Z182,Z182⟩,⟨(R Z1280 u27 27),Z5768,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2173,(R Z7000 u64 64),Z2173,Z2173⟩,⟨(R (R u60 Z3078 60) u64 64),Z7610,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4652,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1517,(R Z6256 u16 16),Z1517,Z1517⟩,⟨(R u45 Z2301 45),(R Z7226 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R Z7734 u30 30),Z3322,Z3322⟩⟩,⟨⟨Z613,(R Z5062 u78 78),Z613,Z613⟩,⟨Z1771,(R Z6568 u64 64),Z1771,Z1771⟩,⟨(R u113 Z2506 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1067,Z5454,Z1067,Z1067⟩,⟨Z1989,Z6915,Z1989,Z1989⟩,⟨(R u56 Z2795 56),(R Z7459 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u26 Z1328 26) u30 30),Z5818,(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2206,(R Z7030 u64 64),Z2206,Z2206⟩,⟨(R u126 Z3185 126),(R (R Z7643 u30 30) u88 88),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4914 u78 78),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1601,Z6308,Z1601,Z1601⟩,⟨(R u109 Z2323 109),(R Z7256 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7765 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5138 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),Z6694,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,(R (R Z7364 u16 16) u30 30),Z2522,Z2522⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5487,Z1105,Z1105⟩,⟨Z2044,(R Z6945 u64 64),Z2044,Z2044⟩,⟨(R u56 Z2859 56),(R (R (R Z7503 u30 30) u83 83) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u72 Z277 72),Z4532,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1413,(R Z6026 u64 64),Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z7126,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3205 126),(R Z7663 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4958,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1625,Z6410,Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z7292 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7791 u30 30),Z3463,Z3463⟩⟩,⟨⟨Z773,(R Z5160 u78 78),Z773,Z773⟩,⟨Z1862,(R (R Z6770 u16 16) u30 30),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7388 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩⟩,⟨⟨⟨Z141,(R Z4160 u78 78),Z141,Z141⟩,⟨(R Z1143 u88 88),Z5727,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2077,(R Z6972 u88 88),Z2077,Z2077⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7579 u30 30),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z4586,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1493,(R Z6100 u64 64),Z1493,Z1493⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7186 u16 16),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3246,(R (R Z7687 u64 64) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z573,Z5021,Z573,Z573⟩,⟨(R Z1672 u88 88),(R Z6466 u88 88),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7316 u16 16) u83 83),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3524,Z7833,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5215,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,(R Z6823 u88 88),Z1889,Z1889⟩,⟨(R u84 Z2664 84),Z7419,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),Z5280,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1972,(R Z6880 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2746 56),Z7442,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4224,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1299,Z5778,Z1299,Z1299⟩,⟨Z2178,(R Z7004 u30 30),Z2178,Z2178⟩,⟨(R u45 Z3121 45),Z7623,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4674,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u126 Z1554 126),(R Z6269 u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u45 Z2310 45),(R Z7230 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3337,(R Z7739 u30 30),Z3337,Z3337⟩⟩,⟨⟨Z617,(R Z5066 u78 78),Z617,Z617⟩,⟨Z1778,(R Z6580 u30 30),Z1778,Z1778⟩,⟨(R u113 Z2510 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4081,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1072 87),Z5463,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1993,(R (R Z6920 u16 16) u88 88),Z1993,Z1993⟩,⟨(R u87 Z2832 87),Z7470,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z247,Z4338,Z247,Z247⟩,⟨(R (R u26 Z1333 26) u30 30),Z5831,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u43 Z2214 43),(R Z7035 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3191 126),(R Z7648 u88 88),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u26 Z473 26),Z4922,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u87 Z1606 87),Z6334,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z7263 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3433,(R (R Z7775 u30 30) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R Z696 u30 30),(R Z5142 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1833,(R Z6710 u64 64),Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z2049,(R Z6955 u83 83),Z2049,Z2049⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7535 u30 30) u83 83),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4554,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u60 Z1432 60),Z6042,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2236 107),(R (R Z7144 u30 30) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3209 126),(R (R Z7672 u64 64) u88 88),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u43 Z530 43),Z5002,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6422,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7296 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3488,(R (R Z7795 u30 30) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z808 72),(R Z5167 u78 78),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1873,(R (R Z6778 u16 16) u64 64),Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R Z7393 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4166 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u87 Z1188 87),Z5738,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u72 Z2084 72),(R Z6978 u88 88),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7588 u30 30),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u87 Z345 87),Z4600,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1499,(R Z6186 u88 88),Z1499,Z1499⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7191,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3262,(R Z7696 u64 64),Z3262,Z3262⟩⟩,⟨⟨(R Z588 u16 16),Z5028,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1677 u88 88),(R (R Z6490 u64 64) u88 88),(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨Z2479,(R (R Z7323 u16 16) u30 30),Z2479,Z2479⟩,⟨Z3547,(R Z7839 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5258,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1905 45),Z6833,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2682 49),(R Z7424 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u88 88),Z5287,(R (R u84 (R Z1038 u83 83) 84) u88 88),(R (R u84 (R Z1038 u83 83) 84) u88 88)⟩,⟨Z1979,Z6902,Z1979,Z1979⟩,⟨(R u126 Z2768 126),Z7449,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u1 Z200 1),Z4232,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1311 26),Z5791,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2197,(R (R Z7008 u30 30) u64 64),Z2197,Z2197⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7631 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4706,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1575,(R Z6286 u16 16),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z7238,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7753 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u45 Z628 45),(R Z5091 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1782,(R Z6588 u30 30),Z1782,Z1782⟩,⟨(R u113 Z2514 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1083 87),Z5467,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,Z6933,Z2006,Z2006⟩,⟨(R u56 Z2843 56),Z7477,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z267,Z4366,Z267,Z267⟩,⟨(R u91 Z1392 91),Z5954,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2222 43),(R (R Z7059 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z3197 126),(R (R Z7653 u30 30) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z489,Z4929,Z489,Z489⟩,⟨(R u91 Z1611 91),(R Z6346 u64 64),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2331 45),Z7278,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3439,(R (R Z7781 u30 30) u64 64),Z3439,Z3439⟩⟩,⟨⟨(R Z747 u16 16),(R Z5149 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1844,(R Z6722 u30 30),Z1844,Z1844⟩,⟨(R u49 Z2532 49),(R Z7377 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4132 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,Z5711,Z1129,Z1129⟩,⟨Z2054,Z6961,Z2054,Z2054⟩,⟨(R u113 Z2937 113),(R Z7567 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4562,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u84 Z1456 84),Z6062,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2240 107),(R Z7173 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3234 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z5007,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨Z1655,Z6444,Z1655,Z1655⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3496,Z7813,Z3496,Z3496⟩⟩,⟨⟨(R u72 Z812 72),(R Z5177 u78 78),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1879,Z6787,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R Z7400 u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4172 u78 78),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u88 88),Z5754,(R (R u87 (R Z1195 u83 83) 87) u88 88),(R (R u87 (R Z1195 u83 83) 87) u88 88)⟩,⟨(R u72 Z2093 72),Z6982,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7596 u64 64),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u72 Z383 72),Z4620,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1506,(R Z6230 u64 64),Z1506,Z1506⟩,⟨(R u107 Z2273 107),Z7200,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3300,Z7708,Z3300,Z3300⟩⟩,⟨⟨Z594,Z5035,Z594,Z594⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6526,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R (R Z7331 u16 16) u64 64),Z2483,Z2483⟩,⟨Z3566,(R Z7845 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z921 84),Z5262,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1930 109),(R Z6851 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z7428 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1042,Z5297,Z1042,Z1042⟩,⟨Z1984,Z6907,Z1984,Z1984⟩,⟨(R u126 Z2780 126),(R Z7454 u30 30),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z226 65),Z4250,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1321 26),Z5802,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2202,(R Z7021 u64 64),Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R Z7635 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4910 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1594 u23 23) u27 27),Z6300,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2319 109),(R Z7247 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,Z7757,Z3373,Z3373⟩⟩,⟨⟨(R u109 Z660 109),(R Z5095 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1802 43),(R (R Z6598 u30 30) u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2518 113),(R Z7360 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4098,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5475,Z1098,Z1098⟩,⟨Z2021,(R Z6937 u30 30),Z2021,Z2021⟩,⟨(R u56 Z2850 56),(R Z7485 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z271 u8 8),Z4520,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u91 Z1409 91),(R Z5994 u30 30),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2226 107),(R Z7081 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3201 126),(R (R Z7657 u30 30) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4936,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6398 u64 64) u83 83),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2338 45),(R Z7286 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3455,(R (R Z7786 u30 30) u64 64),Z3455,Z3455⟩⟩,⟨⟨Z752,(R Z5156 u78 78),Z752,Z752⟩,⟨Z1853,Z6742,Z1853,Z1853⟩,⟨(R u113 Z2552 113),(R Z7383 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5719,Z1139,Z1139⟩,⟨(R u56 Z2061 56),Z6967,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 (R u26 Z2961 26) 60),(R Z7573 u88 88),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨(R u72 Z330 72),Z4569,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1481,Z6074,Z1481,Z1481⟩,⟨(R u43 Z2244 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3238,(R Z7682 u88 88),Z3238,Z3238⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z5014,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1663,(R Z6454 u88 88),Z1663,Z1663⟩,⟨(R Z2456 u64 64),(R (R Z7306 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3505,(R Z7822 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z822,Z5211,Z822,Z822⟩,⟨Z1885,(R Z6809 u30 30),Z1885,Z1885⟩,⟨Z2628,Z7413,Z2628,Z2628⟩,Z3763⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4196,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u88 88),Z5761,(R (R u87 (R Z1199 u83 83) 87) u88 88),(R (R u87 (R Z1199 u83 83) 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6991 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7601 u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u72 Z390 72),Z4645,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1513,(R (R Z6248 u16 16) u88 88),Z1513,Z1513⟩,⟨(R u45 Z2297 45),(R Z7218 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,(R Z7729 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z607,Z5042,Z607,Z607⟩,⟨Z1755,(R Z6534 u30 30),Z1755,Z1755⟩,⟨(R u49 Z2491 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3591⟩,⟨⟨(R Z934 u90 90),Z5269,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1947,Z6857,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z962 u23 23) u27 27),Z5277,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1964,Z6871,Z1964,Z1964⟩,⟨Z2734,Z7438,Z2734,Z2734⟩⟩,⟨⟨(R u84 Z183 84),Z4218,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 Z1292 91),Z5769,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2175,(R Z7001 u30 30),Z2175,Z2175⟩,⟨Z3105,(R Z7611 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u72 Z401 72),Z4656,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1518,(R (R Z6258 u16 16) u30 30),Z1518,Z1518⟩,⟨(R u45 Z2306 45),(R Z7227 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3325,(R Z7735 u30 30),Z3325,Z3325⟩⟩,⟨⟨Z614,(R Z5063 u78 78),Z614,Z614⟩,⟨Z1772,(R Z6574 u30 30),Z1772,Z1772⟩,⟨(R u113 Z2507 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1068 u23 23),Z5455,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1990,(R Z6916 u64 64),Z1990,Z1990⟩,⟨(R u87 Z2828 87),(R (R Z7460 u30 30) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z237 65),Z4331,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u26 Z1329 26) u30 30),Z5822,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u43 Z2211 43),Z7031,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 Z3186 126),(R Z7644 u88 88),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4915 u78 78),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6310,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2324 109),(R Z7260 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3385,(R Z7768 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z693 u16 16),(R Z5139 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),(R Z6700 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4117,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5489,Z1107,Z1107⟩,⟨Z2046,(R Z6946 u83 83),Z2046,Z2046⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7508 u83 83) u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),Z4534,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u26 Z1425 26),Z6034,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2232 107),(R Z7139 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3206 126),(R Z7665 u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4960,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1630,Z6412,Z1630,Z1630⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7293 u16 16) u83 83),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3464,(R Z7792 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z774,(R Z5164 u78 78),Z774,Z774⟩,⟨Z1863,(R Z6771 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7389 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩⟩,⟨⟨⟨Z156,(R Z4162 u78 78),Z156,Z156⟩,⟨(R Z1144 u88 88),Z5731,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u72 Z2079 72),(R (R Z6973 u30 30) u88 88),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2999,Z7584,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z335 72),Z4588,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1494,(R Z6170 u16 16),Z1494,Z1494⟩,⟨(R u43 Z2249 43),(R (R Z7187 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,(R Z7688 u30 30),Z3258,Z3258⟩⟩,⟨⟨Z579,Z5022,Z579,Z579⟩,⟨(R Z1673 u88 88),(R Z6478 u88 88),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨Z2475,(R (R (R Z7319 u16 16) u64 64) u83 83),Z2475,Z2475⟩,⟨Z3525,Z7834,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5216,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,(R Z6825 u88 88),Z1890,Z1890⟩,⟨(R u84 Z2670 84),Z7421,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),Z5284,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1973,(R Z6883 u64 64),Z1973,Z1973⟩,⟨(R u56 Z2747 56),(R Z7443 u64 64),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u84 Z187 84),Z4228,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1305 u90 90),Z5782,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2179,(R Z7005 u30 30),Z2179,Z2179⟩,⟨(R u45 Z3124 45),(R Z7626 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4675,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R u126 Z1560 126),(R Z6276 u16 16),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2311 45),(R Z7234 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3339,(R (R Z7740 u30 30) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z618,(R Z5067 u78 78),Z618,Z618⟩,⟨Z1779,(R Z6582 u30 30),Z1779,Z1779⟩,⟨(R u113 Z2511 113),(R Z7349 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5464,Z1076,Z1076⟩,⟨Z1994,(R (R Z6923 u16 16) u30 30),Z1994,Z1994⟩,⟨(R u87 Z2833 87),(R Z7473 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z255,Z4339,Z255,Z255⟩,⟨(R u91 Z1387 91),Z5838,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2216 43),(R Z7036 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3193 126),(R Z7650 u88 88),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u26 Z475 26),Z4926,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1608,Z6336,Z1608,Z1608⟩,⟨(R u109 Z2328 109),(R (R Z7264 u30 30) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3434,(R Z7776 u30 30),Z3434,Z3434⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5143 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,(R Z6712 u64 64),Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4122 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,Z5708,Z1126,Z1126⟩,⟨Z2050,(R (R Z6958 u64 64) u83 83),Z2050,Z2050⟩,⟨(R u49 Z2902 49),(R (R (R Z7538 u30 30) u64 64) u83 83),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z300,Z4556,Z300,Z300⟩,⟨(R u91 (R u84 Z1444 84) 91),Z6044,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u107 Z2237 107),Z7158,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3210 126),(R Z7673 u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u107 Z542 107),Z5003,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6430,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3489,(R (R Z7796 u30 30) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z809,(R Z5171 u78 78),Z809,Z809⟩,⟨Z1875,(R Z6781 u88 88),Z1875,Z1875⟩,⟨(R u49 Z2579 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4167 u78 78),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u87 Z1189 87),Z5742,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2086,(R Z6979 u88 88),Z2086,Z2086⟩,⟨(R u107 Z3037 107),Z7589,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u87 Z346 87),Z4601,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1500,(R Z6198 u30 30),Z1500,Z1500⟩,⟨(R u107 Z2269 107),Z7192,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z7701 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z589,Z5029,Z589,Z589⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6492 u64 64) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,(R Z7327 u16 16),Z2480,Z2480⟩,⟨Z3550,(R Z7841 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5259,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),Z6842,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R Z1039 u83 83) 84),Z5291,(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1981,Z6904,Z1981,Z1981⟩,⟨(R u126 Z2769 126),Z7451,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z206 1),Z4234,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1315 26),Z5795,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2199,Z7014,Z2199,Z2199⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7632 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4708,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1576,(R Z6288 u16 16),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z7239 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7754,Z3357,Z3357⟩⟩,⟨⟨(R u45 Z634 45),(R Z5092 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,(R Z6590 u30 30),Z1784,Z1784⟩,⟨(R u113 Z2515 113),(R Z7356 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1093,Z5468,Z1093,Z1093⟩,⟨Z2017,(R Z6934 u88 88),Z2017,Z2017⟩,⟨(R u56 Z2844 56),(R Z7478 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z268 u8 8),Z4368,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u91 Z1399 91),Z5956,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u43 Z2223 43),(R Z7070 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3198 126),(R (R Z7654 u30 30) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z500,Z4930,Z500,Z500⟩,⟨(R u87 Z1612 87),(R Z6348 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2333 45),Z7281,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,(R Z7782 u30 30),Z3451,Z3451⟩⟩,⟨⟨(R Z748 u16 16),(R Z5150 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1847,Z6725,Z1847,Z1847⟩,⟨(R u113 Z2549 113),(R Z7378 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4146 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1130,Z5712,Z1130,Z1130⟩,⟨(R u56 Z2055 56),(R Z6962 u30 30),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2942,(R Z7568 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4564,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1466,Z6064,Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3235 u64 64),(R Z7678 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z5011,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1657,(R Z6446 u64 64),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3498,(R Z7814 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z813,(R Z5178 u78 78),Z813,Z813⟩,⟨Z1880,(R Z6792 u64 64),Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R Z7405 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4186 u78 78),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u88 88),Z5755,(R (R u87 (R Z1196 u83 83) 87) u88 88),(R (R u87 (R Z1196 u83 83) 87) u88 88)⟩,⟨(R Z2096 u120 120),(R Z6983 u30 30),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7598 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u72 Z384 72),Z4626,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1507,(R Z6232 u64 64),Z1507,Z1507⟩,⟨(R u107 Z2275 107),(R Z7201 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3306 126),Z7721,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z602,Z5036,Z602,Z602⟩,⟨Z1731,Z6528,Z1731,Z1731⟩,⟨Z2484,(R (R Z7332 u16 16) u88 88),Z2484,Z2484⟩,⟨Z3569,(R Z7847 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u84 Z922 84),Z5263,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1931 109),(R Z6852 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z7430 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1063 u23 23),Z5298,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1985,(R Z6908 u30 30),Z1985,Z1985⟩,⟨(R Z2783 u120 120),(R Z7455 u30 30),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4251,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1322 26),Z5806,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2203,Z7022,Z2203,Z2203⟩,⟨(R u109 Z3147 109),(R Z7639 u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z455,(R Z4911 u78 78),Z455,Z455⟩,⟨(R (R Z1598 u23 23) u27 27),(R Z6302 u88 88),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2320 109),(R Z7248 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,Z7759,Z3375,Z3375⟩⟩,⟨⟨(R u109 Z663 109),(R Z5096 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1807,(R (R Z6600 u30 30) u64 64),Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z5476,Z1099,Z1099⟩,⟨Z2032,Z6940,Z2032,Z2032⟩,⟨(R u56 Z2852 56),(R Z7488 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z272,Z4528,Z272,Z272⟩,⟨(R u91 (R Z1410 u83 83) 91),(R Z5996 u30 30),(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u107 Z2227 107),(R (R Z7086 u30 30) u83 83),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3202 126),(R (R Z7658 u30 30) u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4955,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z6400 u64 64) u83 83),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2356 109),Z7288,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R Z7787 u30 30),Z3456,Z3456⟩⟩,⟨⟨Z753,(R Z5157 u78 78),Z753,Z753⟩,⟨Z1856,Z6758,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7384 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4154 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,Z5720,Z1140,Z1140⟩,⟨(R u56 Z2063 56),Z6969,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 (R u26 Z2962 26) 60),(R Z7574 u88 88),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R u72 Z331 72),Z4570,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1489 u30 30),Z6082,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7180 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3239,(R Z7683 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z5015,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1664,(R Z6456 u88 88),Z1664,Z1664⟩,⟨(R Z2457 u16 16),(R (R (R Z7308 u16 16) u83 83) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3517,Z7825,Z3517,Z3517⟩⟩,⟨⟨(R u72 Z823 72),Z5212,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1886,Z6812,Z1886,Z1886⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7414 u30 30),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3764⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4210,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u56 Z1216 56),Z5762,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6992 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7602 u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u72 Z392 72),Z4646,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1514,(R Z6250 u16 16),Z1514,Z1514⟩,⟨(R u45 Z2298 45),Z7219,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩,⟨⟨Z608,Z5046,Z608,Z608⟩,⟨Z1756,Z6554,Z1756,Z1756⟩,⟨(R u49 Z2495 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3595⟩,⟨⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5270,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨Z1955,Z6863,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7434,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1029 84),Z5278,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1965,Z6872,Z1965,Z1965⟩,⟨(R u56 Z2737 56),Z7440,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4220,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u91 Z1293 91),Z5773,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2176,(R Z7002 u30 30),Z2176,Z2176⟩,⟨(R u45 Z3117 45),Z7614,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4672,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1547,(R (R Z6260 u16 16) u30 30),Z1547,Z1547⟩,⟨(R u45 Z2307 45),(R Z7228 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3328,(R Z7737 u30 30),Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z5064 u78 78),Z615,Z615⟩,⟨Z1774,(R Z6576 u30 30),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3615⟩⟩,⟨⟨⟨Z35,Z4078,Z35,Z35⟩,⟨(R u87 Z1070 87),Z5458,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1991,(R Z6917 u16 16),Z1991,Z1991⟩,⟨(R u87 Z2829 87),(R Z7467 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z239 65),Z4332,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5823,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2212 43),Z7032,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3188 126),(R Z7646 u88 88),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4916 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u91 Z1604 91),(R Z6314 u30 30),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2325 109),(R Z7261 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3388,(R Z7771 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5140 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),(R Z6705 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5494,Z1108,Z1108⟩,⟨Z2047,(R (R Z6947 u83 83) u88 88),Z2047,Z2047⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R (R Z7511 u64 64) u83 83) u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),Z4536,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u60 (R u26 Z1426 26) 60),Z6036,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u107 Z2233 107),(R Z7140 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3207 126),(R (R Z7666 u64 64) u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u43 Z521 43),Z4961,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z6414 u30 30),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7294 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3465,(R (R Z7793 u30 30) u64 64),Z3465,Z3465⟩⟩,⟨⟨Z775,(R Z5165 u78 78),Z775,Z775⟩,⟨Z1866,(R Z6773 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2558 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3721⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4164 u78 78),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1145 u88 88),Z5732,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2080,(R Z6975 u88 88),Z2080,Z2080⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7586,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z4592,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1497,(R Z6172 u16 16),Z1497,Z1497⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7189,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3260,Z7693,Z3260,Z3260⟩⟩,⟨⟨(R Z586 u16 16),Z5023,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1675 u88 88),(R Z6486 u88 88),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2477,(R (R Z7320 u16 16) u88 88),Z2477,Z2477⟩,⟨Z3545,(R Z7836 u64 64),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5217,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),(R Z6826 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7422 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u88 88),Z5285,(R (R u84 (R Z1036 u83 83) 84) u88 88),(R (R u84 (R Z1036 u83 83) 84) u88 88)⟩,⟨Z1975,(R Z6892 u30 30),Z1975,Z1975⟩,⟨(R u56 Z2750 56),(R Z7444 u30 30),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z194,Z4229,Z194,Z194⟩,⟨(R u26 Z1309 26),Z5789,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2195,(R Z7006 u30 30),Z2195,Z2195⟩,⟨(R u45 Z3125 45),Z7628,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z406,Z4676,Z406,Z406⟩,⟨(R (R Z1566 u78 78) u90 90),(R Z6278 u16 16),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 Z2312 45),(R Z7236 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,Z7744,Z3351,Z3351⟩⟩,⟨⟨(R u45 Z622 45),(R Z5068 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1780,(R Z6584 u30 30),Z1780,Z1780⟩,⟨(R u113 Z2512 113),(R Z7351 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5465,Z1077,Z1077⟩,⟨Z1995,(R Z6928 u16 16),Z1995,Z1995⟩,⟨(R Z2834 u120 120),Z7474,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z256,Z4350,Z256,Z256⟩,⟨(R u91 Z1389 91),Z5842,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2218 43),(R Z7053 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3195 126),(R (R Z7651 u64 64) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 Z476 26),Z4927,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6342,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨Z2329,Z7268,Z2329,Z2329⟩,⟨Z3436,(R Z7777 u30 30),Z3436,Z3436⟩⟩,⟨⟨Z724,(R Z5147 u78 78),Z724,Z724⟩,⟨Z1840,Z6718,Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z7373 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3682⟩⟩,⟨⟨⟨Z87,(R Z4124 u78 78),Z87,Z87⟩,⟨Z1127,Z5709,Z1127,Z1127⟩,⟨Z2051,(R Z6959 u88 88),Z2051,Z2051⟩,⟨(R u113 Z2928 113),(R (R Z7560 u64 64) u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z315,Z4558,Z315,Z315⟩,⟨(R u91 Z1445 91),(R Z6046 u83 83),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2238 107),(R Z7166 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3211,(R Z7674 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z545 107),Z5004,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6434,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7298 u16 16) u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3491,Z7803,Z3491,Z3491⟩⟩,⟨⟨Z810,(R Z5172 u78 78),Z810,Z810⟩,⟨Z1876,Z6782,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R Z4168 u78 78),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u87 Z1190 87),Z5746,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u72 Z2088 72),(R Z6980 u88 88),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7593,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u72 Z380 72),Z4603,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1501,Z6209,Z1501,Z1501⟩,⟨(R u107 Z2270 107),(R Z7193 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3293 126),(R Z7703 u30 30),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z590 u16 16),Z5030,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6494,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,(R Z7328 u16 16),Z2481,Z2481⟩,⟨Z3555,(R Z7842 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z883,Z5260,Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z6849 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),(R Z7426 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4050 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 (R Z1040 u83 83) 84) u88 88),Z5292,(R (R u84 (R Z1040 u83 83) 84) u88 88),(R (R u84 (R Z1040 u83 83) 84) u88 88)⟩,⟨Z1982,(R Z6905 u88 88),Z1982,Z1982⟩,⟨(R u126 Z2777 126),(R Z7452 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1316 26),Z5796,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2200,(R Z7015 u64 64),Z2200,Z2200⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7633 u88 88),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4904 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1582,(R (R Z6292 u16 16) u64 64),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z7244,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩,⟨⟨(R u109 Z657 109),(R Z5093 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R Z6592 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2516 113),(R Z7357 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5472,Z1095,Z1095⟩,⟨Z2018,Z6935,Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R Z7482 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4514,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u91 (R Z1407 u83 83) 91),Z5978,(R u91 (R Z1407 u83 83) 91),(R u91 (R Z1407 u83 83) 91)⟩,⟨(R u43 Z2224 43),Z7071,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3199 126),(R (R Z7655 u30 30) u88 88),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4931,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u87 Z1613 87),(R Z6350 u83 83),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2334 45),(R Z7282 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,(R Z7783 u30 30),Z3452,Z3452⟩⟩,⟨⟨(R Z749 u16 16),(R Z5151 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,Z6727,Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z7379 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4148 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,Z5716,Z1131,Z1131⟩,⟨(R u56 Z2057 56),Z6964,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2946,(R (R Z7569 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z328 72),Z4566,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1477,(R Z6066 u30 30),Z1477,Z1477⟩,⟨Z2242,(R Z7177 u16 16),Z2242,Z2242⟩,⟨(R Z3236 u64 64),(R Z7679 u88 88),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5012,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1658,(R Z6448 u64 64),Z1658,Z1658⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7303 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3500,(R Z7816 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u72 Z820 72),(R Z5182 u78 78),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1882,(R Z6800 u83 83),Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z7411 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4188 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u87 (R Z1197 u83 83) 87) u88 88),Z5756,(R (R u87 (R Z1197 u83 83) 87) u88 88),(R (R u87 (R Z1197 u83 83) 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6988,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z3067 60),(R Z7599 u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u72 Z386 72),Z4628,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1509,(R Z6234 u16 16),Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R Z7215 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7722 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨Z603,Z5037,Z603,Z603⟩,⟨Z1742,(R Z6530 u64 64),Z1742,Z1742⟩,⟨Z2485,(R (R Z7333 u16 16) u88 88),Z2485,Z2485⟩,⟨Z3570,(R Z7850 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z925 84),Z5267,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1939,(R Z6853 u30 30),Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z7431 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4061,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1064 u23 23),Z5302,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1986,Z6909,Z1986,Z1986⟩,⟨Z2787,(R Z7456 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),Z4252,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1323 26),Z5810,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2204,(R Z7026 u64 64),Z2204,Z2204⟩,⟨(R u109 Z3150 109),(R Z7641 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z459,(R Z4912 u78 78),Z459,Z459⟩,⟨(R u91 Z1599 91),(R Z6304 u88 88),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2321 109),Z7253,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,(R Z7762 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u109 Z664 109),(R Z5097 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1815 107),Z6677,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2520 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4100,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z5480,Z1101,Z1101⟩,⟨Z2038,Z6942,Z2038,Z2038⟩,⟨(R u56 Z2853 56),(R (R Z7489 u83 83) u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z273 u8 8),Z4529,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u91 (R Z1411 u83 83) 91),Z6006,(R u91 (R Z1411 u83 83) 91),(R u91 (R Z1411 u83 83) 91)⟩,⟨(R u107 Z2228 107),(R (R Z7109 u30 30) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3203 126),(R (R (R Z7659 u30 30) u64 64) u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4956,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1617 91),(R Z6402 u88 88),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2357 109),(R Z7289 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R Z7788 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z758,(R Z5158 u78 78),Z758,Z758⟩,⟨Z1858,(R Z6763 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z7386 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4156 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5724,Z1141,Z1141⟩,⟨(R u56 Z2066 56),(R Z6970 u64 64),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z2978 126),(R Z7576 u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4571,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R Z1490 u30 30),Z6094,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2246 43),(R Z7184 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3242,(R (R Z7684 u64 64) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z565,Z5016,Z565,Z565⟩,⟨Z1667,(R (R Z6458 u30 30) u88 88),Z1667,Z1667⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7311 u16 16) u30 30) u83 83),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3519,(R Z7826 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R Z826 u78 78),Z5213,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1887,Z6814,Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7416,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z4212,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R (R (R Z1222 u8 8) u20 20) u23 23),Z5763,(R (R (R Z1222 u8 8) u20 20) u23 23),(R (R (R Z1222 u8 8) u20 20) u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6997,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3076 60),(R Z7603 u30 30),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u72 Z394 72),Z4647,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1515,(R Z6252 u16 16),Z1515,Z1515⟩,⟨(R u45 Z2299 45),Z7223,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R Z7732 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z610,Z5050,Z610,Z610⟩,⟨Z1768,Z6562,Z1768,Z1768⟩,⟨(R u49 Z2497 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3609⟩,⟨⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z5271,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨Z1956,(R Z6868 u64 64),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7435 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38332 ok38332)
