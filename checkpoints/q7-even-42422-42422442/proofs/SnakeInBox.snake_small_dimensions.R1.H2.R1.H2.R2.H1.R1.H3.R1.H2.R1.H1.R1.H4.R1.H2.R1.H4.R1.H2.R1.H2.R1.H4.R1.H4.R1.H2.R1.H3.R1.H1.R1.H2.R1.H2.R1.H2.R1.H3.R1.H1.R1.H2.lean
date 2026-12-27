import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s36219 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 8560172049193664806954) (lf 90117)) (node (lf 26941055131685) (lf 105564659515436) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 8855364999165921312826) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 936838887815544844) (lf 1990819) (lf 1990819))) (node (node (lf 10403045515) (lf 3309923) (lf 9002866895261339729980) (lf 10403045515)) (node (lf 131954281685164) (lf 136353133035596) (lf 131954281685164) (lf 131954281685164)) (node (lf 14027432133) (lf 1008919574550937678) (lf 14027432133) (lf 14027432133)) (node (lf 9150666052579048063144) (lf 6936714440123032567822) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10404224882845061103626) (lf 15033983072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3825655849) (lf 8265042151815214858270) (lf 3825655849) (lf 3825655849)) (node (lf 1990867) (lf 11811938352) (lf 1990867) (lf 1990867)) (node (lf 13577312605488242360368) (lf 6936741465019331723284) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1035920284480454790) (lf 1144019866924613667) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738356244511) (lf 927847081589604398) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 6936741458422261956616) (lf 1007643) (lf 1007643)) (node (lf 1121531562716496056) (lf 8781496945983028166692) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8560118009296671146032) (lf 1597587)) (node (lf 11879686309) (lf 14227767342) (lf 11879686309) (lf 11879686309)) (node (lf 15503777927) (lf 8265042170506912530496) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 882798990016725004) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955787) (lf 3252619) (lf 8560226103384309628990) (lf 113810124955787)) (node (lf 7852204083) (lf 15033401440) (lf 7852204083) (lf 7852204083)) (node (lf 131405532717255) (lf 1117015861212676192) (lf 131405532717255) (lf 131405532717255)) (node (lf 15772246187) (lf 6789194530728616263694) (lf 15772246187) (lf 15772246187))) (node (node (lf 14832607381) (lf 1008913529518686238) (lf 14832607381) (lf 14832607381)) (node (lf 136352328261800) (lf 9372026940224896368670) (lf 136352328261800) (lf 136352328261800)) (node (lf 729171) (lf 14966833214) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 9002812830075578630164) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727649128485) (lf 1008922877850550356) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216672799) (lf 1008919572671741998) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 8781451894593591590920) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675216444) (lf 6567833615037838524454) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 9002947953457562779696) (lf 13221666949)) (node (lf 34637770743823) (lf 139650191573046) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668906181) (lf 9150593972437638709312) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 828760191729549324) (lf 1908841) (lf 1908841))) (node (node (lf 5436219405) (lf 3383707) (lf 5436219405) (lf 5436219405)) (node (lf 7852040213) (lf 9371702681051725103134) (lf 7852040213) (lf 7852040213)) (node (lf 5436465225) (lf 116010288283660) (lf 5436465225) (lf 5436465225)) (node (lf 62129856929839) (lf 7674692289463813898254) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1843359) (lf 105564055535662) (lf 1843359) (lf 1843359)) (node (lf 138001394393259) (lf 9371783751342576058408) (lf 138001394393259) (lf 138001394393259)) (node (lf 1728711) (lf 855758700151930888) (lf 1728711) (lf 1728711)) (node (lf 136355885498580) (lf 91270471270436) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 128104447402121) (lf 92369580261406) (lf 128104447402121) (lf 128104447402121)) (node (lf 1581121) (lf 7822257256844736544822) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 114358336749576) (lf 1040479) (lf 1040479)) (node (lf 1148555360443547838) (lf 104464745218086) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1122313) (lf 3473749) (lf 114361155321906) (lf 1122313)) (node (lf 7583703087) (lf 131954281152576) (lf 7583703087) (lf 7583703087)) (node (lf 13758980235) (lf 1117002667073142856) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1098981670956531724) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 116558232961156) (lf 12214362166) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505339063) (lf 819742001921966110) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595533) (lf 1004399484933111844) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 127552879132686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1026915284316102818) (lf 1144021519950659638) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 68723839311931) (lf 9371954890327439704108) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901705) (lf 8781289765007005958152) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 8781442902787499622436) (lf 16577781943) (lf 16577781943))) (node (node (lf 8560118009301034107016) (lf 11274666024) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953559225) (lf 7379562422871689527354) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 792714901499052044) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 9002812842170206535722) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 127554758180906) (lf 1138821)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 7822338331541218279556) (lf 954865383906115642) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 11006148620) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3309929) (lf 107764756545596) (lf 13624500363)) (node (lf 3959873587) (lf 123159127523406) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 9372062995410194464846) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 8781388847497343172622) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1532059) (lf 16644595832) (lf 1532059) (lf 1532059)) (node (lf 8120705081) (lf 8265060166213724373022) (lf 8120705081) (lf 8120705081)) (node (lf 102762974726248130400632900) (lf 14161477688) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 9002776801278559600660) (lf 16175194289) (lf 16175194289))) (node (node (lf 26940786663461) (lf 1080973874818842696) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956087) (lf 1116998268757737518) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 93467615510536) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 104464611000356) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 7231970450385677025328) (lf 2483101701)) (node (lf 26941189349415) (lf 1015854) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1098971775351734284) (lf 7047274535) (lf 7047274535))) (node (node (lf 113259295359110) (lf 3449251) (lf 9003056050843736145988) (lf 113259295359110)) (node (lf 3422855189) (lf 139654083887216) (lf 3422855189) (lf 3422855189)) (node (lf 8781650092566125297862) (lf 116007603634184) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175112397) (lf 7674638246268285353998) (lf 16175112397) (lf 16175112397))) (node (node (lf 34636696838159) (lf 1144021518340046878) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064487979) (lf 864783491727212584) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 15571083368) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 101165002326036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31339370061833) (lf 1144030866671910996) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117051) (lf 1117009263874179118) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389402717) (lf 7010609499510527197192) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 134152230699056) (lf 2617319431)) (node (lf 61026049777679) (lf 113262180548666) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 9372026958916594040896) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454227529) (lf 1098976173398310924) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1225023082331226120) (lf 3506559) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638441930791) (lf 837756396002197534) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 1728524) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8781505941087655018510) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 303139) (lf 116561319460910) (lf 303139) (lf 303139)) (node (lf 138001528610987) (lf 864783495753891880) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 1071931485486940168) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 6936741473815424745508) (lf 8523817079) (lf 8523817079))) (node (node (lf 101716168319113) (lf 102265185058846) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738222010417) (lf 9150449851752004452406) (lf 35738222010417) (lf 35738222010417)) (node (lf 2089183) (lf 738668406630367244) (lf 2089183) (lf 2089183)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261111941) (lf 3359067) (lf 8781496956978144444472) (lf 110512261111941)) (node (lf 7583703085) (lf 112163608428616) (lf 7583703085) (lf 7583703085)) (node (lf 1679437) (lf 8855365009061525962828) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 12751192076) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2080563207) (lf 12482797626) (lf 2080563207) (lf 2080563207)) (node (lf 105015642841239) (lf 7822257243650597011486) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709085556937) (lf 14966620196) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 6567779561946705330196) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1368103) (lf 1080971125435793466) (lf 1368103) (lf 1368103)) (node (lf 4362575917) (lf 100063880069166) (lf 4362575917) (lf 4362575917)) (node (lf 15101272265) (lf 81372987424776) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 6936777502612443775012) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 90068884532267570048622626) (lf 109962437656616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 8855301948771138011194) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 882786895388639244) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 9002839863767970807850) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 6936777509209513541680) (lf 1138823)) (node (lf 33538393350157) (lf 11543740460) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 9371954898024021098554) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 882796790993436684) (lf 1908965) (lf 1908965))) (node (node (lf 5167751181) (lf 3342703) (lf 114361826410556) (lf 5167751181)) (node (lf 837769598262853778) (lf 139651802185806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929432590) (lf 9371954912317672259668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958123) (lf 7674593210272011567118) (lf 1958123) (lf 1958123))) (node (node (lf 12550627475) (lf 17047249022) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 8265096195010743402526) (lf 136902151184567) (lf 136902151184567)) (node (lf 119311307415701) (lf 1071972722408276028) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175145169) (lf 6936768486617095995412) (lf 16175145169) (lf 16175145169))) (node (node (lf 31339370061863) (lf 954875284275494988) (lf 31339370061863) (lf 31339370061863)) (node (lf 34638576148527) (lf 1080973869248479278) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056415) (lf 7231916385199915925512) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 8560226089090658467876) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 7674701315354766327856) (lf 4630618117)) (node (lf 34637904994343) (lf 109963377180726) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135164195684672269221896) (lf 8265069192104676802624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 846773490995822604) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739465) (lf 3219847) (lf 130855843250256) (lf 1006739465)) (node (lf 4094107669) (lf 756691601904173086) (lf 4094107669) (lf 4094107669)) (node (lf 8781650092016033906830) (lf 950362884595482632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957100675276) (lf 7231925395697705566222) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10551960982613777367054) (lf 107213926809644) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 94905178124558541550600218) (lf 92367298609192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 581655) (lf 639585914816921608) (lf 581655) (lf 581655)) (node (lf 68727597867093) (lf 8560226080294565445652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 97318121824421) (lf 123158389555296) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 123153624596526) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305045) (lf 8781496930589865377800) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 7674674288259443916838) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 101167015591986) (lf 11208302727)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 1071957873766367244) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116979577059917854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 14161133582) (lf 6510223437) (lf 6510223437)) (node (lf 110621361578709332567638062) (lf 8781532962685419290638) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1368227) (lf 10939760686) (lf 1368227) (lf 1368227)) (node (lf 9224227824150620029098) (lf 8265060171711282511912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023575) (lf 6124958618387998687240) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 8781415881189735350308) (lf 16712130803) (lf 16712130803))) (node (node (lf 128105521225897) (lf 113260301500446) (lf 128105521225897) (lf 128105521225897)) (node (lf 1441187619047702576) (lf 9371864823832450269238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 846754799297871884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178761) (lf 6936768498711723900970) (lf 3178761) (lf 3178761)))) (node (node (node (lf 109962438189190) (lf 3408225) (lf 104465953177656) (lf 109962438189190)) (node (lf 7583834161) (lf 131954818023496) (lf 7583834161) (lf 7583834161)) (node (lf 12249052440094493458500) (lf 8855446073854818779212) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835899593) (lf 1071971067906097164) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10671546503) (lf 13423108168) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 837756400431480862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008921229322191048) (lf 950362886877184042) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 9002749779680795328532) (lf 1974385) (lf 1974385))) (node (node (lf 88859811084653856798556166) (lf 1144021520219095098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115557187757) (lf 918836583665713198) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 7231862342004387381256) (lf 761931) (lf 761931)) (node (lf 136905775554745) (lf 6936804524210208047140) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 129205167038635) (lf 123156577386536) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 8265042167208377647162) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9932275724) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 7674692304856976687146) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 9002812845468741419056) (lf 1204363)) (node (lf 103915460059301) (lf 12885426222) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 9372062984415078187066) (lf 15503794375) (lf 15503794375)) (node (lf 2007269) (lf 792726996127137804) (lf 2007269) (lf 2007269))) (node (node (lf 3154370575) (lf 3457393) (lf 134153036005436) (lf 3154370575)) (node (lf 8929061901273685835922) (lf 14228095060) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858300559) (lf 1144030862041382996) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 7674611224670521081870) (lf 16846282987) (lf 16846282987))) (node (node (lf 12684845205) (lf 837759151492251678) (lf 12684845205) (lf 12684845205)) (node (lf 1116998273120780456) (lf 9150593953745941037086) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002018649834406084) (lf 14966816828) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 9002803822876323872788) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 57728185999399) (lf 112163273277516) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705583) (lf 927853678659469358) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728667) (lf 6789203534629336137736) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 130852890460196) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 8560172052492199690288) (lf 10000343173)) (node (lf 61026184060943) (lf 123157516910646) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912455614601) (lf 8855392024062220468288) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1044931877552914444) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435940873) (lf 3473789) (lf 134156391448686) (lf 5435940873)) (node (lf 7852204053) (lf 8264898036627138740254) (lf 7852204053) (lf 7852204053)) (node (lf 62127843434573) (lf 116008409006092) (lf 62127843434573) (lf 62127843434573)) (node (lf 128658162942124) (lf 7674674275065304383502) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 12819095703) (lf 100066497314862) (lf 12819095703) (lf 12819095703)) (node (lf 103916399648939) (lf 7379535391378320605224) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827033) (lf 792708304429219848) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 6494001601647080685604) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101716705222823) (lf 1144046259834699888) (lf 101716705222823) (lf 101716705222823)) (node (lf 1144019871287689398) (lf 136347764326446) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1810645) (lf 8560145008904202862600) (lf 1810645) (lf 1810645)) (node (lf 140204578889919) (lf 7674692302657953431590) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 103366038880306) (lf 13355835527)) (node (lf 3288719401) (lf 112163071557696) (lf 3288719401) (lf 3288719401)) (node (lf 1663051) (lf 9150539933640156676168) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 882808885621522444) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1220629) (lf 1335342) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 7084369466302363254814) (lf 101717107957911) (lf 101717107957911)) (node (lf 7583965257) (lf 14161182740) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090831) (lf 9002947934765865107470) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88255274378863047984037892) (lf 1008906383028650038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 9371954888128416448552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 6936615357632695353352) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 6789194542823244169252) (lf 17114783987) (lf 17114783987))) (node (node (lf 8560118009301034123428) (lf 136350046027806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115691389105) (lf 1008906380411404342) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305041) (lf 1071934784021839884) (lf 15101305041) (lf 15101305041)) (node (lf 3326221) (lf 9002803834970951778346) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 127555697705016) (lf 1812045835)) (node (lf 132504104607917) (lf 113263388508236) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249052440094493409292) (lf 1117004866096398412) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905372803241) (lf 16375513100) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8855301933377975222302) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080987069898653896) (lf 1004417077924724784) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 91269397528596) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 127004935774343) (lf 1008913531800387648) (lf 127004935774343) (lf 127004935774343)) (node (lf 105565801365676) (lf 102262903357486) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007699) (lf 6936723444023752441864) (lf 1007699) (lf 1007699)) (node (lf 1121531563521933528) (lf 9002839860469435924516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1053936882281627786) (lf 139649252048936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115941660810297348) (lf 8855355991966666555450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 801730896981164044) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 103365502009386) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 107763548586026) (lf 90119)) (node (lf 33538393350187) (lf 109962706092076) (lf 33538393350187) (lf 33538393350187)) (node (lf 125908377247941) (lf 9150512904345811009594) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1044925280483049484) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3178857) (lf 104466221613116) (lf 11476787339)) (node (lf 131954281685160) (lf 13691224140) (lf 131954281685160) (lf 131954281685160)) (node (lf 14832771277) (lf 9371954909019137376334) (lf 14832771277) (lf 14832771277)) (node (lf 8855486620552901755048) (lf 7231862345302922264590) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1302683) (lf 16107462768) (lf 1302683) (lf 1302683)) (node (lf 8120639543) (lf 8855337962174994251806) (lf 8120639543) (lf 8120639543)) (node (lf 1728659) (lf 14966718512) (lf 1728659) (lf 1728659)) (node (lf 1657386792259289136) (lf 7010528441314304147476) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 8486322021408760414342) (lf 1144019866924638272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956091) (lf 954868679756480558) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 7231889363602151653384) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121530463204868280) (lf 9002857874867945439268) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 9002839867066505691184) (lf 7158066364012550996100)) (node (lf 12685025453) (lf 15033172014) (lf 12685025453) (lf 12685025453)) (node (lf 8486430125394151096454) (lf 900825486912454720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 936842186350477324) (lf 15369543845) (lf 15369543845))) (node (node (lf 113810124955783) (lf 3375481) (lf 114361960628286) (lf 113810124955783)) (node (lf 4094058533) (lf 139653010145376) (lf 4094058533) (lf 4094058533)) (node (lf 113813078204559) (lf 9372063005305799114848) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175161549) (lf 6936768483318561112078) (lf 16175161549) (lf 16175161549))) (node (node (lf 120958896783508) (lf 1116982328389730334) (lf 120958896783508) (lf 120958896783508)) (node (lf 1531963) (lf 1116979577328959518) (lf 1531963) (lf 1531963)) (node (lf 729159) (lf 14161576004) (lf 729159) (lf 729159)) (node (lf 16846348531) (lf 97866467393556) (lf 16846348531) (lf 16846348531))) (node (node (lf 31338833158153) (lf 1080980471888609364) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216607263) (lf 1117005965339246638) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810525) (lf 97865662087176) (lf 1810525) (lf 1810525)) (node (lf 1711436586065559612) (lf 6789194543922755797030) (lf 1711436586065559612) (lf 1711436586065559612)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 114361021104176) (lf 13221798021)) (node (lf 61027123585067) (lf 105565599039546) (lf 61027123585067) (lf 61027123585067)) (node (lf 119310502109321) (lf 1008911877969543232) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642343) (lf 882803388063301644) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219401) (lf 3408255) (lf 5436219401) (lf 5436219401)) (node (lf 11363716799950966112276) (lf 774706000413687838) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 62128917192783) (lf 122607358050316) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856897071) (lf 9002857862773317533710) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 15101075615) (lf 107215269134382) (lf 15101075615) (lf 15101075615)) (node (lf 105015911276715) (lf 7527136365566029725736) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 882780298318807048) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 6494019616045590200356) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101716705222821) (lf 94568603549726) (lf 101716705222821) (lf 101716705222821)) (node (lf 35738356260921) (lf 8264979114614571089974) (lf 35738356260921) (lf 35738356260921)) (node (lf 778271) (lf 127552476479496) (lf 778271) (lf 778271)) (node (lf 1148555359906676926) (lf 107763280150566) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4899282953) (lf 3490133) (lf 8781695112063214223410) (lf 4899282953)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772278987) (lf 9372062992111659581512) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 12616957964) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 9371765731446508404766) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085573321) (lf 950357388916310052) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 134149948997646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8412490009117514285188) (lf 900827140340645946) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094124077) (lf 837769590141796398) (lf 4094124077) (lf 4094124077)) (node (lf 15101272277) (lf 78074452492296) (lf 15101272277) (lf 15101272277)) (node (lf 2039929) (lf 9002803831672416895012) (lf 2039929) (lf 2039929))) (node (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (node (lf 12953559217) (lf 7527136375461634375738) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 801722100888010764) (lf 876647) (lf 876647)) (node (lf 3244315) (lf 97867943788586) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 130853293113386) (lf 1204357)) (node (lf 33538124898317) (lf 123156845821996) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 8855446063959214129210) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 792724797103849484) (lf 7047258149) (lf 7047258149))) (node (node (lf 909820593553129611) (lf 3342697) (lf 8560226102284798001212) (lf 909820593553129611)) (node (lf 102816619585683) (lf 131955220676686) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 1144027563506499662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 90169483231246) (lf 1925227) (lf 1925227))) (node (node (lf 10671579283) (lf 1335420) (lf 10671579283) (lf 10671579283)) (node (lf 8120639529) (lf 9371864810638310735902) (lf 8120639529) (lf 8120639529)) (node (lf 102762089264516544363790356) (lf 14966784056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 93468420816916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 31338833174565) (lf 1117002671837872200) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356146207) (lf 105561438289966) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 6567833598545164107784) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 7674728330355460833316) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 7674692308155511570480) (lf 4630585349)) (node (lf 34637904994347) (lf 17046683694) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535120437257) (lf 8855355995265201438784) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 11408850956) (lf 7449927719) (lf 7449927719))) (node (node (lf 113260302033034) (lf 3506553) (lf 130855037943876) (lf 113260302033034)) (node (lf 7852154917) (lf 16644014200) (lf 7852154917) (lf 7852154917)) (node (lf 8191291231262545068174) (lf 122604673400840) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175112365) (lf 8560081961807954444302) (lf 16175112365) (lf 16175112365))) (node (node (lf 10551960965571011592206) (lf 900827139132686376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 34638576115755) (lf 900812289283047464) (lf 34638576115755) (lf 34638576115755)) (node (lf 679959) (lf 15973736558) (lf 679959) (lf 679959)) (node (lf 2007157) (lf 9002857866071852417044) (lf 2007157) (lf 2007157))) (node (node (lf 57728186064937) (lf 1080987068958376032) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200686117047) (lf 116556554731566) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 7231970428395444469768) (lf 6241820749) (lf 6241820749)) (node (lf 69827243663423) (lf 96768163708966) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 6936804531906789441586) (lf 2617368583)) (node (lf 61027123585039) (lf 116560715481146) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668906121) (lf 1116998269026631744) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642313) (lf 11945787404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 864777994169073694) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 1826828) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 9002866869972572291086) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 319523) (lf 131954482479150) (lf 319523) (lf 319523)) (node (lf 102816351084699) (lf 7527172394363048755240) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 9126903816) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 7231889378995314442276) (lf 8121147447) (lf 8121147447))) (node (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 11806208975238779568176) (lf 9371810780636921724982) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 765690004797243404) (lf 1826975) (lf 1826975)) (node (lf 3252619) (lf 134151559610406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92368171745412) (lf 3391835) (lf 9002857885863061717048) (lf 92368171745412)) (node (lf 4362477609) (lf 113263120072776) (lf 4362477609) (lf 4362477609)) (node (lf 44535388921925) (lf 9150539935839179931724) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 936856480001851404) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3691241495) (lf 13087752250) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322675) (lf 8264979101420431556638) (lf 135802505322675) (lf 135802505322675)) (node (lf 132505178579145) (lf 950362886608748582) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374734) (lf 6789140490831622602772) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 30239724216359) (lf 102265521143866) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389140541) (lf 1144014369366392878) (lf 8389140541) (lf 8389140541)) (node (lf 16711950553) (lf 6125057697579801018376) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 8781451909986754379812) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 90068884478223274941366282) (lf 112161460944936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 581699) (lf 9150449853951027707962) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 936830091722391564) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 101166478721066) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 7231925414389403238448) (lf 1204359)) (node (lf 33538124849165) (lf 139649520484396) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302198343) (lf 1080966173472718906) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 936839987327189004) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3375473) (lf 127555966140476) (lf 9887797121270128132100)) (node (lf 1089973376620322978) (lf 123159530176596) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 100949364644899552838074382) (lf 9150666041026793046100) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056427) (lf 8560036925811680657422) (lf 2056427) (lf 2056427))) (node (node (lf 12550627467) (lf 878296495940796446) (lf 12550627467) (lf 12550627467)) (node (lf 136901614297257) (lf 9150539910550412492830) (lf 136901614297257) (lf 136901614297257)) (node (lf 134704738771093) (lf 12617146428) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175145137) (lf 7231916391796985692180) (lf 16175145137) (lf 16175145137))) (node (node (lf 26940786663433) (lf 1008918479804039244) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576148511) (lf 1117002666804314158) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 7674638242969750470664) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 9002947946860493013028) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 8781505959779352690736) (lf 2483200005)) (node (lf 26941189316623) (lf 112162400469046) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485877768) (lf 8855365002464456196160) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 855780690384781324) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288457229) (lf 3375485) (lf 134154378182736) (lf 3288457229)) (node (lf 7852236857) (lf 6862945487022662680606) (lf 7852236857) (lf 7852236857)) (node (lf 1712209) (lf 1004417075240370184) (lf 1712209) (lf 1712209)) (node (lf 131957100675244) (lf 7674647253467540111374) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 86441664369572064459407374) (lf 878301994438541356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105016045559987) (lf 1144006672784932904) (lf 105016045559987) (lf 105016045559987)) (node (lf 974871) (lf 666607512983797768) (lf 974871) (lf 974871)) (node (lf 8389599349) (lf 114359142055956) (lf 8389599349) (lf 8389599349))) (node (node (lf 101716168335525) (lf 1144037463741677664) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866527) (lf 1144037459110920238) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 103363220307976) (lf 15101305037) (lf 15101305037)) (node (lf 14093884494345342271550) (lf 8560118003799113007142) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 7010609522600271380530) (lf 13355786375)) (node (lf 35737416622125) (lf 12483264570) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560262138234951729288) (lf 8855355999663247949896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820872) (lf 1098979471933243404) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 86869740470302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965261) (lf 950349691261059092) (lf 7583965261) (lf 7583965261)) (node (lf 110621361578709332299202606) (lf 107761669537806) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1400995) (lf 13087244334) (lf 1400995) (lf 1400995)) (node (lf 9224227824150620029082) (lf 8855446054063609479208) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002143725928598) (lf 6272532570977943535624) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 9002776810074652622884) (lf 17114800375) (lf 17114800375))) (node (node (lf 128104984289417) (lf 116558836432926) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441187619047669808) (lf 954863184882860086) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457348696) (lf 855761998686830604) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178765) (lf 7010555475006696325162) (lf 3178765) (lf 3178765)))) (node (node (node (lf 109962438189188) (lf 3440993) (lf 107764488110136) (lf 109962438189188)) (node (lf 91882494649641645491191848) (lf 136352864600136) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100344237589254090412032012) (lf 1008918475039309900) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 13959299084) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 12282224791) (lf 13423370312) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 9371783745845017919518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1080978823360118984) (lf 14161362986) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913489) (lf 90169885884436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953559227) (lf 1008908577555300398) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 8560027915313891016712) (lf 1007709) (lf 1007709)) (node (lf 136905641238713) (lf 7674674287159932289060) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 129204227498123) (lf 131952670539816) (lf 129204227498123) (lf 129204227498123)) (node (lf 1613893) (lf 9150485882748046737466) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 747687700647411724) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 8560136020396645777450) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 97868346441776) (lf 1335435)) (node (lf 11611234469) (lf 13422362670) (lf 11611234469) (lf 11611234469)) (node (lf 13490512007) (lf 1144016568390221882) (lf 13490512007) (lf 13490512007)) (node (lf 1876165) (lf 801734195516096524) (lf 1876165) (lf 1876165))) (node (node (lf 5301854223) (lf 3482023) (lf 7674728344649111994430) (lf 5301854223)) (node (lf 4094107699) (lf 139652204838996) (lf 4094107699) (lf 4094107699)) (node (lf 131405666967751) (lf 9150666047623862812768) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 8560054940210190172174) (lf 16040943819) (lf 16040943819))) (node (node (lf 1548437) (lf 878304192522305566) (lf 1548437) (lf 1548437)) (node (lf 136352328261814) (lf 1008893186271871006) (lf 136352328261814) (lf 136352328261814)) (node (lf 8117540287063797563540) (lf 950373883335802942) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 96766955749396) (lf 7986913395) (lf 7986913395))) (node (node (lf 57727112241161) (lf 1144026468625399884) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216705567) (lf 1008918473160097838) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 6936777487219280986120) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 134151425392676) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 107763951239216) (lf 11074084997)) (node (lf 34637770743847) (lf 131953610063926) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595147913) (lf 9150539929242110165056) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 1071953475719790604) (lf 16577781927) (lf 16577781927))) (node (node (lf 5436219407) (lf 3506557) (lf 5436219407) (lf 5436219407)) (node (lf 4093943829) (lf 8855193846986918133790) (lf 4093943829) (lf 4093943829)) (node (lf 5436465229) (lf 116009482878988) (lf 5436465229) (lf 5436465229)) (node (lf 131956697825452) (lf 101164599672846) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 12819095695) (lf 107214597963822) (lf 12819095695) (lf 12819095695)) (node (lf 103916399648923) (lf 7527109343968265453608) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777863) (lf 801715503818178568) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 6789149506826970382372) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 97318121824393) (lf 136350381604984) (lf 97318121824393) (lf 97318121824393)) (node (lf 1144019871287689374) (lf 1144050653250650158) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810637) (lf 104462731952136) (lf 1810637) (lf 1810637)) (node (lf 140204578824383) (lf 8560136018197622521894) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 104465550524466) (lf 11208417415)) (node (lf 62125695688745) (lf 113262583201856) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302231115) (lf 8855446071655795523656) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487591464) (lf 936852081955274764) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5704425491) (lf 1597486) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669491) (lf 7379517371482252951582) (lf 135802102669491) (lf 135802102669491)) (node (lf 7584096337) (lf 14966489108) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 114358739402766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95119098552453) (lf 1008913531129298998) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548349) (lf 1116985074887098408) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 7010402333927667777544) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 6936768495413189017636) (lf 16577880247) (lf 16577880247))) (node (node (lf 8560081976655523119240) (lf 10604216350) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575609) (lf 9371954895824997842998) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 9529573388) (lf 15101272273) (lf 15101272273)) (node (lf 3375377) (lf 96768432144426) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2885787659) (lf 3539297) (lf 130854232637496) (lf 2885787659)) (node (lf 132504104607913) (lf 116561923440716) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912724082885) (lf 8265096221399022469198) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 6493920524759159963662) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080595987) (lf 13826023502) (lf 2080595987) (lf 2080595987)) (node (lf 9076653868811560468630) (lf 9150449838557864919070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 1098994319367241776) (lf 696403) (lf 696403)) (node (lf 1657386792662138960) (lf 6494019607249497178132) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 127005875298439) (lf 1080971125838446656) (lf 127005875298439) (lf 127005875298439)) (node (lf 1564735) (lf 1144016568389681198) (lf 1564735) (lf 1564735)) (node (lf 679963) (lf 8560036922513145774088) (lf 679963) (lf 679963)) (node (lf 1121531563521933496) (lf 101166076067876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8633913990596238000266) (lf 11543101484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 918836586887086138) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 828752495148040204) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 7674701312056231444522) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 8560226092389193351210) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 112161729380396) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111747289221) (lf 927843786141843514) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1071946878649925644) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3211625) (lf 7674728343549600366652) (lf 13624270987)) (node (lf 1080969475564863656) (lf 139651667968076) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832738501) (lf 1080977168588996686) (lf 14832738501) (lf 14832738501)) (node (lf 9150634525732254580904) (lf 7674584203072756809742) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 66524816023607) (lf 9150485867354883948574) (lf 66524816023607) (lf 66524816023607)) (node (lf 1744981) (lf 14161428530) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 7231889370199221420052) (lf 16175194345) (lf 16175194345))) (node (node (lf 1035927981061849222) (lf 1144021520621748288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738356211759) (lf 1008911876090232878) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827037) (lf 7674611221371986198536) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 103365099356196) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3440955) (lf 101166881374256) (lf 1089541)) (node (lf 12684992677) (lf 16107044910) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 9371846814931498893376) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1044928579017981964) (lf 1892455) (lf 1892455))) (node (node (lf 86871016292486) (lf 3408249) (lf 134153170223166) (lf 86871016292486)) (node (lf 4094058517) (lf 136355548954736) (lf 4094058517) (lf 4094058517)) (node (lf 131405532717199) (lf 1117024657305698416) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175161517) (lf 7010555459613533536270) (lf 16175161517) (lf 16175161517))) (node (node (lf 1302559) (lf 89620801880094) (lf 1302559) (lf 1302559)) (node (lf 34638710399027) (lf 9372062969021915398174) (lf 34638710399027) (lf 34638710399027)) (node (lf 974937) (lf 14966980688) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 6936804515414115024916) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999397) (lf 1117009268907638868) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691405495) (lf 113258019799086) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 6936804508817045258248) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 7010555472807673069606) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 882795696851320965) (lf 3457353) (lf 127555160834096) (lf 882795696851320965)) (node (lf 61026049810447) (lf 109963645616186) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595131529) (lf 9371954901322555981888) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 936846584397053964) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10035389090457404407816) (lf 3441023) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 11363716799950965997588) (lf 9371720695450234617886) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6510223439) (lf 116010422517772) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574799) (lf 103363622961166) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1843393) (lf 109964249595950) (lf 1843393) (lf 1843393)) (node (lf 138001528610995) (lf 7822284270745919422504) (lf 138001528610995) (lf 138001528610995)) (node (lf 1728663) (lf 936823494652559368) (lf 1728663) (lf 1728663)) (node (lf 136355885383892) (lf 6567806592340562624548) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 97318121808009) (lf 10603577374) (lf 97318121808009) (lf 97318121808009)) (node (lf 35738356260913) (lf 9371783759039157452854) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843423) (lf 130851011411976) (lf 1843423) (lf 1843423)) (node (lf 1148553160883421374) (lf 8560226090190170095654) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 127555295051826) (lf 9740205152082650513412)) (node (lf 4362477613) (lf 12885917760) (lf 4362477613) (lf 4362477613)) (node (lf 13893197963) (lf 1144024264971616328) (lf 13893197963) (lf 13893197963)) (node (lf 136904835915977) (lf 936853181466918924) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2080563219) (lf 12482723875) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669479) (lf 7084387480700872769566) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178595529) (lf 1098994318561935396) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762366017742) (lf 6272631656766815633428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026913085091496068) (lf 1008908582051905594) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8389107771) (lf 864791188308672558) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 6272559592575707807752) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 96768029491236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 32438747504683) (lf 102265856147496) (lf 32438747504683) (lf 32438747504683)) (node (lf 12953526449) (lf 7822284280641524072506) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 828743699054886924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 6936804527508742930474) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 134151828045866) (lf 1335429)) (node (lf 33538393350181) (lf 131952938975276) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670170696942895236) (lf 9150593969139103825978) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 846767993437601804) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167489035) (lf 3162479) (lf 8781587031169715273788) (lf 5167489035)) (node (lf 133603213631667) (lf 136353267253326) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 9150593983432754987092) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255299691) (lf 6936723447322287325198) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671579275) (lf 1597564) (lf 10671579275) (lf 10671579275)) (node (lf 66524816023593) (lf 9150512888952648220702) (lf 66524816023593) (lf 66524816023593)) (node (lf 102762974726248130400632852) (lf 950363987596787772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 6567833605142233874452) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 22542605918217) (lf 109964250021960) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956079) (lf 1144019866924613678) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 6936768480020026228744) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 8560172045895129923620) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9002857881465015205936) (lf 1409392645)) (node (lf 26941189349391) (lf 102266795671606) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259970569) (lf 918839885421969472) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 801737494051029004) (lf 16040927463) (lf 16040927463))) (node (node (lf 113260302033030) (lf 3539321) (lf 134153572876356) (lf 113260302033030)) (node (lf 7852154901) (lf 139654620758136) (lf 7852154901) (lf 7852154901)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16174915757) (lf 8781442890692871716878) (lf 16174915757) (lf 16174915757))) (node (node (lf 10551960982613777399830) (lf 1080971124227833896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 67624193450027) (lf 1008898681950552104) (lf 67624193450027) (lf 67624193450027)) (node (lf 778263) (lf 16376291444) (lf 778263) (lf 778263)) (node (lf 66528306159701) (lf 103364025614356) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 57727649128457) (lf 1117015865977405536) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200686117023) (lf 1080987063388209198) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 7674692286165279014920) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 7674647266661679644710) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 8781478939281100046386) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 123157785346106) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443769540) (lf 9372062987713613070400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66528037642281) (lf 846777889042399244) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812127763) (lf 10940039198) (lf 1812127763) (lf 1812127763)) (node (lf 93694038668630720082395158) (lf 900806791724908574) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5436448841) (lf 1004417075643023374) (lf 5436448841) (lf 5436448841)) (node (lf 110621361578709332567834670) (lf 104463134605326) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 352291) (lf 136347495284771) (lf 352291) (lf 352291)) (node (lf 138001260109995) (lf 8265042157312772997160) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 5460875831733246869512) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 7674611236765148987428) (lf 8523800691) (lf 8523800691))) (node (node (lf 128104447385737) (lf 109961766567966) (lf 128104447385737) (lf 128104447385737)) (node (lf 11806208975238779568176) (lf 8265060179407863906358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 792711602964119564) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 6567833617236861780010) (lf 3293443) (lf 3293443)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 103366441533496) (lf 109960357789828)) (node (lf 62126769446953) (lf 116561655005256) (lf 62126769446953) (lf 62126769446953)) (node (lf 42336231399437) (lf 954875279510765644) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 13153894412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10671546515) (lf 12886237248) (lf 10671546515) (lf 10671546515)) (node (lf 105015642742935) (lf 8855274911780210950174) (lf 105015642742935) (lf 105015642742935)) (node (lf 132506252353741) (lf 14161330214) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341966) (lf 6936714443421567451156) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88858040197222780681601030) (lf 107214866972730) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311917) (lf 864793387331960878) (lf 68723839311917) (lf 68723839311917)) (node (lf 16711885001) (lf 6493992579054663139336) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543862660726840) (lf 9002812838871671652388) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 90068884532266470469812234) (lf 113260972589096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 864793391358541882) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1044916484389896204) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 7010609518202224869418) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 7674647272159237783600) (lf 1335431)) (node (lf 97318390292645) (lf 12214255662) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217785703672605851654) (lf 9372026955618059157562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241477) (lf 1044926379994693644) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3408241) (lf 9003083068043453907004) (lf 1171471)) (node (lf 1089971177395601554) (lf 131955623329876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858300615) (lf 1080980467123880020) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925323) (lf 6936741461720796839950) (lf 1925323) (lf 1925323))) (node (node (lf 1269909) (lf 89620801241118) (lf 1269909) (lf 1269909)) (node (lf 136902151184553) (lf 954849990743326750) (lf 136902151184553) (lf 136902151184553)) (node (lf 134705007206549) (lf 14161510460) (lf 134705007206549) (lf 134705007206549)) (node (lf 16174948529) (lf 7674638249566820237332) (lf 16174948529) (lf 16174948529))) (node (node (lf 57727649128487) (lf 1117004870861127756) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705591) (lf 109959484866606) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 8560081958509419560968) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 114360215797796) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 104465416306736) (lf 4630683653)) (node (lf 61026184060967) (lf 113261912113206) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 927847084676726848) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 882802288551657484) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435940877) (lf 3391869) (lf 130857453863016) (lf 5435940877)) (node (lf 3825508373) (lf 7379454321087469649950) (lf 3825508373) (lf 3825508373)) (node (lf 44535523156041) (lf 1098994316682887176) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080992568731861164) (lf 8560090969007209201678) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10671579279) (lf 1116999921515298860) (lf 10671579279) (lf 10671579279)) (node (lf 105016045559979) (lf 8264961092519480180776) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038938879508502) (lf 738665108095467528) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131093) (lf 127553281785876) (lf 8121131093) (lf 8121131093))) (node (node (lf 92919941079177) (lf 1117024662070427760) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833759) (lf 1117024657037197358) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 7231979435594699227144) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 101166210285606) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3440975) (lf 8781496953679609561138) (lf 10134610055)) (node (lf 3288719405) (lf 139650460008506) (lf 3288719405) (lf 3288719405)) (node (lf 8560262142083443769480) (lf 8855365006862502707272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751488355205487820840) (lf 12348489740) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 11544059948) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 1144001175226794014) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192777) (lf 1004410478975811604) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361574202983892762670) (lf 8560226076996030562318) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1466531) (lf 139651063988270) (lf 1466531) (lf 1466531)) (node (lf 9224227824150619963546) (lf 9150593959243499175976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 6493893499862860808200) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 128105521160329) (lf 123155906297886) (lf 128105521160329) (lf 128105521160329)) (node (lf 1441187618913452080) (lf 9371900852629469298742) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348688) (lf 936826793187459084) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 7231916403891613597738) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1138699) (lf 3473761) (lf 9002947957855609290808) (lf 1138699)) (node (lf 106114751766697) (lf 13422788680) (lf 106114751766697) (lf 106114751766697)) (node (lf 12248998395249496195084) (lf 9371954907919625748556) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 128108474212521) (lf 15570108428) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 13691543628) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 7379562407478526738462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080987069898670284) (lf 14966669354) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913457) (lf 6494001592850987663380) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100616656707719) (lf 918841539252813888) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685107373) (lf 1080966172666970158) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 90169080578056) (lf 761883) (lf 761883)) (node (lf 136905641107641) (lf 8560118002699601379364) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 837764100167843978) (lf 136350717116456) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 46734412161093) (lf 900822188377571386) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 765702099425329164) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 8781496949281563050026) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 6936804530807277813808) (lf 1597579)) (node (lf 12684992683) (lf 13690830894) (lf 12684992683) (lf 12684992683)) (node (lf 15503843527) (lf 7527172407557188288576) (lf 15503843527) (lf 15503843527)) (node (lf 1876133) (lf 828755793682972684) (lf 1876133) (lf 1876133))) (node (node (lf 5301985295) (lf 3506545) (lf 8560172060188781084734) (lf 5301985295)) (node (lf 3825623077) (lf 131956428636256) (lf 3825623077) (lf 3825623077)) (node (lf 114912858267791) (lf 1080987064193646688) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 8781415869095107444750) (lf 16040943787) (lf 16040943787))) (node (node (lf 1810581) (lf 918841536971112478) (lf 1810581) (lf 1810581)) (node (lf 136351858475176) (lf 9371954882630858309662) (lf 136351858475176) (lf 136351858475176)) (node (lf 9003002018649834406036) (lf 12751364158) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 6789203541226405904404) (lf 16577896691) (lf 16577896691))) (node (node (lf 31339370061861) (lf 113260637421646) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638307647519) (lf 1080976068271767598) (lf 34638307647519) (lf 34638307647519)) (node (lf 1663131) (lf 7231925392399170682888) (lf 1663131) (lf 1663131)) (node (lf 1711436586065756252) (lf 6936741474914936373286) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 25841409253391) (lf 136351656640566) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 954868682440998976) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1098975073886666764) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288440841) (lf 3539325) (lf 3288440841) (lf 3288440841)) (node (lf 7852236837) (lf 9150341752166807830558) (lf 7852236837) (lf 7852236837)) (node (lf 53331750412361) (lf 122606552645644) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 7010609502809062080526) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140077751713934) (lf 102265520603182) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393267) (lf 7600896320263237877800) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023641) (lf 828737101985054728) (lf 2023641) (lf 2023641)) (node (lf 1117027414004498644) (lf 7674593222366639472676) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 128104984289447) (lf 136352529088632) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019871287656606) (lf 139646433460270) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719)) (node (lf 140204310388927) (lf 8781496947082539794470) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 107764085456946) (lf 13356032135)) (node (lf 4362477615) (lf 116561118134336) (lf 4362477615) (lf 4362477615)) (node (lf 13893214411) (lf 9371954905720602493000) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205353373736) (lf 1044938474622779404) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14295408787) (lf 12214255651) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091751) (lf 8264961087021922041886) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 1004396186398179364) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192058063) (lf 8781695092272004923406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 125905692598437) (lf 100066497888310) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575931) (lf 7822338316140471222316) (lf 4362575931) (lf 4362575931)) (node (lf 6510288969) (lf 7674485120582419595272) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975))) (node (node (lf 8560118005452542083208) (lf 139648580960286) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12953575601) (lf 9372062982216054931510) (lf 12953575601) (lf 12953575601)) (node (lf 1013431976714764496) (lf 738671705165299724) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408145) (lf 6789203553321033809962) (lf 3408145) (lf 3408145)))) (node (node (node (lf 5033271307) (lf 3162467) (lf 134152767569976) (lf 5033271307)) (node (lf 105564995944616) (lf 123158993305676) (lf 105564995944616) (lf 105564995944616)) (node (lf 14027432139) (lf 8855446074954330406990) (lf 14027432139) (lf 14027432139)) (node (lf 136904835670185) (lf 7674512145478718750734) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2080595979) (lf 14228676692) (lf 2080595979) (lf 2080595979)) (node (lf 1515577) (lf 864777998195752990) (lf 1515577) (lf 1515577)) (node (lf 1745107) (lf 11811840048) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 6567806583544469602324) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819747502366670982) (lf 1116999922857476160) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356244535) (lf 900825483422728238) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 91268592222216) (lf 1007691) (lf 1007691)) (node (lf 1121531563521802424) (lf 7674692301558441803812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1053944578863022218) (lf 100067101294636) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111747322053) (lf 9371864826031473524794) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 846766893925957644) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 104465013653546) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3244331) (lf 114360618450986) (lf 1106053)) (node (lf 33538124898341) (lf 113261241024556) (lf 33538124898341) (lf 33538124898341)) (node (lf 8412670172896167502018) (lf 8265096210403906191418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 1098968476816801804) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3228009) (lf 8560172059089269456956) (lf 11476885643)) (node (lf 1466419) (lf 116562057658446) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 1117005965608026190) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9150666052579047833768) (lf 8560027918612425900046) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1269899) (lf 16644333688) (lf 1269899) (lf 1269899)) (node (lf 4362543145) (lf 9371846796239801221150) (lf 4362543145) (lf 4362543145)) (node (lf 64327135043605) (lf 14966734898) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 8560054943508725055508) (lf 16175194321) (lf 16175194321))) (node (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 35738356211743) (lf 1080969471201902638) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 8560054936911655288840) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 7674701308757696561188) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7010609521500759752752) (lf 872488965)) (node (lf 846773498580123812) (lf 16643981358) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259987013) (lf 7600977398250670227520) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1071950177184858124) (lf 7449944167) (lf 7449944167))) (node (node (lf 927828394254614662) (lf 3424633) (lf 114362363281476) (lf 927828394254614662)) (node (lf 7852236851) (lf 16107143280) (lf 7852236851) (lf 7852236851)) (node (lf 131405532684431) (lf 1144046255204171888) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772262573) (lf 7231916388498450808846) (lf 15772262573) (lf 15772262573))) (node (node (lf 34636696870935) (lf 107212987924510) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638710399019) (lf 837761893560336424) (lf 34638710399019) (lf 34638710399019)) (node (lf 729111) (lf 15570985064) (lf 729111) (lf 729111)) (node (lf 16846315699) (lf 9002839851673342902292) (lf 16846315699) (lf 16846315699))) (node (node (lf 57727112224777) (lf 116561319788628) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691405471) (lf 1008922871206674478) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 101164197019656) (lf 6510321741) (lf 6510321741)) (node (lf 1711436585662906428) (lf 7674638259462424887334) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 1105927) (lf 3490121) (lf 130853695766576) (lf 1105927)) (node (lf 34637770711055) (lf 112162668904506) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013001) (lf 9150666030031676768320) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 1044932977064558604) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1225023082331226124) (lf 3473791) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1499191) (lf 819741997224280094) (lf 1499191) (lf 1499191)) (node (lf 7583965263) (lf 134154579509260) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574767) (lf 7674701296663068655630) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 15033958558) (lf 112163272884270) (lf 15033958558) (lf 15033958558)) (node (lf 105015911211163) (lf 8265006128515753967656) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 1044909887320064008) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 6789167521225479897124) (lf 2023543) (lf 2023543))) (node (node (lf 128104984289445) (lf 100066161770526) (lf 128104984289445) (lf 128104984289445)) (node (lf 35738356228145) (lf 8265006136212335362102) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 134149546344456) (lf 1827023) (lf 1827023)) (node (lf 9408965512754617893054) (lf 114360350015526) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 110512261111943) (lf 3473751) (lf 134152364916786) (lf 110512261111943)) (node (lf 62126769446957) (lf 139650862661696) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634004080183119200394) (lf 8265069198701746569292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915945) (lf 1071961172301299724) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3691175955) (lf 12483584058) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841255) (lf 7527109338470707314718) (lf 105015642841255) (lf 105015642841255)) (node (lf 132506252353743) (lf 14161313828) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374758) (lf 6493992585651732906004) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1026915284114751620) (lf 1008913531397734458) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 68723570860077) (lf 1008906378532012078) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 6493920521460625080328) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 6789203550022498926628) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 90067113590792198824411146) (lf 105564391079976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 869299194305118384) (lf 8265006138411358617658) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 846758097832804364) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7010591503803715354666) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 6789203556619568693296) (lf 1597573)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 1008908579434659898) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 855775192826560524) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167489029) (lf 3244399) (lf 9002947960054632546364) (lf 5167489029)) (node (lf 133603213598867) (lf 13825441870) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465358) (lf 1008922873085821012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960491) (lf 7010510423617259749390) (lf 7449960491) (lf 7449960491))) (node (node (lf 12550660251) (lf 17046986878) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719529) (lf 927828392979054622) (lf 106115288719529) (lf 106115288719529)) (node (lf 134704738771141) (lf 950373883201585212) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 6789194534027151147028) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 57727112241189) (lf 1144024269602144328) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956063) (lf 1008916274136809518) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 7010555456314998652936) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 107763145932836) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 103365904662576) (lf 2483134469)) (node (lf 61026184060971) (lf 105565330604086) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 9371864829330008408128) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 828759092217905164) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394254614662) (lf 3187075) (lf 127557308317776) (lf 927828394254614662)) (node (lf 4094107685) (lf 17046683772) (lf 4094107685) (lf 4094107685)) (node (lf 8781650092566125265038) (lf 1004400582565707784) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15369609389) (lf 96766553096206) (lf 15369609389) (lf 15369609389))) (node (node (lf 10551960982613777399822) (lf 1144021519011135528) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 94905178124558541550665754) (lf 1080956277062221864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974919) (lf 16376389748) (lf 974919) (lf 974919)) (node (lf 7852679253) (lf 104463537258516) (lf 7852679253) (lf 7852679253))) (node (node (lf 57728185999369) (lf 123156242071648) (lf 57728185999369) (lf 57728185999369)) (node (lf 105015911309471) (lf 1117015860944044078) (lf 105015911309471) (lf 105015911309471)) (node (lf 8389369933) (lf 8560136001704948105224) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 97867675353126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3539277) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 131953878499386) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7969930299079227113608) (lf 7600977402648716738632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129453998121) (lf 936849882931986444) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 1008893184392413214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 9530138638) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 7674728318260832927758) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1351843) (lf 136352529055790) (lf 1351843) (lf 1351843)) (node (lf 7010609527555859234970) (lf 8855337967672552390696) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1630359) (lf 6051171642093026263048) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 8560054952304818077732) (lf 8523800631) (lf 8523800631))) (node (node (lf 101716705222793) (lf 112160789856286) (lf 101716705222793) (lf 101716705222793)) (node (lf 1441187619047702584) (lf 918834387863830582) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 828740400519954444) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3514795) (lf 6789194546121779052586) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812293645844612) (lf 3375457) (lf 7674701319752812838968) (lf 900812293645844612)) (node (lf 7583703081) (lf 123158724870216) (lf 7583703081) (lf 7583703081)) (node (lf 44535388872717) (lf 9371900864724097204300) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 1044949469739221004) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 12282159251) (lf 13087801408) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 9150422816960100646942) (lf 135802505322663) (lf 135802505322663)) (node (lf 132506252353737) (lf 1004399485335765034) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983758) (lf 7231862348601457147924) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88859811120685952419553314) (lf 1144016570873266234) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8389107757) (lf 900822184887795758) (lf 8389107757) (lf 8389107757)) (node (lf 1117015867454554312) (lf 6789140484234552836104) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13872496542763149099064) (lf 97867541135396) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 102815948431499) (lf 116559507521576) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 9371810782835944980538) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 1098959680723648524) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 7231970447087142141994) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8560090987698906873904) (lf 1597575)) (node (lf 11879686315) (lf 12482723886) (lf 11879686315) (lf 11879686315)) (node (lf 13893181639) (lf 1116994970491748410) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 11140382732) (lf 15638241445) (lf 15638241445))) (node (node (lf 2080497671) (lf 3441009) (lf 130854501072956) (lf 2080497671)) (node (lf 1089973376418857106) (lf 136353669906516) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967755) (lf 1117009264142909524) (lf 131405666967755) (lf 131405666967755)) (node (lf 1925291) (lf 7010528438015769264142) (lf 1925291) (lf 1925291))) (node (node (lf 1548443) (lf 107212987285534) (lf 1548443) (lf 1548443)) (node (lf 105565532897448) (lf 8855446048566051340318) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 12617244732) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 8560081965106489327636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 31338833174537) (lf 112161125793868) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576082975) (lf 1144024264971190318) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 127554355527716) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 7674728336952530599984) (lf 4630814725)) (node (lf 61027123601455) (lf 116560447045686) (lf 61027123601455) (lf 61027123601455)) (node (lf 110514274869385) (lf 9371873836529263165504) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 936845484885409804) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288457225) (lf 3416479) (lf 134155988795496) (lf 3288457225)) (node (lf 7852204069) (lf 7600815249972386922526) (lf 7852204069) (lf 7852204069)) (node (lf 53331750412365) (lf 14161084424) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957100478636) (lf 97866064740366) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 10671546511) (lf 1144021519279570988) (lf 10671546511) (lf 10671546511)) (node (lf 138001528627387) (lf 7084387486198430908456) (lf 138001528627387) (lf 138001528627387)) (node (lf 1777875) (lf 765686706262343688) (lf 1777875) (lf 1777875)) (node (lf 8389566549) (lf 134150351650836) (lf 8389566549) (lf 8389566549))) (node (node (lf 128104447402149) (lf 131954482577520) (lf 128104447402149) (lf 128104447402149)) (node (lf 864796144299327646) (lf 131949717749806) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 7674701293364533772296) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 7010609516003201613862) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 9002857882564526833714) (lf 11208351879)) (node (lf 35737416622121) (lf 109964048269376) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443753096) (lf 9371873840927309676616) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 855787287454646284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 6863008537417445982238) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223433) (lf 1044957719029415956) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 8781587005880947834894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1351717) (lf 837769597188259894) (lf 1351717) (lf 1351717)) (node (lf 9224218816401005428890) (lf 1008898683830009896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510288981) (lf 6567680476157833232392) (lf 6510288981) (lf 6510288981)) (node (lf 16712130743) (lf 6567833613938326896676) (lf 16712130743) (lf 16712130743))) (node (node (lf 6789194545579406164104) (lf 131951999451166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12953575613) (lf 9150593966940080570422) (lf 12953575613) (lf 12953575613)) (node (lf 1585320401457315920) (lf 1044913185854963724) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293453) (lf 7674638261661448142890) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 114361557975096) (lf 1006739467)) (node (lf 132503030833321) (lf 139651399532616) (lf 132503030833321) (lf 132503030833321)) (node (lf 12249052440094493458444) (lf 1080976069077368908) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136905372803273) (lf 15972810764) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 819742003734659206) (lf 13691805772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 7600923336363444011038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080987069898670280) (lf 950373882396278832) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856716849) (lf 7674593213570546450452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 127005875314855) (lf 954870336271843392) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559213) (lf 1116994970222805038) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 6494001586253917896712) (lf 680011) (lf 680011)) (node (lf 136904835801273) (lf 8781478931584518651940) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1053944578930204834) (lf 11275305000) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681079912863791333380) (lf 8265060181606887161914) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 792723697592205324) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 9002857878166480322602) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 7674674293757002055728) (lf 1335443)) (node (lf 103915728511141) (lf 13825065006) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893165191) (lf 7600959383852160712768) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 846770192460890124) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3539313) (lf 107764890763326) (lf 43433863667727)) (node (lf 3825623061) (lf 136354475212896) (lf 3825623061) (lf 3825623061)) (node (lf 131405666967695) (lf 9372026976508780085344) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 6567833601843698991118) (lf 16846250155) (lf 16846250155))) (node (node (lf 1810621) (lf 954852741804097566) (lf 1810621) (lf 1810621)) (node (lf 1116998273120780456) (lf 9150666011339979096094) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9003002017000365523092) (lf 14161526846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 6936777493816350752788) (lf 16846332147) (lf 16846332147))) (node (node (lf 26940786647049) (lf 113262784905294) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672815) (lf 1144026463994478638) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056347) (lf 8560090965708674318344) (lf 2056347) (lf 2056347)) (node (lf 1711436586065756220) (lf 93469628776486) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 8781587024572645507120) (lf 11074183301)) (node (lf 61026049810471) (lf 12214829110) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 11811553292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435924489) (lf 3359103) (lf 5435924489) (lf 5435924489)) (node (lf 7852236821) (lf 756691607138664478) (lf 7852236821) (lf 7852236821)) (node (lf 62127843434569) (lf 122606955347980) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574827) (lf 7231970431693979353102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1581215) (lf 107214866432046) (lf 1581215) (lf 1581215)) (node (lf 103916399583387) (lf 8264979106917989695528) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777815) (lf 846751500762972168) (lf 1777815) (lf 1777815)) (node (lf 136355885498596) (lf 8560036937906308562980) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 101716168335497) (lf 139651063988348) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019321196298398) (lf 7084387493895012302902) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778319) (lf 8560226073697495678984) (lf 778319) (lf 778319)) (node (lf 1148555360443678942) (lf 103365233573926) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 8560226096787239862322) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 123158187999296) (lf 62126769446959) (lf 62126769446959)) (node (lf 15772262603) (lf 1080973870054113352) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803303) (lf 1071960072789655564) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295408773) (lf 12215148598) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 9150404802561591132190) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573325) (lf 950356289404665892) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735759) (lf 9003056021156922195982) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 774711505958748292) (lf 107214598537270) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738222026797) (lf 8855355984270085161004) (lf 35738222026797) (lf 35738222026797)) (node (lf 8120967257) (lf 8559928836122088685576) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 8560081973902582349860) (lf 17114783927) (lf 17114783927))) (node (node (lf 8560118009301034123400) (lf 94569274638376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171377) (lf 1144014369366966326) (lf 106115557171377) (lf 106115557171377)) (node (lf 843877) (lf 765693303332175884) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 7010564482205951082538) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2885804043) (lf 3228003) (lf 7674701321951836094524) (lf 2885804043)) (node (lf 131953275011240) (lf 131955086458956) (lf 131953275011240) (lf 131953275011240)) (node (lf 13758980293) (lf 9150593980134220103758) (lf 13758980293) (lf 13758980293)) (node (lf 9150666052579048063176) (lf 6493992582353198022670) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3959676955) (lf 15033720928) (lf 3959676955) (lf 3959676955)) (node (lf 4362543159) (lf 9371810767442782191646) (lf 4362543159) (lf 4362543159)) (node (lf 1728707) (lf 14161412144) (lf 1728707) (lf 1728707)) (node (lf 1657386792661942320) (lf 6789167512429386874900) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1035927981128999074) (lf 107215269625920) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356244527) (lf 918839882200645678) (lf 35738356244527) (lf 35738356244527)) (node (lf 614427) (lf 6567806576947399835656) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 8560136017098110894116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1417261) (lf 102266124582956) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 8265069188806141919290) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 882795691481792524) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 7674728333653995716650) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p36219 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ae15e8f6e903722a440d52298eaa1d4430152278b6a485a8dad1b5025947c68f883cea44b22dc45a87a2a44720a441888c110f21f9443b812d0aea174a8f0c38923c2479a8d8d1b1117d488636f84a8a3f747ec3f2521f893e1ba290ec7930f22180a90dc5010f221ca23f6c7ed23e20f4290cc5c90f2a0ecc3e3451d89fa16dc28e521789fa147228cc3fd0a31485641891bb025d484e30886b2a42313f428c520f90f221da906c0d1052101ce1b583d480e301c40038072a4171e541bc51bf8cd646fa87cc62d0c2243e2904c583091a21ac45b8852a40f149c2e952058c820bf43c0520385124162900c78d06c21e828ffc6d70db6180a8e8c36b23a147f636387b0a39317048e451fb918221ba8fcc3650f4147262e9886f11821f9445f91c8a3bf17048ef481f906a207a8fbd0c523eb0f3c8f9c87723e321e441851ef86d646ba8e5c56d0cee1e0242fd1cb10bd47b63c390c523ca47ae43791e9918222fa8f3c5c10e9e0e243d751e58b821d3c1d087aea3c71ebc8f0c8bf118220a41e751df8b5246bc8e688b50a4a22dc43885d2a3bb03fc3c685c301d60a241c9832f104622dc3f3812ca3b7105c22a51d9a1d61e828ebc8b7116947562e1838101fe04b28e9c86310f222ec3d051d18f4243ac86251cf89f6155c28690ef218947362e08787235e1ebc45a91cb916e230a8e4c12d0a661eba8e3c7950ea647162e483a90f81470e31687bea3831e842e990eba1d622d28dfc7530b92197c30187930dae1efa8dec72b0f4146ee43c87eca373018406451b790ee21e445551b5879e46ce3f291b1918220a28d7c7870f4146b62b3877c82b300dc0ac51ab8aca16e428d463d8b6e0ff428d463b8c7a18ec2a951a98d3a1b9a8c6c79511431d7c3e042e582a2228417285530c7a4632450c15102fe0c643aa88a0a34f08741bc516b8c6645aa8d2c6190d71021e04385a0a34718b40ee51a18ada154a8cfc69703ed46762fc86b2a3371c4c3088633037a1a028ccc15505ce18cc0de817ea2a705548a951978d1e091403f81eaa32b18cc0de9158a32701542a94b1f8a7614f458f51918c5a1b9a8c7c07f047a07aa8c6c05d0301462e04181f8a313200c3f8518782aa1c8414a518582aa1c9c14a483d90da20f28c1c7fb0fe1460620c8454a2ff088c30c873f0e861dd42dc851b0b42458c34a86b8a2e707448b9517d8c5e180a8bdc3d9050545e620d8022a2ef01ec04950bd8d1e42f28bac6f10d6145ce3b98320a2e31bc4340516f8aca154a87cc7050d05228631e85528f07010487c477b8ef614f43c148879142221a8b6c6910d6504460898111004545ae02b8184a2d317e437347c98f9200128b3c61d0d65459634f85a0a17f053c85f5163890a11fc2d04165829e185c0b251618c3a457e0a78164a2bb01642a9440f87da103a8adc05d0aa5456602b8180a2af05f40bf80110be207f28aac62102c3053c0b05123829e448a8a9c0d122511fee45787fa8fff053c021862302c91f2e3e587fea2a30fbc02c84a70c6e108a8a7c6b1229b1a4c34a85a0a297180c011817b0c06008c3b0914981ea0be28a3c5b90245059e0a786210e42059c0058294a28b1c8439f51438ffa20164588804a2831a5c0fc513f82120d4a89ec14f02cd44ee40187d2a2730fb40218623081544de1f680430c46103289ac14f0c2e0582401c8af100544ce00980e0a26343c409147d790da1f5a897c565225b16e428e512b8faa20ee450883aa2531c8414b415f829e057a893c14f0086188c0b147f591421fd2892c6a1011207ea891c6210e420a5c005816690ff1f2c43f85e4a243020c35dc69d03f11ade35b85e90d7544660a6804b047a05c262ac7db015b23043f240ab815600440564c4fa232313c62984bb18a9313e26984c7189d447e83b911da1220f0c851511b82aa04140848296a233136426684c118d1445e024862902e14456308867ea227041c888c0890b41443e29c85370102443604285a0a217020c34b81fca213229c454882c963f17142ed87bf0b3612a2344c689156a2c143268b02908b226c4224abb939a275c32589d88d131a2455e864b15751a263278651163d1a1e34485e70d0d441e138825d144944162e284fd0ac6154a881c195031235ca880c5c509be117425550e38b8e438a87fc69d0dd143f634f81f8a1f70d5c22bc7990f2e180a086d0cf027a0434011445188ae14ec22850f987da145c30f840ea1ef053c3118166a1eb026487946998d361a642d050f3938a02744e850f1820a041c01150ef90e2197645b885e8cb719742ef865aa1db043404550eb916e21c2239c45b08e543a623284b090b3053c0a881dc8f7317242a987b90b411f3e3e788588a5b14cc29687aea1cf171c20b845d09ba12aa872c5c509c6438e20b84aea1c31e543e150df8b8a13a42d985dca1bb1e5439382968ddb1a740fe46eb8dda17c437550db8ebe0eea86cc5c301fe1e3c09790d78f5e43563f688791191434e0fa81f902121a7c868c6a10b410d4619f808703f50d3e1a8859f069d433e076810b02794336309867ea1970c241ae83cea1930bfc1be90c785120b42161c28906ba0b0a862c5bd0aae16942e950c394c60bfc51e50c181d604b285fc03f02cd42f60a68243064e07a285dc0d10529350e0a48158804f009c01780291a85009e6ff80271ae1) (ReplayFast.packedGroup 6 0x46ec09852db8ad6177296cc7870f394b5e2d28731218a43be8778508a5ab197443885d2a5a7212c43052d1902e431a967c7bf092e1682966c491247e1ec2285c50b0cba21c42e847cf8f9e2272076c0ed00454b2e1bd92c98e924b1e3c387aea58b187c20552c388ba12a23a2c6c909211d063a285eb0e814b063c7839321ad4afe2bf848ca57b182c6a152bb8b4a1cc495cc5d121de143206bc0ed01ad4ade31c8184a56b1a6437452b3800a2192958c75f0f8145260ba9148a1ef010c87b52a1815a21bc2eb529988b6122a943c0410815488e363839f0f65488623e85a0a40f1e1c8fe51d18c2a101a8e7c06f233f00e401e851aa31f03d48abc0530aa5445e2019210a20716c42ee50d98e561e72869c0ef004523062df92a0916f16a48e845bd8b7a488a3f2c5bd0fc904362e5810c9163054c86948af81fe4a1a454c5a5239d0b0e17f82c2914f0e6c86c489b857e4a62448c4e5244122362de920682b3183c0ac488b82a6455a440c153233d21f60a5918e90f3064c88148358336445a097c5c3025d05b60a5816c8baf16f42eb4171829605c20b7c14b02dd07ae0a681ea83cf05340f341ed829a07b20f4c14d03d10fde1f483f687f30fa41fc43fb87d20fea246c5bf0919143627d850c8a1313ec28445d58b7a17523d7c5c10f5d04ce2e181328257170c09541318b8604c23d8c5c10f611eb62e087ac8f6b17043da44938b7e124a248c5bf0921122e2df848a891f16fc2474815906a2052423c879108d1f2645887c8907322c441c47f391621fca425c89b10951f7e44d87de8fc722a43f1486b9152229a420c8b71081212645b8848902722dc40945839182160a410c8c110412036460880c904f209c4484869904e222a41fc827107d179645785e4882b22bc20a4867915e22322f2c87d0bc9219644085e48b0721a42c1484190d6160a29ac8670a691f8e4328534882b210420a41018fc60402936c78f01fe49b2957c62902e7052c0b945cf8b7a173a956c0eb025b170c09645d18b7a1742955c72101a60b6414a45198aca16dc28c47b38b821eca8e1c5c9238548360aa920ca35713f48d5516b82a245aa8cbc14d232d462e0a9918aa2b305448ac510b82a6442a894c15522514aa631c90fea1fb054c87e50e18b924382874c5c721d143760aa90dc8ddb054c376440787da101a206c3ed08191ca6280872886a3054c1a840d78a06035a0b1c14f02c5060e0a88182830b05440c241f582a607d22eec5c50bb906060a8818082ff05440bf417d82a205f228fc4fd0a3d146e27e851a88cf0fc4233440987da1022205c3ed081512ae2e384aa88470fbc21141fd82a607f20fbc15303ed07ee0a981fa83f3054c0fc44ad8b8e12b2254c5c7095112be2e384ae8963171c25847c78b921f1a3dfc5c90f7d1f0e2e487c2852f055414b429982aa0a6214ac15505290a460aa82908527055414950bb82aa42ea3e0c5c90f811f162e487c4a4d70ebc935521b8eb2486a8cac151232944960a99124a1bf15a486f50cf8b96433a953c03d090d4a9600480a6827b172c09e52a38832154a950c12b0afe123294fc039226601ba94ec8a30ed5470e3ae91c2a537171c20b8552a5330ae41608f70a52f208c3f35295875e03cc17a484d917621e4426529390c622ea916c5c524594a4630b8682a51f05ac7df45d38b7a174a946d1b107a54a2e41483d0908722a4421525b8b821e3c92d48bf9182170445f87aea5131e3c2e083950e9e1eba8e4d1c90a4e149486b52878abe1e3c1cd91c89143172c1da88a08a1713ec285528580c6365a92cc5c324b121b63a9877c8f9b1fa440d82d2800b001443687cc8d77054c35d50c18b860e84860518d8b924632941c1af1ae94a062e1839d2181488620b922090c721e443147e1906a1f82428c8c110a149fe2e0874924fd45060a99140a4ff1b1c38087b324fb47a4449451989fa146231ec4fd0c7949ee43d883307a9226644d8898a4f31d5432f8778a2431d7c8909218a4ef20a41e9527580c21152939c16b05a549c627290e2901f226c40751b58b8646d245ac76b05e70bcc45a52158b86097404c921507a1432e865926124df475c41551218f2a0ec4087912124d549b61cd90d78b82435a928d2510ed5478e2e091e2a4d7172c079810f027949a622e85a0a4cf1e1c931526586c21e34931c733238121de2af8876a47716f42d4878724750bce45b88a485e30bc42a882f2a4c31e3439991f8886710cc3b350d7a1ae04b292fc4fb0e62143292ec361079d46361d8918ca4b71d241c191e2a4b304b492bd1b307a5495624f80aaa4a746c41e852518cba2292927c749239947062de855f0b524702897c4fd225d0b461688819865e2064411c8b71045493627d83f50a11205e4608816914747a4451524b8eb21d743015249a3e60f4a896c4fd2259491e2c091e4a48b171427785690bb920ce41a883290ef431443b88791156490e39a876aa3e321dc1b091f0a48309741e9523f918e215e44d8856a47b1ccc3b550c78e960c0c863523b8f5e47ac2e95121a2420d5291cc5610c961db28fec5c1074647f22e7c55d09aa173a91bc5010b4148d63198682a467140c27e80e0886714bc21952318eae1df2917c78723c948b62d984ed0bb9481e2ae84d70ba11f964148831118221e43f28877240e04b23f7c8350fdd)) (q (ReplayFast.packedGroup 6 0x1cd418a830f05fa0f843a0813f285221dc84c874b06ca28b2a14ca3f14a64cd44ed4bd587b62f047659431061e0bf45ea8876a18f03ac9d58a2897ab1d1c98a940097830f6c5e0481fa512207c8634bc1862a1d040a28ecb281e50c418782fd07c22a6439985a90ba64264439836510d61dac3a3874b17aa1f043ca8bc09d970c547658a96a3db1d3c91d51dd86ca4772765d431062a0c3ca1483730e8228f4555873707b604fc4ec91ed155a1e549f487c10eb20a54009801913b23b2c513543f8e6e22a296ac5a525a950a618a830f147a04fca14543d85122bbaa18c145062a50c454f410ba7120fda06bc10b01ad206607f83650f1a2062a1dc76b05e61e9aa18c145062a0c3c5498a390e6a04fc4ea9335149a0dcc3a083db28622a8c3ca93e90f821d6414a8013003227545118ecb814a0e747655439947e0a245295437893e13d2a1ac4b72867116c24754318742429299ad335103a4cfa076c0f101d92066144839310324cd2928c73124a150be3c687a2a4a34944284533581d64cd2a16c10508ce1682a15c1050521414e144839306ca414a40ed1bb103950a652889d915560a2407f83930b5a1cdc3c68365065e208445987a4a7df1ccc3c683652381474e2d48dfc9fb3474c2864fd18f261f1a7adce3d04123f627a4c7f50fa93d0e88582269c331d2c3a48bde9bfb1ccc9f74df59bea3d0c6fe8fd1042638627a1c201041e083470f4dfd840e08247184df59bea3d6c6fb820b1e8537d66fe8df504223d226fec205040637f2a13c201041e38a2a12c0cf01ed508e8168e3d04163f62899c0072265508601f941f8c4244f2a0ed41d07460e6456b541d958e0e6c5b1541ba8360e541d08ac8a8370e741c8839f15e55066004801901c1503e2af940ea82f010420754158ae6174aa09d1eb0ba1504607589d8a81f156c54946318c6218bc2a953f589ba121a915d3f5281e48ac82c540f854e0aac7c253f59f364fd484c5095a11e127c84a48bf917e1742a06c5cb0b920efaa05c5d310e621ac91e540981a20382949d293235d3b2e04c8ecaa80f1ccc94ec787253a1eba5eac7490e962f52a02d20f0ba1500e3b591b70ba150063a4874b14814ffe3a4874b17b54ff63ca93e90f824fee39290baa7f31c8485d53f78aea15cc86b53f58546419a9f9c1f10c05207e40f88caa18f0e5486353f18e6a1ccc54c53ef916a49829f6c41709ca11529f5c4db0ba94fa60849394a7974f2c22653e781323b329f2c3110eae472a45fc8bf10dd4f8e398876aa7c315b433b844ca7bf475c3f353dd801201b2918c31124614f6e36387b2a7b309843638700a7af020c01153d5874a0f9a8b3c69722cd4f4e2c485dca7a31e3c1cc87aea79f43149e6d24710dd4f2e01e840ea7930fc42d053c7a18a470443888730cba21ac28682b10ed54f16187827b07cd4f0e03180c8a7830fcc24353a987464ea29dfc5a50ba14ef636f84a8a7771b7c3e253b984c2026406453b78e6e47e29dac62d24394ece2a8813ca7630c449d7c7c10f8a21b43c087930f2218b43098602a75b0e6498853ab873a4ea604c8130a74f48743df52ad872603fc43780ad25594e96350808903f14e8e39992d8a74303fc9cfc397025d206e40e881b2376231646290c0a73b03fc1cd878f23914e6e3a4876aa73318649cbc6910c0547e63c691f8a72b1e541a953938cfa1e029c8c09b02554e3e2dd85a0a71b0eac90e87c0a717067c8125389907e1fe29c3c6790ef54e1637186e10c054e0e30d840aa7030aa472353798f7e1f0435e837b26f212429bfc4230aa54b0607592c0a6fb22cc3ce52d381364b9a239c5ab08e64b4c284537b8f1a160a9bcc85b0fde04ba9bbc04d01514d069a0812aa6eb02b409750cd8c2643349b9c5f30e7d4dc630f8406915722ac9b7d20f0ba54db638f873ea6d71e543e3536986061daa9b3c41709514d962be8476a6574cac238536391764d8690785d4a6bf1b7c3df535d813604ba9adc4132531142e2d2855709920fd428552d5a5aa14329acc61b08194d5e02b8184a6ab018c3288432a6a71d4c3c05351a3f617429a7c7530f7d1ca61468728a69b1d3c963534b8ce6180a9a4c45d09614d1e311840ea68b1e142d0534390ae21d29a0c53109194cfe1c980ff25594cf6362933b8922123c298857f02554ce620b84f4a66f47a442887870d8a1eb42978490a66b0e4c863531f88224c7a432c0050c862192999c72721754cc6949879ca6074c0c463532f891648fc3d6532d88ee4cae2be879ca65303cc3af83b505e94c9e0bb87610c7d4c963ab8780a64700f403653218ebe0ed43e3531f80c2114a98ec67d0ce6102a960c0ff25814c6e026806ca633026c460531787664c563ca87c0a59f04243ca92cea627215c3f553118d8e1ec2987c7870f594c36299876aa61715343c053098afa1eb2983c5810f5d491e05691e92183491c86051038ac6440a982c6030db3118c36c84a8a607215c24753018f0e4bfe3a487aca5fb0d342d052fb81320e8c09890d50f5d4be6087813ca5ef00e403652f58f2a1682979c0830d7521563f4885511814b7e1d092df23c94bc63c792ef8e921eba976c699094a119a96bc3f525ad4bae2308486a5d31d2491d52e788261232972c03d08114b8e398874121654b8630c86b288bf117c2d050d381ea434a96fc8c925bb) (q (ReplayFast.packedGroup 6 0x54be111952eaa5b0f94a9654998b665262876c46521d9520e01d9482ab07020c0fa52eb8b764baaac0c56b10d922462e4889082b305240ac557f842e2202abec7250bf217cc37487270f8d54fe2b1953eaaf71e3c1c192eeaaf313bc37455778f0e0e3c8e455758fda04baa23c4af095a107ca2345cf8b9e135443a957391321c0aab8c75d0eb248748ff87c2a2df13f48b7556f89fa16e4ab6c5a125db021497648b58e9222d48d7555b87da17fc2f685b92ab5531e22d94c6aad70d84a17556986fe0df449d55678e6a1ccc4d34fd98e6e3f62ab2c56728b9558e1b9810907524e52ab0c8c32abf475c3ce555d8ac616c4908555b8e7e4842aacc79b0b41555e3989330aaab16a4a2d887123ae4982aa4d47d1e4e0a7477854a58dce12c2a50c1c502c535ee484864b11e535ae36486c512a904d62d3813490f352844d5419f9ad6552443c8f3f033e35eaa51d4a52945554e1cd95518f5e553e299812caa9b09ec33c81de868f0d1c2d0535d87364d72aa5c3f107de4ef2aa4cd6b1b2a3d7c0c68fa8a7c30fb41f793e0a0d3159c82ac5b90a3541362b3851a9f0303cc17c4f77842e1ad27b5cf6b1f023ddc15190689f030a7414d8f809ed73dac82682af20a9551e4ba83f512ed55164cd898f07ea26a2aa1d4c30d621a4c3df53318b5a4cc4286554189a61bfaa9fc5b10a3554f628b840ca697199c9a553af8ad61d4c9d747a784d21bfa3cfc79f0ae61e9a95dc55f257554ee61484cd184125464a889530c0554e604e8b0e906b05540a983568297052c41a553797aa1952a9ad27b218954ce67a8209199554c6319817eaa5f1a5c19a81f6aa5b1714a95c5cb028d54a66818ccb040a33d2a93d18302d9549630b81cd0076058a0c1c1c10305548e433888295cf0e0c57342858e260a12a5ac45b0f0e52d2a80d50115fd54861cd8bbe830718cc0288182aa3f172ca7c951f07460e64572551f8b92172c57f839717dd54763628ba4990b1b2c642551b8c7205faa89c05702f953e6a7c9512aa330e8c5f7551781362e02a8ac38f07422d92a89c5c90b96544c5bd838f1591544e2e485cb07020e0c56a551180a205f2a87c63303014b063a792c0aa1b16a49ce550b871e0e241c18ad6aa1316949ce550787420e5457255058b92172c5b68acb07362e32a81c04929cd54061c98beea9ff06eca7ec0510c720602a7dc5c90b960eeaa7cc5c90b960e341c5837f15e553de0248172a9eb171c2e486eaa9e71fc43fd816e999b171c2e580c3199953c634781eaa9df1bd43138656a9db012c12494e6a9d708fca7354e980a2008a599cb2716660e6c55854e78c5605c2a72c6f12985538e3538602a9c344648a19196a9bf020c3764ccd815633329dfc557277d53764348800a9b7171c2e494d98de21baaa6bc63922b14a861cb80ff25410b3e15882b51f050b361678533059953562b6806ea9a700a46a154d18c3a086c35c54cf8d2e085c8c54ecb8c4e182c76594cca43f1a4431c8707243d53360178d42a99744e4205803d03c13c76a658f1d05763d9aa65c2a505463baa950c09b098a4a8409754c98d961ec2a63c413097a1232a62c2b5053e3d5aa61c6910d6153067998f95056a41daa5fc6dd083a12a2876c0a121d952f630886190ef152ee2ae84bd0ba1516e2ae945aa97315742eb53ad8f1e4eb2a5bc5bb024552d626186c529661eb4292852f0ba24d0c24554b3918e232442b920f0916148c2e854b1807a1854222840aa95f1a5c30e821b0d6952b61818a38a90b226443a4d77884a19fa6b5cd77034206540d68d6a9aef52140d3818f1aed52aea5594ad205d5216a428d6ca95b3d941098e3ea95752ac7c2820f1cc552ae10682111c1152a621283f6a94f529c7aa8e2b04263fe2a53d4a70416081c70454a7a92e3e12a52d4a51efa082472d54a58416081c70054a39fe2388c1098f4c826b157c2679402810304d404080a4a94326b43258986a93f00cc01b802f1bd152761948ffca573155c95c549b8fc221eaa4cc4df0bb9525e73182091ff152567be8e5b041e40aaa49c8770639524605980c126a204aaa47c2051c81523680d902505420a7c14e90491e3650847b2548b829e054c7aa548985563cdaa43c69d03ed52160cd8f38a90707140af543da87a2b7aa40c303142951fe30e90bea8fb51f4a3f8f6d05723ba2a3fc2b7056a3c82a3ed04f1e3a0b047b35479a8f237e41008e2ca8f74bb42d05479841208147ab4f459c363f341078f4482c318740b053578c724d5aa3bca5128eb1ccc529547389a2136c53f5471891e51be2b885d0a8db1f0c3e2875d243951ae2d385d0a8d3169c26785d0a8cf028c0508022a8cb00fc28f5463807e010c28d54618bea17ec374545f8bd21ba2a2ec5b924214fde075874b0abe0e849fb93cda79a174aa2dc5a90ba115de3f588570fd2170c04d84130fc615dc24654598afa122aa2bc72128ab186439f545385261c9c39287c0a8a31cfc30f851aa89f162c2c6835491471e1c3b588a30f59513631d8184a897098481a5449a19e512409e810d0b3a107c25554498a9e03c4255944788ca008a31ec5650c79511634a8466a887123442b8534a6670d54999834ea883492c3e254318f3a02449b25429a08602f473951c58f2a4712765c65717ab21a43fc4bc18c16350c8c1817090ef2f54a188bc11d96) (ReplayFast.packedGroup 6 0x21cc05691d710d6210c93092d728624d544ff89e506ee09e418795f72bf61d24af452d7a5ae56f61b985b90212048a9e3c55f0b4e13442e8886f10e202b48eb9261148a463453b87492b7a286a96bd2d714ea576c54c52d78abe169c2e9886f10e202b48eb926125ae46349e384c92bb62a6c3a495bd14414f1e53b93c714d94b5e52592d7148957ce51895f3147d576e2af85a72bb557ce2af85a70992174443891d710de02b4234873323f24b5c5168a3706e60424a00c4fd0b7257cca0041298252271c4ed92cb13ba157c3b18733278e274c89791ab0802169caf384d113921744af5d0eb23f14b2e2af85a707561d7c8c687c513b6272436f873323f24b2c4e854058dde1c62965c8bb096e5012761c7331d8647e2094c5a70ec64b2c094912f23560fb420095e72bfe57aab01c7490abe169c2e9939d10de134405695e8ac0321bc05695c6abd71d8c529873f115e57ac55755ff8e561d8c39f95eb0abe174c437887123d2475cafd939d259257f61d18a16abf747e452a55eb8eb618042f9938cabcf0dcc08483a52b9504a696581292ba2169c2af85d310de02b426895e70e924e74af455e795321d8c39a8741155e294c1d590a52bc70e5c51455d18abe169c8c68aaf09a24f163a485d110de02b4ade8a28825304a41ad837306ee1ccc2af85a70ba64704438857d0f1a21244ff84d12bc904a63b1874102521ccc2af85a70ba621c48eb926114964f1c26895eb28620eac4ff93c504f2279450b8259209104a63b18741074a4634399855f0b4e174c43891d725b2169c2af85d310e621ac43891d70cba21bc42880ad0e662a6c268925f2ba214c4299876b056242043d0908f025215f4272848d1521574639995d10562490c29793191522139485955d18f42423c2c084e50256026c54852cb8abe169c23485d310e2475cae8912f235610049658373147e498451652cb8b7213f42af85d310e2475c43791e9147e1d8c930873f26da28b439081092be60d4c9658a40aba31d8ca498a372ba228faa00ca412802578aae8c4d10b4e157c2e988712bda5744af389fd145a0ea41bb95f984f20f9aafbc3ab07cd57c63c695f0abeb1a9430155f38b920ea43ca90e1212a168436b86df08cd571e52a95c7072e28aaaf8c3670f4557be9e889c4abdb1cc4a1855c794aa571c51555eb94aa574455755e9ab7a285aaf3ca41147e4f1e39893c6abcb024423b55e3ab7a2852af0c3a907cd577e3c784d1117d128625095dd827e2982aedc73521dd4ce6229933908a14f1e3c387490abe169c9e355d58f0e22faae7c86b28f512862508a60ab7f186ca0b547b8e964da28b7d1d70b5e1cc43ce50ef89920fd487785d0894312844eb51478c421cfa250c4a115393f46a618fd10d61128655384a12b9d3b0e459839b23d24b22250c55f0b5e174c437887123d219748eb95d51d86036492f8a950e66498452784a115524b241d18a2489430e9408480df0b7213f4482890308d217243af8795212a4dac2d0947b21a61a6423384a1092e45bc2a98a2514e2144c26480991db142562e4879522220d52761c5af0abe174c43780ad08d251cc7618aa90e9256fa761c5af0abe174c43891d724c2293c1d2875f26d61af4aea810908d251cc51291470b5e157c2e9886f10a20264a198a8b0e6621cc43588710cba02b43b18741152a497caec8581025614cc3b582b1212a3b0aaecc5af0abe174caebc8710e66557aaeac35b2b45574e2d79260aba316bc2af85d30e6221c48eb85af23f1573e55395c10b5e157c2e9887310d628ec3a5923cab9b01440c25431a3ae21242d79430ab974db439f828d06a5572689c851eab8f03fcae2c099025d570e0f28330ab830c0c51d55bf944a56f61d18099117e56ee2c0812eab730dac39995a305e70bcc3b455b786ba496aac3c25f04ce27ea5e2c38707022f12a85d50b2b0e2bca946c0ff06c24852406c36b079e46d441585810fa3475c3b6c36b0e661e82126c38d251a4b22032c09909a6097c1c595ab07a6149c29980eb01d220a4416882f015a203443587df025e1db491c80c7019203f432686430122023c03287d10ff6200ca7b824f049a1b040f655b5a4de1e7aad9c6c92b621f3caa055b18d9250caad7d26f07a156b600380090149476e2b484e323b556ae04c838b24ae04c2ad4c45b013604ac989848cab4f49bc1ea53658ae64d92ad2c0dd01be008aad1c7330f3d568605691e9025e1604977559f8cc619bc90e559d8e661cd461e559b87de13fc2a9542d8032140ca1655999c7a141c6f0559782aa054417b502d8a86140414b82f6a05340a481685071e21561e1c09586ab2b11542278615081d564e803906106524242921c55b248556464618823065d1da63b485250edd563e3a485af0e660dac8e6558d8f6648fca19537b81fe4deaaabc55b2aad56261c183612b11562e3a4838f23994cbe362932eab131d242d587312399561e1be838315c555361f9955c91471d24451542f8b5e50ba96bc55d25ad4bb62c492eca5bf03ac96f48b78e6e22da90ac38b2429547e18a954c9eef1a5c7bb4ccd816e3332a83c3892a0d54561d19514aa0b547ca8254d1807201aa911c74f24454ae62d292b8a83b1a5ca6842cf85720b3aa0dd40f152d4eae07593aa882b50743d4941a87d70fac20a553d8c3e54f2ac2c78723cd)))) (q (q (ReplayFast.packedGroup 6 0x591e04c812a825304a4550564581a20a5a93fc64b24fd590ea1091392ab959060be817f00b618eab1fc563244e4b14a9f563d8302016c17a563b887e467c205563985463deab1bc08903f9583e0a78153044d58261518f78a2970e8c1d08b6688f30554145914a88eb11d42b884789d871d247615573854a414280ed01d054a403a93fc26124fd555eab988b882531ccc094525fac5e186c2d087990d6104a60a28128a25f156c92f4129ac1244bc06c87630252555c3c68787149a583ca499635a31a2a8ab07d60f2c2a41f2b0cc0d105e904a689781292c12583c08d86f10b5e11a435b827510ee5862b19c1090f2a0d52aabd557152558260a29608ac5f186c34a86b0ac1344bc06e80df02521bc42d784690ec65824b17831d023658cc1d29635214a0f94824916124560b5c7e5823120923e6c0c48b2cac6b1bc43b19610ac671bc43b196110de257ec14b9161245558be06e8763061e58bc5268373021258cc1bd83a926622a8ab19d3332c221adcafd821b052a48aab17c30f103228e2b04c1290de216bc23487632c5e52b4b0a86b706ee5822b18c6f12c21582613a960907cd58beb08907c8867158432584cb086558b601b860f07f220f43fb836f02b158ae34b86b0ac5317c435856278d2e07f2b12c03f01c1588e29e853f05e9588638f879a82530f040928128ac3f17a42fc873eac37026c2465611abf65152b02c04d00d54cc63c39604a25f0514897933108d21d8cb08961b10ee0f841ed87332bf61adc85290991e6e0c7415d82a51f36419c10d861d22360b6c0919543289e22aab0dd611266211a4aed961aac3b088435b561b8e6641f479b82b1213158661f3873320fa52b4b04c3a52c11585e83582bb1ef1585618589f0ac270bc417c80ef052d58463b1912f0e81583e3b1874085d30bac1748552ac1b0984511560b8ebe1f12b04c37b2c120eac526878d0f3a22cc056933f14714df63c688af26f95826b0488b30f3a1e343c38c10ac1347a49648aa2abd3409483d86f520f144beaf4933108d244bab03c5390b4144be2dc84fd0ec657ecafe86b10e7e1a54349912d225e147c29c91390b42446c91556038e42451aafec6190c36147aafdc5eb0bf21ac2af7c6bd2a8157a699884692bb70ddc35b537b86ca2932998c3c1024a1bc4094c145025122be2e1937a82531284094813313aa22bc4ed52cb88b612dc36594b30f6522be9659331058e157c45789dd06061004ae8c39f13894cc62af85a713921d2c1818dfca597157c2d389c7259646344ee878709a2575c2e852cb93924b2c4ee87490b4e498445991e92bdd04ce09481332662581cae882c7115e57669fb8aaeaba304ccaf49330a8034cd452953fd896e51aa998d331026522be1b983a927f9210e30e913c826704a42508133108628fc2af85a701b211a44578373021213442e992bb10de28dc0569400915f4fbc5164843894204a409988af2ba2128442187872bb14d562e99319aabe21c2421d18d0abe169c06c935505fa0c3c4fc873309a2174c95d886f10e62a6c056885110d6210c27e80df26314d568c6855f0b4e13442e988710e6650c4aed8a12a6334d543b5876914ee1d1c299852f0c82159498c8a9125364fb407a806aabb709e41d2837307cd22be457855f2bb6580c55748af915e0bf418795fb28171d242af85a7281557ee2af85a70ba621c48eb960904f21ccc93095fb13ca0eac3af87c50dbe285c05590f504b23aba457c55f0b4e582cb068749247622bcafe560d8abe169c2e9887123ae582413c95f70e6657eab05c55f0b4e0ddcb04936f1175582639992612be627fa68ec1ef06a904ce2e184a114725824551918d07561d7c52687c50f822a8407f8a230d7a1b7c3c285af072e2a2468e845b013e21043f38853026614c42495609954216bc3c3873314460e8cb02d56125dd57ce1b7879ea80f18848af48ab91560e6c1d18b72915722ac60844018e92501a094c12908022752adec391159d1006200812926631284ade9330abcf16e4ae4d12f2b9156f6af38aa32b7a2a82af3c3a92bfe1b7c51180ab073a43d476655bd81d61d2c462c78725f6288a3f4c7e91189514620f84b0a663293440c8aa0880304a420089d4a10316e42d04401825228e42008aa09d87026445344018b5e170c250840115460eac3af918d0f8a1f0452686df0f0a288c07f926115120e5c459845b1a3a160a200c7330b5e1d8c3c38ec3149a0dcc1d284012bce56f43a08a9321020ac49985081a8a24202200c7630ac2503c2008a6eabcf1d24a0394518746288a9b4c5b9235751448964401a25e46ac20095e691570e5c5d941298b4e157c094874b26d20c0c45589cd09921744439886b0ed61ccc4ed48ab8abe169c455876b24861cacb0253698252157c2d384d10ba257cc3999368ac0f157c2d387330ba64da6439886b0e96157c9b45605a25e274aaffc3a921c157ce2af85a709a2174443780ad218d57a62af85a70ba621bc05693ab267e285a96bd3ab145504a6250812925ae271c4ed855f0b4e273426485d110e2475c96593a313b94f1615d8f94a5af128409495f325ae29d49e285a70abe13242e8886f015a580c2af95c72bb70eac3af8a530f8a28a436f93c7a5422a3a9e2c5a7099246342af93c5155d4b5e25081290e6657cc2af85a7278e13242e8886f10e2) (ReplayFast.packedGroup 6 0x3225b1c38b16c55a5eb4b8870adab20cc1e856d384e20f42b68c0ff26b95b3e1b696cd84ca0f42b65d28d14495b2635e936aad8f09c404d83812ae95b169468a1c8fdb015c052412d8fda04b2b42d6850dbe139c2c4858b095215343df535b896a4d6ab61c52915155b0688383d0a68b11849a256bf8abe500ab5ec5ad225d4bde89992f6ad770d7460756b98a8216823d0c3610f1a56bc3d056b784be0f42b5ac271013655d2b59c1090b415ac630c936cad5f15f42b8876ca80716a42e953758b524c362af9402a36b4dd441447cf8e021f3c248480d86d61ccc18483cf105a21ac986880d0aea46d2986c52726195ab61c0838b16f14d9604893652c691dbe293876ea8770c2ca1d56ab8826563aa90c3a12a415aa61fa96a6a887116ca2155a386d6568ab53c55b0b561422b52d31f0b415a8e5d686df17412d861328b60ad4338fc6cb80b11d5d5a7e3b092a2ad3b09c45d6558f8136116cac7568d8eb6154ab43c25d04d62cb2ad0c09907465682b3dc37502454dae3af83b126d559de30d8406ac6b16bc1b687a2ab6f416c79782a91f11323e3998735191d14ae04c852aa4af14cc098452b8136287a219c45b0136510a094c4e72205019609480652c69031618495b680cb0314219852b154e0c2403282712b5603fc1c09257025d01960328a28ab6b15a4b3d55ab813228a2ac5c5750ae604bc86a92ee8a57031421985b50ec60c24ac58a532b560494b428a8f231a02ac04d852aab5710cc0628309155e28a41c7825d01320f4cad08828ab1f04c49899442ab1703fc1ae954da42a28a2a1dc64d0ed14df63a58a2c999f0e3c6675331a40249bc1e74433818a0c240628433220e5a1a98fc795212a4b4e1aa92758d42119a8dcc25d018d10ce2da9245086545be0558ec0a1cb097450b489788ae168244ac25d060a03acad54847871e4b2222cca5506ea284a219c5af018a04943b1843308b229ac04d8529148a0c24399836b2b1629dc8c6968c8a570c6c75d45298136116c2d785c301fe0e043c6812f0a521f9c29588408fbb0c6c836476f90d64c3222cc733099a15842d7830906d656d4a1d838b0a6614bcb3b8a1e886703142da84330ede29c4b42845914ed1dbe13883092d0d10ce06287dd0e6609c4266864b0e06225c435889d108e22548eb8849112602b42b085af0f3e1e74219876f0b024d9405883c3025d1f763ee873306120dacada838b14491f7639987dc849b097412647dd8b6a5a142d787dd06120dacada8ccf871628aa3eec38f266113ee1b5879e88b30e3cac740c5999e2984b4f85b514ca333c530969d237229740628a010ad2134c2d7841709c61164521810906ea286404c826109f61974b49912e89f71f7444a80c924ea1c0a22cc73109f616bc8b7937d112a116435e95ed2a810316398855b0ad2134c04882692a9a4b4c42987dd112a19043d386bd08b2439452d809b08e6123406283f3263d46e66678a6123725a7e52d809b2b6628628dcd69d09c6440a872d0e523b602548dc445988b2116c52d84e326cd5a765328ccf14c2295c325856109a616bc3998a19013209843818893112a225c05691d710d61e743b385810a6604aaaf6c26114314b4e26982692a9a22543814ccfa5a6333aa21c4bb09194b4e2da9244999f333c5324ec3899a116c9694ccf94ae13342b08ec3148616d42e1812514320264af68a672d0a463452d80ab145e116c2098ccf0e9603aca2155ed8b5e0e8c3999330aa9b212404894312bda11d4395954d14b93b0e2da92451d85482604c8a189d8716d452b84cd0f1a03fc2d785c3024a286404c8ec314ce5a1452d80ab08b6104c6679208ad370b642a952278ac6489ab4cc52f253145e61f79178ad2f475c3cf569584ce0da41ea532d9092475c996569381b2048a427c7e1109d56ce26982612b655a461ce8b8ca4eb190493a568f821216d409153cb89c6105c2b493cb23b55a3618d80ab1d755a2e1388bb6ad131f7c064568786d6569a452c7d11149569ead395a2ad0b1b7c2739683963e1772294c5c30a515a068ff87beab531d7c3df452988b6026c25d95a9025614a442087e6acff0e5c5c6567d8b6a59ee27185dcacf30fcc395955cacef026c22d85af2b5212342c0955f10a52fbe3c3878d17dd444688888b0abe31d2c182876a90cb191c432426d8b5e57c212bc257175a09b4596425784ae097c5a956678b16599aadad5b5079d59d639887a0ace720ac2c09224acdf0e3cb37566d8eba1f1ab31c59d024558d6b1a8a3901d604a452f8387295a59b45505635acc604a452f8aa10b5e1ccc1b5958b2c6959c612e95aaacdf0e2c5d9566d8b5e2032b35c851092556c625c809f2b6159a637696372ccb041c2d056638252598c0949664accf167c0915665acca0e2c1c08b72accb59945f35663954216bcb315665872e2e12b31d66314bd4dce2f39372acc7432c5264f1d9e3a3dc482582a91e49598639987351929597e0c2841d0c7212c2b2ec63903bd58a62f39628aab317fc2fd83f12ab1596e2f685f50cfd45ae0eb916b03c152962fa83ef0bf60fc4a52565987ea2fc28b7c78d22dd595e10b86b6acab01340524d0799d2336c1548d06aca7018c4f74129828a04a2b28c43f087a07849a3c043268d593e2048407227200f430a81e0ac9b1c1c3df564b87ea292ab24c03f22bd)) (q (ReplayFast.packedGroup 6 0x431c54755e192164d5454755d7921e4d5454855cf81b251daad8c4c5183d2df604c8b7cab5718dc3744bed86c62fb2ad0c5a9235d562e22e84acaa97136c2eb55098e6a51eaa48c5cd028d51de084967aa8eb1e34a38c5a9280650ee87587a2a8030e0440653f78e661cd45e9538d8b4a14225b1c38116c54df622e96b9096148f61af96cca25f039446ec5cd024a051a3b5c309247904ce132836d07a903962e6812507820394378813311ba1dac9c68a8291cb026450e48a7942e5424510476b91ba1dac3a4855f11ca0e6c453923b2b5523962af876314a616a4a01878728ee4c623b5c0e511ba4df49fb876b15324314472886e8ed723743a4855f0b52500c3c3923b10e221cc1d1865d10d61ccc8e0876b056244bc51053f786e60e94b7b81090b761d242af93f70746568491d886f121a175c9aa84c5151d4fde514938d8abe16a4a0187872bad4df69fb87490abe28fc91d83a3142923a633d844c91bb17341e0812501ca1bc4099855f11ba2a14541940310de02b4474918d148e4e7c50e535589fa171c22e84e1297e5c8246ec55f11ba2abca01886f0b764df40848373271a13f49e387330b52157c9aa53c78f0a4eec54892698b8e49a29ddc4c501364d0642880ad0b0215f49a0538d955e157ca0188710cba16ec54d96932d794df62af960128054b5e202851a91bb237496b810906e60ea49f491c50eb24cf685d94b6a5af157c96b85a9280621c443991d710d64984b72937ca5af500451f48dd81ca04943b1938d0abe46343af83ab0f8a1f0436d878511ba1ccc8e0836f06ca239c47589ff0d5e487246ed18d14a64f1c46e499d84f2578246ec3ab0ebe1f1435e93bb133a026ca3840e58abe039446e8aa9144a02641d195a110de562c2e950c788ba1374aa548dd81ca157c26d85d710e221cc8eb886b11ba16a4863873328f64b6452050c78b52157c26d85d710e621ac43891d727461ccc8fc943b14aa27e41b983a5061e0f9c13a95f31425237626d855f0bae21bc46e88e5ab4228a2470c09b267923760728aae8dab18f48a9851882574b5c52040e58b9a04ac08483730f2a0ea41aa80e511ca1b52447c65707ee1e2e41c888481cb157c447940310e621ac43891d710de02b42d4812b0782173439990c7231a51ec51988e111ba5ba43ce808f011a16043c5878901ca591c50a50c782561e541d4810906e60d54472c5bb11c923a651993ab143923962e487c30f82150c3ae926921fd223e095855f154e136c2eb886f015a46348638a3e90cb026c99d47678abe500cae788728257157cb93812b28e6175c43780ad273e28a42af94732e611b561e081252e6904aead884892e4e1ea42e6972b14a6157c26d85d710ea2264439886b10e2475c43780ad148e169c47488e507821734a3a96e90f3a023404785810f161e24072812b2922026438195410c86191c43f888f0da9039629980e901ca21943b3573381322de2b95c3c1024a5caaad8d7270782173409295b12e665cd60998a7eae6703fc2af9733151e567c54155b18782173409295b12e5704cc5fc55b18abe136c2eb886f10a2285c52395b114915c9e2af972b09b6175c4378871015a475cb93939f2e5228a2b99c55f09b65cc62eb887123ae5ca2b93c55f09b6175c43a889910de21440568a53142e16a4130972d14925c9c2e78a44ae4f5c9cb97c6bd0dfd5cb604c86c926754a9e9538122ae57293c2af8a25154e4e7c8fd9402ae5316a4930539f81fe4e7ab93c45d09ba4d9ab92c45d0dc648daa37c7352d5112363f580ad10ae21bca37848cae47171ca5f9236ab3f13142d385d110de02b4428959eae431aa444b52378c06115c91b571f8aea1742af1c75f07561f12acfc45b01364d029ddc75f27762e92aa5c5bb07fa121aa38c99f01fe578c097538da77a1534aa5935e933f1fac056885710de51c24cec3ab0ebe1f1436f86db098a267c4ce86a92719552e270859b0dbe12b49de94bf1122552c3e2805907ba029438c801b0d52567c34253bd88ba13849de539f81324e7ab31c45d11213f16b3184869b7f36fc7c8818d1f89173e32585ceae3b1b2c5c3571b883a154a965c5a7259555c6ab887c0ae3313245be57178c36103ab8ac10910690c2e18589e6ae27057c3ff80df0a3d5c461828a38aa7b0104a9e570f82ea017ab86c06514095c2e13383d0ab0f561cb84ca2504a62832b83c831241e52e2b82c7e507a15c0e26a85d6ae03146c9629216adff01945a8536fa6de20c2b25d64b148d5b862af96e0adfb03ac1c38130adc320a441891e9241e5b82b7dc15502a20bea5b1c38716c52f161c78bc4adf3019453456f782aa054c1a756f5807e501aae7c7332b9d10c620984b5086149ce075839d24e55bce30d861924214a06399947a8f9b03ac1ce928102d61f323e7c6c90f9d5bc642d87ef02555bbe30d86b2addb21742844c25984a0e8c5be56eb8be21aca9e0d20f10c6174428484b327810d4634b8350add316a42af81250266133c2e8932d10e1217e964885f2d794a9e2dd859d254e43c2b73c5fd0d651d162098744adcb0c0c516537d8e6649849be876aa32701648c953e38ab64f8a995c5af2655555eaab879eadc703ac51f56e1a82a4bba9acd359090d5a2e12e968aadbf14ec8805259870e03ac92c56dd81362e92b6dc5ad2db31cc490056d784ba) (q (ReplayFast.packedGroup 6 0x4ac6008a4b17a6431260bc7210e85300609590c71802293c5248a53013616a499b95609803136c2628c0097a721bc50b863d874656ea28ec12b080a29540958c1710de47a45278a53240e285a202c405024a17340a3851d10de43146318c870c7a4f945e985270a4a49b454d4bd3a18a500c5e992c11931321e631851d10de5054643939d0b5229d2631c51d10de431420281250b9a051c0958c170c7a292a28ec12b015a147460195c6914f02ac76d451d825614745298a550f0e5d244534c198a764c2a28ec1250b9a051c202812b0ace18f460c8c03190e318c270851d14ee2abc1b284d72121321ea0a8a7698c702b499f8c0310e2475c5488a41155e4eec1b292310b5246f231ec56709d619dc1fe863d08a211342a680530f020c54a684c198256306228ec4fd0b76046c08b851d24d21a8cb104c1994a629543c39749142d305ea0a8a44980703fc8f480ad0f1e554a202d1e5025644bc2028c97180621bc8628a96980702b4601939f273a2eea601cc1718321e1cba48b76880b300c095912f218e1014056886f282a3184631950d17e5101660190c709c2117409285cd028e16ec8978a7309ae321c1f19043285239cc2438dc101661014036804d1db5321e897812b180613f427085c70b76321c2cf95591912037c06e86a30d5a1e6c300872714a24d7404a9447290e564a9aec0ff025e0e6c5564c898b3e52da643c4fd08ba13842dd9269020e121c20286a30d5a07ec42194a3141d300e095912f18061314b9e886f015a294407f935d1559300e6018c892a1a321ab92c5c92e492e8e04d809917455d6e31c91a8a1af03ac86b55bb815a56ecba453cf813613149e785d70aea15c4291812f2626586ab78c5272de156ee04c95baae9f15d42ea56f181365bc4247572d86d60f4296ac55705620acc96a56d584e24fac1b59691adaa21ea201c40326d9491e9239560a97306f4141452d825e04c42c0852ca82b135ca5c53e7860e0f529e7c4c50baa5cfc43753c782120dd4a5b533d81324b7a5b5c38707162daa997c4c52e7d2306a8a969117951236262809b0aba2234209886f091a21444605179aafa42ea095c12b0b9a04948bc8146a45f0a349a551e18cf21e028bcc3a9231a4c543ac933ca1b302b48f487b10f661604aa750c18c421d0a2dec38f105220c42de91e9241e505429648e18f0e0dac17f91e091bb0c4c3bf412b91ba45e4bb4812b11c22abc9e783a522665064092922e91c303642d4943f27ce2a6c43787872e922882095c12b155e2a9c26d90c111c221ba860c5d70baa52e429185250ae615c453a90c7265e2a3a470caa709fa04242dd80ad10a2238454785c708ba16843c29749145104ae8f2856709fa04242dd85a9218224444878aa909b64fac437887110f602b442893c723ae1f84ba38a1302560c44515809904c25cb40648a9100c2171c22e90c70b4229dc3cc879700c627e413a976302ba4364bad574786de1e8a860c5a90f0e4304ba393eb10e2475c2b390d924615d1e2d4974f0baa22342629746ae9f1e1c4378a252e9347a405683a30a5a4ea2860d74927d621bc05691e921815d2651d93cd25be157404d974794e2431c5455745a41e4faaaf0c7550f014f3e54c93cf147d575e39b95f2a7cf4314ba385d4a3cb44bc555912f155a1e1cba2886f23d25d228bcc1252ece5da406c9179283244cc8f28aaf1532155c2d293cd147e0e94917ca29014a0e8c9f351e5824a50fc54d8a21014a0e8c04c8ecd1bb60e943c385a9245e28dc46492df241e02d42ea517986e604242dd91e522f228fc557890d2bc20e8404d84c525be5cfc2b9956190de17528bcc6ad22f14d569d591fb0ba945e61b991e5021216ec09291791222243c50995d726aa0dbc04d80ab1d8947962b383a506221d5c1f387130f0145e63c381090b765d3c2ae91790a3228c447888f325be026c9aa8a6aa2f31e1c2d4856701ba037c395851722f255848f2517991be28c42758677089a4bac8bc574f8b524f3447188df26aa28d4ba78a14aecf44bc5558aad2ed20364bb3943f152d5d9e5558907121204242dd9766aed30dcc08494b6aecf4d54546974f144d5d960689624aec74d2c0f057618cca1e02bafc6190e855d760588e62aeb71e5c3cc934b08ae1d543bf4479851a11e2bacc7870f455d5e6ea80bd1d515d3e1d1974eaeab1cac8d757538a06140414a53c5a78a4242b85c36d2e155d462e487952792121c30d923690db1d4c43687790cf20c5aba7c78729924b744648527241e500a96ed4c91192027c96e53e98f0e1ec2917ca37245e2a6a99ec37307524fa4084933cae9b1074255545188ba514264bc5a90b4a325a86bc74f21ad14762b3851cae9719dc2285361a6c22322ba4ca27155a47f455250c1a18228ec51f920714295d1e26d8a94ae8b5cf426d8aa4ae870e8ca645741802e00741f780a509555cfe42880ad01364afe098812f0a624afab9ec5d50b522aaab4cc4b72d315cee1818a2eae730a6c8305737a0e610b483c573587160e045b851b9813246e2b98c0b11b755caeb33964c977f0e5c5df572787464b22a8bc0992a2d5c86182838707a55ba61c5880cadcb118404555c587165712b5cc35f2d712dd6138825d16e94f2627f93c8ad9b082c7ed56b984a60f42b49c5a90f4559ee13280c69933500c8628c98ac8f) (ReplayFast.packedGroup 6 0x5ece2d984df090d46e604c83a3025d3156ae28c5523714b2e1c692caaf0f45e4a5b53e390d64f8a34dc69b08cd47568fc88b3117602b490791d52b87149ca015297a52e570aaa9c5e70c5a1d0c3bc4b41893e1baa560cb41072e0e645604b4195660e8c5a054dd8c12554a88cc10f0f2a0ecc1aa4ed58c561a3c11f978690fb1fec40191190bc621f26dfced51e7a066c6df4ed582ae069c6df417182e2537432a4ed189823b443878ecf9d9e3b52768cedd1da210b46b0566d9b8a42d421690aa9d9f35742168ece9fff3ffc2168d849f1710b47c5417f82fe546cb3657b1a25e0192bd7c6110d615eb684b8ff9047e3efa9bec5c70b764df2bc9c3612f25493e2d68731249d5bae3c3836d24a64bbab5cd75321761c9c2d0557586fe5ae2968c37b262a2d8a6fec0ff2ae92bc61ae836b15e1311e2808296976b57cc048884d08ed1f3e04e87ce904b311c1308b888edf0984565476d84ba2ed2168c78d0e660dac18482890e960b442ba876d1bfa22cc29392d085a31d2c19782d10ede2092ab3c065188d329639b8c6a9647559c6524b15810a02a2589cb1516461cdc5894b158e661cd458a4b6396c65bac56b837f158d5bae1be83851591551eaa38972a25744ac04956618bce5baaaced59d18961cdc61d4ca5934a1cdc4de4c93acc2329439b8c92af571ccc39a8baaaf532db4565839316c956ae2a986992b555e9e34c849708cd490e3a49242af4b04241a49110a3431a0c34087572341585e8368f8503163efa901c36524051c3638697949e4b42643b2909291373c9444d96169ecf0af47b3504b854e413a7b8cf7105420adc7b44f719ee20aac8254d1d838e44d25c3c02302223472432c4c710c92cbe5c38b2eaf471c2cbca57a1827602aa8c1c02929ee460c6a1548382120d04888421f843e520abcfc039039e5812172c2e52c814c0e365809d26061eb294cc85123d24a6429787acaf3b0c443ab82f4af3743aca3555918512564494455c38f1a0d9cae153118f0e4c42974c55f25d15e662ae936fa6de0f4222fc45f0c055e5e02e8180af2b46fc3c8934ea3a71d2c8e9579384be0dfc1e857038a02154a983c501270916f641485bd0fca47a4292930689ab157426a8703113a483cb815791819e038286cc38f21b24a2abc7d5af18c55e368cf9700af1716c48cf963eaca718443bd50578ea61f127c1c63322b13db6b298a6c85cb0b8c172428584460a12790cf6d20ae5e2c15e82a31e413db6bc68f6d1f060ab47b44f6d854a0afc7b6578d9dd23bb41538ef0af17415c78f82ab1e55415e16082bb0552415abc4c011001201aabc3c171000607aabc2c59f02795e0e36f924b274d5e062b485dcaeff040c09e577d871e18f412e9276aef70b541485779aef20ad41549050aef33ca414e8f22aeef5ddcbbc8ef3054a3dbabbcc2bb05463c8abbbcf851e5a0aa482c57759b6610b484457738ada15ac27c577188c612c25c3c26b04de2e1a4adc013003202a2490c96712b626b44d88819124104d63998134a6eb1ccc9ba576fa3ae50babb6c3b3021e4c54870855125e604f20f3c1e7228605babb5c8bb241e4efabb4d769208a1bcc82157698dee1bd485757678e420a4a0a5c60902960fdc41c87fcaec7073c035574f810607f2ba4c4c527192cbe59782711651582600480a8a76755b49d9506b8d3e07ea827d06b1eda415c157904ea0d758247c1829d20d5582614d9608ae7b172c08193c8ae3f5c7c8f5957aae3f157c2eb56f190a247a424753b187561d7c2b393b0ad3347a442886cb2d321eb2b77c56b2c8f16d42ee563d8d2e1a4c1aa5637895212b420f80a4ac5f1d0c826873ea93f00ec0b24eef8342533201ac04b046605c2016d49f005a377401a8dfe805b00b40188eee9eeb3d647ba81951e753bae77582ad1ef14dfe31d937eac030f0418490c285a71d3c16955eb8d3e07daaddc5a709a21752abbcf3720fa0ad47cd556b89fa14043a153db871a4f6a9a8c4d126a24eaa984c75f0f8d123e248848f0a5e4c22a23d18d0ebe07f434f87bea7771314432886f2e9e4eea3dac131025e14c4299857f0b02124c91f87b4a65f1314997899f10de511aaaac7950f7d554e21683f6aa1b086c4214f27a6c2488a792cf251e4e0af4775550b8712494cac2525d86fa49728e6c27124f64faa7ecc5ad0e6e3f6429291ccaa0b1a5c8c551d38abe474aa7cc2f10be61d6cb1e54d181fe0e04097452d871e14b295cc7372571524e17f83ca8ce319c4332921c8a5b47a4056852ca88f04c409785272e3d219642880ad10c94f0e13593c2a79f4e7c50f499f8fd6267c42b852309214eee2ea85d70ae25bc29c6c5a90ba94cee04d80ad10a25cfc1bd87c50d7a4cea9aec39717112dde1c58b76a66f5cfc43793cea617005400d80a4a5db4d2c3c051178e76159c88b52cfa9260c6a5e2cbc52a1548c62ce92eca3cb155c9c647298eb61ca28dec47f2c5d431ea7c95048d431a84b1b4c9989aa555264bc5c7259d32262d495768aef13042bb4c638b5e55aa5e9d6ef090d147620e84b0880b04ac202851d17a6318c55484db19122a6cb0090c4991314643958aaf0b5257ac2ea4c878b5257aca014c63a73a0e6c60185a90b4a21bc9e7964715312f4e28e812b17a6300653b960128292f4e9ce8c030b5221bca0a8a748a3b1014095851d14aa))))) (q (q (q (ReplayFast.packedGroup 6 0x242447e88cf0e6224ce04d8ee2926316d41f683f109da121a489c8ef1226261c161898b24ca2632489c901122623ec161855d27fa21bc42894c710e2475c49897291ecd24c604e894e922724041618913282a21c48eb89990b522652489c90111f612f42ae88ef0d5a244c16185d710f620ccaba894f2e3e48f44aa83812ad2245a489c8fb097a15741618935126249841bf92a104ba5eec4998912a4c324d4b8f8936932b49844ca4f7980d6113a768c73112ed23a62b1955a91a70fb41f7856909de23a21d6c3b5114203ccbc242c3858623bc47d92bf098a4f8419183ed001e17ec00e85f5002e518403688f3075a234c03181fd0152060446d809d04b235746a98d511aaa13dc11f87171da10eb61d6800f002e518403688fb257e13147bc93e1064617ec00e85f503fa236cb4c809d030a566ab4cc3150ea617fc01083ab3009566e00e8017015217ec2fa951f09ee1ba474c8e91047e3b5a1d6d4611ef24afc3a9853f075a566c3c088fb098a17ec2fa96990cf21ba2b4cc8f3001e005c03685f50bda1a0c469870b00c63702acdc01700420c4409f80f6a8c33de43a985c90ada566ca3083ad8042005caf187c5075a03daa30cf790ea617242b6959b2d3251829c9c56d062a4e4ab4cc56d07da003c1f791cb0cee0c54bf78452a8fb02a409e5361ad32250a877c55721dd3de647d8911064617ec2ff890d0f363de495fd3e112013de626285a9273a233cbb5973d0b7223f2775cf7928fa0a841558eeaa51321bc9fe4f67813a254a420d04f10823d9c7b84841a09e0acc7b845bfa6c24a22290c5a708b613142df80ff01364afcacf8521108152ee0d481971f554f86161814511dd0b0e48682c327c2233c47d836101fe0e0429488f730a65ad448242c3858624029f0c2c3102b050448042c3858623ec467890d0b52205428dd4bb0a36175240ac0ff070221bc056812f013e236a161c8fb121a172c16188e301e66104c25856d11fa23cc25e976a858716a416188fd102a60ac4384815a9764efc28dc8f30966130c9f0890485870fb42b395650b721cac28d80d924020b0c40a88bcb0a715ac9165851816236ca499d849126555a6ab49849876a007400b80f330910b461be82d0b09f1e54c26c5c50b6a04249e458458eae6112c25c5670eae566ac24c0a92efd611e3c388b6aa93172c08793c89ef351f4aa4829f05523de2c22c5c50ad6566aa4fc1cd293d610e1cf91ecb0831d5c2e580f32b3560fe2cb85910aa560f65d9837f182130de1b9834e8da730dc3648b8c8da31b442f186d2982b0e0460a583b8b6617722a4c5490a86047c08b914cabeb1aacafa5839a29a484ac1bc56b0ef160d63108c16b06704ecb2a58318392501ac17c0b31d895dae2d4976b276d60b61108d1cb057475c9db5829820649a2b04c0072c11609e7178dfb04023872c12c9e100c6286ac11d20f27196086a018525258d607e9308a26a917053c0aa8f6f029e3e14194948aaafb55f414a581d9f7e546c84b5721833a3eaab38c25f30155166463885726b5079e31481e6a47359c44fd51098e960c14138923922125c828c7d18f233e01aa97fc413097e1b14a2c92fea043062c81051e18eae0c4c8f0581b8eae19e418987809f670eac3af83111f661f02c0cc75b051a0bd29f3c26b27cd206e0a28a0085a703ac40d82d2a3c315ac8f0528b98064a2a247c4c7091d605e2b3912c891f0e3c247581589721e1cbac86c5253222cac09c3092485123e362848f01361ed2c08c25d13f5603e31394e0b01b0e344fd580ba4a61ec2218c0b1086115de2bb87e30af64e42c04c72b2dd9582e1da960ab00f518ca0f537f8e964dfcb7e41d982a2053c0ec537f81d615da8add15b26fd4e663ab8552a1a343441ac450d8b5a14327d8c7550cbe1e027b9c7550ea24e6279ecf3d203e3ec40c48f729e7b601c7ae81911e79601e0c5819d1f4d4e669cc8718b00b0a5c17a53518b4e4d42a6ec02b29b9600e00b802101ee566ac00c5670f013ece3a9856d0ce21e027d1cfb303423e8a286c5590a194ed63a99057276a1f0240ec5c92a3659042cb934e859b207416657ff80720382204c041081149ce939881d27555ff62729366aff727f407589c2a36b46d41e55713a2aa5c4abfcc6110e0a1acabfbc33305251e2e30484290de60fdc3c58652afeb1a4438492e08d6b1a4438486b4afe7004c14b57f183fe43daa32c5b728c9057e0ff803b02bd5fbe027806aa46b06f491a57ed867a0de2bf5c62902e15fa60e78320a94300eca5057e7807a4e0abf2c5f90c320de43a185b902124532bf1c54d0ef15f863bc87570ea20a52142c3df03a20a12befc5f90e855f7631081ff0ace44f42dc9462afb7587c35c57d983861deabebc61d217e579abeac78b0cb55f4e2fc86b8afa342fca0f87432c5e143ca3157cf884a01b2247c7ef11961fac42b809b0d8a123abe6c56909c64f4c9b352bf90a61f9c95f57cb8ada1d5c1899392af93183c1fc9389a7120562a32c04328c95f1e0768552af8b0e3cb7557c3871e300c1b0928aaf8318f43ed93b8af7f024423a44918826130424852cd8d964b32af2c45b2bc9526ea4d93c2af7b09741e856e1adc20f4abddc3052e0f5c1c1e9525d860a497294ec7310e924a72bdcc75705ed5ede3a99314a5fb043c2d0434b86964bf2bdac753262d) (ReplayFast.packedGroup 6 0x156c928498f813a56ca4c5d6512c9d2616089909492e31514816496dae8200824b0c5ad276d0c2e184830a92bf0e3ca9043fb806e0fea3d6c7ad247e12424aac5e70be61d5433398010e85254e07f939f072e4a5a4a7d49b1119252607f85a906c25c124a3c27124b20f4c2ba974510611ca63cb8728927f3bec1048de0881f16ec2dc840e8217183c085815892770ee409f83be8003000c00095271a85035619d80d5225124de15482ad1f3524ce2db92d6833324dc4998f75032206647af4937926e3e8c0ce81a51f5124de79d8f3903563cfa499c189031e4082497c5e92fbd24b6a448ef2925351cc54e84d314f924763998ca4923737946f782a11bc5245e25d95e49227382c71d82491b9923ee79c8f61049239fa471c425084508d63058207034e42f48c494d2824f0e3498840e5813e0e2c09740af922626c2010c021024e02bc0a280e5120100860938125015e1d8c47d85ff003a17b400b8235004225fc4bc88e90e7a25dc39880a71265008611a89ab024e02bc01089b100ca264c4ca89b305870e3c4064021846a049c0578065135661343ca80af0ec623a40108127015e243448888d704ca5f12010c3750212003c01080e1296e23da11ac0af225e049e4a78901119e04fc46782c311d608d42dc973d0f0a02bc3b1955b0a7e049c2af88fb003a005c26280a90bae5dfc437837b23d24bbc4884235815e157c47d85fb0bfe17d42f682352a921e1448b874911c6246c4d385a5123a254248dc0af0e9255243c2855f11f616a448d8949123b0e3426288be923755243c2891a91c702bc48b85ff0ec617b439e812712ee25fc39888e31285246e05787310b521d242af85d325d2470443983c327c5245e11a80af024e26144d4898b137e55243c280af11f6245c54284c52576470406c836d278e24da48bc5a5137e55243c280af0abe23ec3e893fc91c723ec2fd85f50d961bbc85c48158d960e343d94235824e16ec11a8985133623ec057855f27fa21cc435801d002e262caf884bd12c108d62dd80af0abe23ec11a897512fe4ff43c3936110dd08d6057874911f608d405785a3003a005c25e855f0ba621cc435950911c508d64c892cb1291049e0938551262d049e1d9810f003a005ca3e40af815e205446740af824e02bc4774127828a049a057c2c311d608d4057918d122108d64868787071e049c48480af308a038c47d809b25ba04c43f788cb258e1ec4297958f136a614c4a340af91c60e1c07588fb015e08d44aa89532b0a23248dd809b026108d6161893f309e049a057c0170bea061400e8815015e0e1c1e08909024e15ac2e288fb0bf6027c11a83b703fa3a3c74b823f1d921bbc3a99802846b23ec04f83870782049cc2780170bea061400e8815015e049c47d85fb0dde0ef44968ec91d1e35ac11a823f02d661344dc8ea51d2e24bc13b90fc824f049c4804815824e205247ec9112f6a23aa28dd6f12ac112362ae935b10a24a22093c8fd12120b0c47d851b1256257c09386bd091a4eec48d448d8d7a23ec262848d0ea64c541bd932f123a249ca1993432e91123635e88fb098a4eec48e892712521e1c7bc4127898a17ec2ff85f50bda049c493896d128a26fc4cf8950824f245c093891b128a24a2093c5a9098a24ec4a2899b12aa25c499b839d12c24f944c7855d091a049cacf4971898a26141c59336928b1d4caaa493b898a25c43a9933b10de268248bc95f098a1e1c48b9337271a4b7c4cf838f10de21448fd8ec3128624ec9f28944a3f713144cf8946922f1e1c262891d1ef21b2c48b4f798b4e116ca5992990f5a21bc29285d09ecf1c1c73980b3208524ae2fd85ed0d61146e48488fd121a04fc47d82c311d65ed42d484c50baa21bc28d8975130a1e1c9b0451b91f60b0c47585a92f6a24ac28d4edf8ada114a4cfc09f0d960e8c4cf87b49af7169ca5a4c99a3f64e324dac6cb1369257e04d895e91fb242447d84c5135626544888c9911fa4efc43891d7121a265448888fd001e00840708737278e56841b788d6993316ec1f685672422243439585a90f0e4c642ea49b58d8a252a4d5c2c311d52686ba4896c933316dc826451b921a146c471891110de47a4ac249958f2a17241f884ff02124e3a496c6cb073e3b22495c01d002e12f6054926a858712f416149138e62268225ec4bd028a240489789128ca324ac3258651125924ae4c4864d1255262e4d48731137d244e48988ce930f3fc47eb820d1e99257e04e8916922704fc25ec4bd11de23ec489890501fe0e04b5a83611219244e489894f8282233a489c913120124d618283d292272434161926511dd12f649a88fb11de0b0c48984bd0206172c2af84c50bae5c7c43891d730920c8c27f89bf2ab216a4b6c85b9135124d6a4884bd926a12f2489c4bd122624d6469890092270b0c47788fb122649944af4913898a157c2eb887b1066497448648d387da003c1f780170ad2234c2778f7885870b0c48444c38d8a602a25ec8ef122624d416188fb098626244da89ab136e12f43c685a928b61f463e8887089870b0c47d894f135a262c4de84c328b61e341b085a92875253e48088f31932243249ac9130282005c16188fb003a029c47485ff0bda1cf4b2d890d1212233c48288fd013635ec3988ede92270b0c47d801d002e244c0a080a70bfe17b4474873d121a)) (q (ReplayFast.packedGroup 6 0x1b844e5813b07ba051c2da85dd0aaa14fc29e853722061b845338a6507ba04ec1dd8109077a051c2da97a106f65ec452e8a5910be4a7493480d905fa0cda370c3dd2f4204ec37087ed028e25b62da96828fdb0f7409d87ed028d247614a8356900b134c26d8c508fdb0f74bd086e10dbe0a0c14087bb094a04ec00d82e92b5a171c88185b501c2177488785372caa1fb42d081170212201411081dc900b5dec0e197768f7b15343de84a88dc304ec1ee83bb077a1b840a391030b6a177429f853d02120ba4ad680e1066e443c3f682f70666048a19bd5ad068a0cdc17b88050fd9128e2e385410946168244dd07721220acc85946e182760f740a385b50bba15a41ee813b2dde0eec88183bd05aa0ba4ad686e105020a0c1ba81c301c21d0479046e187ba04ec2da85dd0a7614dcb7791030dc25e82420c4cd1b791ec61e991b10f611b861dd8109077a0b5417e85c706f6025419082772f4a094438484a92586166c1ab835b079620ac416882f0cba475c43587df1082226c63586e118b1226e556889b18f224743cf489b8b565d64555484190821cd49218a852d5229da420ca6d0dc231bc63696eb16b91b8626680c70122282200dc71300350b3e44d8ceb059e3bb415b8f2a8bc7308c1fa8c3c83d321047b8904e80370f7414081e906ea006a174c0130032029200dc3dd02760edc1dd8147003614dc2c385e2803704ecbd083dd050607440f486e1028e0eec1db81c70b8e045c08d811f0b421eec3c98791163e2684be685dd014a127400d801d05d24d2c8668eea8dc304ec1ee83bb2f4216242ca859d08ca129470680a483d30f74bd0813b19621b840f4861107760edc08a811d028e2c7c4b685972b5125b62e39499229d07a66588115023a07a41ee828303a20a048ca813b2f42171c4b883bd12da054c0418349068607c405293c900aa0bdc6d8909492db04ec1ee89710dc232c4ad697a10c223bc40a38115023a48cc30885c70b42453c26f8f6b12da58dc20e801b08ad3bc609d83dd077a0454ad697a107e2166c232846309465c541ab90d3212a03440a3910501c125c665881152f420ec43ca897106ae3bc422e8fe588c65eba778c115023a171cb5c49718276020c05283dd2f4232c408e81150dc225c42ca8e0d9342051a6d8c1c703a2184c420d04b1081268602a8059163e26824b8c5c70f2a16842a195548dc332c408a811d2f42171c09d9255094a18b44b6897119e21eec37097150c2248da678c6910dcd25c609d925512da5e842528cb1022a04741ee828303a2171c1db83bb21b625c43dd95970b4218449834cb1996216642c3812299630f7409d814707ba04ecbd08cb10ad615a467883bb163e18b488a4cf18b6a0f74a3b828099d7226c16782af05663bc2658c13b2b5a16d440280a500aa01641ee82812f42171c2a9947721b526863dc84990bb92016008801b003a44c22f1c5972b5249542ee41e983d236c431683dd02765e842f18805222a26840a349718a7e591c0a345e383d204ec92a8db083d30f7409d81e906460edc14181d1232a25c20f4d23d07ba0a0c0e98187050207fc8ca85e31c1a33ac67881e9196138362f186bd1b630f7430897a1027636c470685c7229e16d40a34e0d9c1a0f741408db10c225e842e3813b0b761a9c9348f6b07de107402c80a5003648dc90e83ba9ed70f7487784a89b630f7409d859f0212387a688c62b2305178e68883dd02760edc163923d24620a0c0e98187050207fc8ca86110bc6495431688050cfe051c2b48fe4900b5bbc0a345e39fea36c47de8e5f00f620143fe94f70bbe178ca69918903d934461ee8283038e04ecbd085c703a238340a381090b6a344431686911fca1b9c29b92f49a2334442d083451ed53f96308925523a61772706d23d24624654bd0813b0b36117424c8465094a029402383dd050607440e98187050238341918e1f876e56a41dd41e98d1e08fc0f491432a0538360ff8fe524a238346bc94eb1b01383692c8e0d1c3e08fca815259a4b202fc7f8525980f6445c05f8fb8900b1fcc40294d30bc207b27f2c7fd1fca49468468db1017e397a91fc42527053f964028fe51af2360434781e89fcb1fcc0ac880529a617843068fe503da07a403d8e0c9fcb3fdc7f787831fca0ad478041e9847e07a291ec3dd042e0a0286dd0db076d48c61ee8283038e3e128fdc13b07ba051a8e9c5b32985445e347823f222d45f63ab87530779459e347823f00f6445ea81914303d543be26f8146868f0d241a350958eb645f2816c25d2d393f3eacc8e349e8f609c7e78f59040a3d1a7e7c20f04123f3a810c10f27293ea604c96dc9f4716a42af941326013dd627396ee9ec31cc4b544f5f828225b279fc017003a32940a080a4929704fc0524943929625ec1308942929709c412e894a9e771c3ca1b45bd871e16f20a5cb632f5100ae015814a932316b44c8410b806e042a48bc5af122d3ce604198329ddf00dcbe44ec98ac65e2a181c30323a53a5e1078eee9d1f026c9974e0b8b4e43ba4b8c50312e10fee30783fa9bdf086c8b34de58ea660da6f1c6912ff135ae16a97f692db0fc44b64ca5a94a00824dfc595246126e601d983086a308741a84089811249d24dac5b7222d26ce12e8255140126ae37097249353155c9e049a18ad259f24cdc589263d264e34e96689323) (q (ReplayFast.packedGroup 6 0x4e6e15882bf273552ce25880209ee73dcc3bd54a5b04622ea793c4db1e4d52261cd80ff0f1e522244dc89b212241dc15782b11f2a5bd479952e58f2a4b92a4dd03b085a365aa44c3652b214b9608785cb07664c5c97290e0a8fb09c4b48527b84e249eaa3cc6c704be43623d6c6cb0f59213648b884d2c694cbe99789e8a8df02241a3546185da0bbc8ad545b8b62158c86690ef25955106a208c8b0d922ef2a20c6c72a392c5602c85410b42128c58a5389a7120fea97ec5cb052a0a44ba9872725f9508e6d98f85034e424a790c14f02aa3c829c5c9e705fe278a672c30b060e27d24c3c98719ca081ca114ce5a8823df25b1cb6320a23dbc15b906699c70b0480c4cd399a6338c1568ce4967f4e2c14d8b3ea71741641588f2296c72d8c7bd82ab20f93d16a3c8f449fd314ec29e863e9f833e7c81796cd1c7d3e7e7f48ff9042238aa118c2311f8208ac7cf4231845208c47fe418ba8b64e2c0c1818b204a06247da418b83165c82a2dcf7b1eca06a40c88d7503063d02a26d38b1ef63d940d48d74a7174e2c6d3819d1b2d4e2e0d1938aa883261c1018f5ca8473fc4100902aa03b0fbc1f884a900413fde7fb84a8a02314ecbf14ff7a5e64e9425547ed8b561fb27eed64b14893c461d18aa291573f744558acf07322c72714d4231c5239841028ff69c5308441018e289e1f40447888f0ea0234074788cf1105620a7c8084f119e220a6c7864fe9840a3f861018e629fbb22ac5754f098abe174277fc2051e1a3c641508f0e9dfb3bf477f8fe9055a3f7277ecefd1e120a7c7f04efd85720a8477e543b85723952a14d0bf0bd65912a0dd8072421504e100820f1c554ff69fe8f64a3231a4438291909ea7381c1028f52a49b5de49268ef2a81f1d5c17c4f599eb2503c78782a9201d503e15a829d1e193d667ac94c51dcd4ff67ed82091c7d4f8e7048f65040a3d529f0d57727c20adc15c8ef2a7c33ca41608f7aa79352347f582051ca94f06a148dc0a77f08146f853b784a2030c05b9756a76704241aa4c9989b632629cbc4db0e054e56026978901514e3e3a7878701d64bea9b1c0a121d145a62f99168a30b18f436388930dfd079e1a7918506a9000611d800103cd4d865968ab907462d629adc5eb22bd4ac63f788cb2445497692e92b096671d4c3e04ac195822cca99bd1c706394cbe4f583f513dd4c7e2cd87bb09614c662db856724214b3604e92cca62316a463184cf26c54c1e43795baa6031e541ac52f587a220a441892efa3d2483cc1052e984ba0e34964d25325912efe7258f6f04123f8a5b1c29d05423e6a0fbc1f9274a07dc08985a082972d8c0a58bbf07220e745724bbf977e2b62972c54327654b76ab6813c8fcb03fc1c087e5079d4b5e18a934b0ef54b2eaae9287244d40861d99020a57f013424f92bb810602a2566d2bb071a0e3c56652bb972e0e2c58352a18c16069c6a1529d80f606341049116a53313fc2545297aad61de2944c567081949d62db9268a4cb159c2a94da98c3a089485f4d9ba836503c2ab8a9e9b0336a46c0832b1b35498697086b30c3a07a292ec7910f2a1d7cb0995e30c72060400980f5300949668418ff904763efa928d08324a241628ffc7910f2647fca20525186563fe2926cf7b053e3dba921c4cf2f3650ba795d6f51e5505de0bb82f8a463159c918523d87de008458f86df096148c6877873b0ef147eea1d85d0a3bf135cbb551898e6e321a8a1c95b21b943be30a86132421425682883e120b1395e0588e56a10304e41db4171809618a41198170a09f1d4c2b595810c261e0259fc29f1e590a2659a8289167d412e2b191aa9feb27247dec37f1389015e02b944c9ed74d5c7df4f2b8ffe1884b174165807e0592778c23d048a3ef2598c26b16612f4e5e986b6988f140c6234e0daa9e4b1a6dec21d110136c6191910a904f10fc9724035832a00d2405c70729851b363478ceb0dea189c40588270d9933ae11794f0806b18a401a4cb1807a5c5a63cc60b031e18a432b4c6f884a01c2341c6110e221a0a27fc62d09fd31b60289762805710b401544ff8a0213fc308939698d71c2462cc6910dd1314e38b878096bb012c123816c934314dcb03491d885e3b2a370c36b23bd0ba630c956a81f3179c2f486e68103135c26d8c52803704ec17497a10b8e0f7407c92550932006c1de83b70f2a55542a187590dc2020405285a10106047c48e46e182760f740a3813b07ba006c1de80f924aa0edcaaa85432f42176408489a08037006cbd085c701f212648fd85d902760f7492a8e1f09ce0a040848b5d06ea1b840914b5d89fa5aca4b8c4fd21010cde09d814680375e8407c813b07ba006c19b8282803725c40a7801b027603e492a97a1093a4c9c58f83dd18b20eec5ae921c98b325c40a7801b027603e492a97a1093a4c9c58f83dd08ae2d760ae833705012c7e00b801d014925c6bd080f9093a006c4b88b1f05c2077417682ef307d2c7e09d80f907ba176c0a3497181f204ecad683dd2f4201340a384e300d925b6aaa83b690bf155c9a847ed8ab24932170c2df05c260fa370c13b05d256b4070433789ce051a07cc3dd02761b840a396ef14c604ec1ee81470b6a17742b4853722061b84ad697a10b8e0dec04a833712da12943dd85a101f24d644e5812f0fce197452b8a5d28de296219bc13b07ba) (ReplayFast.packedGroup 6 0xe045bb4be394a2318c45e88332d812e765f18bf918ee4a345ce4be3ae6a420c5f18271205e006c762809916e12f8e07f9215143904be4e5814714b20194097837b17c64d745f54be38ad62f8a5fecc4f09e642425f1c753297a3f42097ca65025e2fac3b7c7530ad65582097c0ff285e22cc0569209025d05be64f816f205e618c576827102de40bcc318aed0ede2f8c5334be98b5e5d622efc071017a36ca0b7c6b72c525874b2b8ff91cc601ec7c2802f03fe0eec141985d19e2420c0c382c7212e090c34781eb100e1fd43e58d430bbe182c0b79093037a3efa5f1c39b14852b9e5738b0a95db2bb45f48c1518912c865f18c2f07022ff2576caf916420e0c5764be9871e0e6c5f458638776420ac2ec3bb0296420a5f1c38f07362f8a64fc14530ba618c8178c9f2b33398c06080b3017a42447628db309f250dc22490970dea424a64fcc9f18e2302c58b8c9d0b5e300cacc5879963650bc58451658d424592b0bd06d1f0a585c0d194ff1b6561dea1b9096b0c70944c31513ba27633aac3aca7d13aa61ce0328a9eb0bb0eecc2e519d8bd64672c38c69f0f3561be0ff8280b0db14548a6586bade65e12165c2cb16cd61a63628ba0afa717acbe95867873e4d32c32c73727e22aaac31c8ab2a396186130839d2a39617e83683db2105435e1d090d6a2df026c8b7585d9156420ab8ecc9b04c22eba619cc330d8e1b145c04c33ae3a30ca9f9c45727e5616e12c9034b0b30e641cf8bc2a7ab0dc49ea52958eb60a3494a558d8d9612ec04e958cb0af02745715855b08a0dfc5e141778ec205da561cac3071a2b1296ec5cb25b93dae84b8f6b1d89613680d82a91ec9612e04c809b2d4561266c680b11d4561161be838516e54ce61f99338b07b09745b356afaa0627ea416d3ef1391124e414882b105a21448eb886b2d5e124c291852f0ed560ae3b389c6ad6f28c41fa8a32a7b70edc84152ff8c964bfa8d8d3db23625ada3e7c4c70c961f3aaabc7310c961364aab40e581ca027cc1587eaa5ff1b14380889310a247a497f53f3a7e60d52c1bc06313f160ce03189e4b02b1b244e24949870225227bcc4b71ef1253e26b894eaf4f16bcc0a482586d62842169c3a105a51d163a28824a30706348c1565b8b2a5e9a4cdc59d133533961e08ce4a5431e54b2d402980524a8274bc60b1d2d26fe2c789be8db71b6c36b86df0042180a8bfc2e922fd2ed62d78bb4935316944d44f678e123d9aa41c37529055e9e2c497a6933716544cd5515aa2a60f2be8c6212fa15f6e30c97da9b7f01846df53058ec24c12c18c25d14295ae6557925b14a5306e52a838113b92ef6b5c8bbd06fe306a982c54d0eb64c12c15c85715c5609e0598d62b0472724b748a16821f043c3ca926b2ada4daa973c09d25cd2c365d18ad1013a2c32c10d1632ab9601e04e9252acd740d40598ecca4a71b2c1c6825d2de2494cc0588290a5e15f4b35571b8b8e1d84b8d5805893a154a571c45b15c56006138928aa9670fbc1f894b2aff349a495a56799092475c23896790f3d5fde135928aa3a71d4c2b594bd23a55ade1c696b6928f0e1c4a357e389a2491a571c4b525cd0e265718389070a2b52befc5b70eda601a598c25d1661463e27e918e898709c42614c85990a2edabe6c95b219d4bd61c692f4af93097451157bb8f421cac3bc579b8e1e4242a1ac6df269d47d68fa95ba936b13f44da85b708bf115c22f5343896e4d0ca1a42f58eae159c27e979b05e95ae61c696b8a9931d5c18991aca8b31b2ca2c94c8af5313f4b79914eaf370bec18982e4a6874d0c2ea579789560082bc5c6310ef15e168a686b2aef3283c4268a80ae830fd4844528b871e4a2ab94c38d07062b22b93c7550ea257d2563c38d158d5c9617f830716695c861c6838916cd5c161c297bcade30e34bde5253a4a62052b75c26530212d665ed8b5902d62ecab6ec313270d5ace1c68a16aa2b0e34b5952f584ba4bd2563c3c10712545456356d989be4b0ab66c5530c765e5a987d1e9261d5ae61c18b78ad670e0c5b956a9a7f6154ab4eca4f2a062892b4cd83f06ad2b8e571838d158d59c6363838d0f0e59c2b48c6c7071a59c2b44c7371941538eb44882e8edb1abca71474584e21db21e3d083078e41b225fc4bf0e894c5e98b96830eba43fa7c0c75f076a3e02b41c3b321c159f63e287c30aa25e12b34d3170766154497c565b8766043c1ac478b8c4e1e2ab2ac2ff147d594617f8a38a47b0fc491e51d9a3b2500a42cc015001a01b442c55b38be656cab25d21d269d591e1bd947cac274e1405556078c764562af2d1c30b2e18c2aefcf1b241a406aad9c5f90dd156a626786feab3f215c973559b8f1e602aaccc8b32eb156469c490a68f9f104c3e755778b4e157caef55759d864c4cb68518584c24612ab8ce3f1bb602ec73955698ea65586a5e9542aab7166c2ce8352aab31dec3a88742aa9f19e438c55498136104c2609378a37346e486a9726aa4f18b43c05521ab5a4c6a8ffd1ff2ae1547681783dd21055426af5934e8f9f09843e7527f89b249fa8fdc5a90f1a0d948fd52ada55a552a9aac4db26a9540e1bf97bca9e3127c09e547da8fa4faaa75c58b0b36121aa63c4db0b7d53161da91ff114147ae8f5938ca4770dac97a41998abe1d241d1923a8317062c0cc4745813e1d12a5ad1b72be1)))) (q (q (ReplayFast.packedGroup 6 0xe94c2f96411f7e08cc0c88b2c82df06a435b8d1904a209d41f2951d118641b420b817f2b5a58146d9816f26c2065c0d78fbf232a424a0bfc3dd07ca41b4128951d0d6e09d4762817f26c2288c120824b1ff2425c10a961685970b2c125824730390b2e567914b176505fe8c6879502fe3efc12382c916cd05be08491c52bfe1e5429e9255137e25c4aca412f825e0504590812f02de40bc5d3874705962e9e76280b31cc505be0978b2102de0b2c3a3d51505110b2e511813f188a2f9c1cc82898276420a0b7c12f05962c84511816f027e03ccbbf8a5f1d8a0a245d38be321221c3c84b82491f7e06ec3a34ba780e21d1ebae8db285133b1404e825106f60f4441491e9174e320c5ff957b0f1e4f4463f980b0e8e472c1248288974f3b142728b8f97c64242590c2cb0de204bc590813f076a0eb4b0590830dbe537c7fc8b8f174e1c1c8484ba7974e0dfc5fb84bb17fd2e9e5cd84bb2d452e3e5c28c29186208ac25d979b205d2c86165812f027e297c590813b21066114c2a8b6696ab5f248174b219d8a288c04e8a891d8a1b7c84b824504923fe47df86a10962107cb2f4ae7aa46194a461c07113e231246d9480597362e3c1fa8ba68f475dd484942cb825e0504165469f8d3e5d3a165c1a9025e2a7446190910996201420b813f15d20b2c8169515205e420c14197cb07a204ec4148ec521c612ac8f484630d422b9c3738ff90c722fe2265c4cb0f452016165816f827e05ba265c4cb10092ba62698c28918713e4165813f1a2a05bc07988c30eae5dcc94d48c3918640b4a8a83d1105247a45738a4d275a2a8a573cbb316e655ec5d748c398522f9c5c28c45275a230c8eb942f188505be1dc90832a2a05bcc2c8b84859704fc1658c3f18e2302c5d6902d06fe40bc841828305020ed40ff8a3b05fe41b45738425099a22ba573c18703a2073c0e181b9212636cc7c28fbf0c16534c5ea8c788597040c09f8d151a322b9c3a982cb21222ba407983b52c1604f4253855309a615b43d14ae99a2a2ba46148b9b0f4661542b6908302724a6a574c4d321210b2e57387531a2a13e4bb9929b01e604e409b82ca95cf2b9c494909095cf040c57380f32c160ed4a784ae789f204fc57390830596028ca1b87c50f861d743c981852e9e5eb45c2984516cd0b2e841977f2cfa3b14867855101e21b8c3e081850f223efc14c824705964162573c41702763b145738a5f205a2ba484b93632ee209140fe8ff895d30dec1e8882f113212ccb974ae7970a2ebcb8887dc87230e4436398688723320c3648bb2835313d484881a918e212ec63e41a989ea42442698ae882df30445ed8391176504be09781a9028e16d4922816f16aa2b9c6158b212dde478427380711b66313cc1b8063306627b4aba89ea989f29dc52297f713d12c860a3816f16aa2b9c61583bb21062c841c7838b00ca2eea617d6f914e530ae2da9245180e47840388db3179b295c03189e695cf16d45734ba3939a018c4e04b1b939e13344e64ae798560eec8418ae71746139c58d4ba3a48a2b34266909096ab05bc0a385b5248a5a140558ec516362d548f080711b660264c124b558132026c5d1806517312c6e05590f31d892bdea8b8af7013a2b2a588c72b05fa4cc2584ca5100ca291a580c259205d22aeb7f8b5490b331d40328ca2903b2f340328bd68afb0c84836428985ba3efa0d4c289025e207442c81451156420c1df93e5062241b4a8e83dd03525b74c0d86790e56159c849964f21122c24580857c96132e6c62880992eea54847624b019316300c42e8a6f0fda2a4a4c5cc9107ea317242cc145161222ac84183bf27ca0c44580906d2a3a0f740d484cd303642442b3898b162120760a28289176e22ac5758b09163a2c6497888c323ae574c58d4289828a04bc61789d50de20a2440e80ab09e23b1484888590cf209ecc25871890b301c405c8db2903b48f43a986df26be415c3c8879306f60f6ca8e985f035219e442c92d726a6159cbaf41a980e236cc0d489f085131d4c8e593e50cee15b49c983db07ca424c40e9453205e3efc82c8195051131260318a6e96235d045884c2f828a61d2615caff15ca0eec565839921053056ab38c2a98272dfc0328b88981b0264130902f00363b12603ca5900ca298a5fcc23d1f7d2fae7628be3816a398a5dbd87314f92e7650e8065144d2dde1048e62962f2c5c032971c962f31c41308b9a93632c5c1308ace845b08a4116822f1ed526be34b86a108d7021c0fe416f82964f6a097c16f025e05145758b17161261e445c8899159e0984817951d2a82595c1218ff882df04bc0b7814508d632744d789b118e601942698ca121221d4c27c97731f664e4c5d88bd916ae2074947446b88d631c460585af0f1a2eb49cf92250fcd22be27c909088d711ac5fb806509a6303484887532ee65582235cd1314fa01942d7942f116602b4457846b273e2eba235c7532a8652f430d9773211211ac8484ae989ea319c26390908f4713e462884d921211dbe4e789d307ea2732179c73105e515f6b2c8c06825f05bc0a3812f16ee275c7fa89cf028e276c2d7876f2da620ac8eb8c630f3e1e8c57787310afa134cb3c8ae896ef2e740328b7717c6304c07f9215176d2f8eb658a4e96ef2e745bb96ad21062f8c138902f00365ccc7624be381fe55325bbc76f17c6) (q (ReplayFast.packedGroup 6 0x5b4ada80ab1d8a441c57b416d808e40bc4a1812f02de05042da81091a2a34645fe816d03220a2cb7b824b032e15ac3ab83130efa1e04309866708ae16841a98463245d0a2e8c68bfd128605042da81091a2a34641bd828b0ad65bbc3ab83130efa1e043098667068a3b149858499112d0d1630981091a2a34647f285a1068e1e6422b8ff90dce0544778894085171d140cb8af515962be493f8afe8323441c817416d97fa011c817812f02de05042da81091a2a34640c8839f0f2a16841e6816d032e092e565826115f1065e60a8261182506465fe812f02de05042da81091a2a346411687950b420f340b9816d8b6a0642023c16f028216d40a2816d0e8e05b4097816f028a0a040ff8197058e092c8c681410b6a042468a8d19068a420cb7b80470b421e5c3cc828b1d8a2c7cad6931b0996424c30a9775184a2bd230ad06d22724b147c282b72131132e9a5945b219a0bbeace909885170b1c0848d151a320bbc92f828103fe061c84484cb1f0a05643f887fb16ba1f72023c1452dee2ff40a085b50212556c1458123008e3b14ad6849922060382023cbfd08ca0fc4163828103fe02541778047100256942044345828a0a040ff82c7049641b40a085b50212345468c801b1d8a0bbc402834485df2df457a416d825e05bc0a28281032e46340a085b5021205b42b495b50bba1bac05590971d8a0bbc8418ccf21e50bbe0ff81871a2a3464a378ff90442465c7c288070fea1f2c0ac94ed21123efc21a82e705de0bb4b4c416da31a05040b69083199e27744e289d72ce2276a0b6c145050207fc163824b20da16d40848d151a3205b41a2c5a1068a4164110829d1f0905b600d8ec517fa0a040ff82c7049641b40c385b5100a0b2c2b587570f0252e40e386151f7e3e140b69088900b0a040ff8bfd0036011c76282c7049616d468a8d19100244e430a9093264636cc0ee842f05de0bb484885db092a154a30ac615250e048a400c281030e42242658f8502da1f767df94b903761e8a265c1c5038e1e8a0b6c1ff02b21fc43fd816c85970c24539416d80960b2c0b64047858e092c8368187000e011c07a8175083e3efc02f81d3038a424c7c292af0ffa1fcc0ac9089056e4b1484c4197825e05bc0cb81410b6a0e7c2658747ab6a15f60558af71d890e7e1de908311822b64565839f15fd132e5fe812f02de065c0a085b50212345468c87950b42132c1e6c7950799132e0c8831b20da430cae09481181a272a0cbc1410b6a042468a8d19045a1e542d081972b6a266ca37835702e64d3c33e8de50d3600648c341978b6a345468c8109028208b43ca85a117fa065c1e6c7c3262a125c29e85dc832f2ff40a0822d078216d468a8196871330bc4e642cb8492425c24b8b8e845b0f041de9083158e2dac1c4419782e60646b77917d192d05ce1e0831b2c0241b20b7c19102de04bc0b9813f14be065c46183af2dee04fc0798d151a325a1c817827d045a1d5c2b696cd30825a7c17d828d2be908b6672857c832f04fc1d78a5f21064634116981b2dba5f2c2b39371211220141c68196845b420c8c682c7045a132c81783cd059641b2265cb6104ca60321e6c1870de207440dc81cf0386424c7df8db31f0a18a4a7b880110d231e42178715212108b613b8b5483531094278417382de04fc52f819102de04bc11697b502e606a212bc737235d06a6b43902f1a2a346446197250ada59047df8b592e42420c1e6882923d2006c76281a916ce2f641248787301506a6a858bb102d656145ab4173af6a095c33c90930ec61bc426581a9030e345468c81b9039e070c7df8db31f0a18a4024860b0caa5fac44187fb02e60e14841801b1d8a08f47fc83432f4a0474bbb44cb84ee40bcc1e825d176623845d841a9add640ba0c8c16f025e04fc0d4926b231a064461f8b85188a2ba436398772121064609f8191075e420c8c680f3058e1adc0ff902d205e092c83682cb0eae5f2c17c84f9297206ec84890931b6610bc2658c5a85970b2c1c68a2285970c24651424b839e070c0e881b91b663e148498fbf0c1608ce3149182835304bc0b786b703fe04fc0c882330ec606a4816902f0496095eb28906c8497061c0e781c303a206e46d98f8521263efc014860b0c521fe44348659084a10bc4574233827e06a4116d6510fb906a609f8c3f18522f1c5c28ae904c242440d48c450d8e488c46388992a8106a6b4194372cd106461418191205d05fea678ec482df04bc0bf816e832f262c63a417f828e065c4ea817f231a0e9484183e7062221641d1822c82ff065c4ea81a921060f9c119831502fd08ce40e839d045b2e6c0328bae8353065c4ea902f07b62edc0bf8679144608b47fc80991d8a3ce404181e1043645020bfc8c30cee15b40bf8ec52b5a02acb0293ec832f051c128827b2a3a230c5118197231a4f944ea83a310b1065e4ea83a3073a2f6c8e3881c8327127c87f416f82de04ba0c8c257187e09bc5a3416f828e1adc0b7902f13622c5c8e38191062a0f9c1d281931d8a065c1168ff91e72086c8b54197ab322eb20c9d02f144608cc11682391f7e3fe4bad90968323471c81789b1118615b40bf8ec52b5a58146d9819121060f9c9b083110326544c7df419186f60e94c2f951329762d4c5969861166905fe8e3902f02fe420c1f38311059505fe68a8d1906f6) (ReplayFast.packedGroup 6 0x5ce73180cd805e45da03ec1ff1bc5000e1778e63205e60bc00181ff02fa40ba001c00302e600ec0238e6309024224018902f08d2062484b80cd212618240d08ff900f6024c08087d5084a1f2c1e68fbf006a01f20d0c1730312425c731822f205d0626001861d02e600ec0238e6309024224018848308fa40bc2348d151a32060c7fc821b02c607240d583472b0660ba0c1c07b2276024a001c0471cc61204844803102e640bc2348f852956183c00187d50fea20eca5481828007000c84b80472956398c2409089006205cc81784690166024c762807b257e3fe2001c04729563e147318481211200c40b9902f08d2000c84981a10dea3a5c3fb87f30fae204405980931d8a01ec7fc8f390d2e420c11b827323161ab48834003808e52ac7c28e63090242240188173205e11a422481830fe21fdc3fd87d70166024c762800300f63fe479c9083046e07047df818929cd07060e08f82845f4afcc1740cd88920332116d0e70dd106ae81783c707ce28020bed5051f3d0336385828a81035214a34407985ba420a023ce6300f20334844861b010210fc848804705c60d12023c0cd2112186c7318f85008e07fc1048ff90d2e1ae2023c0cd21120204a5890931cc601e421f9091007a011c1a2860b1cc600bc0bf817d0faa1fd46a181a5031e41b46368fbe82fb134404940819cc636cc11680cd2112020411090f68103398c6d9808104590336066817d00760e7c03c80cd084a05f42138e63205e0bbc22490930c1212cc01883e9008e17342318ff9029a01ec08085a701663b140c890970dea08bc347862719d61b344038887107621fca77865307f21d340d5872d2619118e01d950c85df0bbc817442782fa0334176c61d05c70884a50417d819a398c03c8425008e17347c2860f02fa40bc06090910892424c74b81a10ff221a405994ef1d8a425c0c8c707286d05f67318f8502fa08247fc94cf1d8a02d484887152cad05f67318079019a05fc7c2860f084a011c2e6810108de424438a84390892111c27a90932cae3fe40c890970c4e109c68a8d19009a0bb40c381a5031e41b47df915902fa0b8c31d42ed8d1e345468c81590fe21fec4018ed503d63efc12181bb22b2544c84182ed0c75109e84b868f0c1e0524731803107d23b1425891970b1216744038123107621fc06c83f90e5e22a20c8cf3b29fe3b147df818f10fa05be3f88158820300c489583f6819b398c6d9822d00f2020406687152c39033611083f31a3a1142040cdb31cc63e1405f90910e2a06b40bf80470b9a020484980290fe2200c0588ec51e76533c84b8ff900361a3c841824303d5020638a80470b9a18447bb8ff9016213d4762849f232a05ba03cce63010240bc0c88079211200f40664079832202048178e63020201e21cfc1ff1085040601d80cd816601f698d8ec480f30e7c3788e630322020481780470b9a3e14a55860f03061fc43fb87f90fe61fd440188670fae20f4434881101824244388870709e2424c84b84890342189ca778655084e15740598ec51a26345ca0a886f10e644bc03c85a708da02346758ff91e72420c11b86d104e65c7c3a487ab0fc6160c066810080f300c40598ec51a26345c04983fb00f201ec03e85a51ff2160c79c868d210608dc36741839f0a056474b8187033a0624849906d1f7e18440c186330d0a0b5c3b9922a873f0e7c84880470b9a13e21e6c1b529f90a2e316828a873f398c0408345818240ba145c1cd252108b605e902e832302040b9c28b205d02060c897e72112064473180810e2a42440b98713212605fc01884290c1202d41fb8ec5107e533c11687d91ff23e141048092845b071403840818322398c02385cd09f242440b980808323398c6d981910e2a065a0d6c1ff0d6d05fe03d807702fe3fe20c8cdb31cc6011c2e684f9032d05ce23797e7211105be84b929d1f7d04be6d98f852846063430892351f7d011e0b780470b6a04bc0b99245032206b4116902e835b051413e419182de011c2da812f02e649140388db3035a0644817428b832236ca125c141015506b60ff85b5248a01c46d986f10e2a1c2438982212122425c8498e631f0a508c48e4197817e42420b9c5b5021205cc8179107032e01c46d98d151a324534bd7925f21265dd40d68b2b04c22d3a116c5df1cc5065e2da81452b6a05042be4191817a398a0b9c1450505011e0b7812f008e05042da819702e606440a2857d1402139c2ee853b0db21ae430e94aa832305cc0cb85b5248a05040848d151a3208b4bd288b12106064412581232956590ca0c422d82e6065c8178f9f302105ce0cb902f028205cc0a283450af905ce0cb902f0b6a49140a081091a2a34640b99083032208b48f086ab2b9642649658b1304ba0e3cbd58bba83235a140c84173878207fc81785b5248a05040c38d151a321aac352839f1ff205cc1de8e630516176c27387070e225184055909721263efcc078ec482e7463491e87952e2a492cb2696ef02e50e7e2da8d151a3251bc1a2c4e705df398c145c0c12121065e084827704f60a2c0cb87152c7a1ae488196ef0c320bba145c2770b6a49140a08109032e420c38a87090e2658f435c909121c2424c30d8acd08524222125c9fb07162b0a0cbc01b1d8a1c545c741918f2a5a920b6c30913b1011e0b78145008e40bc0b781410b6a))) (q (ReplayFast.packedGroup 6 0x20a441586c5015a47a48eb841d13a21e1c70685752e8e281a20ec27107a220ac8eb878730161af45ed89c30b8a575caf996350e561ca446689d3119e273c4da841d2db12f6e1388bda97c75c245edc3d1105220ac05691e923ae38342ba975897ab275c5ea88292d9e28325eac0ad23d24b1c299813101362a2a5b5c27111c20f445b58a32978f23841388bc7071e271a5e3c8e10f0e602c3628a34976f15d4ba34bb38be217cc3cd4bad93a25e9c4e74b9b94925e9c5234b9984e25f0a5becb7d148d2e3e5b583d08987130c4e84b7dada62dae41591d717d12d860ff837896bb15049614b5986b6276c4c58a2896ab276c5538a1104ce16d42e2835b091e436454786bd09be1174b6c8541229a2f4a5a9caaf154e0d6c52981413002276a5a7c73515352cd64eb806514fd2cb6541806513b52cae5538a5313b62a3c590c0ff2d8d2c5e4e48a4f091e292257cd63504a656ba57ac9d915022a344268529141e0dd45284ae9ac6a49bcb67425786b6276454b85ad04ae22961c788b3117a300c4198a512d9e0dd4507476b8f0e1d24452876a959b22d453d4ac7a3ae58d24efc5af14f50b0e16189de958702ec0608d3085870b0c4ee8c1b10190b0e16189c90612496a4efc3092d7126c605f8dcc9337301c4e549938b5a59d24c5c63d10525bc24a1d0f3138a494c4e8484780ca2a144238a829283357c6a8818f1a9d22d62d687310ab622d248ec91d1dae02fc6ec491d817202c47384805900a388c05c8dca900b02c405f8e988afb15f440248c38bce230a3e5c7cb1851230e2f886b88f971f2c26484b7183d23063db964a915f14ec2a694bc912f12ec2688c30910f2dfcb8c8b84910717243dd827290ff034c1484811a3ba293a402d08b1b5a10b484247dd900a1f74408487d8076457a433c053089921661028e5a907f16ec7e2483b8ace1ce43bc481d87de0fc4bcb4805900a3742408cea3016a40aa403d4cf29661a5c0a9924b2aaa55fa402ce310176396a400c01127b91ff624c80888fbb03040598ec08fb316ec95347d79bce39642838e608f7b12a43de841d274d1f2e61084b5186104be925812e8f93003400f80e08f6f1864b2947ab9efe39741048ff282e700e40b9474d8246040c0a341b7836e185c366c6cd2a611b4638e91468d9b18cca87805d0da10d1631c86cd235107e60ff81f880f301e41a24747885a5f54a6e44f9884a13e2397c04f22ad1cb601d94068e17018c61146e58d3218d43db86e48da3016c8d046cd8c72546c0c08011231a1bb2346c2b7211d1a16311804322be09dc89e457d8d0a421c2178daa848309042be4685885210ac6d74653899a13445a6461585aa0ee2120c2411d1a08ec74a4241848e09047ce45df8b063da414f8eec8b070a7415a8f1e8afb3af47db823d1fd90c2e1858ce514c5132e314860b0caa2f54a66448989fa159c172878088db4384af587c288d72514a8444639f522b4a014c60b034e54dc0144427831a3eea1fdc4fd24c90f365cc84c517350f1e26b84c118cd0d16c248e3085df1ce48d642e3811251bc23542998be618d4aa9428b92aa1dea139c347132508de2e597c6845f03b409e422d8c6a1bba0e0c34d0e4e0a620d5c3132649068686982f6832f5b6429d949883131d5c18b4075814e01d48ae417f8a86165c3df4173a26601aa097c63f274d01e603c8d3f0166356203cc0b7017a374203ac055014d011e212840a8007000c03a804704421c2430e916c808f01d4001804708d23e1403c8187025e36cca7f8fbf031e424c87c842508921114848908902fe00dc30783f71ff220fc3ec8e63019b0824066412f9f0a1a443848061031a508c0978fbf0c5a465411640799f0a01d4001804708d201e46d98173212205fc7fc8e63005e082406687d50fea350c0ac860b2112424c0e9844521f105fe00194cf17d505ce03a8003008e11a468a8d190902120c8448e6301963fe410480db819a3d240ac40cb8d221c2410b888103ee1e5407c86b280f301e484880bf1cc501e60308f85008e11a424090891cc6183c03c8ff9041203347a494d280f3398c00194cf30a23b1203ac003008e11a403a82ed1b6601e484980cb1f7e398c0588ec5299e5eb401590890902065a065c00300ea0bb46d982210362398c05f80db212101e6001982d00eb000c7c2807500f23b14a67949680f33e1403c909302e63efc0c78149212e000c0238469009653b43fe88391cc605fc0179851016a4244240908907d20fec06587c882e73e1403a94971f0a062400194cf1d8a398cc2881bb01b602d484840db8e2a09fa03cc0751f0a036ca4b40759f0a011c23481a12126182c03a8ff900f23efc0c78e63012703347a494cc80f3024c6d990970d1e0624001804708d206ec4ef81a520da398c0bf80cd0fa6200c8cb81eb1d8a090c03c95128127011c23480290fee1f5c0b940759f0a06840c48f852126182c001804708d245047318011001201d401780930faa1fd46a19423034a5d8c83641a19f0a0624001871301b606840c3827e83433fe484b89df03a606f46d98fbf253a398a06dc0030e263e140c486972425032e28280cb01b65ffc7964189a12e000c023846903fe085c3568e631ff205fc34780cd0faa1f4c3fa880303d6465cbd682431d8a420c8ca90930c1653340c381a522f641b20bec5bb24d1) (q (ReplayFast.packedGroup 6 0x2aea094c5cd025205b65428065098504a62e6812902822faa094c7870e9216d42e692450252019409984e7220605043b789d302da2642099ca07061204ca094c30914f204a456644c382822772099cac70265116e1ba829908b62aac55687872ef1116e1ba82990b9a12fc2618a8508b612ec0328141158a1ccc5da44c38b9a05043c38c2b18a25f1442689ce897f0dd414c85cd06b62844184826507aa20a48f48847092305044ed4403a366524a179c4130ac2170c075874b0aee2152161c56101364dfa14cc1450532299414c82c32dde137c52d84b321be295cc29814105e6272c209809b023629842018a431432122e25f93132741100e52d89cb0ea64cec459809b14c20d6cbdb83750f2a2864055828106664de41308e7b1d3e15d42c082ad0f490bce4e58a5b0136298453386c50922216c3f787b5184a0dd45ed42c385320b0c0a08c7914b6437c52b8c1114c50b0e14c8a6109da050463c8a5b1396437c6758a5685330b0c20182f32dde137c0a084b304e21bc41ad82991656122c606875300422924473933b10520f541e882fd06f64eba245c7530ad65bbc26f8141096609c486f835b139a27444e484131f7a6054245429988060b0c14c82f382825bbc26f82710de20d6c1798b53098614c45489801149114c6138848f0136306c6fe8a548987277426189c885e70504b7784df0de20dd41798bc7152227745db8a1285e7045c0a08b55155d0b0e20182c3028231e41798aab13b221941ba853085e7437c20182c3028231e43d386f106b6192c3d78b2b05e61f3c6068a488f9f1f3c5908a1685e705044e482f3193a274a179c78d06b605b417947afa31a327c3a09601063641f4589910927ed1e9e1ad8a75139a1e9c6068a448f4f0d6c1ba880c8587100c13886f121be0d6c0a082c3105e136445387af0f4e2a323d7c4df2086088c3d747a7951e1e9c54848a793b2276c4e884df2206555c4e9482f94ee29d44e68a730f4f0e3c96442c384e2437c1ad84c7105e2bb42478aad058609c426390df105e2bb42478aad155e0dd464f88a70f4e284a576c9dd25fe2762453cb13091e2d3c556482f94ee123c4e644038806437c1ad882f2dde15acc2987530966137c0a08905120629c454589d701364cec41487db278627cc14c8a4f01fe0e04aa483cf0f221e4c17e92ec853316cc08b96ef09be1d4cc29856b0b8a0dd43ca95552b0e0a0464b829919fe4ad2417d0df028231e4453882f15da2fdc6418aa52802293a641c14118f2437c4538aed17ee13b46758a49251a287a5fbc8a7151e2a9c2768cea95db29d452288b5a51a286a417c403028231e464f8c8309da20ba453d0df13b627644e689d713a213b4260910325c6274a201cce506b6050420196ef0ad6614c25984df154e2aa44eb8a8b0f0e0e3c04d92df2e7e28ec41488b30eae0f3cb6782fd141a1df41ba872b149e4804b6885712b3e1faa201c14118f2229c2b18c97023641542019226914f22d41ad88a7151a2a3c5488bf7150d229e45a835b028233944538ceb09da2a9c5548aa515da493c54a48a799ca130445a809b06b605041ba812d09da229a096caa7155204b45064ceb8982026c45348b586b605044ec89db13ba275c276910313a605b445a4ce5a1be0d6c53b8a7130a613b45399103028229b44e6838f249e29d266fcaf71dc5333e9678bcb20f9327e2d98c9702361e5c8254bc786b610745e34c9d8b66325c08d87912095325e2e291030ac6045c08d897108f64152648cee301664122641d18d0e82324c18d960120f92f1605980c11db520be8c6831b2c0202ac72a9077016a3aea133cbc504cd1c0673490a3018240d2245c3d1105220bc428889909161c042b886412f7531fe1c1959a98f3526429d910109be440c2d9845d21be31dead6935898eb254c5124c738b9a05044cd49df8b5a277a3d7c4df0b6a1eba636d59729d20682631c27106120d6cad34c5da3ae568a62dcb2d15552f8e660820919bd2d76a7183d08f5f045c5ae412d871e1e1cb67882923d21ebc299812d17c52b1e563882a98a309946154c4f871e5ca261fc04f00a644125fbc38f249d210e4218f4693270dd45218a67132629925edcbdb1401264e4c989ca97b7299c4e58a5b17b61b145fb4c3380ca2a12615d70d13852f2eb9d90c29327300c52c88b317d10bce17989928da730cc369426784ce54045e5495f89fa61aa133c95f04cd30965218c218736272a60fcdeb0552391260ac2a920bd30463e78a1884cf541c56c412d84ce5c2c608812c9827495c9634c118aea59ca606c0ff251a0e04b5a8a1e96bb171422e8bd30d222d748a644c387061e1cbe184c298172a14b388a1c97372e6c5cc8bac980f2a144e78b99148d2d7e1328b5e97ff1cdc3f68a76957705b44ec8abb2b712196528928d144d1e9e18487a6901b09c42988733061220341ea87a7070e20a450389fd2d922192298ca0f151a131c2984bfd8e661e9eb4a926f2be514c629896952c024dac35e87a717ef21944494be796120e0440683d115025dbc4154bb797ee14c604d84c7105220ac5f380ad2682475c2988bb727212fe61ba8a5518365e3a5fbcccf2d9d2f9e04d8829105621449a091d717ce586a5f5cb3515492f9e2b8974697b71b1426387a6883b0d6c0848375083a0e3cb3889c4883b09c43c383d13016) (ReplayFast.packedGroup 6 0x60e1028182908f1414c3247cf8a861f3a413d63b104d211603a906c90772074a24482fac022f2a2c1c2af0b0503d607a970e901b1d4441d42ef8ea20bba3f6c5f12fbd1f6e0ff93c885eb5e7417a4001831e00023ccc79921a11f3e29b92968f5f0eac92e47a785d25f92087c5cb021d1e9603a90828edf169c9a145478a8e2c5239ad4271ea505c60ca81708d8b063468845b18b62412a35bc95526e5170e13093968b7b098451445ab94523c9c557448ba8823214653409f813e122a261c38f0985160697a8a168aef13146134575a7fa504c9f145618c721c622acc4b3098a135c36c8c568a6722cc97788ba8a530e0c6104509841e377a1ccc39507322852261c8290b7a02b48f485750ae6554225fc5a923b1122627e85672d9911aea43846a88e7159c3bc44598b765fe2218d5bb21d656ec268887110924d9220ec26526dd0a6626b84d118390a068ee8a5080eb051403a40e580ca2a32062c06514a101d614c80e50ad6031403a95688253073c3c040758b6a0314072811b2dde12cc2b581410ea60a642e29685248a0084094828109fa48c482a92272c7e3b2489c8739000e0024006800b2d0201d486e920b09862bdc7648bcd1a9e35341548d5685035a145328a591396277c3a98a5714b6297499d873707ea1564b764129818a5a1401085b5248a039408d96ef096615ac0a08753053217141ad828109fa48c482a92272c7e3b2489c8739000e0024006800b237e1b6cb40807523fe1e044a2920b06f60bf42618489083a10c42da9245018a5a1414c8459025211cc4f68a1f00c602644a044738a52026cc19894113c9116653c8a6913d6026c031894088632e8c4e090f31281107620e8fa9166246d41e580ff10524cec602441d961e2b4c5d18abf013a2502140c5b5248a0314b4296ef0966050414c8281083a10c40948459150e3b0c294809b10b6292c3f7918d2dfa28da22cc1290e6e0fd43f6885d10c2212c05680c52d0a5bbc259875326765efc5038375279e2922094c5b5248a0314b4296ef09661d4c535852901364cec52287db06ea04a45014431853215ac0a096ef09660314b4285b5248a10744ef80210ea60d6c53d8a7914d223d439b809b26761564bd188290fb621743c093c30a120bf4997981b25a228cc1e591dd04ca3f741ba8a04883b27344e7876f13a2274c2ac87370fda11cc42e886110a221142188ae285035a1401084b30ea62a6453a89db12162a0c54785ab07ea1564bd1933b30123792072c0e50b6a031414c85c509fa440c2b1811702364da42f985f90eb21e443df85a1092e596c00495792e01039620e8a6301ca050420e80c5053217341ad8459231a0dd418d90c305021d14812445995562a944ec827117cd10760a080e5053217344cd82990b9a2cb46318b3481cb16d406282992d0a49140a080e5083a298c54089d9147a29cc5469411070e5aaa20ed685231a298c5558a81083a2762072c1410e82039418d84592b3a333a22cc7410b9a1164184829914f61cd483e40e582820314b4287410532463405580e52b3a337a072d685015616d492287410b9a12fc072873300ca43cc77140e594ea294c4ed8a8f01ca28a225fca7b0e6a3b8c47289ce88b358043a08065162641f2201c403275510765288529151905b6a43846c81cb03fc07240c5828a0312096d37123a21dea094c0912cf503160b6812902820a641ad812d018a2abc554827117f21ada062c129025a031422c412d82820a641ad89930d6d0316062856b0b6a046cb7784b302820a641ad84bf2b6a14cc1c7812d083a2e645be441d8b5e29c4527813318062a544599755244d04b61c780c502820a641ad8375025a10745b5453393ae09c45f4950b117222f44e3889910661d5c381920507a912fe0a0829906b612fc1c78533162e2e6cb6144bf975a275a22cc14116b22992094c0c52dde139c0a0812914ce2abc54889dd097e14a422c4129adde139c2da9245096605042b0857714ae272c52d8ec30252214c612884906ea245c5004577adde139c2da92450ad60d6c25f8577071e16041ba85c314924a2c13588e113da606c51a45c3871e14a40948a448b03280c0948a068aef5bbc273814106b6250a2b0c9db14ca29d4547838f01365cfc20987db2b1e4f0cb7191e113ed04ce2d7813288eb09ac94240c78122031c42784748a670dd40a08bc717a914c6c138d4a898744e4c0d867904ee076c07b94cb0ee2456a25fc09104ca1c5471f4257831e35f20b6c29904ae29ec88184b30b6203141ad84bf0282296454289cf11c20e3c519816d248a139c8f08a6914f227ac04d826b00c62d720b6c29914b22a144708a33018a05040b6841d14fd12fe14c8a8284af1414062829906b62a0c4ef96ef0282296454284b3139e1cdc1c791ef116622f4601973f1066291c53c83d106ea139c1388b5e82db050452c8c0714fd04ce1fa85590e6e4a4c28440c5828a0312094c4131d86563c42b8533118e4b1a062c133025203145288aad0f1e0a64555814115ea276412b8b992206139c55240c582520a642e6816d053217340a080c51612272222dc5af0ed504a60948133853231ca094c12906ea0a645558a81155a283c3c39635114a05044ec412986ea116c14c835b097e04a4099830917fa284a099c2710de216d43c392c9071e302c09995b50282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27da12cc16b026a096416689f7061e05144ed839514a62aacb718e1924da229a166c25906060b3418e8927124a1aac1ed91fe863b05141878135063a0e566508ab9181d0c7618183db225e26f44dd86ab23fd0b3612c816b157e2d6c897814516ad09660b5825906060c3c09a81450d5a0c741668abd27de2aca166d12f13e909661bb813505fa096429082cd028a2c6458e8aeb072a2b72166cb550599148617e814507b6514c3e68aeb15ba2cac29047cd859a4fbc1b2943d212914862908aeb24062b72290cb4f059b2b5c3b38aee84b304d412c814516be16a48978b53165109661818377026a05141ed945304b2248435591ff12ca414c4ac42598ed22ca20b5c2fd026a1f34188825913b6294c4da8a3f14524cfc0b59439059909663e6830304b214841bb81350ed22722290c145062204d4290839b96be2644202839b160114860a28311026a0e4e5af8405159d09661ed831104f20ddc09a86ad1666415c3c286df12ce0bf4188814507b62d9c0c388a31326096450a8a35072e148212cc39304b2212cc2f4b67942e28b41ce825896bf2934551948914712c062d48acf0f1a03fc8e48990959f16a452a8a2d2fc6291a3e6c7cd15561f344ed8145225e2a8255cd33517b11f360a28ab906061f343568acf13b261d42d4939d05a52b3e0a28b5f27de27523e6cab906062b3c4ec830315722b3c356814505fa03fcc3a87cd2bc61af436f93bb15192b3e356814504f20ddc5af93ef159e0d945804b5fa25e61d23e6c1871502289c51e87cd0a4a4d425aec5a916a5259e0c389c5138e05ac4b34b59974636ca5aac5a927de27649ce8aac96a74e748ee8bdc96530e845284ab9828a04d45288a4d074344bc4e44303827e0e841818135062a27dc1888315103f278c59489e4874304fc1818311026a0f941d08a3f14a6276c5538393103d0e861f283db028a0ddc09a8311074228ec516836515710e86188881116a6207c137902f06ca27241d08a5496a7514c90189c9149a16a49aa8a1696271da45e148119022275a40fc26f103d212e1b28a168ed30d940014303827e1da4555876906060c3c4fa876906ee04d4528884b15491da60a28b5306060b1c1bb81350ed22c4c526884b15391da617e813506060c3c9f7855f13ca293ca01864d0e661da25a9caa1166b44bc4ed430386062cd451e4b4f86ca617a59ac145060604d45558a5113b22a9454f8c99267d0c0e0a28135060628b451f93ef14710c0e0a2813510322cd44e4830313b5206640c8a4c966b1d9c2af8aa7255a294a40ccaa113aa28e440c8a9e965b2cac56e839716cd2cae1c995bc965347744e04b1393e20c3c51c4af5a93a416a12cc18704b12ae6137902e903f0f6c81a4395872a207c2938400911747744ea484b86ca212a12cc25902d6222a4b3c25915723eaa4b2c96512ce47fa445cfa51116546ca898fd3206609147524ab99116546ca898fdb208e091475748ab9e22275209ac1450269079e81a8dbb017a39a20ccc09b05e5044e089801903cd04d609f83db033204d445589f11446275412c83e5231a3c4481a48ab833204d4451c3e513e2288c4ea8b1314710c764558ab885a72bd44ee4199827e0b4c0cc8a2913b604ac541918d162a2aba0ccc2d306220bf40cc89c513b2157c399918d13ba1d2445193750d8e275c35684d1139d0666169831105fa04ac18e81991456289ca058a1c83330664add886f0c7a2bd68978aac83332a140cc8a80863b4634169c31d147e0c7457a89db026a0bf451489f705a62aba590d5d915552bd609a9336863b0c748e38af5142a271c5208b17825628cc58ac63d260d2bd618e91c7026a0bf41ed83e515ea27044f0938f13f12c4e0b5839d04b202647d295131d492bd658789c513ba2bd4c2d4b0f825616a4584852524e628acbf18a1c96134f345429351145512862508a7e863b04d418e4769a36e1da2169c16b05a52bd6ae889c695c7275c79389c6918b00740088009003229a2425c26f109504d60a2813f062a04d446289d9062a2a7c187831502562aac2d48ad3955a28f4bf18a80918b0c3c09a88c513aa0c54187813515a6231689793ff154228e4432caa301d6231242ec7672bb104d61878877062a0dc41d496f7026a48f48ff95630b724c542f590bb10c904d618a8ae313b22b8c4ea8877061e1e5408483710752558c17e885d13b6275c4e38135139d2b8e1d48275061e0c545718af519362f5c5d7839d28952bd618a830f15562a9451e85a915db4d545134ae3a25e1e541d4830f10ee0dc40329563021229f442ec85d2f0d04d63a5813495a7276cc1589d8959b0a34a7c4ac7852a07a2562cb9f073a2f4255dd355155129a6b7b8b86914f4cd445349b5872e0e4c5b44993a3ba28ca427c84f17d126468ee8a4092ab27244e289dd275a275a4a1c3712bf1245e27289168f8f60fc3e3494184f257da3e6ca2713ea1f3451e4917a39619dc7b948f593ba271cc2189c4917309bc45c48e5875e5bda28dc09d0a3522f626b95b09173098459448a7a7de2f7a0d7cd4b1caa06bc73a48a58eaa4a8a432c53d0eb246aa0f3c1ef03cd218639591ac90bb13f493a4855af9a55f228dc4c50d96146a429c56705de3ec44da484f899e5292426cf2520d9212e1f2902e859341dc16490a28da71bc436944cb831e132a145c6670515) (ReplayFast.packedGroup 6 0x1bfa127c0e3061e04fc4ec40e381c60a045504169874a4eca071c28101c60ddc9bd800281c709d43d4810505a61d5c140813f026a0e944a18a9d2c1a288c90386c7013222ac46388c9101e46ec127816901c60be213ac281020a0ddc13a8aa285a70a041878a9e85030a0416987a9062a10141b8939d06390dc62d38a82863b2fec58a8b78862b04ac5148b1515050b4e140810506ee09d4557428185a60c442d4810505020c549ce8405142e2c545234315862a4f946004315ab8e32645544281820a0b4c09a83a512860a043c3812b021216a4a39938d10de21c431e91d7143a28946bd879d143e1cdc2e3831d14410a061888105074a0b4c09a894302560424a398aa9050228ac542938d0b8e21c443d88750cba1f8444c93b90b860184320831515360c762dc85672f510c5639b8bff23ca15b499c42d386220c3c09f840505a6289c58a8a80862304141bb8275826a0eac1f382750f5d0c3e1878aa1061e04fc59a430f827e0c44187876330e90c46188813f0abe500c43891d70b521d8c9d182d286230c3c3b1813f30ea04fc897882d0abe500c43a8899225e0ddc082831d061e04fc1e0936b0d7a12844e789c504c256a2187c311027e27541b8830f06220c521b8c311027e27541878311020a2a8c1d28135114e288c13a83a32c2a41c218acaa314461484526430f862204fc4ea8105062a0c3c1bb831d06222a74526837726f658343e68a22862b0c4409f89d5020a0c448c68a4d15261e3418a87e7124d0c5639885ad2abd0c462af940310de47a418a83110d5a44bc09f895486230c443568135020a0e948978763027e229c13a8acd06e21a1c03886891746370a1b8c76328aa146218ac105027e0c4418793ef07410c3e27e8377063a0eac2e481350212558c3ca830f2c664f1c9b5899503e2037c22c85e708f10c46897813f062a157ca0188710cba4f1c06c8310863b04d44a04315a7de44bc09f89c886235af44e94105828a0412140ca85155228ac4c78a90820b04fc08241d984c21b1cad4410583b20a040828bd915c210145e78a3517bd0a060ec8a3903b20414140831106ee04d4afc83bf138e2c5c50a43119476271c50a84db0f0e47ac8fe428183b2041452041d983b22a8409f82810f0e0764511933d13a90a060ec81051545076609f828103b2276a140c31103b20a041bb8135062a0dc4afc837b027e47b44e4855506390dc609f8315062216a40ec89c9298e2042188c5a903b204141408377026a0c5418882792bf20e9c1bd88cd23da2714467855d0a36273448b89d0862b04140ec813f13b90c462d4813f06210766092810503b20e4c45141d986e20414140813502560764541890b13ee24345148aaf09a2169c9a88275133e0c542ae8a8f122e29d20ecc12b06e2041414085a901d604d458485550a4a0e6c13c8fb1073a19e40ec87810ea216f43c3924725f6134450e45bd922257d21cec9e113f22c544f5439b9252491c55d8a2a86e30494082837113760e4e1cd839286e304141ce8aaf14521d3c1b8439d820a0c04587410586ee0a048e38105073a2c4c5ec439d820a0a0409f91c7149a222c5504105826a0a0409f8753238e04148d6872b073a271c51f8a2d142a16a48fc93df273d0e7609a82810ea604142b3878106ee04fc2e49803238e0bbc14985b9246217544ed890b14520e749da91bf2872259c55380d90b7a0f74aef45d5a38e480c2d489c911ce285c8df93551021041614091c7020a28dc51f8a2d0aae4622082c105026a0ddc140813f0ea6471c42e85d5103209e48e5913328324bdc052885fad4214c629880b7017a376a42eca991506276c42f8a289033471c09a85d52bf20dec8e389672ece0a44149938727c2002c9ad45d584b224a440885d510e2475c1d4935523ba285a1d4c9d312c2272218ec99d24050416140813f0ea6471c08280d90d5a2af418e943f14410c7655e85a9102250fc9aa89d2820b04d41bb94b72cce04143e0829106f6259a140c13f07520a0440c828107522aac18e89d916ba294218ec5a9063920665eb94111942328c3c3874f159d0c764ec812b15a50a061d48a9f07522aac1d4831d147a0a044ec431d95560c742d48ab8875304fc40c8a39075220649ff8aa110ca275240ccadd0abe0ea455f88f510ba0ea656b987510320424ab1831d07522aca56bcad715bb44bc4e34ad7a25e1d9c4ed4acf96324bec5d74abf9642276a55ec9db147e2a9c54c8a290b4a4d5255cca3d154a2bb44ec4ab3aea61e542dd93c724d245e251acb1516d127d66479689191926ee4518a3e936b45940fe499d85265d9c392877c932707a490682ce9323199caf04967967e617cab98f2892cb55643c0495985623cda147c11308ae04440118353051e4fca493d39f14452486490854f083e0432490d0e90962167411743a7826a0e9c4a148a7826a4f521b8c30124e50c761b8831c91472abc52992c113b5212e2b688a4903f1d542b69760872b0e547c047cd872e54722d5cb2d15d62cb45b9839d1785148607f91b8872b4daca6b926a83473e5c83c81a31b850c7609a899c862b16ac553431193ba2b8c4e240e381c64ea2187c37107521e544624303a0360ca47ed42cd89a2169c98642598b4e169453d4135827e04d20b5caaf1556294c5508a830e9255da09ac259062a0c440b58135103e)) (q (ReplayFast.packedGroup 6 0xbd2007c90d001e130c47489010042003c2dc973d0f0a005c2d4801d0fa25afa00ec01d11dd008600784c311d200740a3401789862422007c81b004202bc00780170b6a56d403685ed0bea0954261867f020a01d42ff873d07da42dc6e390ad213210b44c6836112c6613c79f4105820a25fc07180af0bf617b41f889310d710fc6082881912fd041608282551031041608284c31da225f212ac0af0042139c7af4105815e00841f683f104aa041427384050b66121a202c5ed0bf625d41f7c0e30d710416082892b015e00842fd83ef0bea1b9cb6c4105925602bc0a0810484ab17b423485fb0d62095423485ff098617b439e83ed0bf642b435c80e32a8d095646980af898600841f8801d015e0954202897f12fa25dc4ba87311c1625cc27d88912ffa1af4286440591b6130c27d825d0809143612a80af098617fc2f6873d00420fb4856850d21663e8c27295448a1b13440574081810256a227dc5ed103a095627d88db0d5a0bd412a84fb09861016591840489f717ec2f686b308d202bc261801d001e0fc42dd880f26b212cc40d850d134a26f44be89a9117613ea286c5ff098617b439e85f50cfe007485b8e79015e20942af86510ba2061c438865d23ae20b44bd89b713462624b6d850d2b9e25a2416c3ed215a18240ff864b12e60404085827100f63e6c8248215201920962d285a9134d02be261882d135a02bc2ff85ed0e7a20942fa880f222a21e485b482d803a209426189ad015e25e435682f511b6094c2024825898600744d680af12f224ac46d825d080b130c2ff85ed0e7a1014824481d8bf61ac240dc4c31645206607185fb0bda1aca121cfdb208e090c81a47e5992239e23b3c37b0f821d7c0a54105804217fc1f785ed2db2041488044c3921a1f94467801d11de00843b38f7512022064488838f09865b3c17a86ad11ee2c5446d48198ece48f43f2c01d11de00843b38f7512020fc446d825d121a16a43f2891111fa22441bf83612f3223ca3f2c01d11de236c3d7890c8ecf1d9c00e88ef120a09c448681411202136c9c6887b10ea20cc44c881912221d4c40d87e511d5206e4ca92192bde23da40cc8ef1202136c9c6886f23d2049c46d4767803a23bc48282710bf617b4467890d0d621d9c4808949025623aa408c4291b71203e01083ed07e216ec9fa47e5af26236a3e6c3612a05101638a87092039007607180210bf60fbc00e85ed002e1ae435993bd129610123d7c36b25e91d9e01083ed07e25eca290cf571ec60ab477344e18e6e382a202c021194a138440e437986f22b245bd838f16d90de61bc838b2a310de6579838d15c90bd617a87670a4228444078a0e85eb1d9c17a8a01142227fc1bc89fd23ba04fc4e1437991aa235c2028a130a424ec47d98a0923be280a17ac76705ea0f041bc47678a42173417a8373028e1ebc17a8a1106e628041ad8521141e5afc184887b10661d9c1ea47afaf6a1eba3e5c5a923a90bd62028a130a4228442d487e514021f2c46a82f50e56204443891d7240227fc89087cb0a4228442d482f50e561f94500881110e2475c90089ff13fa1f34bda8a0e902314842d495bb282a5d249f58a051406281cb318a0c8f9b157ca5a96be8ecf26cc4fd42f591aa28443f28a010f96148417a8a090aae4314438887323ae21ac3b38a0f0e625b6caf889ff224227f23b3c52105ea2824862887b106628443f28a010f961d9c4fe87cd06c25ed44ff47cd8fca2804b8289fa8ecf148417a8a09218a21ec41988d514221f9450087cb22421f344ff42f58a4228442d487e514021f2c08185cb0b721d9c50787530ace485c1b580dd102203cc1da83fb2efe0bd486e85469023280429089fd10da0bfc8e68a0c8ecf284429088110ece27f2408c8d514221f2c2909121101f4fbc4ff47e5827e1f2e29087cb225e270a3e5c7cb141d1f361b096ae8f971ebc00187cb104a28023e5d1c714220d944ff47af880a284a3b4d1f1280510163b489c30a421ea42028a05162a27ea3b4c13f140214844fd838d136648ec5084583a5aa0f4a290ca0b103614842c1838f142260444fd80990d111d461b5906c8b07160c50545219426282c2c1876913fe1d44500852114211da63a88a01141646340a089fd13865fec17f92388ea30514505468986d60f4441480ad23d2304a2eac5a906c21f922dec5a92ba90a261448ec48ae343543da451b898a0e3428d85730ae24b3429793028b0705044e14521a51a27ea250c2590ba50efe21b84430aa506366e1818d1f910eaebb49047216a1be485843a9875202cc05d8e4e87533ae40608dce874f36fc6e043a5917a1f2a1d0d53319d10e761018ddf0a0e38821cdc21104163bec2838fd48727084c1058f5486ef0954a8e43718f0e3de218ec083274a43f42d04315a1ee506a188c0e304fd00063058000861f149498742d38b521e1c299879c8317062ca88944c85373c742c182b105363ba2140c7552a4d017e0bd805e84eb36641518d6e849f05740ad8478826b4ac49d54105a6162c7cb0940e3828a038c09f89db049e041409f80e304ea04d41bb95f9074a1da457542798ace606a127c135020a0ddc13a827901c604fc12795f906f60e949f287572bee27744e689c90a6615746438861075109d6071813f13aa038c188813f13ae27744e286c704c2136c9c688751132) (q (ReplayFast.packedGroup 6 0xbd20aec15d05e91aae35582f4844f089c17a46b383fe1aca458c1ff116107be0f782f4920b03ccb4f490186da2be247ec145153923e61b1800288070e1420148f7870a24d247ad0411e2a0b047ae48f38f0e0dac7ec458390f64dbc41985828a5f12ecac6852f259923be469877e854b0e741528efb041637823ebc2a51bbd0e761ce8e2d0406386a1cec21104163f321cdce29073640a43eb82051e02141c7f7439b87360e747e7424f8d3a17da007c00f049d23b6007892091d7003ca3348e9801e29a2429c00f10a523960078c6c9183003c460412f801e04ba3dec00f0f791f6600787d891bf003ca3641a1801e068211bc00f046d08be007822e91b7003cb25445f801e117a46cc00f2609235e00797268edb003c3b648d5801e5312469c00f2451233e00791fe919b003cafa40ed801e03b2386c00f0e19232e0079794917b003cbd148ab801e5e0a338c00f0ce1229e00789aa9147003c91b4891801e5c8a23cc00f08f1222e00795a490f3003c869486d801e4d2a432c00f275d2186007938490bb003c9254847801e4872370c00f22611a3600790f088af003c22b410d801e0432301c00f21f517de00786028047003c01145efaea649a20d2c5ef2dcd068e0d185f7034a069c6d345f7a5063dea2c8c2bd20f90fbe72a8ebb0162369a180c3010d1a3df2180c2af05663e4a147d38b06020c1c5174111801e007c4c982cf03d2034485d879701c216e4088854b021225c429f945d0bf217cc2f5854f0a8a458c9c183ef0d7257ec2c8822706860224147927109ca013c38284548b23085c38a8355220604e40a343ef8bf217ac1f74111801e152c2a280550222443401143758a5259fc57f40efa49a1ce488d9069237a16e400f86e106ea5d9c894875701de1e042c888472f51164600784fd0eda18b431885910bed1b8637082f4908f342c67482b519b520b630c8c16903b2074685482585d261b4baf481d99d20adc697481b9eca409415b90488a13142477d465d8cba32f227dcefd09f6180240cc07513e9205e1b98dbc8fdb1fb472982ab1c811fb614e82b71c911f2600783e301c64674aed82f5003e1f24a2a92e12ebe159c34b87ed0ae91f263e4880f82364f823e8cce91996083c68147c987c6038caed8def0c3a1acc34986950f911f2e8068f0b0a0e400a3e4c0e305ea1daca9485bb022e16823b5ccf319fe081466447699f36082473c46e1ade6257c3598697074119fe73a8f970412402232ec20519c119467a28f591e8e0a7414f85de89f70ae415684fa8c033bfc48d45ff908e2a5a2fdc63918d517de2348971296e33a46658d2b043a088c0178cf50306340a2fac00f1f6257d22f6ccbf19ba083c67745df9dca08146ee45d3801e598435985fd0d22592a299cf510426389a293c527040e2dda293cf8504163822286c5f92c3e41a43a144fba91e403a261c4fb098612ec2628c7089f7131c26984db18cd130e63e84d118d10fb63d391a487b31cd47ad8f62803f0414299801e8707132c7d7412b8b52157c3b5401f92160e0c1ad801f02560f64261837b121e238493388df119a241c07983ec8987007c485838306b6053c0aa84c30a4a13ec3c386e10bbe478a27dc3d9121d130e2d4835b029e05542e9887b10660f3c17e924c87b304ac00f890b0b520e0c1ad83d909f61e349f788b70a1a03dc9f7852705fa0bfc2614527879e1da441485270a4a205c86488de8a1b053c0aa8923123e159c8968b11249913ee09588cd02a6055495088e687b31ea41bd84fb0a1a24641ec8385127914361be837f0a1a245227dc15302aa0424980412b82aa053c00f890b09f604ac47345df8e560bf4775412b87060dd400f85fd0bde04ac35c453382360e0e485801f0bbe17b446688e702aa0e0c299890f01ee480c46f45ed829e055427d88e68bbf007c2f685df2dee0dec29989250c0217f42fb85ef0256265c58a89508bdb007c2ef97150f0a5bdc1bd86010bfa17dc2f788e50a6625744a882ff23ce232c41992408a670dac29945df813e243a299c5330b525d622eac2ff128d0e0e1be837f0706243c286c0f7127113ee2ea82fd06c21f2c3958f7102363baa261c15102aa241c46f80f32f71126e93d954a83cb07941af8ff887db1d5cb7d43d992de03dc4ab401f803e23fa07bc75f02a205541da80f305f5027e3ca9714803f01d40a781552eee130c00f859f00ea0fb48818563028216d42e483f10e2a5ea427484df09861e54466890311ce236447c809f11e1007e03a83ed0ac6050488185b50b92007c08a83f112e211f438a97a8803f01d41f691030c02007c00a85b12a7e1d4c599934f093644141ec82df01ed0f660a7815507b1126e2fb8015093610d421144c3898604121ecc3d91e390fb630085ef07d9041608288ec898723fc0a088cd121e242c1b5898b11b1101649b892c87e3046c12a43ed8e861f2479043d9829e055414dc29b0bbd09560a9814f2c1e0f62082c10501c60bd40a9814f0ae904161f180e305ea054c0aa8255069e0fb4082815302aa0d3c49e815302a249621f6c36f06c625aa1eccdf505e9095607182f504aa0dbc485425581c60bd40a9814f02aa3e1482c8df5053a0f64836410581c60bd41b1815302aa4942057c5e728bd01b64148831015a483cae181308043003c0a993d6803b084c7a7401786ea) (ReplayFast.packedGroup 6 0x3c341558f18865b0aa467140db844a036c08d80e3044617844d3429182065dfc2a985472c42211c31b88de81b7005c08d80db043a089411180e3188e0a4408b9457065a0b546b583b9281a17cc39287272bf611643df432d80ea0d6c3ea87f5134608ac3a286d5103a2db4196833a903b5a2c9f78b748dab40b45c2433b9716498c5c4429181c6088c112821d01b6046c00b829112790a4e8638d2085230a4418982db05ae0b5462385cb0206047c1498fdb0faa40d47d58619105a1dd411d914f0daa463cc128d96852708c45974291988e0cec148976705261c9cafd85bb24d256cc9a783b913465f340a545e1821e09c42f0481b9f2e3cd416090b68feb3d5478582c120191f567b28f1b058241222f0d5ed021d03be071893c81b7036c112811b01de493206dc2250faa036a0cec71d28a9036e0718017043a0894111874127c22d8c40d881d0232311cb2287270bc257ec8b1907d201a3e6c8568e7908d2067406d47d58b72046c9f0924d2bfa45123e9c5c905aa0b7c90d95e50ed9033601780cc8bc3324cace825f2f562ea439b8bb883d734ac37a8d28819b01ec06687d50fa61fd44018d430bc207aa241c48324410cee19d942a93571c84b1749a98d56007c60b8721228a159c17a49a7b09a3c6a4d2cf5d202a0aa478a4997823610162028f6f132e419a077d3e10f6e305c2b380ee934742947c482c11e5d267e7ca8f33055241824cecf9521660b04799499785823c8a4cace55204a02cc75d49938d5a043a4c6c4c514f126267f182ab201920663a0881920f925fe09283c1127b01d40a34939a29a186c35c49339e8a0f6415682ab1dcd240e36f960a83f714340fd48fdac160eb445093290dbe450a448c0df1265223e9db9757016238da42ac61d0d651e663cc81f68baf1c0ca4285d69047234c1fd481f8e261dea3f3c6632cb917be30484290c4e223a28cce4b1be20ab473c441d9e36406c156904886fb5bcc35c43779e9a38041028f5c865f400c73682091f1d09960848890821f043c2da8a9d0b722a5455387e70805043e132810f15390996197814113ad043e1bb8aa9021e0df451d918d149e09940718a61144a0dfc20e437d84ca038c5308aa7065e275c08187e706ee2aa41be8a4f0f2a0ecc00b8a252e0a0e144188d0d241e49a4ba48a8a86fb09940718a6106fa107613280e314c22a9c2d487e7220e23f428c87a0821f29fc13280e314c21f9cadd887b1066043c51d97051449043e13280e314c229fcadd887b10660cbc4eb87e706ee2aa420e810f2d39107619789d706ee2aa41da80f32efe29fc26882650b9a2a9c3f384fd0b2e2a5499094371a1e005cbb58a4e84cb0cbc4eb95dd06ee2aa419789d704ca0f045b083b300ea2a7455385c9086229fc2dd841d290615142a192f9123e486220ec3771552099403a8a9d154e10c453f85bb065e275c1e08b61076624f40819301083a17bc42a441d86ee2aa413283c1231a2d82132c81f065e275c55383771552099452789392231099619789d702822a74530826506fe2892132c43114fe09942d487e70f42107428cc72b0aae157454a851914e1207e197813f13ad1f9e19789d70fce2a9c1b695dc8fcf2a9c071836b14c1100e86287372d2d0cbe4bf8a9d028a289404c8a610716441c1bb8aa912fe2a7403a8aa7024a240c1b596e908062a9451d87530ad65bbc8c684b3149e03fc3c6939f236a1f9c3f582fd060e208c3ef904f103e1e044f9832f2dae236c14e806124aa3a040e3807892ff2a9c4bf8a6106d62894036c38b013201b4bde497f86ee2aa455380e31312471c4bf4989a25e2a924bfcc75149d207e40f899114e201c44f98063060e369247ed10726dd0dde1bb8a9d11fa2a9c530836b0282275c4c58a2486ef2a9c2d4897f01c604fc1b789d7273a293c1b98a2507460dda4bfcaa714c20dac97a8a2483ff07fc8b645f583fe5f4a2e9c1ff0ba506960ff81a485eb17d417a43ed83fe0fb218ec1ff063925f60ff9712801f003c17a431583fe0c524bdcf4305e9044e08982f4918b231417a48e991d20bd2071c0e305e9230e0ff88c288d707fc235416d83fe05b24bcc1ff2cc1257e0ff895e908707fc421446d83fe11b24bbc1ff2339235e46b82f48edb1db417a497583fe5e124b9c1ff1fed25be0ff942883ef07fc0fb496b83fe484a4b4c1ff17a5259e0ff926092c707fcc1c48cd919a0bd24b0c1ff226925760ff950492af07fcbe8495583fe5fb24a8c1ff2fad1e9e0ff87a6929707fcbed494983fe469235ac1ff0d69251e0ff97f4928707fc68e494183fe455249ec1ff241524e60ff976c926f07fc835493583fe57aa498c1ff274924b60ff941e925707fc9704929a78e0bd2493d47705e924960ff9110924707fca3f488183fe2202490c1ff2a49247e0ff92f28d7707fc35d491983fe52320b0c1ff02c1245e0ff9140922b07fca10491183fe42fa487c1ff231524360ff9126921707fc892490983fe448a0b3c1ff02cd1a9e35382f4844b089417a422184420bd20adc15b05e9241e0ff913c8447088c17a421d843a0bd210dc21b05e9086610c82f4842b085417a4217842e0bd20f8c1f105e907ce0f982f482c707fc0b1427d83fe09f213fc1ff04fd07d60ff81f48d4b1a9417a427784ee0bd2356c6ad05e91ae60ff86b883f707fc0fd46af8d5e)))) (q (q (ReplayFast.packedGroup 6 0x17d4378867908d20cfa1c1c3bf218217e449583bf21820e0c1e6c4690be90e0e0fd89410cf21bc41a883bf21821c7c01286212ad61d8c0c397f1122a0e0c3a38cd51bd2081413c8f0487070d441df90c10e3e0094310956b122a0e0c66b827886a30efc86085f912560efc86085f51282045c0fd86792fe20efcc1a829f06a21d8c0c383cc86a30efcc1a892d00760d446c543bfafba07ea1a8c0250c4255ac496803b306a43046578d3b0e3e08146bf827986a209e42d0402583f61d8c08b8941030e24b401d802500125fc448a86210b1226ac4ab82910bea19e4234847d077e0a7c1e68dc11b16367c6ce8d3b0f1608146d086bb1afd0f3614f84690de20f3480b874720250f363788469017a391c3a38e42877f2504496803b03f62454bf882910cf216244ab85f508fa11a43788763030e002438c86bb067e0e0c1dc87471e0a08146f443b99aca081469943839e0e08146f6433f9e2e359c3a38f1286770b949db8dc083f7045c48a9603067620bc0fd82fd12320bec1028f0b053e3f8a19dd7f1122a1d0482a91472c06045c17e962307ae01d45b09295028d0bee725829f1be10b666548cab0b4107ee49680092fe22454310837303f509e648a97f1052224b401d800704f2250208bc117023e255c38f97f105b2188448a89ab125a002448b82fb06b22d841f087da85f701d41eb8b61028e0ebc18d87da85b30ba408b811f12ae1c7c2fa92690e3a17e42f98621122a5fc44d58291125a00244a080750cf20b645b082fb0e321bbc195d7b5028d0beea95848285cb4edc56142d98cf20f843c0853909061c6435d87da85230a440d6897713325d7a13cc5850b76252c1f685f51186547cbaf82790309093e316824e8523587c495415f8392057a111c4970d35087619f8798833b1fb40ce4171945e463452140ef95b2463457240db8dda511a022c0ef0b96087402280db0d56007c00b810304565dfc08f88cf008a311c0b880db0d5a1a9411182292ada1684042944509321c62115c0f310fd08a6393879a844b08a4544421d808a089406d83332ef61a946b58727043a1724356801f0d5617cc455811f285908a653e84b514dd089606d804513520894407406f884a01ba10ec225008a038c19983b905aa036c4d4880e82e301140718171045608741998614843b08ac06d801f045223340b88711008a1ab410e82250446038c3808291062e19e418d42438462090a148c7270e421c9428082d905ae0a34149807506b60cec08d977f020626743ea811f0a8e08c42a985550eee0c8433d88872a2a2ef4a3a8b7109922dba115c22501b6011400f8229119a1c84407422981b60114355822501c617cc331865f0e7e005cb22832127c105c606d8705008a1aac3528225003e217446588cf02e21efca2b87272c8a35ac9f0419d9bf20a84703417588de1e2a0b8c85d2aa905ae07983af05f5009e3b1860b0de21ce44668625114a108432a91cf110a1fcc0ac80271a85035e00f88d70339011608d80db0d561bc4112801f01c6148417480ef008a1d8c46b80d72ebe17cc38f816b119e59343df8705249a05d411581710452307c14884cb182a3cc2148cef705523eb2114ce01016604ec74241718456036c35680d7044a007c02288d702d61484baf871f0f7e1c1411180e305d203bc2f986ab119e49340ba822903b632c43b186f105220b940608dff1be618240b8813b1b910b960608e028523089406d86ad01ae007c02288d702d61484baf871f0f7e1c1411180e305d203bc2f9924d02ea08a40ed8cb1005a061c3b186f105220b949c08dec85cb182c6a187f910d2195432d862908523842148c0c10457036c06b8225003e011446b816b0a425d7c38f87bf0e0a088c07182e901de17cc35588cf249a05d4b2687630de2269409d82f504560b94265829085eb37dc05a8e7e85cb37841548e2c85233c5c154901684573e841548ef4845303bc071816b0a42035cbaf871f1142089418b924c832b29ec26884bb18f505d62e5801f0eea0b941898185000e004402e823682d7005c29080db01ae5d7c2f980450ec603bc2e582e90de20874112822301c649344d387730eea05acc0d82e502ea3d547cb8f41032a08a44f0417582ea37c479a84cb1df105d61548e4b070641920b5c5cb01c60ee40b595b702ea0aa472590650166132c75b8faf026e015a0bacf551ede0cac1158a1682d73bcc6f88f3509963be4ae680bd1ad1035e00b80e30446036c35286ad0d56148417480ef008a007c39c88cd01ae159c17a8317043a089403a816b0e0e1b6c36e86390772269cadb899f04620f3444b84d12a2905ae07780db008a41a42dc82230d5a1aac29082e9003e1ce4466865f0ace172c1128719104e076c31d813710bd035e32f85670b96007c03a80f3120a208cb8d863709e21c62022c0ef0a42036c35586ad0d4a089411180e3002e2074926832105fa03cc3a094550e3a4db406b85cb05d21cac00f88a1008a0bec1bd813b10be16e40b59055077e5e320b5c07506b615540b58a6517de12fc6208401188905ae03a835b079e20ac8eb879f02d5011607985b90b9606fc0ba82dd05225dfc287910f008a008a40ec31b24991d1605d80b51a711b5605c888e8bc35d5c06189b0896f132425b8a6a8a430894202433b86f20dd4294837f12fe2b52196c521065a) (q (ReplayFast.packedGroup 6 0xae46f34119803a038c1b985f5023218746d4802502c2241c4a8800b10ee0a5c27d8efd0c0204841029019053e408a090c4fb0fb6394a08cc0e3003a04641ec81210236058c160850882c7038c0fa8ee48233038c00e81750bea151c0b18119104904860718121040a06bc2fa8373003a0f640ce8f452c8a0a5c773800b05720f84421419d803a038c0908205050e046c4994121835e038c00e81750bea0dcc65d827f02420464b22914d0a8e0f840ce427f803a37dc07181631bba1cd40fac2b907c23d1a0d7c0e30bea0dcc00e8209040206bc0b1893f058238f20d7ccc102ea048408c9645229a3d142a382ab1c7905d62f6865d04120804661416381c617d4baf85b90a8e158430c83732bb60074b1783e10a9219448e582970016102a00ec3e301c604fc1f283dd003a230c0d6827b294e1c543898709029e1874176890d08da058c46784512cce001cad693b303021f540ba81af158105d67338d411c1e08fcc12401d84fe0f940a2800301c6082c09f81ad0e1209ec3898715003a1ae434a81f5121a11b40b18951001258dc3d3401d8416084c30e861b0f7a3d2c299801d294600c40ba427f87ba038c30c827f021258f435c427f81c60f7430c86b50bfa0514001820b07ca04fc3f3827f0e261c540fa82ed121a11b40b1890911861ae42288007001256b434a81812c6e0bc43f184230b5610542ac88051b091f9e07183dd00060f9409f87e71212529a3f3c6190d6a17f410594a7122a06c417887e3082a02445628b0a8fc73c0c7f3829f1fbd1f6e27d891b053e39223eac8051a6d17f646f85fd0d7106760ce87ed1bf51f2e6738ce90b411ef67bd8f9b0eca3e5a3dad02b04263d723d9c2cf01a207a23d6cff110b240aa299c5330416081c70247ab9ae6081c6c347a7a00e1f2c0ca45ffa7e217fa3cfce9d1d361bcc74c47998d2e0d9c0fb478b926e1682236c61d007e058a00ec7ab003a082c1038e0282db11b40b687c10d76150c4c247458e2a148a385c6970ddf187435c43939c3a38bc1018e4c83eb0e4c0714087926224d404381f4803b007471246d5922e0024a86469b82c2148a344c96d0f8919563a985b50ad64b6c45e87808c431d4ca5e88ce874750d42cd86df095222bc1d146158dd642aa2fcd6bf23e623da2f7c1411609178e37985ee819b082406640938412024a2f0c01f11dd14362f4850c818f09a40634199898206622e0d1610a450b9625982e48af702e43a240f781ee23522bcc7a700890d9e3938366849f054c1274571925601122b0c94b0089151e4a480448a4737d4113449185b64fea22cc1550e4217da1dfd4f508b1031e26980c687471ef446f4383878a410a1a8c38306a212421c1c3510282050c2e68c5b07460e0c1a891e1147d0e8e1c783510b6a050c07583a30aaa148c2ee84e71506563c54743a386a205040a185cd18b603ac1d183510b6a49147ba8a7508262a3a1d1c3a30af615e486b43a38b821d3c3f187e887070d444fb826b07460e3c2da92450282050c2e6838300c60e247ba92db14d612ccb9f830724ed0e0e13583a3071e16d492280711b76365c00d8d630132026c1c18a1e874716d492280710282050c4e08b1b139a2e8c23a8dc10e1e139c6e289d10d9627121a8c5b506a24b6c2b58f750282050c05583a3143a273c12e838d07820264bbe8ecd1d5e0bf48be8c52874705041d1838f071a27121d1c5b506a249141d1856b1eea1e1c0a083c101561ea41798ecd077a606c0388d6300c66094a2c89ec86a305040a185cd06a205044ec8547144d0d461df83508a8f0dac4c5452b81120d2a276c3bd26650e0e7ba812502860e0a1d1c141028601d41d18f750ad613b41b588e115b6606c0388b5889db0e3c3c38a6b01364b7c518981b13d209ac3444463a51a2e4a1d1c5cd07110b0e3f386ee845b08b42a941438282050c86f845d0b6613b488185dd0a7631dc8804143858605c405585b309da050c1d18ba5248a3b6c2608b948287050c2d984ed1916491476d84c118c90e8e23182c302e2614c0a28afd189630d43a483a30d9615c43d94463b0a6050c1618aaf155605c45478a290e920e343658815119246ec3da89da82e305c42314521924637d2161c0ab30a601d435682c3161a0514762836d14c50b0e86f814305860bcc0a28a671432296c52b87870e921eb2161c0ab00ea1ab4179852082e33ea4a9c414382821ab40b88143078216cc922968509da01d405582f30a42276c53a8a8f0586130451f8ec1231a0d7a290c36d1d890bce87a852b138905c60a184ed0b664914b42985300ea2a345398aab0982050435689d906da45ba0a1d22d0a7a614c0b88a631556038c8e2814314a227644a98a2682e316cc9229685028a050452d8a5714ca1ab44e5809b09820bcc0b889531431143e03a82cf2a7e1d0225ac6330ac11006214842f1b06081c6b843ed8e3a1cfa1b3c34d30e10d7e1b38a6506be294a1b3c36d06ce290a1d4c3a91c5e3a8405a901e87af013401043cf984630b42f18b490e16210219dc33f1b820cec1e743b987722eea1e7c7451aa90efe184824c877330cc56a43838b9a0d465ce89c4867f1b542f0429183ea086a13cc4af095a14ec9e941fb83a60a0a012c9150c4224b44a097f1007607ecab58025077e430438f835105220e0c656827907710a463b181870522) (ReplayFast.packedGroup 6 0x40321edc7b51c6d0f2e7d885f6873b43843e0869110b90e6ec1b8a7687272d342688b4a86fb39d4704818f1c2d0cc67ca82131ce50c663ab856b0f010b8e18c82ce85c300ec038806b09de15a443342ddacce44fa167c7b3158d0b168c381b28537189c26284d715ce1b3a14cc7170ef50a061098cc884e725548bf4241853254ea0cdcf971e82066c6ba41898ef206243bd41e39fc63c2c156900c82e316e44be414585fa0a3c18580f3281d04be7cc900b041239da03cc88510720244a6e40298bd64da2013c14502e200a40138079025e078c0978027015d078ead98742825f01e40a080290ea61f14aaa934f0f221e4c3a185e703c60eda08cc36f17d901e62da856b00f2007c01387532462046446d829b04e504662b585c900ea009c00f80290b6a1d4c03c82830232316414092310be218dc41192ab06260bf40c3986f02825bbc92a84fd0a0a09443958241059e2ccc1bd82dd05c6036428b846905c22bdc09783cb1056204c162938921110b861708ebf1d060a8c75842e1a7123a2a167c7952cce1bb40089424848315ac2e48075004e007c01485b50ea601e41418c59050248c42f8863710464aac189863902520504b7792552ad2120423e953f022a25c43ca87bb0296090457b82cf1d7909060a5824106ba360472b8ebc8483285c167824085bb17243dd83b702120d5c494946e8537009c03c8283062605043a9868884e7264414141e380f2007c01382830dd20c4c82788da83670a6c78e411983860462094c1d30251067ea4f89b90f0101e603c81718ad6009c0b840798ad6009c03a819f00f2089cab490df04e605140d98071062e4634885885e836715ac0d985dd004e00a40f18075033e01e4113956908fa437c13987730626051401382dd20ae5edc95486ed1002076a16ec5c9068e05041db427380ea067c03c822703c615ac0d985dd0ea6007c013878110ca5e8413984f308fa220c460866700e2217a139c01f10ca15ac3a987810b92437c338808904e64d3a03cc56b03661d4c014801f00ea01e43c082dd0f221e4c43696f52ccd0b760d980790ad61d4c3c08027269e470c62c41b3804e162c8e9934e80f300a44dc8773033e086c0f1856b003e009c2ee82dd0e72518cab48f2b0eda120423e8313036626640a08075028a007c3a980ab00f10b3e167823986d608e216fc2df18460d945f042df86d60d745fa40798b92037408a85a101161e5401184210c7e1eec0a58079025e356c6e980bd1d490b762b58029033e1d4ca5e801f004e55a4baf86a70be61ba446d42cf94ca272c51791dd148508e61ae8a5283c715ac0148753297a55aa0cfc56b0ea652f401385d28053379400f80290cce19cc46d8691003e379401486670ce6236c013856b0dd205c6a4c9568805300a46f2819f005237940b8856b0b1617743ca859f0b2e00a4ac08de5003e009c1ed85c92ad218444ba86830fa64204318419fa1f24d3a0b8d0f920ad00a6013856b21be55a2013d6ef0ea6009c3ca964c804f01d42da801f0caa15acb7788bd1bca05040a28621076e606c16e82cf1102086c0f1924500e20decb4280ab0e560bf425981430de21d8c01382510e1e4d3ca23878505c2599c00880d908461894014812f02e22f341b5835d30662fd20b8cd311a9e35442658d5e825f05c41b58af6805301c4097819f079620ac40982c5005235e40c78dae805300a4213419f80e202ac57b8bcd1ab104be09788290796279a097c82110a204bc59c8b3b167a615c593412f866215fc07f8ab1156a4b9c55b402780ea16d400f86550ad65bbc45e8de50282051431083b730360b7416a82cf1102086c922807105be5a1405581430ea6172435294bd2c9a1c1cab5812f0f22599cbaf878300f201c40cf80ab06fa0a8c01390631b3e405c75a823930490df603880ab1aea60945e6825d11f50b3eb77875300ea0b3c2e08523007e5caa167c7152ddd0a960a1810e850f33ec65a80bd198d09fe14385990b0e09fc0914287835e36a41748d0919b20ae4696427f924608820d7c1c302c208820b3c167035e5fc402241af82ce010c27e93470b32140c07094b682cf059c01d839f035d087e0458022833b16642cb85010a060d541ab83af0529059e29b854108a606740b381af12c219eca57876a83eb32e466382ad198906be2c38599035e011409141af89fa140cb12419d89fa140cb1285410a6e0674229844f0e2e250c0e380e3050506762cc8587043e048a0b3c16702c613ac2a08537073e00ec229894302d337bc3b541678b320114a5b803f0b3248cca5b41638b2a161c2434119838e1e0200ec0e3035a058c00e816901c622041b9891700121c24aff8697023216e41be853902cd04660b480e3003a22041b989170032002408c86970d72186407082ce82d30f940b1c01d01c6058c1b9888082cf1a5c35c861d0c320b3c3d980e103d213f43cc416382320486a5580e28233007434b86ef01c5007608c801d0a46048407189152cce059c0b4839d02c61f5c0718169003a048408c8523122a599c0b38211054905a60b181191ff1058e08c80e302c63f840b18119003a148c09080e3122a599c0b382a51c61059e071890902d2059a0b1c11901c600741058205205d0486071801d0232148400e811901c638a42918951268e0e6c53d809101c61a6c43b83930566))) (q (ReplayFast.packedGroup 6 0x39e408d83ca825f005c0228e7908be38241ef82b71ca9005e00b804500930f8c22f4017808a038c00b89151282242401281c305f63952022c0490089047e216900881ab0814824407980ea3c6c10283ca80eb005c10c8feb05720adc1508f0b1eaa25bc7f14049802e2d82019c425250d00b68b19716802f046c016801704323c2c0198ef3041237c2019c049005a005c0848033023635a46f88cdb04fe02fc30e8f330e2a141c4ba404988be36a4016801704323c2c9df8f1a805b005c024802d004a117a016c17100921d043b1801706e609f40c3802d2fe260d48608943038601d403c80d50de2047c1e68746823f00cc6d3829f1b45035600b837330dd01e6839829f20b901d683c829f20c900b61b9801704fa061c0b88049125e03640848219105a5d7c17485471256251c683871f08d2120c8b18713133e0cbc016867f0bc604ba024c11f03c605c400b8373006601d41ad827d030e0124bf889430386177c0d88d9b105e41f46d38e5520e6206483c8fb52b3a5cdc30480790c52126c32b404986e6078c00b827d030e047c06c8219080a03549f087f508160ccc14281b90636268c40d85610ec6181c024823b2fd61bc40ba411f83c60a742e580d9002e04241b98729075e03cc08f817504fa1c540bb80d50816267405f82c11c1105de13f81c302ed078e14e85cb01b2005c08482190ed615d40f1839f0c3a0cf40038009023e453435c9269097a042400b80d903c60cf410c876b053a172c2ba861d073e002c08f914d0d72120c9348175003e0ccc1ce8161052a17cca028017043215d41b9803303ea19e4417829a853b0dcc49e417181b2005c08484fd0b7205c490b851f0a725fc4202833d066905c62dc84fd01b2005c0848033043205d40b8853320d2255c1d0845f0e2a0cd419e8bbf0c42267c15480bf1ae905c600b85b902120dcc019821900ea0a740b88957062a0094b0186d10362070c38f853f05ee051c1ac882f02760fba14ec017021205d4019821908be515ca2a8715177e1c7c1548359003616aa0f1c21903c50a6e72a8da7017a4092139c01d28ca21da0afd66926ae5a0a06ac0331aea35a41608dc68067107414d80331caa332c06a8e09056e0a7473c8e4b0af2186417784fa81ab00cc14d8219003e038c6658e5502be382415b82b5053a007473c8df1177e034406a912928ae20b442987c882bf038c01d839e8067046c14d84730ae200cc01d949f02be0d044dc85eb0a320c840c480172fe65352019c5710536046c6f88ccb1c1218841608e790e42035422f82730536046c3108df11c120b0473c80330ae211cc22f87211ad639a470482191c560c5c8b982c705ae39d470b837d0c524af411d94f288bf086422f45718432038c1ef815f0ae911ce10c81cf0392117e2ba80448537011420e82190aea0f8c14d440b8432102a177d45705de305a14dc41d043215d41d0827d039e0a6c2bc86190d6e11642b8429b883a08642ba827d0376073c3128709025e1c5437884730cfe01d440f845f04121da43478f410f7a3e54303823f05362eba312c41d043215d41d08625039e194427d880e8ca3107410c85750c4a073c3e4462587c609f2239c41d043201142ba81d30e260a143e4827c88bf08647aa8989201a1fd406882b71fd65ffcbf4849108e5107601d839f00890f2ea1d8df08683072443e4339857240920f1c1e30a32081420e42198432011210ecd75017a382210cc817043a533ca97869716c208642a385bb08be4be449e421d8672205c1e58697234e151c17483410b7608721e5c339004a1f4219cc81704322d82177c01f05de159c1e5421986721b5410c43398672265a310ce4b1c120aa46f8460f8b52473218cc313063118063a0856b12c917f634b86b28beb41f415f8f288bdb0dec98a814a8bbf071cbec45d39f1637022d5ce8b1f2a02e46ba4571823649322b0cf4105823f2a100c2010aa515662ac8dc1213610b485045598ab236d4217909c8ab310ac408454b92161e2a2a4c5bb090d14ce39c98168a53159c46e452188ae18dcc1f45098b8e60120f9c7390e76222c0f985f68a0f16ec0d644f39fea272a22fc5450a96520a1fbc89718510f864708a3887b356ec5414377a5ea288219ad163127105de00f914d02c218740bb432d89ea0cea0bbc1770bed0bd608485bb08bd0ab641783a8855727ac1838a5884c7293452f837f1445083e3ff867d226d08068a8977e83eb072c4b0417589e607d45b081750212047c0b4cdef10aa54a40b4914c83eb0f843e44175835a11a42798b610212046c08f850902ea07d41ec833512c625d4302861b2bfa0aac19e848324d24bac10088f5041e37dc17a80bf26ee35b2107c2c1127d080608d8263041e08041608dde84c7046c01684f306ee03046ee8dff1c06141c21483f70df220f464a8c390e662224131865a85570f641968f4505560ab42ef41f589e62d84084811f0a12046c19c832d0a42334c10781f48a432d8408d84f30212047c1a0892502eb2d840ba83391a0d142617486190ae225d434b817489f715e42b844f387c661ba19accf317c608041028cba843b0cd419c821c89971a4c3cd446d803e1ce439d8823084217da213c37b2612052a113c9af044d108e306860f21510ee61bc837506fe14a41dc405d80ba016c9cc9640882b4b4c2d0440b8ed2) (q (ReplayFast.packedGroup 6 0x4e4425807881ef01143a994bd0006080418b802701ee0e8a100c01f008a4d4c38288ca82330464022801f0e1a0e94c0d87530ef2172407983b51142582c48180f7075a165c100870f0c3e4e542284263821212da129c00307ee13442bb4119800601143a9801f0e1a1e04013831704ee078c1b4811906de5ed43ca955518862bf42f694350d7a3a3c61a41e580060a3c18b8332808b01140138aa10006009c15c836b008a159c0f287370b5a0c543ba83332ca2463452682632f921e820f2c027152506560018027065504b61b596ba808b000c29d8027008a50d436f859b20ae0cdc2584045808a2ccc1bd934f0d7a0e9445097b5057215b42b3812d032a0da435641958ace15b415c83a52f6a0114450934f0d7a2ccc1bd812d0aaa0a240ca85a523ee4dbc17f8a1504a61ab20caca87013a2882096c2df025a0f7453d4045874a5ed415c856d0ace009c3c281e505be13c419c8195116e01120f2c59f0f0a162cbda82b90ace155429b85c90d5a0da41f2848d28e230240f28baa891b0ae4bda85670d5a0da42e485370b16167c1f281b304a21e1445b953505fa0bfc47e8a3e87cb04fc2a542df86d60d7416f8c0887bb29b42468a86874b009c1d1c003028d0b7e00182df06d60d7400e8bfa825b47dc17e82ff025a5adc23942b98006009c19582b88623000c52f42b980060ae408c81e285b3000c52b42b98d5a000c00f82d9074615b401383a505710b66001801f0ada1d4c01386ab0d5a593446788470b360cdc03c42b98ace0ae43ba882d06725ce483b42b9800615b42b396770672429c85982df05720fd439b8c2c8573000c5f283651879099e0018b330dc2099a15bc003051d0ad6138838d0d8e0f4c3d888310ae65d1213dc5a92da90836001831683f30e2c1c78bbb225e59ba0bac2a5150505b62e4817f0f7e453442e413f803e00440049419097904862ce81228237000c1db40e3803612aa00ece0b057e142a001c00307ca0adc090400382360adc09f8003003a038c090822507ba1a5c37087970d6a1aa439f8b62827f000c084801d0b760adc07183110d2e0d0c1a682b9121e04fc38a827b03f224c4bc487cb03c6084c1988ddb01720b6209fc0e3000600742dd813f06220d0c1a6816d0d2e243c08482b712f225ac49591a926fa24c410681748237046c15a80e304f625e400181a50f6e115c2fe83dd0d1d0c4615b822501c50ad618882b5056e038c11d87b70bf90c4618882b58afa046e00182b9056e038c15a8343023515f600182b701c6207c00e87b70d461c4c00f88d30f02159c60b924d283207e42be474782a608921cec795073915f61ee8c36802f005c2be4745802e20fa39dc0170e891cd600b8750844f005c11342cf802e0b3a377c0170f59067600b819c882b005c20a42c5802e0b12171c01705c51ba600b968e85bb005c16e46e1802e44fa0b6c01702d913b600b84ec8d9f005ca5b46b5802e259a34dc0170f451a3e00b93b2813f005c04f4111802e04420f2c01703c91a2600b874c8a4f005c2934301802e0c0212ac01704a90a2600b82888d07005cb19467f802e25ea089c017022519ce00b88c48ce3005c474465d802e1f6232dc0172ab5195e00b889a8cab005c78745c1802e1702329c01724a1194600b90208c4b005ca454621802e261a301c0172f59178e00b91188bbf005cbba45ab802e5dda2bcc0172e2915c600b96668ac3005c9e24547802e5bda29cc017106914ce00b95ca8a47005cac9451f802e4cca28ec017289d146600b922a8a0f005c88e44fb802e447a25ec0170dc112de00b860288e7005c8444461802e3b0222fc0172119107600b8e5e8817005c84b4405802e3e121f7c017204d0f9e00b8d0e87c7005c83f43df802e34621edc0171e590f3600b8d148247005c0914355802e0d521a9c01706a50f2e00b902a8783005c7dc43a1802e396a1cfc0171a7d0e4e00b8dac86fb005c7184373802e36321b1c0171ba10d5e00b8356869f005c1a7435b802e3fe21acc0171ab10cf600b8e628673005c8484335802e424a199c01720d90cbe00b8db2862b005c84c42fb802e3b12177c017205d0ba600b90828573005c1f342b78006042400b80e3003a248ca5b42b5802e3f0407141e986de0d8c60741b3802e3f02001c01701c606cc1b780028367005c07188f914a505d600b877b109a05d208dc0170366046c0f442a9802e2e9c81742a18eb617da14fc2730dd50a767ff900480bf108402f429b88c25992142c017211640141038f9084e71174ba6423b802e148a112c017294d086608396e480b710842a9805b0c7d084600b94ab0d59048600b8120841b005ca53869712d21f2c1098ccb1992120a101c209041a10ac6c482031b2d083681d8203200508268218203200d081600b87dc83c7005c00141778e6e3bba0bac01701562c347624171802e0f0418d8750822f005c08b9494825f005ca55411b802e2454a554117802e0f6c10682111c0103567ae82a3202901e6383851d09e101d6329839309ae2d42024c28d259d011611284b7150500962b380e0802f0114024804501c6005c17e83df022e05c200bc04501c6005c1f18024802f005c1f18044802f005c02280e30432248c03a80d5201901d600b804501c601d403c82050671005e0978017008a038c08d8171873e09cc0b0411b802e) (ReplayFast.packedGroup 6 0x1b6429b96ef0282050c03891db220659dc03696850b8a1734147853905021a3c32d81f7042e1c6436e84a5119a0a3402482ac8503000c2e6814309ce5a1403891db00da440cb3b81412dde0a3c1de82810e821ca2140c2650b3616742e6814309ce5a1403891db00da440cb3b81412dde0a3c29c85b50bba14ec36c85370b8a0a040fb88cd042e1b7425a8fe88503000c1de85390a761b641ab82e705aa0b840369677002e23341b4828085c31b747f44281800601b4b3b8017119a17dc1b7861d03ba0f3a132c4e70b6a177429d86d92dde05040a1807123b6440cb3b806d2d0a173425484ab0e124c2c140823b0c3a0994147c00307760ee42ac4281923e537c35582648483000c4cd422f80060c6a038c4e7028609043559103279608bc400807104ee1c6411d86ed25ee1ba2117c2410d56050c27391031962053c17687190dba233400184e70076050c88193cb02825bbc170931b03920ea411786010e5220ba120c4e70286090414082ed051e1c62140c24102860a04147c6910d710a0627382808483139c30e8241050309e438c94cf0449090630e8709025d08be00184e72dde5a140a185cd07760ee427390351d9a02ec85141fd8d5a062e0c586a32fe2164c2cc859f0b1a07dc112418bafe2090424286a30c36120411797f1050204bc14783170e8e234c22b8123008207f4094818a862f2204112428f8c365fc40978709051e201c112428fafe208941b396b10a310a06389812e84eb3abc05a9042845f243411782418482332c674821307bd090623f848522c61f2c14083cc845f2434112861b121a054c48b88810012115c3cb834d045e186c486936d0a3108be0fe92790b56145c3a141fd8ada4a220c5d279230254f20b3c4fd02ce44da0b5c0032a55051e54c8a29154213c45574075808a036407b8147253e01d40b586ad031505ae0018f6d073660945e6816b071a23cc4fb418b881201b434d8dc70d560af4b248d7480eb03dc0a394190cbe059438896ef0d5a1c4c03a4173857a371a0b5c06300d901d6001801f04761a9446681fd0e520c5c0c580750cad051e2b68677031103de00191332ebe17cc0c086ad2b7e1864b7a892f28321bc40b9814703fa1cec11d96ef2e961c24389806d045e005c1d380f70481051e0b996f5125e1cac899941901b21d0c60b85f30302047400f88d30212051c2e281431eea119c45141478006051c0b5831703ca0a3c8e582751eda2f34454836b18922d5a1e1c45100d9094e1e1825289274c5c2f1448d8dd642c2231c45d07134d9c036430584ba23da174c00317110b6632782cb8c92024a13dc23b00e71874358406d80da291416c82cb00e629d4022827b05d229cc1688a3084f701cc165804514ea09ec0a08a6f27de2e4a174c2d906fe29d41b082cb04f60ed4174427b939a09ec039c073021d09ee13d8a6f0596011489782d9060a118c630430584f629bc165806d225e01145f9427b8596009c0a185cd185d01b613d80730a1601b42e68a77021e009c0a1838880db09ec0398a6f00da2e445818c5f0ae60b62036c06d05b212340228a7280db0b64537827b0a162c1c632836b00da2e5a13dc50b04f60ecc53b427b8a1609ec3ca8a7684f7050428582d914ee12345998a7280e701cc16c830514360e140a08a6f04f629d2182c9cd05960b64039830514de009c539889514350c1603985d505b101ce51880730597142c53b407385b229d418288b50a9629ac16c8a750a4a0c143b18a4526d609c404d82cb0d7a124c039454b8a4a0c148978a6f0b6a04943b18a45071223c43ca936b02120ec41aa84df08ba1a742a5430594ea0b6418285258aee149401385ee8aef15dc0138a728aef29d453782d9143615ce1b5806c8a4b29d450d8a6f09b60b64138938d10f621d441988992f262914b97936a8a17286c16c852506a2142a292c2d90a4a05044e694790ae60b62292c2d914de14942b9c36b14e90d461a8810e8a4b0e348d8969104be14942b9936e81c715042ca8d1b01c633da2a5c6e32ea113c62d284f08a1729bc53a836b25ea286a278c38d0aae431412e858289930e3412e96e0891b29d42468304896f09742fc448da25e29ba1c1c38321450fde001986e87cb000ca48430580060f940a383e514de0c140958a76860b0f941828a3107ee11ae1b081e287ef0dac39988a10f0a1e548e08bf0860b000c18282c70ec60c6c39a43e5828227321eec35d06710f6e08185cb264255bc1d643b7800629921cac00306420e52144c71105110c7e001817902f60c7a1d2c459096d0b0616083da82ff05fc08c42c185820c52195cfc9085a3f0a16fc2ef017a0cf215cc2a320c108be11780f7066a1a6c202833d1d96102a144c473065e10ac19c422f80062d1c5a48b43168a2cdc16c84c92ed508062fa82b312b106260018188832b040c117417f857a0aec79b41199f36101415f8ef281ef0b7c0964079800616ec3444045832a000c03c80450ea603dc33c87810356046400f817f0d56233c1db8201027608ec0e4870706750806022875301ee19e43bc801f00f205fc35586db0e7206acbb386d70f020464ba781fd283216ac0e4885e82ff04641004079800601143a980f70cf206ac08c801f004e17244a29057269e05fc38c83b70f221e4ca5e85f700f2080623581b280f3000c2cd86ad066e))))) (q (q (q (ReplayFast.packedGroup 6 0x8e43adc365076d1d4629f854f08991d1e1bd83270d071a0c02247078cf6043a25ac35d06ca12d236dd36b008901be397806e8b270d3c02245858b0a164a332c6db0b59183e39c876c81eb1d5c8c980f48b9319dc08745818cca1c1a256cc6f082e581403584ab0b2a1cba090c589024112a62da844f89de17e2201c7ff20aa5bd4a2e43df89d217e21d0c41b00ce113a1c7c45d0cb5031608786770e4901161ef80c5149a0e3c08783a114a2011452982390b0229521d0c0c5149a294cb5f887b10660f7c1b5830921ca0f52062c38f021e0f7c2e6814106a2050c4e48a55148e009c062438f94a6100c1c780270b910e3e30783df06d61d4452382710e8e29541c78787091e2924c05845d09be1af425684a900360e8420b475187be09c452a838f171d1d1e52a87a5071f0f7c1c7860e88070f7c1b58a4d0e8e16a4516947d08065acc52a440387be0dac2e48027149a16a4b2384028c1f05044e445c987be2944184860f0b922932307c36b0c1d172652883df0282608a201c027149a16a43af85c907be239c378840309fa159c2dc96f31fa222448e693eb05fa0c1c43889e523ae4524b49868d097a4d143a84403804e29342018a4a8ea3008c43c96188b330d7c0f145878b0e1664091474d850608ea3a3c74706d6294a3a3ca4d0e8e043c17f91cd0b52294a3a3ca530e8e294402288e114a91d1e52684b7142d1ca6022810e8e4b1394386c41708991c2e13b810e8e0f106422644af882e12ba2f7c4fd0bdd1bee2b68687882e01b2175c2eb0e4a0a5232dc417095517b62d7932c88f30d0c23c426786f6099a294cecf078504b609683108797171432d40d581aa0f2a162c2c527c10c0e18182ee81b7463406d429b8b760a6a27bc7570a510e762a3839c8117041c04544238bda0dd20afd18d02bd0a4e30584228007000c1494425884a13da2b7c4250add101e2128406881b10942064455884a1a1a036c45500d91136226806c889f113c03644dd89ba01b2272c4e500d910f621e806c887f10fc03643fd87fa01b21ffc3ff00d91106220806c887310e40364437886e01b221ac43500d919ee33d806c8cef19dc036406980d201b2334c66900d91986330806c8cdb19b403646758cea01b2332c66500d910ee21d806c8897112c0364445888a01b2224c44900d9111e223806c8887110c03645658aca01b220dc41b00d9106620c806c8adb15b403646c3a9ea4ad233ec14f119912fe39b855725aa12fa32fc68307820ec485d42578cbe37020cdc19b031b06340d382568c87190c36186fa830319f4036405d80ba0602277c4ef00d913a6274806c8ddf39a4b988ecc8dbf1b7c6a080b51ab51b7e05c80bf1ba51ad67638e65016236da05bc6b50dbe02dc05e8dd28dbf35040598d5a8b27164c09146b98b921d742a942db85b65a6a088cb6302225aa2104c2090ddd080e10181e288533ffc214842f1b0510ae80290010856361a228c45100da1b7c38386b91b251c1e214842f1b211b7e228806d207a365421590388ba71204b8b433186620ce2142c18b12621522103c1e3050a11440368fff040e174a32fd0af085a429a200c1e30802197c2158f8d040e400232fc7ab03c5100620081e286d30da40f144e39cd6351473784510cbd11be271806c884f109c1ba41838e223fac72a9073204a41ec83b803108de060a36ec70b025d1b6e1b5848a858304640bf82c08daf1b5410d42df90be257410d821d0ab20a8c16f832e8ab3368c80d80bd1c95087610e8f6485630abc1588ef288bf2034466407180e236ea1e0c10906ad0926230845f04920f021bcc55907850dd636b837506f11b5e6278c1a8da73b7c036432b865635f235cd037085a40f22f7c5672326222a275c2a720c1114e229806c874313641e5439389d601b21bec2710bdd030e1c980c3079602fc1be40c3818602f41d0439386e60e4c060839e86c702e405f83628d6b363c71980b11d491a8e30c86568d3b2184258469b8c52063c5e0428985121a6a344c02708c9005e228801700d9197e216806c8cb713f4c1043e799e6346c19383e68caf58ac11d406780ce01b230fc36b03c518062818236882f105c03645698ad201b22fcd78100d911e60f881ef08f117d6ab885f5016a030475745f59ece3b6a001c00329f513ce00184f28557000c155435f80060d7a2f7c0031171109e0018426828b000c0a242e380060b8a0fdc00303f503be00180ee8617000c18544ed800613b2149c00305250dd600183748bdb000c3b3437980060de22eac003105d16b600186d2866f000c19b414b8006052a2d2c0031c3d163600190da8b07000cace457d8006260a2bbc003130109f6001827c8507000c141457380062e022a5c00314b514e60018c308a4b000c52e450b800630ea278c0031869139e0018c2c896b000c5a444a580062962242c00314c5119e0018a2e88cb000c53344098006279a1efc00314850c8600183208777000c1dd43cf80062e2a1dec00316fd0ee60018b828737000c5c2436780062d9218dc00314310c5e0018afa85cf000c56542e180062bf2156c00315fd0a3e00189ca8503000c1de427980063132132c003179107de0018b8c809316d4024870509ce177429d84a908ca1674881827902820294899812280e3427c21590a28093000c132859d0b36139c2da85dd0a76) (ReplayFast.packedGroup 6 0x428c19c86bd11be16b427d979f03a237048578235042e401a045c3390c0a02bc6a190b10fe2200c85e900701160ae202cc4c309ea043c05d805907ee0574141405989ea457c02c81c7038a05e41e140bb8672410c9e0838301760984a4f83bd07365da43b740598b961444bd4405780de0374bbf801f01be23ac08184fd023a172c02c85170a22186c467829f008e05143ff86850cf61a940b280570306208c2a9822f0ec20a820c1c419086a501202bc67b0586077c38c863b00ae10d4b4685f682cb209c21b822d0e31051600f88eb0b961464045823b0e121c4c13b97e12c0a581c0a28321033641ec7f58fb51caa459c6d3408b810614ac4da405980de0374bbf801f01be23ac081811d0282172c04580590bce17ac335861321de19bc30b853d22b20c8417c82e280b3007c27e829f0306020c4da8021011207c420a80590696228c3cb88230cc61cfc0b2851883071c4438287130e02170411d867b0396527c144818304a64f02045c10309fa0474bbf85cb01160a7414fc911063a089214ec5cb02065dfc0a0811d01ba037c00f808b00de13f48a6829d009a58141eb888b2f9e09dc11d80850aca07244b892110d6e117c9b6429d81ba007c06f88eb0206172c0bc85652422114c02c8419111617dc042871f12e105e60d48257099a0f1a045c4fd0d5601c618e861d044901be03786a900de5dfc356891112ba0892037c0dd2efe007c06f88eb020613f408e81410b9601bc038808b02f2153414e921107da4534411429d8dd6043c1fe84d9084a42c4332833882f3037400f80df11d6022c27e85cb0aa6464c44581790a2e0ff421288e32f1605ea0bcc4fd0b960a6c00f810324224bac200936d084a1064307408b821e007c2b385110aca1364212817925d635dc445804d04ad01c608780dd003e037c47596f30aca1364212848d067216b4245836d0d5d01be06e977f003e037c475810309fa047403786c311be1f1429e96f280df0374bbf801f01be23ac08184fd023a05042e585e70eba237c31b95ab07f61594212817a80bf0d743ad405b82f207f40bd802700e204541e58bb30b8a17c42f386b30a2211fc00f805f09ee016c0f781130476006c045405b8eaa13f444585ef053e016a02fc17903fa05ec0138071022a0f2c5d985c50bce14442f885e10eaa1acc1fe80df09fa007c106806f053a222c2f7887900bd0a760f7874c82f717c42f386b3021e05e41fe846902f618cc31c83ab0442085c26c90af1ce63e5416c900682f705e428885f10bce043c1fe80df09fa05ec317862d02da1364692829d0e5e4f0214ed7cf278105ee0bc85110be2179c359810f07fa11fc03880df09fa007c0bd888b053a0eac11082170116006c26c97cf214642bc85883391f2a401c11a8dc0853b043c31b829d045e136485983391a4a0b6c275429d821e13648598339056641da133c5d520a241f4153833282f7043c00f8011084205ec31a94f50e5e154c43c85d5045e41e46d3842f20ed05ee31f876109b21754117907682f301c406f85b709fa17cc00f848726324baca7592110b1e1174445853d0aca099c0bc8fe902f6043c37587c1053a1b5c4d780db068608bc5b1429d8cbe0114b2284d90a4505ee3568709122e06ca0bcc5f302f20c7c0bd9161059d099e2db80712422159498c85050be2179c23486330c5a05b414e810f0d6611541338187293e1364ac88f94853b1ab4108866302c1099e0b6810f09b24f020b6c713021e1acc22a84d90442085c0e98fc71b82401c73990b1253a3e52038c0df0b6e13f42f985f10bce007ca2a85130a2e1d54243858125d653ac2c7859d11161084397846d046e0d6443c829d0c5a05b4133828100e10a7628b92eb003e037c2f885b7090e163c2f99455111611b443c835909fa1d542898421046e1cbc2f7845d29d6016c19d801701961c241e0810f02360a743754301860241d220ec60100450e7e2b4856308190d8e0208455088218c41fe9790816f02ac05b4359803e034c43c9186867f061c14140498092043a172c8eb095506f63788282817709c41308572817312cc08784d9098e134c26d80b9037a0b9405d80b506b21bcc257833f050638e46608cc30c221b344898ba102820bca19fc18706c638e42228675039a38d411d833f1bed0d8e0c383f70376085c0e98e151c4a18aca704359816a02ec20e8e3b050607140e78e05055e3942172c4b3021e02e40de84d305ca37640608ead05060fdc0e2818703a63a2476e860b0126085c3cf42e5821e1bcc37b84b309b202e40de84d305ca0a0c75742e5830e0b947558445039a19d4753823b1cfe0cfe2fe810a85cb061c08783f70376071410b81d30f3e3a1c6eb87471d2502e608784b306c602fc05c833f123a0a0c1fb86f31bae08840e88dc9055e373a0dec10f06b20e7c37981bd016a15ec6a3828307ee08840e88d35055e34f20dec10f0de60b942698d551a62357c14183f7042e08840de81870dbe353c6a88747847e03321cfcd49016a35821acc39f016a0d6236fcd37016a354a364c91d0dbe0d8454786c914511b7e2a586c906351ad636f86b48bf709dc62c85fb23450a761e1837909b21d1c14e440192ee257cbaf4207840e10041e14793881a1e2e20c806c8f0b1bc41fb476989b2095a3b3c10f08a6136427c82568ec70c8c33f4239808a)) (q (ReplayFast.packedGroup 6 0x33c08e81550002153c2a285cb01964d24b2b40cf80ea04740c1815302aa000407885cb019e217c070883b0e1e23b2070c545001205a2043c323010d033e01c97cf09ca20ea043c00102aa060c081811d0d2e5d3c07880f3019e15442a785450a7e172c35089b5010e26bc2558009042e07040a280e110bd060e00080f30206147c43f817981ee01120aac00101e6040c04481550a3e01120aac08900020c8c11580f780e2194a044c00101e24aec0a080f70112000407880f3019e15442a785450a7e040c2e5811d0b4207040a281550306085c389893902f2114a0c1c03900d65d8c13b81c50252252c5b14155828a054c26184f50672428c73990611db60c9405880451b8200e411b83f703dd05160a982a910be06740d68039064a08dc02286dd03dd03de00080f3019e151408185cb01ee055409b814501da00e4115851f0b76172c42f81699162085a0a2c29b0382086207bc1e3000204dc08185bb01ee051410c8183033a06b4192804503de05a409741adacd639a20ceceb7203602cc7254183800204dc07b814504320fdc10b414580de03b401c885f03c60fdc10b807180e2164a07bc00100de04dc2dd80f10a8a172c0fe814501da222c01f803910be14643a080f71162089207bc27701ed051600492eb0e2a0e4cbe7885e81770984138831a80eb04dc000405986d6051a010c67709ca1bea000c1e301760474081977f00420024005803f007201640008ce71992067465b8213017a085c67f400182065dfc0a0811d00420024005803f007202ec02c8041000e015c2e58001028a06b403a87fd0b420d2c3cb818280eb030415e80bf0e8222c403a40bf9cf2371c05f90b280eb01d413b954e835b0084081977f023a0024005803f007202ec02c80570b9626fc96e86bb06961e5c28c86ab0e85051605485cb038e0d4c3cb8519035a07c4087806f0d461d04141814510da1dd43b8850901b1071e0d681f106961ff408797af01b106360e8802a818338246ba80bf1f29000605d811d02065dfc0108009001600fc01c805925ca0c8c020800700ae172c1a7868f0a3e1c9c2cd882d229a08ec112806f015203048a797af0506181407c8187058e08940c6800105ae00ac7cd82b31ef500ae1578590800300ac6be8d751b7600046e1402b838e3e5c7cc8f8f1e8208fc88b8e09011a00aa0e3c2bd21721b147e5418d9eaa0af480640d98ed20f0a060c8cd0e7652fa02cc5cb008a16640f1805901820a5c2f9867f2bf609dc38984b522b2066a060c045136a01c60388af48177008401c803f00820024003806f00ae0474bbf81030b96030411286a70d5e078c054845d090e127c46f80bb00b203642d04059808a311c02c40d9ac4208a428c40bbaefe008400380090206050402b8041007e00e408e80c101521174243849f093a08ec11286ad05061abc353806f0b961a3c28f88a301764c9a060c5cb299e04bc10e86af03c6533c34b806f2e9e02a422e88a30be65d7c16f82bd050e0d2a010d77f031a020c48b80208177165c3cb81c708ad0086bbf81410206047402b8021017601140c681e3042e1ab4357839d021e079c10580c101b21af4bb4904309b2136c045839108764b0a06cc21704363d9467f81030b96120c1a682a32035030606c80c104e209841dc839b25720f3a105ce3f1cd20f14130831a83cf0084356810f0d5e040cbbf8141023a015c05d8045073a063410b806f03c6079c71f8e691cee0f141308b410736136c73941e78d5a1abc10b821b008a07c408e81030b96079c22e88eb114603442f9818283cf256c37583d7208e077605e8dc4831b0084081977f023a015c05d804528120d3a0a8c60b01250386be784dc8177172c19180bb079a038419e832308d2194c1ad91532eca149c18a823b031a101205dc32308d202ec73481511ffa082c194905b22a65d94852823b1f12063630686ad067e024a0a8cd1f0b96038604189b481770c8c2e580bb0106502402c89b481770c9419394091fc501be0aa81530a8e0114329806f00e30c9c1928fe280df05540a98547008a2bd4329402180ae008407040599a0a0c9468f402180e20084bbf80590146015c08e81410206172c06c850301a20d3c022865300de054411d8303036a072411880bb07920acc1dc88a9073505460a8834f008a194c1af8277229d05461a780450ca60d7c0ae823b2ec606ec05d87b705e21752037c34f008a194c1af85cb00de09dc087818d0bd217acb8b861102a213e424f8499093a114c2d0853d0f8a1e6a0c6c34f008a194c037834f008a194c1af82770b96453a0a8c52309b20f0a038d77f00b2047408185cb2c0a0544475850303ba01c414f415182a20fc42a38283008a1894468871303190776010805701a217041a78283008a01d4329830b064202ea010c6d70041071e43686690ade18c2010d77f00ae0164051811d0b96008405081030a0626d406883530f2e028c01080d103075d7c28c414582a60514436828b0ef6077460c8783030a588c3b341458e82146205dd071064e3faa045ce3f017e365a037c1e7064a156202cd77f12b6038402bc11d02825dfc04a81030b9613f406e80df003e23ac037805709ea130c73980591f2a0cc401781452162022c11d83d72781022e851810f0506061c04580ba828b4b74375879521ba1a7c29180448177) (q (ReplayFast.packedGroup 6 0xa0c0c3810b00563b4c8018e6d048a0332015c0ab003601d2012c29b0b760a74212845d0d4e1abc08f8c6f0746040c3678087007204ec09c97cf28a200440098015083e05f411e8025008a00ac1b282a8805700e411081cf0dce24ec3b08bb301ae23943e583cd22a600aa012c23d0b760a6c14e842508ba1abc1d181030d9e021c09d811f00725f3c00a841f02fa514435e801302720dec35385c7021e12cc1d788a30c6a0a9c14b83c10a42009412886ff112622748f4920f27d250545514025807208ec1a080250baa265211ec5bb05360a74212845d0d5e0e8c08186cf010e04ec08f80392f9e005420f817d00a2004ca2881390d4e171c11e916904ce0a9e10b834705433324668829f816633fa133c45d020616ec2e388a30c6a1b3c04383af052e0f0429080250e7e099a14bc1030d9e021c1d7845d0b764bf2133c22f04cd08f600886ed021e1b9c8c880d719e6349c3e78ced19a2192c11e8bb882fb117498f869d0a0205f208fc3a30536040c36780870276011c14e810f0966078c298885f0442085c0e680b70c821c0c26a889f1066021c1bd8311025a0f4c1d79650816f11a405b811f0c92193c0498296853b1ab414dc28b0e2a0fda14bcd4b085a39b208fd003023e3622145c1b30daa04ba144c39707020c6a0d0c4790341089e0848226850f59a402241f183e2011213bc62d18b1098e17783350df20ce2129c777307508d6469862f0d0108c61918af106ca0b82116c56d0b0107be0f7804484530ffc1e1406fa32218b43dd806f108d05a60b48044832f05040238197012a562c1794197821e08a426c8141008e186c8818197081a02ac01e804108c2357437486c9008908ae39797ce845316ec1ef407f923a2014114911700fe01ec6ea42299d2202c4709421f98de111210ec719021d084e330810e80ab1c6402a4189881e12f20bcc56307450596319878a82970d3c0bc411b8ef61e0449788d2808f052c023807108de050405585b509de13a42e2843f0236186c0c48165229d052e023807108de050405585b509de13a42e2843f0c36046c377821302960dd43af8fd08427042492f420b865e0bec058833c839b3a2c6ba80b11c11044608893e080e3084c2e9800b090256fc023820b09ca078c30d8435008607342b881890cae57ec2588217003601c434782968427011c10584e50902186c21a82130d620866348977084270e8c107c5b902060004091420b808e10fc24084f50e2a082c2e9804310be02ac33f813b02cd082e003800903ff02a442f41cd8b3a1624a0b81228313186c405418383120c8206bcbb300061682023c0d7090205ac2dc80470067249c30d803282d71aac203404782d6120406b80430e76186c3528047007a5d3c42f416b8e2a035a0b3c5b9027e249a0b2c59f0212040c2d240d781ae120427c413f810e0e8a08dccc9196e02c466840d7808616d430d8481008e05040038009007a010449385712c4e029439d80d7298616943e140d78ae2108c1dd86ee816f39d477080b11b85015e041937680ab0eac08740438c46010c02780470ffe088402a867b087a043ca618057014f349468186f71a5501560538221009e50740a780430c46103c9a38055008e1ffc0b380b7298646f406b80f50836019c258832c81eb1a3410f40d781ae1a340b5914e81af159420d806700da0e8c05184f4816f088402793470c46010c0238565081e1ffc0b3814f01c202dcae484bd01ae019c10540b7809e1a940538221283a053c0218623081e4d1c02a80470aca1ffc0b380b70746000442f40b7808e103c03384370746008c04390ed0272154c42e8164814f0884027814f0086188c2079347008e1ffc0b385c500ae113c0a085c50aca57eca61914f0b3e04243468115084e106c03385b100da03d4237811b016d015e3118043008e4d1c20787ff02ce4c7433d9611229e0454af340558026037425e404f8ffe010c311814f014e015c367810300aa019c029804f0746103488292270da21a9c469405580aa0884240833a80ab015c36781030b0a029c3118043081e059c02a83a3073e464c1ef840d225a1c748a386a708d9015e08a80a722660ff428886ad0022188c021840f02ce053c07081ff028203b402b813b030611ec21285a1083e514409f855283071ab405391330a22145c3118043081e1ffc0b3847f029e0884353833b039a0d0439785e102f6060a0ffc0a7226614443118043081e0e8c24085dc830707fc2d0413f8e46060a09bc0010745032e2a985a1068e1ee406540a78086188c207814f097a029c20685111116120410d8219000217741d14001826e0002053c4810086188c207814f097a0ff4bc8868d0d5a0884109813f014d07fe391876c814f010c311840f029e12f41fe9791067600040ff80a7041e1bea000c13b000107fe1fe81ff021d084e08787ff0c46059c0a781cd088610dc07091630aa61c8c0c183aa81c3172c070420ba326217a0ffc741278202fc04582710b05079e272810e838f0ecc02241c18ca201120cec0ab10bd060e34c86350bed05a62d280f682ab0a0c42f415387620112067c0cf07850516131804481f313bc08740e18b8a0e8a067c4290855032e3919870810f033c03a8087008a59a40c1815302aa00042a8854f0a8a14fc065823711da07bc07c81fe8197060c03a803910be) (ReplayFast.packedGroup 6 0x3840fe80cd025e2484101800d12ba0cea066c03f132501fe01f870701c2264c0b08210807f00fc03f862d001a16ec35380cb046a042422e809f053900fe03f803f09b2003423180b90156000414d407f809e069430882e306061e143b5952905e900fe006803f04d21e1467c8cf700fe18840a7861705c60c0c17a407f807e013e3088344808b003419c800d20ee00341578f94807f013c10b803f008a16ec065800d02d60a9c06b80cd003646640ab848708ba01fa0abc6110d4e234c10b80cd08fe26840ab87210ef9055e353815682d71a9c0be801f02af21b40de404f807e16ec14b8611001a08ec02794eb02fa055c127808702d60e8a027c2550b760a5c065800d009e042e8218e7301663b6a027c5bb001a0004055845d24d2128c94c403f8b760a5c065800d029e086c110804f007e121c0b194eb25d6163c06b80cd293e034419d802305d600048c981792ec901162dd80cb001a05b424394eb08ba011410b919b01ae006c03fc00d037a07ec11a818700fe3702022c00d0b7605b4243858f02c61844022837d07020c2c79e810a808b08ec006816d29d60a9c2dd848708ba4bac14b861103a60e0c317863303ae4ddc01c83a9008a17520e9c187001a4bac08581d3111615941d0410b801a11a47ae810b206d074e3a0800d04e2160c180416d8b760a5c353861108fe0a7c00f816d0526074a14fc041001a0e0c0bd840c8527032c2dd800d0cd211141498cf9199a32ca0e9c611001a0df48b88cf919ee0d8a0b6c1bd019616ec30881d302da17ec14f919082db466c23f80cb0b761a9c308800d02da19a4692829284ef15a422641a18302106c22940458342011211ac6f104ed065e378823482d30c8c0b4416b8de2065a019c0330089043e0b5810e82cf059c02243958de213e21c9c4a9021d0086010810e87231bc427a43638de20d8a05cc6f101710e0e3788d7687031bc422a417b8de205ea1bac66d021d07ee37881fa86bf1bc43b34285850a043a1adc725021d0d6637886a286af0c8c1ba41e9864607a21aac3232c4d04b6191812c85eb0bd402243538de2195a1a7c5f5021d09ee378827a83fb07f4087434d874a01121a5c39500890d261918bb28317062c08740738de201ca0afc15f00890846108810e868f0c8c27943458de217f214cc299021d02be37880ae85bb0b7402243438dc20112148c3230521000e1918002867f1a3c02243378de23162199c8d7021d027e04f8044865f1bc4ad941a58de20692196d8190089003e0078044865319f40874327808a1bc4249411382260112192c67300890c7e3388044863b1bc41df430b8de21b32181c6f112f10be6378975a85e31bc41a241b78de206da171c6f112ed064e378819285c3236408742db8de25ea216cd68300890b5e378914e859f0d1c02242c3919a043a15cd1e1021d0ace2f1804485531bc4bd742a78af2011214fc8a700890a76ba88044853724a40224297924e0112149c8a300890a3636c810e85071bc4b14427f8a660112133c6f123790916378961c847b1bc4afd4239a97e043a105c51d008908069358044839b4864022419da31a01120c6c6f1255105f63cb804482af0d2402241558f2a01120a1c6a5021d04a638b810e823f1c54087411b8e12043a088c679021d042637886e682031aac08740e18e26043a06bc355008903361ab80448197042402240bb8686011205bc28d008900ae191893a804b0ebc022401584020c52006c29b004a13a4015800d002a1a9c05b401585361aba006c015001a5f3a05bc0250bb600ac01284e918de02dc0e781d3038a16ec14d8047017600e48cf811b0a1d02ee01284e9005631bc05b81d3038a061c2e2829b008e11a4be78217017604a41158c3f0a0233cc39e8ce719920a4c04940bb804a13a426f81410056022442e80bb06ea16341798ecc817700944698543016e11f401584e92f9e014c63781cf038a17142dd810911460fb43b08110816f00ac01284df0282050c08784e9011202ec1798eae8113013495297ce805700940a084df015600aa03dc20d056e369c0319837081227dc47089e280570094015814302a901d618d8361145100ae044807b05361a9c08485bb003e1abc01285c508fa228c9b9802b042e137c0a080750156050c08784e9008e0734105818d016d022603d802b02120a6c4948025028216ec013801f0b8a0a6c23e86af0d4e085c45184ed0cce0c6203dc0250282137c0558239041501d614d8221005700940a084df0339009603c802b0746021c19b807b053600941c9801f005601e41d180e1022a021c09c83370b7601d422384390892022408784dd0aa6032c35786a709060d0446987230dca57a426583af0ba9032e0128393005601e41d18087066e01d40e28282811301ec2a986b90eb21db203dccc919a209fc14f40758536088442f402b80ea00ac03c80250746021c19b81cd0536011c23484491f1e38247aa8f9700f61824080407580f200942dd83a301c204540438139066e0a6c03a402b8746055c015829b00f2009426e8393008e11a42e58103010e022411d8283030e042c30a829b008e42ac69187bb090501d623e821700e900ae1d1802b01130a6c03c802509ba16ec081808902720cdc10b85cb08fa01d642f844708720a84065402b82ae08ec14d8079004a13741c9804708d2)))) (q (q (ReplayFast.packedGroup 6 0x2bc55180a7004a021c014827f225902be00083b507b6021c3c8936880ff000403c80ab01e6026c0248a9f14fa0c4447f8a9315421cc405795892db62a8c45988bb0ebe0ed41d6885110c60254b538f6107e601fc54484bb288650cc20886bd0f8d02be02480ab015e067455140af800201246cd8aa1153e29f422d831081570124550804900f202ac05c81c7015e2a8a05cc049153e28e416883108157012454f80b90b722a4c6cd80aa817301e405ac0870206048a057c049153e52b4188824d1445026e024809b0aca2a4c54f831115421cc43a0836b062902ae0248aa10e620c4451c95f1115a20cc1828a22814f0124188836125d2288a04dc0490622026c0538a2304ba0bbc1b58aa0814f0da4385409b80922a7c188830913e231bc19080631b4d01fe2e3835b03ce105c1ba8213051a0b8403f408b800216a42d384e6811300049c683d880fb611c51b40798746012603e807902820e4c26080490156022203ec0010b6a01e496d8141009217344e880e514f101e60a080490b9a022c1a8807900fa27445488065004e2a3203ec00100f2012453c40798002050403c89cf00f2022c1a88141013627644ee89db0b5e0c240b8819d00fa432a04dc07901160d440a0802713b901e607c841301160d4425985cd013601e4219806510b61fbc3f094d12dfa4f0c053802714820ae44fc40a7955a067451e40798002022c1a880f9014e2a1403c817514665b140ce40a78002022c1a880271509022e00084a50092152c07c814101163b0cc2b82e6811700040a085cd01161a24120409382820a3a045c141051e022c42b88c72e860c6a045c787076d01feb8185f680f300042098199070e03acac78a8080b7000491f40419c161cdc1db403f8ace100a016c0db0565005e2b680c4801b0004104941d022d000e637806b08361132000c01713260034016800309b202e42318000800700fc0de800d00060df40169769207d00fe016803f000202e40c380170006003423480551ce642bc11082171f2a05448034001800202aa01fc00d030e00b423184d9002e000c006846900aa39cc8578221042e19247ca8093200d00b601f800d008239cc016904300b6042a016c00d00820ce40168017044206f4037c1cf1f2a0abc83b4041805a005c00180411cea0cf437c8e3f044206f40e78e09009f0abc72a4041801a02d426d84d9098e00fc1d180790002021c1c782fb29b201bc0e3402d808200b401f80788083005c001800d00860362016c00d0006013c1e1804107fa00fca6d807f29b20cdc3c585370746021c08187bb005901fe006838f00b700041d1404f809e003403f805b0002152422e80aa80ff1364045805b8082186c206404f800600340f180d90182145c15e80be807f003401f94d9004e01fc02780a7015e1364045805b066e05ec01f94d9014e01fc02780af09b2022c02d8027065e16c2057c0a7009e000c00683c307fa016a053c04f0006003411484d900fe003401f81410111022e001800d0a52138c0588dc0809f0034027803d02d5013e0a0800d0006013c01f83370c6e09dc26c807f01130bcc76d404f807e02bc2d9800d009d01fe01f824a80b700fc0578337000600341cf8792807f16cc006845d090e005c357803f007a013e1cf85dc808b1074052403f809e00fc0228017001a16cc22e848700861abc001829b0082016c20640458b66003401f86e3002e11742438043009e13640018639074e09cc3b18db10692006c02283e730520d5a01fc0170d4e536c084803f042e022403f868281130034c1d801b2dbd01fe0a094db002e1a9c084803f037a061c10b804500fb0a241a3404f800600342b48686808b005c00685b308ba121c02180030d6a0114253856900d90116001800d08d213648508e651ff60b2c7c3403f802e00342d9845d090e010c35782550eda211c280822724d1005e1458785054a062c13e8003001a005c1b78285007e081c06783c30362046c12b832b2cda135c11f8bb0802f0a2c3c2818b0006003400b803f851609f40e2800d050a0892001c003007e264c07081f5042100fe2dd8003001a00fc12983df0702074404480d6807f01140018611007e000c027807d03aa087a03ec00d10be4f040a7808a809f095400686a700064bac3a281630746000442f81d518de112c21d8039032e08da022c611000600341348303009e01f40d282e3008a01fc13e80a7019a33fc17a407f83a2072c2ba40458c2216ec001800d04a60e0c1ef403f83a206f2000c10300021b3a001c07f007e055c02284db000607a40f1400380fe011426384db02ae00fc0f1800300df14e41b08c80800704bc00686a7007e058403f804509b206f400186750cd216ec22e8463090e01bc08483ff0882007c27f885d063a464c346416b80721d120b0c07f008a136426384db02ae00fc006838f0a7211ac6404045825e60b402241578b7601fc01f800d07be136402f8338825f01fc0978157011300342dd85dd0a760f7c26c96ef028218441c1862d258602249e04157825e01fc00682550116053c9e0804d026e19720a7c27104c2136c1cd408b801a410c26c808b088a04dc3a2412f801a55c413a810b801a2f1206bc00d0b760f7c26c810a819b09a400682ef2086136c0f4407f807e038400681fd0422264c9758291036500fe03f803f001a) (q (ReplayFast.packedGroup 6 0x3401687a900f600a4019941510f620cc0108041001a00b403c804500ae04ec03f984713dd015e10087cd13c101162d4826b129e018c04a837306c20802010c0450042152c02b831a808b0004006840900c600a425284d100920edc082802d0f5201e42e5808b09c201ec6e0852501e61d5c02381a909fa16e42b383fb209a5594284971b083e125406f80dd03e603d2020c001001a00a403c85cb04a200cc26b804505fa0834079875700ba1294204804100c614946e08489025200fc0cd405d8052505443d883300ba0f541b58a28808b0004014803309ae0944006804500ba12941db840909c2018c2928dc10ace100c09481a280bb00a426b800d005a50541c6887b2e0e20cc18383d106d627da022c9e10636018c1838da6806700340168029004200cc00c8059063628a4022808880b300b401480570a961ebc5474057800200b4014851b0d9612941b883b6806710244f0851b13d9006600084d113190036006808b0e150036006801902220124061805f0116015c0f081db06260164019856d014205940c240338002043c2dc803280b30444006805703c2006404583c30146017202bc00d00f2006404580c30222010c19d83c3041e0162006c019001a1c2c03c85cb00ae01f4be78083009a02a203ec07900320034385807d0476015c2e5800900720d5404185710242029c054c20500b3012401687a900b20172053c70b04aa0064024802d0f5200a403c9609027608e41a182c3016e029c02e407d8092006400680790b96015c3858083007600b43d497cf00ba01340a3836b0409015e03e8019001a1c2c12a81110ada015c021815d039206d43a8844d045a15343bf8001005a1ea403c81030286507422c834d05ee017c1cc802b07c5015e03c8019001a1c2c03380690152044411d8057069e0872054c00104aa172c00b841702020ccc658818901520fea03ec001005a00a426884a515061ebc50e400d800200b4014807d001a13442528a8306da4bd450e407d838a08944988331000200a426884d7098a29e420b89728033006408f828a803301e42e5801903ce01f438580830156056c01c81010582305c2d540ab800201e4081801903ce01f438585cb010602ac2c480290aba12cc12c85d110de47a4024802d0f525f3c0788053009a5dfc258837b0d7a4fa40a3805c8157048c01c91332f9d020e12a84fd0b72159c8cf8333045501f600c81e700f2022c023805d014601f404185b9209a02a609c8086814700a43858079009200b43d483130146029e01181468147083c42f40838032079c03c808b00ba011c38581110b9607840ef807d09fa159cab287390c760ca203ec029009200b43d480a28047238403e40198116000402481a90ada044402380230032150428184fd0b0e5ffc22940238e160954023856d09660444016802900f2040c2a780f308a601a40768139010e044c091805f0b460e642df83ef3062119a00cc00100321c2c12a8049022206a4050856d005a1ea403c81030b96008c05380830286040419985530356404420c9187069a00ac07b40a780f2172c38582550ada04440a18333014e154c808819f10bd008e000870b04aa01240d48023015201a442f401982860004385801900f201240d48255022202842b685cb014e05744698553087207fa053c70b04aa15b4088823b02020ccc2a99011083210e422c82de8147051c1b5984706ed02862b6806708360684038806c813700041bd802d005201e425283b70a4a13442ab976b0b7a00943a7846681170da40f1836f076d017600080290aba135c0168079011612941db85d110de21c48f484e10a4a017439598172992021c233837b269901768eb83b70052022c016807923f20c6cc338467004a01fa016c00100ba11941db8029094a13442d380790e5212142af87330ba221c443991d7286221ac8fc947b0566119c0f7802c80bb017404d800100522a0c51495bb10f620cc02f95028137026c0ce805d155d026e02e800100522a0c5148a3f2caa56ec12e838524910176000805d014227e40148a8508621c2c515825d0135028639480790052028421895bb01460acc0f780a70baa05c2053c02d00f1028e43d883310e2475c01485a90f9a607a050c0010e522874000802915025afc43d88330f9a12dc0ce8a3280bb000402e8a850e5200041358187005201e454096bf061a21ec41983d506c20d2c51984b71439026e1b582ee80bb00a4add804590f620cc1b593e68053012401480450e522a8a022c04915420c441f08001009200a45508a7d06221ca45518787008a2a24511838d0a5d0116000807901e6040c04d813d0092017454980290e522a8c3ab8a7d062223fc05080a314460e3402283f5213e00040248a7d11fe00a43ab807901e6040c04d813d0142028c022872915460c44511838d15421e1c480805d021d011620b856d0042005c01e804481370004024805d152600a455080790e522a8c3c380f30eae29f447f85cb06f60094511812d0a5e2a2409984170ada008400b81e70aa600f4281859505c90176000804900522a8403c872915461e1c079875714fa16bc18885cb09fa159c1fd836b00fe0dec09d802515d2288c12e98070f4231fc544872b0d7a5c6c20b9565299201742668071049101fe2dc80b4805301fc055809b00922a7c03c81031542) (ReplayFast.packedGroup 6 0xc540bb847280a71464305817f057a42ec7e58dc7058e08ca01ec07b001a42cc15e8338806f00f4305807b006a073c0dc80d90656177c0b185db028200dc11782c7230605ca01bc02706321de4140814b092205fa01ac03502c631bc06c4035830615ac190402b8146060c190853b0da5000e00f807b001600dc0158003006a014c7ca82bd216500d600690ae805701ec005801f00ee007c11d807b006e033c04180351c120cf473b802b021e376a01ac07b003e00dc04180b3006a1f9474582bd05f500d603d801f006a08ec95f90b908160af47cc403785de412415e8f64806b002c02a80cf003e01ec0538451208a412481d8d9729363d943038037034e534c3fb87f9107a21a401a823b0c4e411c087885e814f01ec05340558c36011c0578054814f033c0ab823b0c3601dc041885f01b2043c0534077a16e0cd415e8f96803f002c0d7801f208a18741a08e75017a370a00fc07b001606bc30e80af068201dc06d82ef209233fc00f82bf1e35036e04180a783ba39da051c44703050276a2e955d02c6159200fc115023a03ca005c07b019e030407286110d2e1a4c0f1801f06ca051419f82d521760a540bf800b0396457a03dc0bf009601ec0458619018202bc10b80710d261a542c2975f12e2032c081911b02d1012e03d952d0c3201c43ba892f0a2a0454025407b8ee6022c30c80af00aa011c03b861900e20304baf956b0a1a16e408a80f280ef04f4681405182c605aa027c61900e1012e08580c12ebd00d61fc87310cb100be04582170dae3d94177815b057a4122015c08b008e00d4027802b0116085c04a802f10be3eac02880a702364adc23780db00125f3a017c85f1f56014408d92b7075a0e8a015c077005e1af404a808b008e182c0a48217001a18a40c7804b1a861a6c3f887f70ff2091c04e87fb10d24abc16382a12076340467e803f035a0fa444c800501ce00ac2ec81630cb20fac777874b0ab614d2015c0f900f6028c0158497059d01ee3dd888322260382027c08b008e00d410b8e3e806b0254045807b016614c473681590fe21fec01a8e17022e06fc02740f180f201d405a927d01e1031630d80c5015e0e220b5c161008e105c369400384c6000a000c00103210596321800282c700041ca800282c3000c000839081b30364001415d80020d7c001415b800600041ac4157800600041a94151800209ec001414f856a000a039c003000201ca0a3c0010555050e1be8002826b04d4001413d83d6000a09cc5d7000504ce24d800281030204001412f909e000a096c1d9000504ae19380028253170c00140c7818e000a093c00113bd047e000824082370be4001411785e2000a089c1b7000504460de8002821f064c001410b8006000416d4109a30a000a082d35500050406a3e800281f3536c00140f7a622000a07ad243000503ce001800105ad03c6093800281db123c00140ebaf82000a072c0010552000a070c0010445037e8e6800281bb0004b8b40d78b9e000a067c00300020a0a066c98f0005031613380028187000c00082448183000411e8002817f000c0009630817357a400140b7800255b205ad541000502be001800129c902ae9ec800281534fac00140a7831a000a051d4d90005026e35f800281131b0400140838dea000a03fc647000501f6326800280f709bc001407984e2000a03ac6c7000501c600091750005017e0008a7c80bb000453d4059800228ca02bc4b90005014e37c8002809b133c001404989a6000a022c4db0005010637e8002807f1bfc001403d8c8a000a01dc4d9000500ce00084a4805b0004542402980022a0a011c001139d008612d80028033097c001401784c2000a00ac7030005004e0008a1c80230004540400d801a000c00084d309b629f2006c0030b6a12cc26c85f88007000c0168029001a2aac242836b25ea289a006c001000600b40068555005201e43a480110b5204ac39984a509a251ac9ba85bd10e20bf42ea837b23ae588c04391f92b4202dc00a9147056100460168013005100360168029002200343998013876e0c242648a28801b000400680110e565174001804900522aac2428a8106d613442188071067100460008003005a00a40088aab090a2a042d491ef21d656ea008c001005a00a43a48011076e2a0c18482cc8023000401687490052157c00685b9000601e42d4812b0f0e1294268946b117e4dd4438837b05fa17548eb808701e647e419691aa801b0004001802d009200a412c87411b360034438887323ae21ac2ff8315002212941db8525090a13449cd92b8802317fc8f78a9930262aaa006c0010092000c6cd84a10051000e006802118de15b403c85cb0022079c00b803d00d6000c3ab84ac802301e40068021006631bc014801900b20044035800b007616ac009820d0589004e2c3803b0ada040c2e580f30eae154c21c94c105aa582409e40118002007c010802d005201e42e58007002203c4029804d032a0dec0018757004a0fec3c78075143a28a418d8a21097e47d2001c01f0022001c03c8021009a0654009800d006631bc2e4856d005a00a410682c50ffe1cb401f80030efe026c14c82eb00462cc432a403398de15b42e58087007201acbf7801300a644cc20183fb0eae0bac15b820d20a258e40f24021808200340108033008a11d44fb40458066))) (q (ReplayFast.packedGroup 6 0x6ec1ae8602802b002c514800b00ea2aba008c00d0016000c002846f00f212cc0084013801a002c001800508de01e425986bd002300fc44e920f2b762a82000c003001e0014320807908de12cc2e380130022000400b94850029005e001800d001601e407286110d2e055c67f8113027656ec1218bb08023105c0084013882e00440018005001e11bc32080790966083c08881811b3604e40058aa080230864072400f800a11bc1d14005801a004c0248e73000a004476d80b11b82019c0074011800600340248e7300f2410c19c8013000a196c76d81210162370401c801100d500160068003000a01240a0807920860ce40078137027613ec0e1807b02fd0016005800513b5004e005800513b60026004800d000601241ee400980160034001808b009201e40a090430012071c1598087042a059c5508a990aba0074a6082fd02650046176806e80130034001800b028201245148aaf1542053c28380252ca900160028007801628a2002c00d0006012403c85c70716038c003800900220014009811100363e1c1f182af20de07440e7837880270034001838b009201e4818823b01760352002c0030716004c04580048027006cc1682ed06f100160068003009201e471b800d0006012403c903707d2004404c838b011a023c36b8fd7029a004c3f595c5026203ec0748005101207b4345807280270034001804900f21b5c7eb87df11325b5c03084510c82044c020823f1f4d0046001800d01320e2c024807901fe4e7c62a87eb01221f7c44c96d700c2004422887630c82044c36b80411f4e08fc7eb4011801a000c024807900360de432080148013000c006800700f201241c580e3013204942e38013002e00340248ec700123a142308011057a0a8c15d8ed91d664fe473e4009801a0124742800908c1004e006800300f20124754982d05da14a2003c003001a02641c58049024a0fcc06380430026001c2308ec71d0a002614082af05463ae416a8eb2800f000c006807900920e2c07185c7000e162c2cf861b01e5001e09285c700120294003805b018900260048107010a25c406e40178006003404c804906ba1182009c00d001604941d185cd004e01945554011801a055406580490db6054c76380b70b6a0e8a005c61f000700440058689001a0edc18895bb000621c48eb8365285d000e00884650006002c01383108007173400f80030026054c09f4013803e000c06090bb03820f92001c01f00161d4c0018691039a0f92001c00d0b4e000c44688751132007c0058753009a013cc0b83e5039a1af401f8017079e13841dc400380260394005856d003e1d4c027877f00060034add8875113201c430d80e5001615b400f8753009e1dfc045809f009a0f3c066801709e200fc38686bd00321b6c10640138b9a007c00587530d22004a00fc01108c9006600685cd02c60554add887b0fc201340c080a100a2018403483a30192071c0e08095021a034c18f4013839a0e8a005c485002644bc00540138016049408f400b8126003400583b68023004400683b706360c4403a8017025a020418788928023003418d804902820424147400f8222050c821400d805200cc006836b001e16a406f82ff00b1003e008805e801b004402f80190066022c00980250196021c091820b03e215c4192801102ce049c02e82dd001a0804001836b01be611c0a3802d001e3e0436d921f2981004e1d18011806600440138021005a0dac4c58012802300cc1b5801f00220c2401940218282008a00fc0031089006600c803306c2008c0a0805f0b5204041bf8012803300cc94680128017187c188801901ee0064005801f2b7621bc056939f05d1006600597b100320084132819d04f2002cadd886f0c7a0ba2010c019001616bc08282e88033000c00c85d50e69006600c801f001606740fc95bb10ea2264438884910de47a402685af00f200fc00a86271776322429692c701360b4c2bf80fd01f6025c38d860708e211dc1f48031129a4aca00cc00b2b7621ec419801907165cb200fd12f0017000c00f8021001600d401b85af009a3c2443891d725b2568c0fb82d902560a1c0af819d038e0acc371810f1f8e0b241b340378e66008201ac04d0042157c8fd400b803e0b9c2d7804d0016008600f8ad1009a16bc17480a901ee01e443a8899007e1af416c8bbb06d604ba00fc01f0042121400b804d0b5e03c405480f710ea226401f86bd05b22ab2010c5af062e03c40548b2501ee21ec0ce883315be0dacb82401f809a16bc78488751132007c0b2887123ae000c0108017016a04a409680d70d7a0224320807f006a0b64ad191d7109216bc2be8577006e1cac2f6932b0f3a023c3c485e5106e0fe42828740806f15dc2be91d7109216bc399943126561e748248789044217940b787bc806b19042d7804d1e1221c48eb855f0f1a03d4136879d0e561cc43b280b920ee088402387bd2c5a41ca010c04d0b5e3c2443a889910e2475c439855f025a568c1568021046203d2010c86b0abe0082015c53d0a9a01b4023815c80434a04077401f804201f400a400b9e12317443840038116002c03d801f0182003400184051f363e543998737008e027428c811906d6142c85d80d120220c4cbff80350da5000e03d800b003e000c10b80c100ee00f402380370056061c0e781b900a6) (q (ReplayFast.packedGroup 3 0x2ac00a864103550006005814100161734000801100260034001800f004e005a005c00102c2002c00c80c31f2a0ce415e8561055e42cc7999077009602fa00cc0010016006c0b090428017011400c800a8003022c000400381da000a006c0650019006e03c80028033015c006400b8016320200bc00b155d005600589f68027002c54740118016276a007c00b155500160058a3e8003000c03c8001000a00bc0a880150d22411a002c00300f2000412a800f082e00140178150800b17a434882190276237a000c0050222105c000800f08de085c0098011002a0acc0038019002e00aa00cc7bf0f8a04ec98f40178006) (ReplayFast.packedGroup 1 0x38003028200040b1800880070e8c2e6800100760044006800f0ad6009c00b863d01d604d44498063000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36219 : (runProg 6 (evenMask 217) (s36219,get4 s36219 0) p36219).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h80 h87 h90 h118 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s36219 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7613,(R u1 Z4 1)⟩,⟨Z1096,(R (R Z4956 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1771,Z5734,Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z6940 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3773,Z7774,(R u65 Z231 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5033 u12 12) u76 76),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u118 Z1981 118),(R Z5845 u126 126),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2676,Z7073,Z2676,Z2676⟩⟩,⟨⟨(R Z639 u14 14),(R (R Z4104 u12 12) u76 76),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u26 Z1415 26),Z5280,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6491 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2865 u64 64),Z7218,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z985 u87 87),Z4585,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1575,(R Z5544 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2311 45),Z6809,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3103 u128 128),Z7458,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7647,(R u65 Z32 65)⟩,⟨(R u118 Z1134 118),(R (R (R Z4973 u12 12) u76 76) u87 87),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u107 Z1830 107),Z5756,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z6964 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z341,Z3854,Z7803,Z341⟩,⟨(R u26 Z1311 26),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2034,(R Z5866 u126 126),Z2034,Z2034⟩,⟨(R u113 Z2726 113),Z7108,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z716 78),Z4236,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5309,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u43 Z2210 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),Z7246,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1002,Z4676,Z1002,Z1002⟩,⟨Z1591,(R Z5567 u87 87),Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z6836,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3181 u64 64),Z7501,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,Z7676,(R u65 Z70 65)⟩,⟨Z1162,(R (R Z5001 u12 12) u76 76),Z1162,Z1162⟩,⟨Z1877,Z5780,Z1877,Z1877⟩,⟨Z2628,(R Z6982 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z369 8),Z3881,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1327 26),Z5207,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u8 Z2056 8),(R Z6054 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2791,Z7139,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4382 u87 87),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1501,Z5372,Z1501,Z1501⟩,⟨(R u107 Z2232 107),(R Z6723 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (R Z7410 u64 64) u128 128),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨Z1025,(R (R Z4921 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1625,Z5657,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3260 u128 128),(R (R Z7545 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R (R Z7722 u64 64) u128 128),Z141⟩,⟨(R u8 Z1211 8),(R (R Z5017 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z1925 109),(R Z5814 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R Z7007 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4075 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1393,(R Z5256 u126 126),Z1393,Z1393⟩,⟨Z2078,Z6304,Z2078,Z2078⟩,⟨Z2827,(R (R Z7166 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z931 u90 90),Z4512,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1523,Z5502,Z1523,Z1523⟩,⟨(R u43 Z2250 43),Z6745,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z7431,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1041,(R (R (R Z4938 u12 12) u76 76) u87 87),Z1041,Z1041⟩,⟨(R u80 Z1663 80),Z5708,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2491 49),(R Z6905 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,Z7586,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R (R Z7626 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1101,(R (R Z4960 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1779,(R Z5741 u126 126),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R (R Z7781 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u26 Z1255 26),(R (R Z5037 u12 12) u76 76),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z1996,Z5851,Z1996,Z1996⟩,⟨Z2680,Z7079,Z2680,Z2680⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4112 u12 12) u76 76),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1426 26),Z5287,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2176,(R (R Z6566 u64 64) u128 128),Z2176,Z2176⟩,⟨(R u118 Z2870 118),Z7225,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z990,Z4608,Z990,Z990⟩,⟨Z1579,(R Z5548 u87 87),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),(R (R Z7467 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7653,(R u1 Z38 1)⟩,⟨Z1149,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z1149,Z1149⟩,⟨Z1849,Z5763,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z6969 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3861,Z7825,(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1315 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2043,(R Z5954 u70 70),Z2043,Z2043⟩,⟨(R u118 Z2772 118),Z7112,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z741,Z4252,Z741,Z741⟩,⟨Z1471,(R Z5330 u87 87),Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,(R (R Z7256 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z1006,Z4692,Z1006,Z1006⟩,⟨Z1602,(R Z5574 u87 87),Z1602,Z1602⟩,⟨(R u45 Z2332 45),Z6848,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z7507,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7687 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5005 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1882,Z5785,Z1882,Z1882⟩,⟨Z2640,(R Z6990 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3885,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1365,(R Z5224 u87 87),Z1365,Z1365⟩,⟨Z2060,(R (R (R Z6098 u64 64) u70 70) u128 128),Z2060,Z2060⟩,⟨Z2797,Z7149,Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4400 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1507,(R Z5380 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2236 107),(R Z6728 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7414,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1029,(R (R Z4926 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1636,Z5669,Z1636,Z1636⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6886 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3319,(R (R Z7560 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z183,Z3733,Z7738,Z183⟩,⟨(R u8 Z1217 8),(R (R Z5021 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1943,Z5819,Z1943,Z1943⟩,⟨Z2664,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2664,Z2664⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4079 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1398,Z5262,Z1398,Z1398⟩,⟨Z2086,(R (R Z6348 u64 64) u128 128),Z2086,Z2086⟩,⟨(R Z2836 u87 87),Z7191,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z936,Z4540,Z936,Z936⟩,⟨(R u26 Z1530 26),(R (R Z5530 u87 87) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2273 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3074 u64 64),Z7435,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1064,(R (R Z4943 u12 12) u76 76),Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5713,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6910 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7595,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7634,(R u65 Z24 65)⟩,⟨Z1109,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1109,Z1109⟩,⟨Z1784,Z5746,Z1784,Z1784⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6952 u70 70),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u8 Z263 8),Z3825,(R (R Z7786 u64 64) u128 128),(R u8 Z263 8)⟩,⟨(R Z1301 u90 90),(R (R Z5041 u12 12) u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7089,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4120 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1446,Z5298,Z1446,Z1446⟩,⟨Z2196,Z6590,Z2196,Z2196⟩,⟨(R u118 Z2878 118),Z7229,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z994,Z4628,Z994,Z994⟩,⟨Z1583,(R Z5555 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2320 109),Z6822,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),Z7474,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,Z7661,(R u1 Z42 1)⟩,⟨Z1153,(R (R Z4993 u12 12) u76 76),Z1153,Z1153⟩,⟨Z1859,Z5769,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6973 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3868,(R (R Z7841 u64 64) u128 128),(R u8 Z354 8)⟩,⟨(R u26 Z1319 26),(R Z5194 u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2048,Z5994,Z2048,Z2048⟩,⟨(R (R u118 Z2781 118) u126 126),Z7121,(R (R u118 Z2781 118) u126 126),(R (R u118 Z2781 118) u126 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4316 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1490,(R (R Z5338 u87 87) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2223 43),(R Z6713 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2958,Z7278,Z2958,Z2958⟩⟩,⟨⟨Z1016,(R Z4704 u126 126),Z1016,Z1016⟩,⟨Z1611,(R (R Z5579 u87 87) u126 126),Z1611,Z1611⟩,⟨(R u109 Z2356 109),Z6853,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),Z7525,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R Z7696 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z5009 u12 12) u76 76),Z1201,Z1201⟩,⟨Z1886,Z5791,Z1886,Z1886⟩,⟨Z2648,(R Z6998 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4058 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5232 u87 87),Z1383,Z1383⟩,⟨(R u8 Z2064 8),(R (R Z6166 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2811,Z7155,Z2811,Z2811⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4414 u87 87) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1514,Z5392,Z1514,Z1514⟩,⟨(R u107 Z2240 107),Z6734,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),Z7420,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z1033,(R (R Z4930 u12 12) u76 76),Z1033,Z1033⟩,⟨(R (R Z1649 u16 16) u64 64),Z5686,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6892 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3351,Z7569,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3759,(R (R Z7747 u64 64) u128 128),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1221 8),(R (R Z5025 u12 12) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z1964 u54 54),Z5828,(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2668,(R Z7024 u70 70),Z2668,Z2668⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4086 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,(R Z5266 u126 126),Z1407,Z1407⟩,⟨(R Z2097 u72 72),Z6414,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,Z7200,Z2840,Z2840⟩⟩,⟨⟨Z959,Z4552,Z959,Z959⟩,⟨Z1547,(R Z5534 u87 87),Z1547,Z1547⟩,⟨(R u45 Z2299 45),Z6786,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3082,Z7444,Z3082,Z3082⟩⟩,⟨⟨Z1077,(R (R Z4947 u12 12) u76 76),Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5720,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7641,(R u65 Z28 65)⟩,⟨Z1126,(R (R (R Z4969 u12 12) u76 76) u87 87),Z1126,Z1126⟩,⟨(R u107 Z1818 107),Z5751,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6959 u70 70),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R u8 Z308 8),Z3829,(R (R Z7796 u64 64) u128 128),(R u8 Z308 8)⟩,⟨Z1306,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1306,Z1306⟩,⟨Z2026,(R Z5862 u126 126),Z2026,Z2026⟩,⟨(R u113 Z2718 113),Z7101,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z703 78),Z4210,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1461 u90 90),Z5304,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2202,(R (R Z6600 u64 64) u128 128),Z2202,Z2202⟩,⟨(R Z2891 u128 128),Z7236,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z998,(R Z4644 u126 126),Z998,Z998⟩,⟨Z1587,(R Z5559 u87 87),Z1587,Z1587⟩,⟨(R u109 Z2324 109),Z6829,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R (R Z7487 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7668,(R u65 Z63 65)⟩,⟨Z1158,(R (R Z4997 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1870,Z5775,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z6977 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3877,(R (R Z7852 u64 64) u128 128),(R u8 Z360 8)⟩,⟨(R u26 Z1323 26),Z5203,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2052,(R Z6034 u70 70),Z2052,Z2052⟩,⟨(R (R u118 Z2785 118) u126 126),Z7131,(R (R u118 Z2785 118) u126 126),(R (R u118 Z2785 118) u126 126)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4374 u87 87),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1497,Z5364,Z1497,Z1497⟩,⟨(R u107 Z2227 107),(R Z6719 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,Z7399,Z2975,Z2975⟩⟩,⟨⟨Z1020,Z4720,Z1020,Z1020⟩,⟨(R Z1620 u87 87),(R (R Z5584 u87 87) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6858,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3250,Z7533,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R (R Z7704 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u8 Z1207 8),(R (R Z5013 u12 12) u76 76),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1890,Z5804,Z1890,Z1890⟩,⟨Z2652,(R Z7002 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z459,(R (R (R Z4066 u12 12) u76 76) u87 87),Z459,Z459⟩,⟨Z1389,Z5248,Z1389,Z1389⟩,⟨(R u8 Z2068 8),(R (R Z6230 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2816,Z7161,Z2816,Z2816⟩⟩,⟨⟨Z906,Z4494,Z906,Z906⟩,⟨Z1518,Z5411,Z1518,Z1518⟩,⟨(R u43 Z2244 43),Z6739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z7424,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1037,(R (R Z4934 u12 12) u76 76),Z1037,Z1037⟩,⟨Z1656,(R Z5700 u126 126),Z1656,Z1656⟩,⟨(R u80 Z2476 80),(R Z6898 u70 70),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3380,Z7576,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,(R (R Z7762 u64 64) u128 128),(R u1 Z199 1)⟩,⟨Z1242,(R (R Z5029 u12 12) u76 76),Z1242,Z1242⟩,⟨(R Z1969 u54 54),(R Z5835 u126 126),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2672,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z618,(R (R Z4094 u12 12) u76 76),Z618,Z618⟩,⟨Z1411,Z5273,Z1411,Z1411⟩,⟨(R Z2101 u72 72),Z6472,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2859,(R (R Z7214 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z972,Z4572,Z972,Z972⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5540 u87 87) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2307 45),Z6797,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3099 u128 128),Z7451,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4951 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1755,Z5728,Z1755,Z1755⟩,⟨(R u113 Z2515 113),(R Z6935 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,(R (R Z7604 u64 64) u128 128),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R (R Z7617 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1097,(R (R Z4957 u12 12) u76 76),Z1097,Z1097⟩,⟨Z1774,Z5735,Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R Z6941 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R (R Z7775 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z5034 u12 12) u76 76) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u118 Z1983 118),Z5846,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2677,Z7075,Z2677,Z2677⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4106 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1417 26),Z5281,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6492 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2866 u54 54) u64 64),Z7219,(R (R Z2866 u54 54) u64 64),(R (R Z2866 u54 54) u64 64)⟩⟩,⟨⟨Z986,Z4587,Z986,Z986⟩,⟨Z1576,(R Z5545 u87 87),Z1576,Z1576⟩,⟨(R u45 Z2312 45),Z6811,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u128 128),Z7459,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7650,(R u65 Z34 65)⟩,⟨(R u118 Z1136 118),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1833,(R Z5759 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6965 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z344,Z3858,(R (R Z7807 u64 64) u128 128),Z344⟩,⟨(R u26 Z1312 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2035,Z5867,Z2035,Z2035⟩,⟨(R u118 Z2763 118),Z7109,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4242,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1466,(R Z5310 u126 126),Z1466,Z1466⟩,⟨(R u43 Z2212 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2930 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z1003,Z4680,Z1003,Z1003⟩,⟨Z1592,(R Z5569 u87 87),Z1592,Z1592⟩,⟨Z2329,(R (R Z6838 u64 64) u128 128),Z2329,Z2329⟩,⟨(R (R Z3182 u54 54) u64 64),Z7502,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R (R Z7677 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1163,(R (R Z5002 u12 12) u76 76),Z1163,Z1163⟩,⟨Z1878,(R Z5781 u126 126),Z1878,Z1878⟩,⟨Z2633,(R Z6985 u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u8 Z372 8),Z3882,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1330 26),(R Z5208 u87 87),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2057,(R Z6056 u70 70),Z2057,Z2057⟩,⟨Z2794,Z7143,Z2794,Z2794⟩⟩,⟨⟨(R u80 Z813 80),(R Z4384 u87 87),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1503,Z5374,Z1503,Z1503⟩,⟨(R u107 Z2233 107),(R Z6724 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7411,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z1026,(R (R Z4922 u12 12) u76 76),Z1026,Z1026⟩,⟨Z1626,Z5658,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7551 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3713,Z7724,(R u8 Z160 8)⟩,⟨Z1212,(R (R Z5018 u12 12) u76 76),Z1212,Z1212⟩,⟨(R u109 Z1930 109),Z5815,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z512,(R (R Z4076 u12 12) u76 76),Z512,Z512⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨Z2080,Z6306,Z2080,Z2080⟩,⟨Z2830,(R (R Z7172 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z932,Z4520,Z932,Z932⟩,⟨(R u26 Z1524 26),(R Z5521 u87 87),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2269 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3052,Z7432,Z3052,Z3052⟩⟩,⟨⟨Z1042,(R (R Z4940 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u80 Z1665 80),Z5709,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u49 Z2495 49),(R Z6906 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3445,(R (R Z7587 u64 64) u128 128),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R (R Z7631 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z4961 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1780,Z5743,Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R Z6947 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3800,Z7782,(R Z244 u70 70)⟩,⟨Z1292,(R (R Z5038 u12 12) u76 76),Z1292,Z1292⟩,⟨Z2017,(R Z5852 u126 126),Z2017,Z2017⟩,⟨Z2681,(R (R Z7081 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1428 26),Z5291,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2177,(R (R Z6568 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2872,(R (R Z7226 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z991,Z4612,Z991,Z991⟩,⟨Z1580,(R (R Z5549 u87 87) u126 126),Z1580,Z1580⟩,⟨(R u109 Z2316 109),Z6818,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),Z7468,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7654,(R u1 Z39 1)⟩,⟨Z1150,(R (R (R Z4978 u12 12) u76 76) u87 87),Z1150,Z1150⟩,⟨Z1850,Z5764,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R (R (R Z6970 u64 64) u70 70) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3863,(R (R Z7831 u64 64) u128 128),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1316 26),(R (R (R Z5054 u12 12) u76 76) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2044,(R Z5956 u70 70),Z2044,Z2044⟩,⟨(R u118 Z2773 118),Z7113,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z746 u16 16),Z4280,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1477,(R Z5331 u87 87),Z1477,Z1477⟩,⟨(R u43 Z2218 43),(R (R Z6708 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2946,Z7263,Z2946,Z2946⟩⟩,⟨⟨Z1007,Z4696,Z1007,Z1007⟩,⟨Z1605,(R (R Z5575 u87 87) u126 126),Z1605,Z1605⟩,⟨(R u45 Z2334 45),Z6849,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3226,(R (R Z7511 u64 64) u128 128),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7688,(R u1 Z100 1)⟩,⟨Z1168,(R (R Z5006 u12 12) u76 76),Z1168,Z1168⟩,⟨Z1883,(R Z5786 u126 126),Z1883,Z1883⟩,⟨Z2645,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2645,Z2645⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1371,(R Z5225 u87 87),Z1371,Z1371⟩,⟨Z2061,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2061,Z2061⟩,⟨Z2807,Z7150,Z2807,Z2807⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4408 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1509,Z5382,Z1509,Z1509⟩,⟨(R u107 Z2237 107),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7416,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z1030,(R (R Z4927 u12 12) u76 76),Z1030,Z1030⟩,⟨(R Z1646 u16 16),Z5671,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6888 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3322,(R (R Z7566 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3735,Z7739,(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1218 8),(R (R Z5022 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1944,Z5825,Z1944,Z1944⟩,⟨Z2665,(R Z7016 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4080 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1399,Z5263,Z1399,Z1399⟩,⟨Z2087,Z6366,Z2087,Z2087⟩,⟨(R Z2837 u87 87),Z7192,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z941,(R Z4546 u126 126),Z941,Z941⟩,⟨(R u26 Z1532 26),(R Z5531 u87 87),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2274 107),Z6779,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3075 u64 64),Z7441,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1065,(R (R Z4944 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5714,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6911 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,(R (R Z7596 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7636,(R u65 Z25 65)⟩,⟨Z1112,(R (R Z4965 u12 12) u76 76),Z1112,Z1112⟩,⟨(R u43 Z1789 43),(R Z5748 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6953 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3826,(R (R Z7790 u64 64) u128 128),(R Z272 u14 14)⟩,⟨(R Z1302 u90 90),(R (R Z5042 u12 12) u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2022,Z5857,Z2022,Z2022⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7090,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u109 Z664 109),Z4196,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1448,Z5300,Z1448,Z1448⟩,⟨Z2197,(R (R Z6597 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u118 Z2879 118),Z7231,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z995,Z4632,Z995,Z995⟩,⟨Z1584,(R Z5556 u87 87),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6823,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7477,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7664,(R u1 Z43 1)⟩,⟨Z1154,(R (R Z4994 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1862,Z5770,Z1862,Z1862⟩,⟨(R u113 Z2605 113),(R Z6974 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3873,(R (R Z7842 u64 64) u128 128),(R u8 Z356 8)⟩,⟨(R u26 Z1320 26),Z5197,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2049,Z6008,Z2049,Z2049⟩,⟨(R (R u118 Z2782 118) u126 126),Z7122,(R (R u118 Z2782 118) u126 126),(R (R u118 Z2782 118) u126 126)⟩⟩,⟨⟨Z750,Z4324,Z750,Z750⟩,⟨Z1493,(R Z5339 u87 87),Z1493,Z1493⟩,⟨(R u43 Z2224 43),(R Z6714 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2959 26),(R (R Z7282 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z1017,Z4708,Z1017,Z1017⟩,⟨Z1614,(R Z5580 u87 87),Z1614,Z1614⟩,⟨(R u109 Z2357 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3236 u64 64),Z7526,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,Z7697,(R u65 Z118 65)⟩,⟨Z1203,(R (R (R Z5010 u12 12) u76 76) u126 126),Z1203,Z1203⟩,⟨Z1887,Z5792,Z1887,Z1887⟩,⟨Z2649,(R Z6999 u70 70),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,(R (R Z5233 u87 87) u126 126),Z1385,Z1385⟩,⟨(R u8 Z2065 8),Z6174,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2812,(R (R Z7157 u64 64) u128 128),Z2812,Z2812⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4416 u87 87) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1515,Z5408,Z1515,Z1515⟩,⟨(R u107 Z2241 107),Z6735,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),Z7421,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z1034,(R (R Z4931 u12 12) u76 76),Z1034,Z1034⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5696 u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6893 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3372,Z7570,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z3760,(R (R Z7753 u64 64) u128 128),(R (R Z193 u72 72) u76 76)⟩,⟨Z1223,(R (R Z5026 u12 12) u76 76),Z1223,Z1223⟩,⟨Z1965,(R Z5830 u126 126),Z1965,Z1965⟩,⟨Z2669,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4088 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z5267,Z1408,Z1408⟩,⟨(R Z2098 u72 72),(R (R Z6446 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2846,(R (R Z7201 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z960,Z4556,Z960,Z960⟩,⟨(R u78 Z1548 78),(R Z5537 u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),Z6788,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3093,Z7447,Z3093,Z3093⟩⟩,⟨⟨Z1078,(R (R Z4948 u12 12) u76 76),Z1078,Z1078⟩,⟨Z1731,Z5722,Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R Z6932 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3489,Z7600,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7642 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u118 Z1128 118),(R (R (R Z4970 u12 12) u76 76) u87 87),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u107 Z1819 107),(R Z5752 u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6960 u70 70),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,Z7797,(R u8 Z309 8)⟩,⟨(R u26 Z1308 26),(R (R Z5046 u12 12) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2028,Z5863,Z2028,Z2028⟩,⟨(R u113 Z2719 113),Z7102,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4212,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R Z1462 u76 76) u90 90),(R Z5305 u126 126),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2203,Z6606,Z2203,Z2203⟩,⟨(R u49 Z2895 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z999,Z4648,Z999,Z999⟩,⟨Z1588,(R Z5561 u87 87),Z1588,Z1588⟩,⟨(R u109 Z2325 109),Z6830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),(R (R Z7488 u64 64) u128 128),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7672 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1159,(R (R Z4998 u12 12) u76 76),Z1159,Z1159⟩,⟨Z1873,Z5776,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z6979 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3878,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1324 26),Z5204,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u8 Z2053 8),(R Z6042 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R (R u118 Z2786 118) u126 126),(R (R Z7136 u64 64) u128 128),(R (R u118 Z2786 118) u126 126),(R (R u118 Z2786 118) u126 126)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4376 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1498,Z5365,Z1498,Z1498⟩,⟨(R u107 Z2228 107),(R Z6720 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,Z7401,Z2986,Z2986⟩⟩,⟨⟨Z1021,(R Z4722 u126 126),Z1021,Z1021⟩,⟨(R Z1622 u87 87),(R Z5585 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3252,Z7534,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R (R Z7711 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1208,(R (R Z5014 u12 12) u76 76),Z1208,Z1208⟩,⟨(R u45 Z1892 45),Z5807,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2653,(R Z7003 u70 70),Z2653,Z2653⟩⟩,⟨⟨(R u26 Z469 26),(R (R (R Z4068 u12 12) u76 76) u87 87),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1390,Z5249,Z1390,Z1390⟩,⟨(R u8 Z2069 8),(R (R Z6232 u64 64) u128 128),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2818,(R (R Z7162 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z921,Z4496,Z921,Z921⟩,⟨Z1519,(R Z5415 u126 126),Z1519,Z1519⟩,⟨(R u43 Z2245 43),Z6740,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),Z7425,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1038,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1038,Z1038⟩,⟨(R u80 Z1657 80),Z5701,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u80 Z2479 80),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3392,(R (R Z7577 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3764,(R (R Z7767 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1245,(R (R Z5030 u12 12) u76 76),Z1245,Z1245⟩,⟨Z1970,Z5838,Z1970,Z1970⟩,⟨Z2673,Z7041,Z2673,Z2673⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4096 u12 12) u76 76),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1412,Z5274,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6486,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2861 u54 54) u64 64),Z7215,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨Z982,Z4576,Z982,Z982⟩,⟨Z1572,(R Z5541 u87 87),Z1572,Z1572⟩,⟨(R u45 Z2308 45),Z6801,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3100 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1093,(R (R (R Z4952 u12 12) u76 76) u87 87),Z1093,Z1093⟩,⟨Z1756,(R Z5730 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2516 113),(R Z6936 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7606,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3519,Z7618,(R u1 Z18 1)⟩,⟨Z1098,(R (R Z4958 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1775,(R Z5736 u126 126),Z1775,Z1775⟩,⟨Z2522,(R Z6943 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3794,Z7776,(R u65 Z233 65)⟩,⟨(R Z1253 u72 72),(R (R Z5035 u12 12) u76 76),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u118 Z1986 118),(R Z5848 u126 126),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2678,Z7076,Z2678,Z2678⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4108 u12 12) u76 76),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1420,Z5282,Z1420,Z1420⟩,⟨Z2155,(R (R Z6530 u64 64) u128 128),Z2155,Z2155⟩,⟨(R u118 Z2867 118),Z7220,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z988 u87 87),Z4588,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1577,(R Z5546 u87 87),Z1577,Z1577⟩,⟨(R u109 Z2313 109),Z6812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R (R Z7460 u64 64) u128 128),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3593,(R (R Z7651 u64 64) u128 128),Z35⟩,⟨(R u118 Z1139 118),(R (R (R Z4975 u12 12) u76 76) u87 87),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1837,Z5760,Z1837,Z1837⟩,⟨Z2575,(R Z6966 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3859,(R (R Z7817 u64 64) u128 128),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1313 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2038,(R Z5869 u126 126),Z2038,Z2038⟩,⟨(R u118 Z2764 118),Z7110,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z724,(R Z4246 u126 126),Z724,Z724⟩,⟨Z1467,Z5311,Z1467,Z1467⟩,⟨(R u43 Z2213 43),(R (R Z6672 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1004,Z4684,Z1004,Z1004⟩,⟨Z1599,(R (R Z5570 u87 87) u126 126),Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z6839,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3183 u54 54),Z7504,(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3656,(R (R Z7681 u64 64) u128 128),(R Z87 u70 70)⟩,⟨Z1164,(R (R Z5003 u12 12) u76 76),Z1164,Z1164⟩,⟨Z1879,Z5782,Z1879,Z1879⟩,⟨Z2634,(R Z6986 u70 70),Z2634,Z2634⟩⟩,⟨⟨(R u8 Z376 8),Z3883,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u26 Z1333 26),Z5221,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u8 Z2058 8),(R Z6058 u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2795,(R (R Z7144 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4388 u87 87),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1505,Z5376,Z1505,Z1505⟩,⟨(R u107 Z2234 107),(R Z6725 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2998 u90 90) u126 126),Z7412,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨Z1027,(R (R (R Z4923 u12 12) u76 76) u87 87),Z1027,Z1027⟩,⟨Z1627,Z5662,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6882 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3262 u128 128),Z7552,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3719,(R (R Z7726 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R u8 Z1215 8),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z1931 109),(R Z5816 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2662,(R Z7010 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4077 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1395,Z5258,Z1395,Z1395⟩,⟨Z2081,Z6342,Z2081,Z2081⟩,⟨Z2834,Z7189,Z2834,Z2834⟩⟩,⟨⟨(R Z933 u90 90),Z4534,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u26 Z1526 26),(R Z5522 u87 87),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2270 107),Z6751,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,(R (R Z7433 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z1044,(R (R Z4941 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u80 Z1668 80),Z5711,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2505 49),(R Z6907 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R (R Z7632 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1106,(R (R Z4962 u12 12) u76 76),Z1106,Z1106⟩,⟨Z1781,Z5744,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6950 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3818,Z7784,(R u8 Z251 8)⟩,⟨Z1293,(R (R Z5039 u12 12) u76 76),Z1293,Z1293⟩,⟨Z2018,Z5854,Z2018,Z2018⟩,⟨(R u49 Z2692 49),Z7086,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4116 u12 12) u76 76) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1431,Z5295,Z1431,Z1431⟩,⟨Z2178,Z6570,Z2178,Z2178⟩,⟨Z2873,Z7227,Z2873,Z2873⟩⟩,⟨⟨Z992,(R Z4616 u126 126),Z992,Z992⟩,⟨Z1581,(R Z5550 u87 87),Z1581,Z1581⟩,⟨(R u109 Z2317 109),Z6820,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),Z7469,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7658,(R u1 Z40 1)⟩,⟨Z1151,(R (R Z4991 u12 12) u76 76),Z1151,Z1151⟩,⟨Z1853,(R Z5766 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2602 113),(R Z6971 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3864,(R (R Z7832 u64 64) u128 128),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1317 26),(R (R Z5055 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2046,Z5964,Z2046,Z2046⟩,⟨(R u118 Z2776 118),Z7115,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z747 u16 16),Z4300,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1481,(R Z5335 u87 87),Z1481,Z1481⟩,⟨(R u43 Z2221 43),(R (R Z6710 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2949,(R (R Z7264 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z1008,Z4700,Z1008,Z1008⟩,⟨Z1608,(R Z5577 u87 87),Z1608,Z1608⟩,⟨(R u45 Z2335 45),Z6850,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),Z7516,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7694,(R u65 Z115 65)⟩,⟨Z1169,(R (R Z5007 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1884,Z5787,Z1884,Z1884⟩,⟨Z2646,(R Z6992 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4054 u12 12) u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1381,(R Z5226 u87 87),Z1381,Z1381⟩,⟨(R u8 Z2062 8),Z6148,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2809,(R (R Z7151 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4409 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1510,Z5385,Z1510,Z1510⟩,⟨(R u107 Z2238 107),Z6731,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),Z7417,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z1031,(R (R Z4928 u12 12) u76 76),Z1031,Z1031⟩,⟨(R Z1647 u64 64),Z5682,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2435,(R Z6889 u70 70),Z2435,Z2435⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3756,(R (R Z7740 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1219,(R (R Z5023 u12 12) u76 76),Z1219,Z1219⟩,⟨Z1950,(R Z5826 u126 126),Z1950,Z1950⟩,⟨Z2666,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4082 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1403,Z5264,Z1403,Z1403⟩,⟨Z2089,(R (R Z6398 u64 64) u128 128),Z2089,Z2089⟩,⟨(R Z2838 u87 87),Z7193,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z957,(R Z4548 u126 126),Z957,Z957⟩,⟨Z1534,(R Z5532 u87 87),Z1534,Z1534⟩,⟨(R u107 Z2276 107),Z6781,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3077 u64 64),Z7442,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1067,(R (R Z4945 u12 12) u76 76),Z1067,Z1067⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5715 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6912 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7597,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,Z7637,(R u65 Z26 65)⟩,⟨Z1122,(R (R (R Z4967 u12 12) u76 76) u87 87),Z1122,Z1122⟩,⟨Z1807,Z5749,Z1807,Z1807⟩,⟨(R u113 Z2551 113),(R Z6954 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3827,Z7794,Z300⟩,⟨(R Z1304 u90 90),(R (R Z5043 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2023,(R Z5858 u126 126),Z2023,Z2023⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7098,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4198 u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1457,(R Z5301 u126 126),Z1457,Z1457⟩,⟨Z2200,(R (R Z6598 u64 64) u128 128),Z2200,Z2200⟩,⟨(R u118 Z2882 118),Z7232,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z996,Z4640,Z996,Z996⟩,⟨Z1585,(R (R Z5557 u87 87) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z6824,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),(R (R Z7478 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7666 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1155,(R (R Z4995 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1864,(R Z5772 u126 126),Z1864,Z1864⟩,⟨(R u113 Z2612 113),(R Z6975 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3874,(R (R Z7847 u64 64) u128 128),(R u8 Z357 8)⟩,⟨(R u26 Z1321 26),Z5199,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2050,Z6022,Z2050,Z2050⟩,⟨(R u118 Z2783 118),Z7123,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u80 Z752 80),Z4360,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1494,Z5358,Z1494,Z1494⟩,⟨(R u43 Z2225 43),(R Z6716 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2962 26),(R (R Z7286 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z1018,Z4712,Z1018,Z1018⟩,⟨Z1617,(R Z5581 u87 87),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6856,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,(R (R Z7530 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3683,Z7702,(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),(R (R Z5011 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1888,Z5798,Z1888,Z1888⟩,⟨Z2650,(R (R (R Z7000 u64 64) u70 70) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4062 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5234 u87 87),Z1387,Z1387⟩,⟨Z2066,Z6208,Z2066,Z2066⟩,⟨Z2813,Z7158,Z2813,Z2813⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4420 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1516,Z5409,Z1516,Z1516⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨(R u107 Z3033 107),(R (R Z7422 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z1035,(R (R Z4932 u12 12) u76 76),Z1035,Z1035⟩,⟨(R (R Z1651 u16 16) u64 64),Z5697,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6895 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,Z7571,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z194,Z3761,Z7757,Z194⟩,⟨Z1238,(R (R (R Z5027 u12 12) u76 76) u126 126),Z1238,Z1238⟩,⟨(R Z1966 u54 54),Z5831,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2670,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4090 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,Z5268,Z1409,Z1409⟩,⟨(R Z2099 u72 72),(R (R Z6448 u64 64) u128 128),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2847,Z7203,Z2847,Z2847⟩⟩,⟨⟨Z970,Z4560,Z970,Z970⟩,⟨(R u78 Z1553 78),(R Z5538 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2301 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3094,Z7448,Z3094,Z3094⟩⟩,⟨⟨(R Z1089 u87 87),(R (R Z4949 u12 12) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1742,(R Z5723 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R Z6933 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,Z7602,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,Z7643,(R u65 Z30 65)⟩,⟨(R u118 Z1130 118),(R (R (R Z4971 u12 12) u76 76) u87 87),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u107 Z1827 107),Z5753,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6961 u70 70),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R u8 Z310 8),Z3831,Z7798,(R u8 Z310 8)⟩,⟨(R u26 Z1309 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2029,(R Z5864 u126 126),Z2029,Z2029⟩,⟨(R u113 Z2720 113),Z7104,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4224,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5306,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2204,(R (R Z6625 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2921 113),Z7238,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1000,(R Z4666 u126 126),Z1000,Z1000⟩,⟨Z1589,(R Z5562 u87 87),Z1589,Z1589⟩,⟨(R u109 Z2326 109),Z6832,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3179 u54 54) u64 64),Z7492,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7673,(R u65 Z65 65)⟩,⟨Z1160,(R (R Z4999 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1875,(R Z5777 u126 126),Z1875,Z1875⟩,⟨(R u113 Z2617 113),(R Z6980 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3879,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1325 26),Z5205,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2054,(R Z6044 u70 70),Z2054,Z2054⟩,⟨Z2787,Z7137,Z2787,Z2787⟩⟩,⟨⟨Z776,(R Z4378 u87 87),Z776,Z776⟩,⟨Z1499,Z5366,Z1499,Z1499⟩,⟨(R u107 Z2229 107),(R Z6721 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2993 u126 126),Z7405,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z1022,(R Z4724 u126 126),Z1022,Z1022⟩,⟨(R Z1623 u87 87),(R (R Z5586 u87 87) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6863,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3255,Z7536,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R (R Z7717 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u8 Z1209 8),(R (R Z5015 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z1918 109),Z5810,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2654,(R Z7004 u70 70),Z2654,Z2654⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4073 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨Z2076,Z6300,Z2076,Z2076⟩,⟨Z2819,Z7164,Z2819,Z2819⟩⟩,⟨⟨Z922,(R Z4506 u126 126),Z922,Z922⟩,⟨(R u26 Z1520 26),Z5482,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2247 43),Z6742,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),Z7428,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1039,(R (R Z4936 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u80 Z1659 80),Z5706,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R Z2482 u128 128),(R Z6902 u70 70),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3393,Z7578,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3765,(R (R Z7768 u64 64) u128 128),(R u1 Z201 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5031 u12 12) u76 76),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u118 Z1972 118),Z5843,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2674,Z7047,Z2674,Z2674⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4100 u12 12) u76 76),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1413,(R Z5275 u126 126),Z1413,Z1413⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6489 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2863 u54 54),Z7216,(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨(R Z983 u87 87),Z4580,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1573,(R Z5542 u87 87),Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3101 u128 128),Z7455,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z1094 u87 87),(R (R Z4954 u12 12) u76 76),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1768,Z5731,Z1768,Z1768⟩,⟨(R u113 Z2517 113),(R Z6937 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R (R Z7611 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R (R Z7622 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1100,(R (R Z4959 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1778,Z5738,Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R Z6944 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,Z7777,(R u65 Z237 65)⟩,⟨Z1254,(R (R Z5036 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z1991 u70 70),(R Z5850 u126 126),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2679,Z7077,Z2679,Z2679⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4110 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1424 26),Z5284,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2175,(R (R Z6532 u64 64) u128 128),Z2175,Z2175⟩,⟨(R u118 Z2869 118),Z7222,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z989,Z4604,Z989,Z989⟩,⟨Z1578,(R Z5547 u87 87),Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z6813,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),Z7462,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7652,(R u1 Z36 1)⟩,⟨(R Z1142 u70 70),(R (R (R Z4976 u12 12) u76 76) u87 87),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1840,Z5761,Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6968 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3860,(R (R Z7822 u64 64) u128 128),(R Z348 u72 72)⟩,⟨(R u26 Z1314 26),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2041,(R Z5871 u126 126),Z2041,Z2041⟩,⟨(R u118 Z2770 118),Z7111,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z736,(R Z4248 u126 126),Z736,Z736⟩,⟨Z1468,(R Z5329 u87 87),Z1468,Z1468⟩,⟨(R u43 Z2214 43),(R (R Z6686 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2937 113),Z7255,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1005,(R Z4688 u126 126),Z1005,Z1005⟩,⟨Z1601,(R Z5572 u87 87),Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3184 u54 54) u64 64),Z7506,(R (R Z3184 u54 54) u64 64),(R (R Z3184 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3658,(R (R Z7686 u64 64) u128 128),Z88⟩,⟨Z1165,(R (R Z5004 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1881,Z5783,Z1881,Z1881⟩,⟨Z2639,(R Z6987 u70 70),Z2639,Z2639⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3884,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1360,(R Z5223 u87 87),Z1360,Z1360⟩,⟨(R u8 Z2059 8),(R Z6094 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2796,Z7146,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4392 u87 87),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1506,Z5377,Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R Z6726 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z7413,Z2999,Z2999⟩⟩,⟨⟨Z1028,(R (R Z4925 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1630,Z5667,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3263,(R (R Z7556 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z177,Z3721,(R (R Z7732 u64 64) u128 128),Z177⟩,⟨Z1216,(R (R Z5020 u12 12) u76 76),Z1216,Z1216⟩,⟨Z1939,Z5818,Z1939,Z1939⟩,⟨Z2663,(R Z7013 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4078 u12 12) u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1397,Z5260,Z1397,Z1397⟩,⟨Z2083,(R (R Z6346 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2835 u87 87),Z7190,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z934 u90 90),Z4536,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1528,(R Z5527 u87 87),Z1528,Z1528⟩,⟨(R u107 Z2271 107),Z6752,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),Z7434,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1063,(R (R Z4942 u12 12) u76 76),Z1063,Z1063⟩,⟨(R Z1673 u128 128),Z5712,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2506 113),(R Z6908 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7589,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7633,(R u65 Z23 65)⟩,⟨Z1107,(R (R Z4963 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1782,(R Z5745 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6951 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3821,Z7785,(R u8 Z260 8)⟩,⟨Z1299,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1299,Z1299⟩,⟨Z2020,(R Z5855 u126 126),Z2020,Z2020⟩,⟨(R u49 Z2694 49),Z7087,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4118 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1444,(R Z5296 u126 126),Z1444,Z1444⟩,⟨Z2195,Z6578,Z2195,Z2195⟩,⟨Z2876,Z7228,Z2876,Z2876⟩⟩,⟨⟨Z993,Z4620,Z993,Z993⟩,⟨Z1582,(R Z5554 u87 87),Z1582,Z1582⟩,⟨(R u109 Z2319 109),Z6821,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),(R (R Z7473 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R (R Z7659 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1152,(R (R Z4992 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1856,Z5767,Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z6972 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3866,(R (R Z7836 u64 64) u128 128),(R Z352 u87 87)⟩,⟨(R u26 Z1318 26),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2047,Z5988,Z2047,Z2047⟩,⟨(R u118 Z2779 118),(R (R Z7117 u64 64) u128 128),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z748 u16 16),Z4312,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1489,(R Z5336 u87 87),Z1489,Z1489⟩,⟨(R u43 Z2222 43),(R (R Z6712 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2956 26),(R (R Z7271 u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z1009,(R Z4702 u126 126),Z1009,Z1009⟩,⟨Z1610,(R Z5578 u87 87),Z1610,Z1610⟩,⟨(R u45 Z2337 45),Z6851,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3679,Z7695,(R u65 Z116 65)⟩,⟨Z1173,(R (R Z5008 u12 12) u76 76),Z1173,Z1173⟩,⟨Z1885,Z5789,Z1885,Z1885⟩,⟨Z2647,(R Z6995 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4056 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5230 u87 87),Z1382,Z1382⟩,⟨Z2063,(R (R Z6165 u64 64) u128 128),Z2063,Z2063⟩,⟨Z2810,Z7152,Z2810,Z2810⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4412 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1513,Z5386,Z1513,Z1513⟩,⟨(R u107 Z2239 107),Z6733,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),Z7418,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1032,(R (R Z4929 u12 12) u76 76),Z1032,Z1032⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5685 u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6891 u70 70),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3337,Z7568,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3758,Z7742,(R Z191 u76 76)⟩,⟨(R u8 Z1220 8),(R (R Z5024 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1956,Z5827,Z1956,Z1956⟩,⟨Z2667,(R Z7022 u70 70),Z2667,Z2667⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4084 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨Z2092,Z6404,Z2092,Z2092⟩,⟨(R Z2839 u87 87),Z7195,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z958,Z4550,Z958,Z958⟩,⟨(R u26 Z1537 26),(R Z5533 u87 87),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R Z2294 u76 76),Z6783,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3078 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1076,(R (R Z4946 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5716,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6915 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7598,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7638,(R u65 Z27 65)⟩,⟨(R u118 Z1125 118),(R (R (R Z4968 u12 12) u76 76) u87 87),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u107 Z1815 107),(R Z5750 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R (R (R Z6958 u64 64) u70 70) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3828,(R (R Z7795 u64 64) u128 128),(R u8 Z305 8)⟩,⟨(R Z1305 u90 90),(R (R Z5044 u12 12) u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2025,(R Z5860 u126 126),Z2025,Z2025⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7099,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4200 u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5303,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2201,(R (R Z6599 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2885,Z7233,Z2885,Z2885⟩⟩,⟨⟨Z997,(R Z4642 u126 126),Z997,Z997⟩,⟨Z1586,(R Z5558 u87 87),Z1586,Z1586⟩,⟨(R u109 Z2323 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),(R (R Z7482 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7667,(R u1 Z45 1)⟩,⟨Z1157,(R (R Z4996 u12 12) u76 76),Z1157,Z1157⟩,⟨Z1867,Z5773,Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R Z6976 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3875,(R (R Z7848 u64 64) u128 128),(R u8 Z359 8)⟩,⟨(R u26 Z1322 26),Z5201,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2051,(R (R Z6026 u64 64) u128 128),Z2051,Z2051⟩,⟨(R (R u118 Z2784 118) u126 126),(R (R Z7127 u64 64) u128 128),(R (R u118 Z2784 118) u126 126),(R (R u118 Z2784 118) u126 126)⟩⟩,⟨⟨(R u80 Z755 80),Z4368,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1496,Z5363,Z1496,Z1496⟩,⟨(R u107 Z2226 107),(R Z6718 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u26 Z2965 26),(R (R Z7292 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z1019,(R Z4716 u126 126),Z1019,Z1019⟩,⟨(R Z1619 u87 87),(R (R Z5582 u87 87) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2360 109),Z6857,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3248,Z7531,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z7703,(R u65 Z126 65)⟩,⟨Z1206,(R (R Z5012 u12 12) u76 76),Z1206,Z1206⟩,⟨Z1889,Z5801,Z1889,Z1889⟩,⟨Z2651,(R Z7001 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z455,(R (R Z4064 u12 12) u76 76),Z455,Z455⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨(R u8 Z2067 8),Z6216,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2815,Z7160,Z2815,Z2815⟩⟩,⟨⟨Z883,Z4470,Z883,Z883⟩,⟨Z1517,(R Z5410 u126 126),Z1517,Z1517⟩,⟨(R u43 Z2243 43),Z6737,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3035 107),Z7423,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1036,(R (R Z4933 u12 12) u76 76),Z1036,Z1036⟩,⟨(R u80 Z1654 80),Z5699,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6896 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3378,Z7572,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R (R Z7758 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1240,(R (R Z5028 u12 12) u76 76),Z1240,Z1240⟩,⟨(R Z1967 u54 54),(R Z5833 u126 126),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2671,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4092 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1410,Z5270,Z1410,Z1410⟩,⟨(R Z2100 u72 72),Z6470,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,Z7209,Z2850,Z2850⟩⟩,⟨⟨Z971,Z4568,Z971,Z971⟩,⟨(R u78 Z1559 78),(R Z5539 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2306 45),Z6794,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3098,Z7450,Z3098,Z3098⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (R Z4950 u12 12) u76 76) u126 126),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1754,Z5727,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6934 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7603,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,Z7646,(R u65 Z31 65)⟩,⟨Z1132,(R (R (R Z4972 u12 12) u76 76) u87 87),Z1132,Z1132⟩,⟨(R u107 Z1828 107),Z5754,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6962 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3832,(R (R Z7802 u64 64) u128 128),Z320⟩,⟨(R u26 Z1310 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2032,Z5865,Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z7107,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4230,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R Z1464 u76 76),Z5307,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2206,(R (R Z6626 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z7239,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1001,(R Z4668 u126 126),Z1001,Z1001⟩,⟨Z1590,(R Z5565 u87 87),Z1590,Z1590⟩,⟨(R u109 Z2327 109),Z6834,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R Z7500 u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7675,(R u65 Z69 65)⟩,⟨Z1161,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1161,Z1161⟩,⟨Z1876,Z5779,Z1876,Z1876⟩,⟨Z2626,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z366 8),Z3880,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1326 26),(R Z5206 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2055,(R Z6052 u70 70),Z2055,Z2055⟩,⟨Z2789,Z7138,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4380 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1500,Z5368,Z1500,Z1500⟩,⟨(R u107 Z2230 107),(R Z6722 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2994 u90 90) u126 126),Z7406,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨Z1023,(R Z4732 u126 126),Z1023,Z1023⟩,⟨(R Z1624 u87 87),Z5653,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6869,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3258 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7718,Z139⟩,⟨Z1210,(R (R Z5016 u12 12) u76 76),Z1210,Z1210⟩,⟨(R u109 Z1924 109),(R Z5812 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2659,(R Z7006 u70 70),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4074 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1392,Z5255,Z1392,Z1392⟩,⟨Z2077,Z6302,Z2077,Z2077⟩,⟨Z2821,Z7165,Z2821,Z2821⟩⟩,⟨⟨(R Z930 u90 90),(R Z4508 u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1521,Z5484,Z1521,Z1521⟩,⟨(R u43 Z2248 43),Z6743,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),Z7429,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1040,(R (R Z4937 u12 12) u76 76),Z1040,Z1040⟩,⟨Z1662,(R Z5707 u126 126),Z1662,Z1662⟩,⟨(R u49 Z2490 49),(R Z6904 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,Z7580,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3769,Z7770,(R u1 Z206 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5032 u12 12) u76 76),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u118 Z1975 118),Z5844,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2675,Z7070,Z2675,Z2675⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4102 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1414 26),Z5276,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6490 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u54 54) u64 64),Z7217,(R (R Z2864 u54 54) u64 64),(R (R Z2864 u54 54) u64 64)⟩⟩,⟨⟨(R Z984 u87 87),(R Z4584 u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1574,(R Z5543 u87 87),Z1574,Z1574⟩,⟨(R u45 Z2310 45),Z6807,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,Z7456,Z3102,Z3102⟩⟩,⟨⟨Z1095,(R (R Z4955 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1770,Z5733,Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6939 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,Z7612,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36219 ok36219)
