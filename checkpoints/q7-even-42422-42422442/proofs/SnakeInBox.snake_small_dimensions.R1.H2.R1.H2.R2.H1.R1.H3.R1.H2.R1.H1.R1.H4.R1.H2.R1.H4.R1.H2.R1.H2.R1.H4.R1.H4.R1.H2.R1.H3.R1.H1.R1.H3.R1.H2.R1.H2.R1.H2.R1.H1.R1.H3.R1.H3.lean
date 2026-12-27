import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s38093 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 9371720687753653223440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685099180) (lf 954875276826345536) (lf 12685099180) (lf 12685099180)) (node (lf 876647) (lf 1153035863212032012) (lf 876647) (lf 876647))) (node (node (lf 4899151881) (lf 3309923) (lf 4899151881) (lf 4899151881)) (node (lf 102815948431499) (lf 9371756720948718764056) (lf 102815948431499) (lf 102815948431499)) (node (lf 12101460473106039095364) (lf 1071972719723921428) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726091) (lf 936852087592583204) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124955787) (lf 1144021517937393688) (lf 113810124955787) (lf 113810124955787)) (node (lf 855780697633505422) (lf 116553870213148) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 116011228954686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 134706416615636) (lf 1099005864239333424) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 83418980840616371454885892) (lf 113254932701248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460757) (lf 94566322012204) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038938879508502) (lf 9002839845076273135624) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3285391) (lf 140753327947884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3244351) (lf 1335435) (lf 1335435)) (node (lf 1253521) (lf 954842291477413904) (lf 1253521) (lf 1253521)) (node (lf 1564831) (lf 1144024264971616328) (lf 1564831) (lf 1564831)) (node (lf 1925283) (lf 1044949472289357838) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 11068532859376786292772) (lf 900803496679899160) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128107132035209) (lf 950357389050527782) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792233005) (lf 846777896155938854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398541) (lf 113254932439068) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 1144030862041055260) (lf 11879686289) (lf 11879686289)) (node (lf 5436465229) (lf 950373883335802942) (lf 5436465229) (lf 5436465229)) (node (lf 7986913337) (lf 127555966795832) (lf 7986913337) (lf 7986913337))) (node (node (lf 10268893331) (lf 112161125793868) (lf 10268893331) (lf 10268893331)) (node (lf 16577405095) (lf 7527109350565335220276) (lf 16577405095) (lf 16577405095)) (node (lf 729161) (lf 1153035862943596552) (lf 729161) (lf 729161)) (lf 3326223))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 125906229436549) (lf 711652306021744664) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 950360685572194312) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 127555966500884) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 918821190502694940) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 950373881993625642) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 846777896424374314) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731940489) (lf 954852741804097566) (lf 9731940489) (lf 9731940489)) (node (lf 133603213598867) (lf 7379535385880762466334) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027432137) (lf 1099009165123027054) (lf 14027432137) (lf 14027432137)) (node (lf 16846250171) (lf 140750240579646) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832560971784) (lf 6862873421732043227152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 466997) (lf 918833288352202804) (lf 466997) (lf 466997)) (node (lf 104576584825608356753915930) (lf 7674584201973245181964) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490073))) (node (node (node (lf 10134560903) (lf 3375445) (lf 10134560903) (lf 10134560903)) (node (lf 3825524745) (lf 7600770210677578252312) (lf 3825524745) (lf 3825524745)) (node (lf 8412634141899923931268) (lf 950349690858405902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 8707628904894762926116) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 1144021517400522768) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243175) (lf 900818886352863260) (lf 12819243175) (lf 12819243175)) (node (lf 114912724033677) (lf 950367285460631602) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880243) (lf 1153022671488221232) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 900827140340645946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 918821193724297246) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 1044925282630533128) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304358953199) (lf 1099008064067895404) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2080612379) (lf 954842291477118992) (lf 2080612379) (lf 2080612379)) (node (lf 103916399648923) (lf 900822188377571386) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241755165) (lf 846777894411108364) (lf 6241755165) (lf 6241755165)) (lf 3309861)))) (node (node (node (node (lf 155655) (lf 3391789) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 7527082309176361648144) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 113258019799104) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 846766899428884494) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913990596238000266) (lf 7600896311467144855576) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101460473106039078920) (lf 950357388916310052) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040943787) (lf 1098981674178215972) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 107213926793244) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176731336846) (lf 927851479636181020) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 15570796627) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1103514964915290292) (lf 1153055656837546032) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 116553870237760) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 900814491796176940) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777815) (lf 936852085713534984) (lf 1777815) (lf 1777815)) (node (lf 3350935) (lf 1153055660998295662) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 900799098633388048) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 1144026463994871884) (lf 35738356228145) (lf 35738356228145)) (node (lf 8929278100447367282850) (lf 846766899831537684) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3187075) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292621) (lf 9371864807339775852568) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 950367284655325222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233612) (lf 882808892198256678) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 82209907429028706310520840) (lf 116553869975580) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11289920815357093109794) (lf 7822194193255813709854) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436465169) (lf 1062965523690389572) (lf 5436465169) (lf 5436465169)) (node (lf 206716105588792) (lf 140750106329144) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 1237139) (lf 954876383787122766) (lf 1237139) (lf 1237139)) (node (lf 12819161239) (lf 9371783757939645825076) (lf 12819161239) (lf 12819161239)) (node (lf 14564368585) (lf 6493893502061884063756) (lf 14564368585) (lf 14564368585)) (lf 3457297))) (node (node (node (lf 10000375941) (lf 3539273) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 83567178907672) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 127557509906440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 140750106034196) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098442) (lf 878285499884830736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130303739076749) (lf 1144001175226662940) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1098994318964588586) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976881) (lf 936852087995236394) (lf 7449976881) (lf 7449976881))) (node (node (lf 14026940557) (lf 1144021518340046878) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579221) (lf 837756400431480862) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 846753704886501384) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711436586065690716) (lf 1071964476071067716) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12416393367) (lf 7600743184681767469072) (lf 12416393367) (lf 12416393367)) (node (lf 4362543129) (lf 9371873829932193398836) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 6494019602851450667020) (lf 1810587) (lf 1810587)) (lf 3440925))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 3825606665) (lf 774702703086764056) (lf 3825606665) (lf 3825606665)) (node (lf 5302198343) (lf 1071972719321268238) (lf 5302198343) (lf 5302198343)) (node (lf 128108541542600) (lf 8707655926492527198244) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789811215) (lf 878304192119652376) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583345) (lf 98964368424988) (lf 16040583345) (lf 16040583345)) (node (lf 130305886822541) (lf 1071972721737187378) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566579) (lf 127555966730288) (lf 8389566579) (lf 8389566579))) (node (node (lf 46731190509587) (lf 954865381221621818) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702859460787) (lf 954849990743326750) (lf 134702859460787) (lf 134702859460787)) (node (lf 9002984002601856041108) (lf 1044926382142177288) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204578824383) (lf 140753864458356) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3959676955) (lf 6641539514444890226704) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610987) (lf 7822347331036307374138) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832804045) (lf 1153022669072302092) (lf 14832804045) (lf 14832804045)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3227955) (lf 1204357) (lf 1204357)) (node (lf 10671579287) (lf 9371756716550672252944) (lf 10671579287) (lf 10671579287)) (node (lf 1432213955031851066) (lf 139646433460288) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1876163) (lf 846773496498749454) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926672416811) (lf 900803493190172696) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 950367284521107492) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389501035) (lf 1062977066414997540) (lf 8389501035) (lf 8389501035))) (node (node (lf 9346855575561) (lf 107214866432028) (lf 9346855575561) (lf 9346855575561)) (node (lf 401453) (lf 927853678659469340) (lf 401453) (lf 401453)) (node (lf 131405532684431) (lf 130854501072979) (lf 131405532684431) (lf 131405532684431)) (node (lf 1040503) (lf 936852088532107314) (lf 1040503) (lf 1040503))) (node (node (lf 117110136283269) (lf 8322048064) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819308723) (lf 9371864818334892130348) (lf 12819308723) (lf 12819308723)) (node (lf 2023623) (lf 1098981672299167752) (lf 2023623) (lf 2023623)) (lf 3178765))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 1400995) (lf 918813497142902800) (lf 1400995) (lf 1400995)) (node (lf 175926223028272) (lf 1144030862041382996) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 7674638249566820237332) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 954846692208443416) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 1071972720931880998) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 1071960076548161574) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 10939760668) (lf 79724190736521) (lf 79724190736521)) (node (lf 12148170899) (lf 810734798640676894) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 1062965524495695952) (lf 5436416017) (lf 5436416017)) (node (lf 8389615731) (lf 8781587028970692018232) (lf 8389615731) (lf 8389615731))) (node (node (lf 1253401) (lf 116556554731587) (lf 1253401) (lf 1253401)) (node (lf 1107989974287270038) (lf 954862082686713908) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14564270233) (lf 846758103201513484) (lf 14564270233) (lf 14564270233)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 1368199) (lf 954846689523630104) (lf 1368199) (lf 1368199)) (node (lf 125908377215173) (lf 116011094343692) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 1153055654958497812) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787531) (lf 878304191582781456) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707655931444491223180) (lf 900814488306286620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 116011094638640) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 202317522370608) (lf 1044949474168406058) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 14027202705) (lf 98960543318068) (lf 14027202705) (lf 14027202705)) (node (lf 64324987412501) (lf 927828389891932190) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 846754804398145544) (lf 1728707) (lf 1728707)) (node (lf 14093884496544902529118) (lf 1071971073140834384) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 711647907975233552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 900822184887844922) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 6789194529629104635916) (lf 2056395) (lf 2056395)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 10994520700901422022666) (lf 9371720692151699734552) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15503794375) (lf 950356288330924052) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8707664933691781955620) (lf 1925227) (lf 1925227))) (node (node (lf 9961593089371192508422) (lf 107212584779800) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040419495) (lf 918836583665713180) (lf 16040419495) (lf 16040419495)) (node (lf 8707800064226900869260) (lf 950363987328352312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389566549) (lf 140750106263600) (lf 8389566549) (lf 8389566549))) (node (node (lf 46730922074117) (lf 109962102112320) (lf 46730922074117) (lf 46730922074117)) (node (lf 103916265447589) (lf 7822230229749414133804) (lf 103916265447589) (lf 103916265447589)) (node (lf 729111) (lf 7674638242969750470664) (lf 729111) (lf 729111)) (node (lf 1153061708850118846) (lf 1153052359644790852) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12550627475) (lf 7600770206279531741200) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 9371900854828492554298) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810641) (lf 127555966435340) (lf 1810641) (lf 1810641)) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 12819095695) (lf 9371783738148436525072) (lf 12819095695) (lf 12819095695)) (node (lf 17114325179) (lf 927851482723237960) (lf 17114325179) (lf 17114325179)) (node (lf 1892547) (lf 7674674275065304383502) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3252619) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055082509) (lf 83571205734424) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 1071972720797663268) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389501005) (lf 846773498109362214) (lf 8389501005) (lf 8389501005))) (node (node (lf 44531361898505) (lf 112155286593564) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477585) (lf 954876376337989660) (lf 4362477585) (lf 4362477585)) (node (lf 1071971074416623758) (lf 134153036005471) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023667) (lf 1044949474705276978) (lf 2023667) (lf 2023667))) (node (node (lf 954862087049461892) (lf 1144024269602144328) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819308711) (lf 9371900847131911159852) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1044949471886704648) (lf 1777753) (lf 1777753)) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 6778363941) (lf 9371873810140984098832) (lf 6778363941) (lf 6778363941)) (node (lf 1614019) (lf 950350789967396872) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 7674674278363839266836) (lf 15906709733) (lf 15906709733))) (node (node (lf 42332338626571) (lf 3539325) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915728511141) (lf 810734797835190300) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772262603) (lf 950360687853895722) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485263) (lf 1071984265803972646) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316511015049) (lf 107212987432990) (lf 97316511015049) (lf 97316511015049)) (node (lf 133602810945683) (lf 7822230222052832739358) (lf 133602810945683) (lf 133602810945683)) (node (lf 114912858316945) (lf 17181769939) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114816755) (lf 8781713129760258621496) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330573011789929414664) (lf 1144030866671910996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1515577) (lf 7600959377255090946100) (lf 1515577) (lf 1515577)) (node (lf 1007699) (lf 6493992581253686394892) (lf 1007699) (lf 1007699)) (lf 3375385))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 3825524773) (lf 6862900447727854010392) (lf 3825524773) (lf 3825524773)) (node (lf 117111747289221) (lf 1062965519932293132) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 6494019616045590200356) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 900827137522073616) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879669927) (lf 94566321848348) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323595) (lf 1062965522348212272) (lf 130306155323595) (lf 130306155323595)) (node (lf 7852679219) (lf 7674674293757002055728) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 102265520652346) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 7822320294045380313118) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 7674512142180183867400) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457101795695841518534718) (lf 130857454501998) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14564139161) (lf 79169132396560) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 102262903406650) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 8707655913298387664908) (lf 6241820749) (lf 6241820749)) (lf 3490079))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (node (lf 10994736881380117200906) (lf 7527082313574408159256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8486430125394151096454) (lf 950363984912433172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 8707691955289546227748) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431687) (lf 927848735823216664) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819161231) (lf 1144016568389681180) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 1062965522885083192) (lf 1695823) (lf 1695823)) (node (lf 68727329300533) (lf 9002947953457562779696) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801187861) (lf 112155286855744) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 900814488306450476) (lf 134702591025317) (lf 134702591025317)) (node (lf 974943) (lf 7674647250169005228040) (lf 974943) (lf 974943)) (node (lf 3187075) (lf 140753059315792) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 774698305040252944) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399665325) (lf 954873077803057216) (lf 103916399665325) (lf 103916399665325)) (node (lf 2105553) (lf 140750105968652) (lf 2105553) (lf 2105553)) (lf 3506473))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 90117) (lf 90117)) (node (lf 1279072873654419468) (lf 6862999522521609830416) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 103916332548268) (lf 112158508154944) (lf 103916332548268) (lf 103916332548268)) (node (lf 942183) (lf 140753058758668) (lf 942183) (lf 942183))) (node (node (lf 79791760533807327459983364) (lf 3342691) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 837753097870065688) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101424440460528091144) (lf 1098994317488193556) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726059) (lf 127555966631972) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706443) (lf 89620801110044) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176731369638) (lf 8322023452) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100948774286038799349235726) (lf 116011631607876) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 134706416615604) (lf 140753059053616) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840616371656237060) (lf 113262784528448) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 1144008871808335916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 1153022668803866632) (lf 1777875) (lf 1777875)) (node (lf 3293443) (lf 140753462165614) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 10604445840) (lf 79173159223312) (lf 10604445840) (lf 10604445840)) (node (lf 2089151) (lf 927853681746493516) (lf 2089151) (lf 2089151)) (node (lf 1990851) (lf 9002947934765865107470) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3473785) (lf 10403029131) (lf 10403029131)) (node (lf 11068532859376786292748) (lf 9371846792941266337816) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 128107668906121) (lf 950360687585460262) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016824868412175078228012) (lf 7674674288259443916838) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44533509398537) (lf 113260637044764) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879678096) (lf 139646433460252) (lf 11879678096) (lf 11879678096)) (node (lf 44535523155985) (lf 1098994320306765886) (lf 44535523155985) (lf 44535523155985)) (node (lf 206716105818200) (lf 1062952878501363768) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 10268893319) (lf 112163273277516) (lf 10268893319) (lf 10268893319)) (node (lf 12819259559) (lf 7600896326860307644468) (lf 12819259559) (lf 12819259559)) (node (lf 5973286937) (lf 1062977064535949320) (lf 5973286937) (lf 5973286937)) (lf 3375377))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 810742502000967812) (lf 774702701744455704) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926090784102505085681668) (lf 116011094310920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 1062952876085444628) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 927828389891653660) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 127557510185002) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718415) (lf 8707691958588081111082) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316510998665) (lf 954849988058832926) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061900174174208146) (lf 7527109338470707314718) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912724066449) (lf 140753864646772) (lf 114912724066449) (lf 114912724066449)) (node (lf 14020088513050675347548) (lf 936856487249707076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10268893333) (lf 684626312492679184) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 8707601870102859120652) (lf 1810643) (lf 1810643)) (lf 3522841))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 3825606693) (lf 7822131139562495524888) (lf 3825606693) (lf 3825606693)) (node (lf 8412670170696942895236) (lf 950350790370050062) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 846773497975144484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891447050372) (lf 107212584484888) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879637135) (lf 918833285130780700) (lf 11879637135) (lf 11879637135)) (node (lf 130306960662733) (lf 950373882530496562) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846315699) (lf 855787295105073200) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 918841538850160698) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 9371864810638310735902) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406084) (lf 1153011673687425032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304358953151) (lf 140753327587436) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3959660571) (lf 79173158928400) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 7822338323837052616762) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369885) (lf 7674674273965792755724) (lf 8389369885) (lf 8389369885)) (lf 3326245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 7600869285471334072336) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 1144027563506122816) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 7674584203072756809742) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 7822257240352062128152) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 950360687451242532) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 140750106165284) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892837519) (lf 98966985670684) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176328683662) (lf 954873077803057180) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967751) (lf 15570985148) (lf 131405666967751) (lf 131405666967751)) (node (lf 134705476960436) (lf 846777896961245234) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99516071190661) (lf 116561319460928) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 9371846803936382615596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728711) (lf 127555966402568) (lf 1728711) (lf 1728711)) (lf 3514795))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 9371846788543219826704) (lf 417827) (lf 417827)) (node (lf 1441187619047669808) (lf 954876379022393422) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 7822347312344609701912) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 950373881725190182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833233580) (lf 936852087726800934) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035389090457605750796) (lf 116559171977244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920812058490978322) (lf 774706005648179230) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436448841) (lf 1071972722945146948) (lf 5436448841) (lf 5436448841)) (node (lf 206715971371064) (lf 7674701319752812838968) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10671546503) (lf 113262784905294) (lf 10671546503) (lf 10671546503)) (node (lf 16577454247) (lf 900818886352961588) (lf 16577454247) (lf 16577454247)) (node (lf 14564368537) (lf 846754804666581004) (lf 14564368537) (lf 14564368537)) (lf 3490065))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 900803493189877784) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 1062965519663857672) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 8781587009179482718228) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 79169333723152) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 810742494416699420) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 140751649718314) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449747505) (lf 127555966681130) (lf 7449747505) (lf 7449747505))) (node (node (lf 11879456905) (lf 878304193998700596) (lf 11879456905) (lf 11879456905)) (node (lf 64325255864371) (lf 9371783745845017919518) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 14020088513050675347548) (lf 140750643232836) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101715094462601) (lf 7822104113566684741648) (lf 101715094462601) (lf 101715094462601)) (node (lf 466969) (lf 954862085371232308) (lf 466969) (lf 466969)) (node (lf 1728715) (lf 6789167508031340363788) (lf 1728715) (lf 1728715)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 1333096279248781320) (lf 7379472332187444281368) (lf 1333096279248781320) (lf 1333096279248781320)) (node (lf 6912811079) (lf 950349691261059092) (lf 6912811079) (lf 6912811079)) (node (lf 128108541542600) (lf 1153018272636338212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794827) (lf 83567178965016) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040468623) (lf 1144013269854748700) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629901) (lf 1098994319501459506) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679253) (lf 1062952877964492848) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496389) (lf 954870335869190202) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517816152213) (lf 9371900839435329765406) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 846770197561163784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061709118619886) (lf 1044949475510583358) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10671579283) (lf 6862900443329807499280) (lf 10671579283) (lf 10671579283)) (node (lf 102816351084699) (lf 927843786141843514) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 855787292689154060) (lf 778319) (lf 778319)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 10671579279) (lf 837748699823554576) (lf 10671579279) (lf 10671579279)) (node (lf 1432213955031851038) (lf 918844283468480584) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1876131) (lf 7674638246268285353998) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 918817891968090136) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 950373881590972452) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742797) (lf 1071984265669754916) (lf 7315742797) (lf 7315742797))) (node (node (lf 26939175854093) (lf 10939269148) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605713) (lf 954875276826345500) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071971074416656582) (lf 130856045215854) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974951) (lf 127555966746674) (lf 974951) (lf 974951))) (node (node (lf 810731505810817156) (lf 13087244352) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416606375) (lf 927836089560449068) (lf 12416606375) (lf 12416606375)) (node (lf 1630359) (lf 140750105935880) (lf 1630359) (lf 1630359)) (lf 3195149))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 1466531) (lf 9371864802941729341456) (lf 1466531) (lf 1466531)) (node (lf 1441187619047669808) (lf 116009483362340) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564549) (lf 846774596413046804) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059277) (lf 9371900836136794882072) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 1098994318696153126) (lf 5302231115) (lf 5302231115)) (node (lf 130307430383788) (lf 140750106181670) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 9731956877) (lf 13087244316) (lf 9731956877) (lf 9731956877)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 12396576851988690042896) (lf 1098994321514725456) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389615723) (lf 9002947957855609290808) (lf 8389615723) (lf 8389615723))) (node (node (lf 31337759301641) (lf 116561319788628) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107986675349635222) (lf 98964368523316) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 761931) (lf 7674512144379207122956) (lf 761931) (lf 761931)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 1892519) (lf 83571205439512) (lf 1892519) (lf 1892519)) (node (lf 117111478853765) (lf 950367282910494732) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 846768000416923684) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 89619861864464) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 918828887084204060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 936845485086998576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657385143260282928) (lf 846774598292095024) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 7674638247921714299016) (lf 107214463828020) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339638464533) (lf 954849988058808350) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 7674485120582419595272) (lf 1990867) (lf 1990867)) (node (lf 14093884496544902398014) (lf 1098992670905106512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119309428007061) (lf 774698303697944592) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638576115755) (lf 918836583665762362) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 846773496364531724) (lf 1663131) (lf 1663131)) (lf 3408159))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736881380184383522) (lf 6862999526919656341528) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13490512007) (lf 950357387842568212) (lf 13490512007) (lf 13490512007)) (node (lf 7449976939) (lf 846777896021721124) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956875) (lf 900827138058944536) (lf 9731956875) (lf 9731956875)) (node (lf 12819193999) (lf 927843783054671900) (lf 12819193999) (lf 12819193999)) (node (lf 8707854109071898132620) (lf 950367285863284792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389566517) (lf 1044942877501194288) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801155093) (lf 109964249595968) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 7527109346167288709164) (lf 103916265447573) (lf 103916265447573)) (node (lf 680007) (lf 1044931879700398088) (lf 680007) (lf 680007)) (node (lf 1148555360443678910) (lf 1062977069367787600) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12550627467) (lf 7822131135164449013776) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1144016568390221882) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105565) (lf 1062952875548573708) (lf 2105565) (lf 2105565)) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 900799095143661584) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325087) (lf 9371873840927309676616) (lf 12819325087) (lf 12819325087)) (node (lf 1892515) (lf 936852086116188174) (lf 1892515) (lf 1892515))) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 1143997876692058136) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 1098994318561935396) (lf 119310502109321) (lf 119310502109321)) (node (lf 8389500973) (lf 7674638259462424887334) (lf 8389500973) (lf 8389500973))) (node (node (lf 44533509398543) (lf 112161125400604) (lf 44533509398543) (lf 44533509398543)) (node (lf 532529) (lf 113258019799068) (lf 532529) (lf 532529)) (node (lf 1071970524325265550) (lf 17181409363) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114783975) (lf 9002947954557074407474) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813060) (lf 954875276826345507) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819308695) (lf 1144008871808827436) (lf 12819308695) (lf 12819308695)) (node (lf 5973385289) (lf 8707800026287440527368) (lf 5973385289) (lf 5973385289)) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 954842294161932304) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 950352988990685192) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 837756396002066460) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 116011094589482) (lf 13758980235) (lf 13758980235)) (node (lf 17114718443) (lf 140753058971686) (lf 17114718443) (lf 17114718443))) (node (node (lf 11879456911) (lf 900827138461597726) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 810734802667208734) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 1071986467847127148) (lf 14027448521) (lf 14027448521)) (node (lf 17114816747) (lf 1153051259327840312) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573028832560988180) (lf 139651063988348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543157) (lf 900818889842688052) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 6789140486433576091660) (lf 1007691) (lf 1007691)) (lf 3408153))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 2617548809) (lf 711652308303462424) (lf 2617548809) (lf 2617548809)) (node (lf 125907840311429) (lf 1071933684510777356) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911047) (lf 6789167521225479897124) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 918841536031588368) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243179) (lf 1144008871808172060) (lf 12819243179) (lf 12819243179)) (node (lf 130305886871749) (lf 1098994319367241776) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 1044936280431329328) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 107214866481210) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 900806795214782494) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632900) (lf 846766899026231304) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141304358985975) (lf 134155989385332) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 119309428007049) (lf 900799095143366672) (lf 119309428007049) (lf 119309428007049)) (node (lf 11585104749883086422042) (lf 1144016568389730362) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 1153018271025725452) (lf 8389369941) (lf 8389369941)) (lf 3522847))) (node (node (node (lf 1677860873) (lf 3514795) (lf 1677860873) (lf 1677860873)) (node (lf 12550774955) (lf 7600869289869380583448) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 950367283447365652) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 1153022670682914852) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671497359) (lf 954870333587488792) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 109955995140124) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806795) (lf 1071972722139840568) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329169461) (lf 1153035865627951152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 112163272884288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025301) (lf 918828887084367916) (lf 134702591025301) (lf 134702591025301)) (node (lf 974919) (lf 846777894142672904) (lf 974919) (lf 974919)) (node (lf 3195139) (lf 9003074071839315427408) (lf 3195139) (lf 3195139))) (node (node (lf 10478164980977407000588) (lf 7527046280379342618640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 103916332548268) (lf 109959484866624) (lf 103916332548268) (lf 103916332548268)) (node (lf 140752254075088) (lf 1153025967607234572) (lf 140752254075088) (lf 140752254075088)) (lf 3522857))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 810727102059282448) (lf 1302559) (lf 1302559)) (node (lf 12685050028) (lf 1144026463994478656) (lf 12685050028) (lf 12685050028)) (node (lf 942187) (lf 1153051256375050252) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3178861) (lf 110510650499207) (lf 110510650499207)) (node (lf 12550758539) (lf 7379535382582227583000) (lf 12550758539) (lf 12550758539)) (node (lf 12101460469257547055112) (lf 950350791846445092) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846282987) (lf 1062952877159186468) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480967) (lf 107212987154460) (lf 10671480967) (lf 10671480967)) (node (lf 1071953479747289230) (lf 139646432968732) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465358) (lf 114361826435152) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 134706416484532) (lf 1153051258790969392) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99516071190675) (lf 116553870213155) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7600959372857044434988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777863) (lf 855787292420718600) (lf 1777863) (lf 1777863)) (node (lf 3318163) (lf 140753864818804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 1143993478645547024) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 954875279510765644) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 140753058775054) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 7822338305145354944536) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 116011094556710) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307900154029) (lf 1044936279760240678) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10035244958226898321416) (lf 113254932701212) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1466419) (lf 774706001621647390) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 950373883738456132) (lf 5436465225) (lf 5436465225)) (node (lf 206716105818168) (lf 1071960077756121144) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1253527) (lf 954876376337989667) (lf 1253527) (lf 1253527)) (node (lf 16577454259) (lf 7822257255745224917044) (lf 16577454259) (lf 16577454259)) (node (lf 729113) (lf 1071984263790706696) (lf 729113) (lf 729113)) (lf 3408145))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682631049378) (lf 810731499300290584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 950367282642059272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1071960075340202004) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 954849988058529820) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1062965521945559082) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144045712696983758) (lf 1153022671085568042) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697043081) (lf 954870333990141982) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 5239505895649074839560) (lf 14027432081) (lf 14027432081)) (node (lf 1711436586065756268) (lf 127556503699524) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543129) (lf 7822347327737772490804) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 846767998806310924) (lf 1810635) (lf 1810635)) (lf 3375389))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 3288637449) (lf 711652312329994264) (lf 3288637449) (lf 3288637449)) (node (lf 8412670172895966150788) (lf 950352989393338382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 7674638258362913259556) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401540) (lf 878288798956634136) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040468647) (lf 927840484519739420) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323533) (lf 127557510250546) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 882808892869345328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496403) (lf 927848738104918074) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996995749) (lf 7822347315643144585246) (lf 103915996995749) (lf 103915996995749)) (node (lf 8117540287063797563540) (lf 846767998537875464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304358887615) (lf 1099009163579523182) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080595987) (lf 1143993478645252112) (lf 2080595987) (lf 2080595987)) (node (lf 138001394393259) (lf 918836586887086138) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810645) (lf 8707691942095406694412) (lf 1810645) (lf 1810645)) (lf 3162407)))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777367054) (lf 7822230214356251344912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956063) (lf 116556554731584) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925349) (lf 846767998940528654) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 837753101896597528) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 116011094540324) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1044949473765752868) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 107214463729692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450033) (lf 109959484866588) (lf 1450033) (lf 1450033)) (node (lf 131405532717255) (lf 129754989428819) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023543) (lf 7674674294856513683506) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 8322023459) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023635) (lf 1062952875280138248) (lf 2023635) (lf 2023635)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 7600977371862391160848) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 9371900865823608832078) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852630117) (lf 846767999343181844) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 927825094444171288) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 127557510152230) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1067481769849749676) (lf 127555966648358) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750792) (lf 116553870237724) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 9371720695450234617886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 140751649931332) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056315) (lf 1044949475107930168) (lf 2056315) (lf 2056315))) (node (node (lf 1302679) (lf 1144027568137027662) (lf 1302679) (lf 1302679)) (node (lf 855785096216887446) (lf 918833285130879028) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1777865) (lf 7674485122781442850828) (lf 1777865) (lf 1777865)) (lf 3522833))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 918817891967795224) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1098994316682887176) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074085041038983332) (lf 9002947938064399990804) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098436) (lf 107212047613968) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 837764092583575580) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947140) (lf 950357389721616432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315529777) (lf 1062952877561839658) (lf 7315529777) (lf 7315529777))) (node (node (lf 14026940553) (lf 98960341893155) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 900806791725056030) (lf 29140480991253) (lf 29140480991253)) (node (lf 696403) (lf 7674476113383164837896) (lf 696403) (lf 696403)) (node (lf 1711436585663037532) (lf 127557309005904) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10268876937) (lf 684626316519211024) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 9371900851529957670964) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 846770197829599244) (lf 2056403) (lf 2056403)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 1333096279248764936) (lf 7822194189957278826520) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 4899528711) (lf 950350790772703252) (lf 4899528711) (lf 4899528711)) (node (lf 15638249672) (lf 846774597486788644) (lf 15638249672) (lf 15638249672))) (node (node (lf 43432789794823) (lf 89620398735384) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819194023) (lf 102258876825628) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898132676) (lf 140751649783858) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329415221) (lf 1071960077219250224) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004497941) (lf 107214866972730) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 1144001175227432990) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 7674611221371986198536) (lf 729159) (lf 729159)) (node (lf 1153061709118619838) (lf 140753059168318) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10671579275) (lf 711647910256951312) (lf 10671579275) (lf 10671579275)) (node (lf 7010609527555859234970) (lf 9371873833230728282170) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 882808890453426188) (lf 1040479) (lf 1040479)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 7822257235954015617040) (lf 12819095707) (lf 12819095707)) (node (lf 1564859) (lf 9371864833728054919240) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1044931880103051278) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3506545) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964965) (lf 927825091357048856) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 127557510135844) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742765) (lf 140753058955300) (lf 7315742765) (lf 7315742765))) (node (node (lf 44531361898509) (lf 13086752796) (lf 44531361898509) (lf 44531361898509)) (node (lf 4362477613) (lf 112158508154908) (lf 4362477613) (lf 4362477613)) (node (lf 936862535504150670) (lf 134153036005459) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800679) (lf 1062952878098710578) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 139651063988288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416606359) (lf 9371873825534146887724) (lf 12416606359) (lf 12416606359)) (node (lf 2023575) (lf 7674701293364533772296) (lf 2023575) (lf 2023575)) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 7822347307946563190800) (lf 1351717) (lf 1351717)) (node (lf 175926222979120) (lf 950340894362599432) (lf 175926222979120) (lf 175926222979120)) (node (lf 7852564517) (lf 7674647256766074994708) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 130304812884139) (lf 1143997876692549656) (lf 130304812884139) (lf 130304812884139)) (node (lf 5167996939) (lf 950356289807319082) (lf 5167996939) (lf 5167996939)) (node (lf 1957999) (lf 1044949473899970598) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 139651063988252) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816485367955) (lf 7527082316872943042590) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 129757943062636) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389615675) (lf 1062977067757174840) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 1144030862041055267) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107989974287171734) (lf 1144013269854847028) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1007709) (lf 1153002877862707212) (lf 1007709) (lf 1007709)) (lf 3293461))) (node (node (node (lf 7231862348606289805445) (lf 3408207) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 1143997876691763224) (lf 15503515783) (lf 15503515783)) (node (lf 125907571875973) (lf 950373879980359692) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 7674593222366639472676) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743109) (lf 79169334018064) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 927836086473162780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 950373882396278832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 202317522141232) (lf 7674647272159237783600) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 3422724115) (lf 954862082686615587) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 86869740617758) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 6789068426640514777096) (lf 1728659) (lf 1728659)) (node (lf 14093884496544365527102) (lf 140751448539216) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416393353) (lf 810727101253779472) (lf 12416393353) (lf 12416393353)) (node (lf 32439015923739) (lf 927843783054721082) (lf 32439015923739) (lf 32439015923739)) (node (lf 2056347) (lf 7674638245168773726220) (lf 2056347) (lf 2056347)) (lf 3440927))) (node (node (node (lf 1677795335) (lf 3490139) (lf 1677795335) (lf 1677795335)) (node (lf 10994736873683535806474) (lf 810731500105793560) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15503843527) (lf 950360686377500692) (lf 15503843527) (lf 15503843527)) (node (lf 7315742795) (lf 7674674287159932289060) (lf 7315742795) (lf 7315742795))) (node (node (lf 113809185431691) (lf 918823944382414872) (lf 113809185431691) (lf 113809185431691)) (node (lf 16040583339) (lf 954865381221548060) (lf 16040583339) (lf 16040583339)) (node (lf 8707854107422429315212) (lf 950373882933149752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564565) (lf 1044949474571059248) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004465157) (lf 112155286831139) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702859493557) (lf 7822257251347178405932) (lf 134702859493557) (lf 134702859493557)) (node (lf 974931) (lf 1153018270757289992) (lf 974931) (lf 974931)) (node (lf 2105598) (lf 1071984268622544976) (lf 2105598) (lf 2105598))) (node (node (lf 837756402512576650) (lf 711647914283483152) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 918844280247222336) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777873) (lf 1071960074803331084) (lf 1777873) (lf 1777873)) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 1302681) (lf 918813493921579024) (lf 1302681) (lf 1302681)) (node (lf 17114325179) (lf 954873080487510088) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 127555966451726) (lf 1990891) (lf 1990891))) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416781) (lf 7600959361861928157208) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595131529) (lf 140751649669156) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 1044931881713664038) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175837705) (lf 112155286855708) (lf 26939175837705) (lf 26939175837705)) (node (lf 401425) (lf 1144027563506122780) (lf 401425) (lf 401425)) (node (lf 1712209) (lf 17181597884) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 855787295641944120) (lf 2089207) (lf 2089207))) (node (node (lf 1237015) (lf 954875276826345539) (lf 1237015) (lf 1237015)) (node (lf 16577454265) (lf 837768491032854580) (lf 16577454265) (lf 16577454265)) (node (lf 729173) (lf 8781587002582412951560) (lf 729173) (lf 729173)) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 9371900831738748370960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 950356287525617672) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002839851673342902292) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3383707) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304007577765) (lf 86865713807388) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 950363986388828202) (lf 13893197963) (lf 13893197963)) (node (lf 140203773452495) (lf 846773498377797674) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026940559) (lf 927848736225869854) (lf 14026940559) (lf 14026940559)) (node (lf 16308986035) (lf 9371756724247253647390) (lf 16308986035) (lf 16308986035)) (node (lf 114912858284177) (lf 1099008065611399276) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114816699) (lf 127556101046334) (lf 17114816699) (lf 17114816699))) (node (node (lf 84628054252196339615170568) (lf 684626310076760080) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 9371846808334429126708) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 846766899294666764) (lf 614427) (lf 614427)) (lf 3424537))) (node (node (node (lf 2617368583) (lf 3539279) (lf 2617368583) (lf 2617368583)) (node (lf 3825606695) (lf 7379409281792660979736) (lf 3825606695) (lf 3825606695)) (node (lf 8412670172896167502018) (lf 140751649472524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 846770199440212004) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 89619862355984) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879669903) (lf 837768490630152220) (lf 11879669903) (lf 11879669903)) (node (lf 130305886871693) (lf 950360688390766642) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846332147) (lf 8707691961886615994416) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403111059) (lf 900822184887795747) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 9371846796239801221150) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762089264516544363790356) (lf 7231862342004387381256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141304358985967) (lf 17181769916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 7969822186296669536392) (lf 918813493921284112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105016045559963) (lf 7600959380553625829434) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241820701) (lf 7674647252368028483596) (lf 6241820701) (lf 6241820701)) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611234443) (lf 7822230218754297856024) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 127557510004756) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 855787294299766820) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892722831) (lf 89620399226904) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 112155286831132) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139599) (lf 1098994319904112696) (lf 44535523139599) (lf 44535523139599)) (node (lf 134706483601589) (lf 1062977067220303920) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980732527781374738436) (lf 113254932676643) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 927836086473326636) (lf 103915996881045) (lf 103915996881045)) (node (lf 581655) (lf 7674674271766769500168) (lf 581655) (lf 581655)) (node (lf 3227907) (lf 1153055658985029712) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468628) (lf 7822194185559232315408) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 103916332548268) (lf 1144024264971190336) (lf 103916332548268) (lf 103916332548268)) (node (lf 876645) (lf 1044949472155140108) (lf 876645) (lf 876645)) (lf 3162411))))) (node (node (node (node (node (lf 90119) (lf 3326251) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 7379508356586416799760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564735) (lf 954876376337989696) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 1153055654421626892) (lf 876611) (lf 876611))) (node (node (lf 110511187370119) (lf 3342701) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772115115) (lf 7527109335172172431384) (lf 15772115115) (lf 15772115115)) (node (lf 12101460473106039095304) (lf 950352990869733412) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040943819) (lf 1071960076413943844) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955783) (lf 94568939094044) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176731369614) (lf 918844280247222300) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929432590) (lf 116012436914256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1103514964915290292) (lf 1153052358302613552) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108257235091) (lf 116559171977280) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023641) (lf 882808890184990728) (lf 2023641) (lf 2023641)) (node (lf 3326211) (lf 1153055660864077932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 7822320286348798918672) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 9371900864724097204300) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 1153055654555844622) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511147) (lf 918817895189413912) (lf 103915728511147) (lf 103915728511147)) (node (lf 7969930299079227113608) (lf 950363986120392742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307497500845) (lf 855787294433984550) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10035389073414974177288) (lf 113262784528412) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289668610479358230546) (lf 7527046288075924013086) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 44535523123217) (lf 127557510398020) (lf 44535523123217) (lf 44535523123217)) (node (lf 1693418338862694456) (lf 1098981675520393272) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10671546515) (lf 954876376337989699) (lf 10671546515) (lf 10671546515)) (node (lf 16577355943) (lf 837768495059386420) (lf 16577355943) (lf 16577355943)) (node (lf 1777877) (lf 140753058725896) (lf 1777877) (lf 1777877)) (lf 3440913))) (node (node (node (lf 13221568645) (lf 3490121) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 837753097467166744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 950373879711924232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1098981673104474132) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 86869740339228) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1071972721200316458) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976913) (lf 855787294702420010) (lf 7449976913) (lf 7449976913))) (node (node (lf 11879456909) (lf 107212987924510) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579237) (lf 7822257243650597011486) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 6493884492663606050824) (lf 14027399313) (lf 14027399313)) (node (lf 1711436586065756252) (lf 1062957276816310340) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10268893321) (lf 7526956208386795044880) (lf 10268893321) (lf 10268893321)) (node (lf 532537) (lf 927840487606960180) (lf 532537) (lf 532537)) (node (lf 2056413) (lf 7674593209172499939340) (lf 2056413) (lf 2056413)) (lf 3391773))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 3825508361) (lf 9371657641756916432920) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 116011094360078) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 1044931881579446308) (lf 15638249700) (lf 15638249700))) (node (node (lf 1171471) (lf 837759151089598488) (lf 1171471) (lf 1171471)) (node (lf 12819243151) (lf 954862082686615580) (lf 12819243151) (lf 12819243151)) (node (lf 130306960629957) (lf 1062965522482430002) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 936852088397889584) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465171) (lf 954865381221548067) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 927828392979054622) (lf 103915996995733) (lf 103915996995733)) (node (lf 9003002018649834406036) (lf 7674593206973476683784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204578889967) (lf 140753461805166) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 2080595979) (lf 6346391609265000529936) (lf 2080595979) (lf 2080595979)) (node (lf 105015911211163) (lf 9371864826031473524794) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 9002839847275296391180) (lf 1810637) (lf 1810637)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 1138821) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 810727106085814288) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 1144030862041055296) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 7674593210272011567118) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3441009) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 9371783742546483036184) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 950363985986175012) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 8781587017975575740452) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 102265520603164) (lf 1187857) (lf 1187857)) (node (lf 4362477613) (lf 1144024264971190300) (lf 4362477613) (lf 4362477613)) (node (lf 131405532717199) (lf 129756533588076) (lf 131405532717199) (lf 131405532717199)) (node (lf 974963) (lf 8707691962986127622194) (lf 974963) (lf 974963))) (node (node (lf 117110136316053) (lf 10939760704) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 918828890305691692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728663) (lf 1071960074534895624) (lf 1728663) (lf 1728663)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 7822338300747308433424) (lf 1368227) (lf 1368227)) (node (lf 175926223028280) (lf 1144027563506499662) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 846773496901402644) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 9371873814539030609944) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 1062965521677123622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833036972) (lf 1062952877293404198) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10035389090457605734408) (lf 116561319460892) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12550840499) (lf 6862999530218191224862) (lf 12550840499) (lf 12550840499)) (node (lf 5436448785) (lf 127557308145744) (lf 5436448785) (lf 5436448785)) (node (lf 8523849851) (lf 8707800052675719594040) (lf 8523849851) (lf 8523849851))) (node (node (lf 1237127) (lf 116556554731555) (lf 1237127) (lf 1237127)) (node (lf 1107989974287270054) (lf 927840484519837748) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777817) (lf 1152999579327774732) (lf 1777817) (lf 1777817)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 1324114368157466630) (lf 927825091356753944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 112713432342661) (lf 950352989259120652) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1153052356423565332) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 878300893047848976) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 94562295316508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344237589254090412032012) (lf 950360688256548912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317522370640) (lf 1071960076816597034) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 114910844559497) (lf 98966985769012) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 918821190502973470) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 6493893499862860808200) (lf 1745107) (lf 1745107)) (node (lf 2089087) (lf 1062963873886077008) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 9371630615761105649680) (lf 12416393365) (lf 12416393365)) (node (lf 12416614552) (lf 1144013269855338548) (lf 12416614552) (lf 12416614552)) (node (lf 1728667) (lf 8707628891700623392780) (lf 1728667) (lf 1728667)) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 774702707113295896) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 950352989795991572) (lf 13893181639) (lf 13893181639)) (node (lf 15638233288) (lf 7674647265562168016932) (lf 15638233288) (lf 15638233288))) (node (node (lf 9961376916589078724614) (lf 83567380529176) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11476983951) (lf 900822184887795740) (lf 11476983951) (lf 11476983951)) (node (lf 8117504253868195217548) (lf 116011094704184) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566565) (lf 1098981674983522352) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190542357) (lf 1144021520219095098) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 810742495222071340) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 846773496096096264) (lf 974937) (lf 974937)) (node (lf 1153061709118554302) (lf 9002947964452679057476) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12550660251) (lf 7379409277394614468624) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029098) (lf 954865383906115642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 936852085981970444) (lf 778271) (lf 778271)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 10671546511) (lf 837748703850086416) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 7822347338732888768584) (lf 12819325087) (lf 12819325087)) (node (lf 1990887) (lf 846777894545326094) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3539313) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926403964941) (lf 954846689523925016) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455598217) (lf 1062965521542905892) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693613) (lf 846770199574429734) (lf 7315693613) (lf 7315693613))) (node (node (lf 26939175854089) (lf 109964249595932) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288702993) (lf 1144026463994478620) (lf 3288702993) (lf 3288702993)) (node (lf 1071971074416656526) (lf 134154580099188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 17114783987) (lf 1098981675117740082) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087250813074) (lf 954873085252239432) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16577405107) (lf 954857687324721196) (lf 16577405107) (lf 16577405107)) (node (lf 1108004269683425430) (lf 7674728314962298044424) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 3557138469) (lf 927820696397660176) (lf 3557138469) (lf 3557138469)) (node (lf 565315) (lf 950349690455752712) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 846777894947979284) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3506557) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 774706000279355420) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893214411) (lf 950357389318963242) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 1062977066549215270) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956873) (lf 89620801388574) (lf 9731956873) (lf 9731956873)) (node (lf 133603213615283) (lf 7600869293167915466782) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448525) (lf 134155989573748) (lf 14027448525) (lf 14027448525)) (node (lf 8523833403) (lf 140753059119160) (lf 8523833403) (lf 8523833403))) (node (node (lf 10330428896601853558792) (lf 1144030862041055299) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989973884518550) (lf 7527172400960118521908) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 761883) (lf 6272631652368769122316) (lf 761883) (lf 761883)) (lf 3326229))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 3288653861) (lf 6641539518842936737816) (lf 3288653861) (lf 3288653861)) (node (lf 125908377247941) (lf 1062926485121818636) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1044926384021225508) (lf 15638257863) (lf 15638257863))) (node (node (lf 112709673787525) (lf 107212047908880) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 954857684640038940) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 127557510234160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 202317387923504) (lf 846777896827027504) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10134659219) (lf 954862082686738484) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 1144001175226941470) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 846758102933078024) (lf 1744981) (lf 1744981)) (node (lf 14093884494345342271550) (lf 129757942874220) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14563877001) (lf 837748699420655632) (lf 14563877001) (lf 14563877001)) (node (lf 67623924949035) (lf 954865381221597242) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126020867216195738) (lf 1044931879968833548) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3473695))) (node (node (node (lf 4899020807) (lf 3539291) (lf 4899020807) (lf 4899020807)) (node (lf 90068884532266470469812234) (lf 7379508360984463310872) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165191) (lf 116011094409236) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 1044936279626022948) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 918841536568459288) (lf 9731956871) (lf 9731956871)) (node (lf 16040419471) (lf 102262903357468) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898083468) (lf 127557510299704) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7852433461) (lf 8781587024572645507120) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509573) (lf 112161125400640) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 837764097012875308) (lf 101716973625493) (lf 101716973625493)) (node (lf 679959) (lf 846774595607740424) (lf 679959) (lf 679959)) (node (lf 3162371) (lf 1099005866386817104) (lf 3162371) (lf 3162371))) (node (node (lf 51129237020685) (lf 9371657637358869921808) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 927851479636181056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2105561) (lf 1098981672567603212) (lf 2105561) (lf 2105561)) (lf 3457321)))) (node (node (node (node (lf 1204363) (lf 3211583) (lf 1204363) (lf 1204363)) (node (lf 1302673) (lf 927820693310537744) (lf 1302673) (lf 1302673)) (node (lf 140200551866527) (lf 9371900862525073948744) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925315) (lf 1062952875682791438) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 7822320290746845429784) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 950352991003951142) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792429613) (lf 8707655927592038826022) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 112163272884252) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477585) (lf 116556554731548) (lf 4362477585) (lf 4362477585)) (node (lf 44535523156041) (lf 17181409375) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023655) (lf 936852088934760504) (lf 2023655) (lf 2023655))) (node (node (lf 2080579607) (lf 954875284275494988) (lf 2080579607) (lf 2080579607)) (node (lf 12416508055) (lf 7379535397975390371892) (lf 12416508055) (lf 12416508055)) (node (lf 5973385241) (lf 9002947931467330224136) (lf 5973385241) (lf 5973385241)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 1143993478646038544) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 950357387037261832) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 936852086518841364) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 900806791724777500) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 950367284923760682) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114718439) (lf 8707655929791062081578) (lf 17114718439) (lf 17114718439))) (node (node (lf 114910844559503) (lf 954849988058570782) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308920467) (lf 837756396404949022) (lf 16308920467) (lf 16308920467)) (node (lf 14027448465) (lf 140753327775852) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 1062953978281427006) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560988168) (lf 6641512492847125954576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543157) (lf 7822338320538517733428) (lf 4362543157) (lf 4362543157)) (node (lf 1007643) (lf 7231862344203410636812) (lf 1007643) (lf 1007643)) (lf 3473689))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 3288653833) (lf 7526983234382605828120) (lf 3288653833) (lf 3288653833)) (node (lf 7822338331541218279556) (lf 950340894765252622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 7674611236765148987428) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 107212048400400) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468651) (lf 98960341893148) (lf 16040468651) (lf 16040468651)) (node (lf 130306155323589) (lf 116011094655026) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662515) (lf 9002839867066505691184) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 900822184887869498) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 7822338308443889827870) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 7674584199774221926408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304358985919) (lf 1071986466303623276) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1269787) (lf 927820693310242832) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 7822320309438543102010) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369933) (lf 1153019370537369612) (lf 8389369933) (lf 8389369933)) (lf 3227941))) (node (node (node (lf 4899086345) (lf 3228003) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 810731504132325400) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 1062965520469164052) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846266603) (lf 882808892064038948) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480971) (lf 107212585271320) (lf 10671480971) (lf 10671480971)) (node (lf 16040583311) (lf 113254932676636) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 140751649833016) (lf 61028331806735) (lf 61028331806735)) (node (lf 134705544077493) (lf 1071984266475061296) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 113260637044800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 954857684640202796) (lf 134702859460773) (lf 134702859460773)) (node (lf 974871) (lf 1044936277746974728) (lf 974871) (lf 974871)) (node (lf 3252619) (lf 1071986469256413292) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873654468620) (lf 774698309066784784) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12685099188) (lf 927853678659469376) (lf 12685099188) (lf 12685099188)) (node (lf 942181) (lf 8707800028486463782924) (lf 942181) (lf 942181)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p38093 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c0614885844a0a3413841d3813a032c6af8d95044a074c13a82710cee0f4c6cd8d891af20b046b8826304ae35f43bfc3931acd074e3ee80cb1abe00dc11288010efe204480d8d6703a608ec31882572046366a0e9c8010efe204480d8d67110a20cc0658d5f188e0d1480e8d9b0cee09646be8d99204e367c1a783590d4635e46ac8d970c7a0f3c1ca839703a612642cb86570cd5409e6b380cb1abe18c46cc82591afa0d14623863b079e06948168d79076e0d3438f87191ab2409c38385611b2d40b60d2863b0dbe0e5c38385ab0b2e40ae32b8666a03b032c80e8d5ea04735c41608d88a04316a42cb501d9b12095c1608d70a0371f740658d5f006e36546cc8659203635e480e90212046365c8138d9b205318e43335027886e032c6af8037110a20cc33b84cb0d4611146cf847b1f19408e1a280cb1abe408c6cf83931afa0d4c6ac815b00a215840cc50238196408c6af5025893219a2811c355072635f2810c345203f032c6af862b0c6a3fb46cf501d8cb2032c6af8225047618ac333501b8fba032c6af8037044a0f4c80d823b0bfe0ca280dcd990cb2032c6af834f1b3e406631d8666a02f19f4355501383e607c4014479391561e4a805c6791b391dde3bb800aa00b07c41f84fef844e0ca23bdc77b00153f8e32286aa93f708ac36c832888cb10e4274846489ef10dc31985590891032e06584f71ae208b44fd828b1fba365c21b8fe3048e0914015804b009e35346ac828f053a35b46cd8d891fde1a0c1bf8d791b3e1ac4319855909821de422449fb93f63622406c8a910191f0e0df878d8f1a1f0a801c5d109e53fe60e783ce9fa710e423249fb845a27ec02582c51ff127ee6a690031fba365c4fd8d9f1fa60df46ac80350ab2032c1b28d7906e235f40aa900b1fa60df46ac83651af205544fd8d9f0db208ac06590048ef3055436c822b10661de4802c80d0655400e7e9837d1ab20d946bc815513f6367c36c822b01960ab41638d6d1b3619dc04e827510021dfc408832a9fa73f8c7e94fdf845a012c16282429fa727ec6cf90151b2e18cc21b822d048a092415682c5058e00ac0278d6d1a9a366c6ac8229013a19dc265855904ea11243fe88a9106527ee324822d13f6400a065d0050196367c4fdcfdf2025032e1a2822d1fc609240278d59009635340159005051640546cb84371fa618cc6c482ad058e35b46cd89fb013a132c13a8ff701953fce3bc87fd04e93f4e1148d6d1fe608ac6bc82291fa635b280ac22d00a6192c12446a38c5a10dc01c84cb08921bec3515005868a40124fdcd9b068a13dc6b8822d0ce619dc6ce8d6d1fe63f741218d970096353427882f7099627ea809c4f70c92352c6cc90118ca6199a807c77f0fd11e2630487891105144621d806b0a22196c23c500d8cee09ca804c6a91ff719fc34085d69fe70ab46c44fd3868a08b47e9860d0c1e36241ef8343003e0a227e9c345045a092c00780111fa60d0c30e82889fdf012c6a6800f09ee35c4116829d1b12366c1ef8ffa9fdb1b7c3814fdf858e362227bc4f7068a3fb23ffc8ab0ffd13de7f98fef1fe640247f68fdf09ed402611490089fbf3fb480483d31fbd3fb67f69005845a3f8c1224ff99fc6091a7efcff91af113de27b8fed1fba365c8028fdf1ff235646cf8559007a35f46bc8155064e2034805c7790f5e0f2c0bf500985b235b2193c155064d401e34186aa8f031e044094ff39fe6367c802c6491fda08b4801cd8906fe0912800cff70f213ffe21c80530c9611827fec43900a6192c2314ffb8d060a227f9cd671fe636623dac17f0f0b1e143da4ff39fda3fcc6bc822d0c7e09147fcc3651b113fde45487fc9feb1a0c3564ff3844e13dc6ac8fed02aa1b64195880d0ef220cc7ee8d97086e18cc01e8559088e11ec3368d989fe31f9c455880e9fdf0b846ca40098456002419544f789ee0df46c444f7809e3fb41168fe3049513c627b85c509e13fb615c8d889fd721e43cb4fe98f2a3f9e44c88369fcb1b7c1a14fdf845a3f8c7ef82449fc718fc6cc4403880636227f0c227049d3f7e1b88d889fbb08b4029864b048d3f6e2ac8a6c9fb322643ef4fd78c6200ec11d4fd58d1602c41444fd387be3622065c7911066032c0bc844890ff1dfc43f860893f735341868d5302a6044c4fd46af8d5e18343594fd1917a1f427e7c63d0cc93f362958f729f9718fc3324fc98162175a7e3c63b0e013f1638887291f8710cc44f88a110513f06451866f91262112336c66f0c1619b27dfc54f0b4e165a7dec2571ac13eee29b84b70a29126624c848b0b2d3cd676d86cd1e693ee67db86c4895f1d0439f862883db3e3c10d81ed005112a6257858509513ede34386850bad3ed62d881dc9f6722c44314fb18bba15740fd8faf90ca22843e4485b8966133a3c5c78b10b53eae2d6853b1f4e3eac2e287650bf53eb623784b70a6a14527d5c53b1f5311bc28c4fa788de14ec28a4fa58e7a1dba7d1c5411f43179c2fd4f9f8e3a1cf43b982f707e53e7639e86e306853e6e0df8f998fa222f43dc4f978ea63e563ec887b11893e4e0f183d89f231a2c2eb43ef87c602bc14443ed87de17541f64f8f834e07ac10d4f8d8c7619926dfc3bf085d35763638f569a9736746cd86c91ae1029e05180a70bad00c66ae80370062352a6aecdbf005a35727c5c04901bd) (ReplayFast.packedGroup 6 0x5b40fe508b8c7e09126cac1e10e5e103c442c1fd110a36523bfc54f0efd1f6e41887daa11322843de5087916222bc3a44d599ab208226a6cd4d1175421639d87390c51420e2a987390dc942062a785e90acd41fe2a78566a0fb112c2b1507b8c721aaa83cc6990e9941de2a78562a0eb078c0fe5073837641c60fe906f9abe1eea4f3c1e1033e279c104506d9f3206ea835c19f207d02660d584730b2d025e04b800d013141a63e888bd20cf209421850658c7219a2831c6b50da941862118d4aa0bf1aec35f8628a0bb108c3b6505b85e20fb282cc16f1ae315346b850578c761c2282ac32f07d9414e0738f9f0a0e077c2be8206a0a31cd43a34d958bda1f4445d8d949b2f178c6cb504f90f61f340fe4d9d8b3e15346ce4d9f9b3e218a826c8bd1175412e19783b0a0930a1c3144d97881a365a823c253076d40e681c87cca08b1d4c45d88bd104a10ba821c46f0959410645888aea07f17bc20481e9041140f645988650abd40ee434903990f622dc3a350258912407e43188b1108121964508864a01717b43978c470ea63fc64578d9f916222fa6cec55f0376366e43188b10f75365e2f6872f188e22bc45887d3117e3656104857f0ea535e620c876c9ae3157c6b6c86511421f240fe47d990f61f626b3c4070411357e45887c69ab310bc6a9c7d11a9b22f44124d4b834a1c741d84c478e5e1d1a4f3c1fd0fa2221645e87c4910717a42258564906f0f242d281be902712f47d347978cc2197c2cb43ef8e7a001e38e876c800b001c6b880cb1abe001414d8d9b1b320a2c623828d1ada3624118868307de0a646a6879707ca40c41fe480f84fe18a23f5c8a50fcf21ec3e047e58362088a3efc0a501b9100e3a78774849f09ec20241d3901a1f72072c3731ff100160038d710196357c0028d5304ae359c17e824e800b001c6b880cb1abe20dc0e98d790196357c0728899000a0d3c6cf8d9904a640621fdc6472071039607280071ae2032c6af8801110a35b4178824f9b3240746a5400581ca074c6bc80cb1abe08943ef88111b32196480c8d9f0c6a1b6411d8005065903960728d9503a635e41e98d6d049e0bc4177800707f6054c6b880cb1abe353414c8d530226098c6be84031a951ace31e9024880736540e98d7907a635b41188d890d060ad41f7839f0436279c20489f887fb18e435643fb81ca36540e98d7907a635b412782f104620f44003901e849f001c6b880cb106e357a003c0e51b2a074c6bc80cb1abe08941fe8d9f069e18d436c800707a20f4c6b68d8905ba0b6416f8d531ace367402e8651049e1f943f388a911561f74407832b000a055411d8d5904b235f41b98402800f074c6bc83fd1b3e1b640658d5f069e08944418d6d000e359c17186b31aa6027c13c8801113220441944007910635b40e98d7907fa367c36c80cb1abe0d3c1128329102622243f5880307f6354c1758d9d0cf2194400343fb813e01741fd82789107074c6bc83fd1b3e1b640658d5f069e089416e82d905be354c6b38d9d00ba19441948ff1049d1fbe14586aa8fd3190435546b385b20b948058d6c87fb032c6af8d990c760ff46be8259201a359a1fec63b0cce185c6c483750e05001e127800704f103960658d5f044a40ec6b680e5051a35c417082e705d2359c6a98d9d00ba027c33c865107fa09e440088990fd2093a1fec0cb1abe40ec6b680e5052a366c1468d7105c2359c6cc82e91b3a194433c82e71aa601741498d4d1b1208e414581d31af208941e883fd1b3e1b6435986091106208c3f7824e8d6718e421b8d9709d21aca81dc0cb1abe0b6c1768d71106f095c6b340e58196357c112903b113220040728d7104ae359c17d82f9106d40ee0658d5f044a1fa481d82e105ce0ba46b38d531b3a0174328824ea077032c6af8d7104c6095c6be83991acd0ff60658d5f05c20b046b383fd04b20dd46be50398ac21c2a80fcd4b0f2f1a0c05282b70511180632086b083a7074c6be80cb1abe18041318d7081cb0ba480580cb1abe0894173879681c3038400780e48c03407c1978601080a3622813c1470645407e6c486010801407631c900d8cb2199a3cbc7971aa53fce30686150ccd18063008d888ffb08cc3fe48878c8e1c0a41bcd9d1aa6201e33c87968c0320dc6b386011ada0b84403483783a635f406582591abd201e14580cb1abe089416082bf1b363fcc6a6406780ce165a3fec15b06de3f923cbc09f04e91dfe2f285668c030a9c6c441d383a636221fdc601049d0e5e32b84a684e710dc265844883a70e4c1c883fb072e0e5419783d10efe407c1ef8d6d207240746cd81d304e63532351c63b0e0509ce15f840483a7032c6af8225201a201c4118887100a21e43cb8801113220dc3fe88a90cee311c01b809d03a609cc8138d9f1b320d643518d591b2e0c8c21c8051093218f408784610982031a81cc3fb065e40de1458404a06b3fdc3ee483b90f220ea818c4dd09d6175a80ec2c1080909ce0658d5f044a08ec3ee88a90ffa09cc1388679013e36741758d5287f740c480e877f0196357c11283911b120fec15f82a7058235346b68d9b1fe719dc04e8ff303a540ce0ad8049032540c680e84038516100a817c47300511dfe0658d5f1ae2095c3bf502d886e15642234885813e2212811c1cf0325407e1ae901ea03b0d746c4501b8136)) (q (ReplayFast.packedGroup 6 0x1a3c27847c18df61f025bfc31d0da9220e2f1888296f7178c83a4b79816a13ba592c6fb170529a636a8843a28a210a4fcc8b710a321ec42847c18a9a178c3e048af90d222da441c1e103f9218e39785e30e8d1f063a381792079159e39e8d78837b407c240415d970205745348567037a169c5bf41bd837a16b45bc41bd879602040de456782ba29a42d283cb1702218c5be8b7f0a9e17942b38b25043e27e4191831d00f6456c441907d02c61b9c0db87eb0e55159e5be8b7f0bca153c2d285e303c2067c3e086e70ace058c83947c196fa2dfc2a785a50bc61cac44e88a5116221ec45787c10376058c441907916f52df62d286f116de42cc39548639702057453483cb16f202040de8b7f108b17942b1c54f010216941e591990afe15ec0df87bf0f82224c43d8845114a1214395843f0dce158a0dec5a502de2dbc87688630afe22c43dd81bc96df16942f190c8917716941e5808122f505762d788bb16de100411089f906460c746688ee922b63bc433685e70a823b9c10e852916fa11bc7dd84b70a261d743b085d70b2e057405481f496df08844fc8323063a2dbc5bf854f0bca376c8ad888320fa112c0e68541205712a4253863b2055456e4fc8b8116f61abc0708699017a37626edc31d16f219b4298915b1e052dbe10e8b2503c22e0445d859d0de22dbc5c1c5e322812dbe8858b6e91772e045c187111bb629a41e590ed16fe169c45d514fa0e206da87fc19f21fd22ee5c187111702376c53483cb21da2dfc2f285a50e5e17b43ba85fb0e52226c45188bd112622ec4228751229e1adc10f916f16f946662a785a507964664394857d11462294449887b108a1f0424281b7087e058c2b251998b4a0f2c0409197837e46563f587289bb716bc3ba822113f20c8c6ed831d0cda3c0a8c9c4b72323179c29b84eca3171c4439785e30de6462a8c7c7110e5e178c8c6c59d0de2462e393889d231322c44578746a30f17bc0cf8208a30b17740b79074a3070f1c21a508b845a422a8c0c16320fd1f462048d590ae21f42216cd4d085945fe45088428f9f20c43e7517d8bba05bc0db906f20e945ee8af81bea18b17b439b90c4a2f322f42f688bb0ea5204644c8810a2ef42240db51758aaa165a8b9c71d0d6a45c62118772a2a701fc8a9516f93f20c74191853b0a6e19b45bd80e1017a375a82ec71d20b945b603f916b88821222003c425000d45a606b80288abb15342ae512b82da447e88f84348f7b06fc89587bca2cf05b42ee91658dee36728b1c5dd02de3672861c5ef2185458641284348fa317bc2198825105222f445087d1113e08248afc57f0e5145766af8826a2b717e477a51598636455e44586d4a2ab0c6c1e38432a2a744540969151908622843d350fd8bba43f28a7ca690bf6088c28e85470a7e2de45be914d8102452e2348486a293214c3d14ddb93f23e8c1918b7b01c20c746ed50e38bc2438a8a3c6d7113e4516450888e9ae317746b8514388821202899c38722660e228a0c1791ae1440e450889f0e5143762068711078e17bc0cf85a5220643723c1c00b10f21e0a885c419221544fe31c8628a27b067c0dd513b878e44426b3c5ef1acd44e60f984bb0bad359e386857f1ace0ec289bc0b502a544d603d81bea267013c1235131834a165a897cd5f0f4944b644f912b91424422886c7290d6e4434451486990f621a26edc0bd1bb51eb641887ac90a722f4429512980820372893d1250da907063d3812c836f07042b881b6a24b413444551238b7e16d40fe512186a207f288fc1bb223b4224414511b8a9a16740bc86f70bba157a83ec54f20f9446605e85230255445e2a78882a22b168403f84690a4e121a889c82f0869444618d8434a21f1134278510d8daa22464498890a2170cbc87d5109905210d2883c1df03f942762cf909ca20b09947395103917a440644d8728a1ff1cd438890eea1fb05bc0fe4d598bde356287dc3cd1a9542662a79098a1f3311c87bc727075f0ebc4574d538812067c2178d53207d43d66df90d121e74104413508d8bc605b4846906f037543c620c81ef1f3e43a2877c40f1f2f17b47cb50d98b4a4362876c5a50bc615340b786f10abe43ae8598726a08b17b482250c98a9a05bc86441898322062401450e9835a439e0f7821aa1cb078c84650e3817a07ea870c4b70bad437e1c78393071943763e888bb041216fc3a950db8bb642da86cc1bb0fd61c9a86bc1790bba1bdc6b847c78f8e0ebe458889c875b0eb42ca83aea1ab1f3443d88b6a16f1c442a6859d0de242da869c5dd02de067c6ce50d18e6a433e3798746a11f423c3914f979f2e0822866c5c70b920fc2865c54d21931bc42af43ef88320fba863c5e30b4a1bc482c50c58e22102c82250c3841243066a98432a17f16942ee816f20e542f62f6871108161cdc18f87532177353421850b982c607f2825c419209542de2af8863116242d644e8722a1673ecc44e50b18e22402a40dc8b1103542be44e8726a15b1aec85450aba09a226a436c8bd10da1602854c7170e3618a2417c831105d429e461885991262162852c16f0de23672851c5bd03fd428603e81bea13f0c7c21a509d82de06ea84dc6f30e4d42660c78566a12f16843945049895e412284ac3570371424e2a985d6a09310541f883f3067a4122848c6590cd1423e2bd8486a11b) (q (ReplayFast.packedGroup 6 0x4aae0ce83b0a553156c21f84eea54f1bec82852a58b2a086a951c25100514a861e5831d00f609aa94fc7110e4d4a7633e8628a53721cc41d8444a5330cbc94bc73d07e14a5694783cb114a4a4e3f381bea523137c357528f87961caa91cc0e924721412946c28707e54a2e0748206a51341042ed8746a50f3f9c222522b83d248aa942c69915a520f61328ee08fc708ec41e87e2a5071af435c8628a4e31dac3b686b5080e49c42835281a4ae227293fc1e1041149f623c8596a4f71c147b45279915a1d0a93bc0e923b1472e2ec885b2396156a93ac851118949ce39a885ea4e321743ed820aa4df1bec0bc8e46a4db1f147e88853247748ec103526b88ee04247dd5269a2321b242695267a4c63d72932c6f31ed1498e31d8f8d24c3185c381525f8dba1c0a92ec0a101b9496e39e8772a4b311bc28952579abe41048e052558b76134a929c86f22fe468a928c4b310bd493e2e984f2a49b01343238462a49711a48d0524988c6190c27952478436491607f8105005119d633a885ea487141c08b86d4a4830cf4372523f8b0a164c0ee51d5a2fe21bc8ea523d8c963f4a91dc57d0a0548e62de8206a46f4134429872f0d6e1d442bd8506a46b19f43565233887e1b9c83b52318b22146a901c0bd240548be1e18726a45b10fc267502588821764812855ca1d743ac2af522b881e461a914c501214e1d42913c46901d222c4912d17f090d488e26985bb0e8548862ed81730df6157a90fc1ad0e3a10941d8521d887e058c2b2521b8b461b9c2b5843f0911486638e84250ee5485e269884f0f95485602f8090a4271cbc903c711240d484600c8192a41f21643eb4d9d82e63672906c72f0ea1482e1e181bb241315fc39352078d6e1d42902c047008213c2901c5e11abe21340fd92018b7a133a8ffc04901b947f66cd81b6a3f712e431451f98e320ccc37251f78b761d428fac5bf0ea547ce14283f2a3e3114c2534f9f8b4e3e7a8f7c8bf208246a28f6c5a523d940ee39785e30de240ec5b751ed8786462a8f5c8590a0947a639791e78e221d428f2c01f0325478e31d8f8d0c2e1c028f0c6c30a2d477e244901fa03e156a8dcc1a9237122c63ea88571161477639b91818e221d4a7dbc6e72301143e7db850f097d476e25d84eea3b311a428151d7808e117a8eac6f1211d474e21f855a93cf06bc4f351d1833e078410351cf8e5e1d0a8e6cfd1040d472e4278866837b176422081bd0ab9472643888c4a38f1404367878b8f1622528ded1bd0ee547160d38028a3871c443978752a383448c3a351bf8d321b4a8dec6b50a0d46ee4598746a3730cc40b051b78c8e11828dad0b30ab51c2e25b85128e0b1c2c3078704a15f167c37885db0abe36747d9857f215d46ce2de8502a363069c0b051af8f0621ca8d6c1d3065546ae31e8460a2bf422443785a522be42728d4c5e320a1468e8d18722a34f1ddc3d751a580a6192c12551a38af612028d0c4b30a0145be19783aca2db13342dd8748a2a701442304acf959e031a8a0c0fb21d144ae258868f09e5136626c85d6a1ff1adc2804acf8efa1e520aec15d159d416602180470ac9414e0d78fd780ca165a7dec1630ad13ec623886289f3f17942fd4d95809e15a24f3c1a9005122f620a9052916317ac8b748ab877a44aa454c52722a522862ee9140913f178c6ca48998bde279a449c5dd20b11de61a58778911315347d8488183d243fa43ec59b22d921ee18d8f0290f310547cf42738c5e09ca43bc25f1f790c9e115832690eb08947eb4831843a2af2105c5ef04150cae115832a865308ac194432d84560cb213ac22904e909c6114827084ef08a413b4279845209e2222c4370889111e21b8446888710dc2214449886e112211dc2250475140e2f585028abf15342af455b8a9a156a3a9c5ed0ea5083e2f7820e840f17bc103420d8bde08323aac5ed0ea91d462f687508eb317b43ac45098bd61422283c5eb0a0d14062f585008a0b17ac28247fb90621fea438c87b10e11eae43d87aa8f9b21ec3e6484790f6211a3bec8990ef91ec644c87b08f1f22643c7477b91561dea41ac8ab1069213e449884e9017224c40547a991261ea23fbc8930fed160645085808feb22843fa486f9142227a3c3c8b10f0d2136458884c902f22c440b48099162202242fc8bd10dd206645e88189047208c42f483d904620f23cfc8790f3d1ece44487b28c1322a4304477791521dda3ccc8a90f31182643e860890e7220430445c190ee1702438c8750b8121be43885c08f0f21cc2e0458190de1602005c78700151df63be800aa33f1c44877c73703d243ba104c5ef041141f62d485e920f91d5e2f6875689ef00f427b48078452201a7f2c2331fc93e761198f9c849708b41254249845a092222ec43908b9118e21c84628dcb154c37241618aaa0582122c22d0489091e1168246848708b4121456b8a9e15aa2b2c54f0ac915a62a78568897f10f425f445f8872117a230c43908c111e621d8478851308c4144434384660d0a874c41721d1420e38b90829fab08c47ea4fa38b5a3e8a8b6c52d22d9467602384eea33706b48ccc421043545ee2388596a2df081c2de8502a2cb12dc279515ba1561c9a8a2c14d012d432631d870120f3185c333507382e6459281ec46f0b2d376e1ab83591ce535e624985969707105c0d683b09703) (ReplayFast.packedGroup 6 0x40928dad1b50e5549ce0f49272a7c3102c9f053e58e22103480553e38d3214ac2598469238d4f8638885d90de2402a875c5a502e643aa9efc8af0ab54f7607e86c30a314f6e3958fc109014b7e2ec92de9e6b3cd479652f98bbe4be289ac5a522694a3e2d2928ea04b166c81253b18d064ec29c6c22f27193fbe31d901086af0d2c7f7435386ae0d4a9adc41926b54bb614692eca533106494c4d9783c2365a9ecc65320514d062f39340a6af02949ab53d7808a090a910c59f244109ce01c8272a75b169c9d652e987064ba29eac737081646029e9c33721054ef619283db04de0b4c1b282d0a14b178c852481d8b3a4f2a3ecc3d9103a206c3ec88bf27794f46834820aa62f146428b8477262d408644886d68a1f153c81040ad8bae02b4287504b8e3a412a87cc71121f14f3e032848d08f14f361c783850dbe1c029e5cb250b7e1f029e4cf231ec20d5474253c78c32184433353c5917e41043a152758a4249d28c8c439087a46429e1c5a70bca41da9e0c43d087614fc07e8514a77f10e421e85e70a8a13b29dac4390876186430885ad0a8e199c2524eb98872188c30885ab0aca41dc0c787029d2722bc3a241c5838a165a6d2cf731dea1b247ba4d699b4a3ae412d8e9290ef4ed443b8e5704ca35a299dd33b1d914ef60f493bb881e1d4c9dcc57f04110f9e1f385d6a76f154421d91318e3a44c29dacd731cce096c74e53b3835a0ed29d8c2ab0d594ebe1e481ba908714948a588430dad03d607a84bd0a2906f623485a302de06f28dfc52f237d4eb62f28564a7570fe413d823f0599224e2cf88928e9b194c34286288e8b1d142da874c88cb01343218464a7531a3431441d383a60cb29d3c063011d4d1e0259346a74b18fc9d1c04b048d4e8636c832ca35b1b648d6539f8c7e4e760228246a737102c5a153998c2a1ab29cbc36707614e0614c9380a72b0dc41d853758c6a4dd29c9c27d00514e460698028a71f128404952f3806e026c979823aa71b186412a8028a54709f4951538b93ee102450c53899002194402e9387a01e3f829c2cfd9102208ec2ff832aa6ff1f7436c815526fd40d681a823aa7071b640aa832aa7031b640aa91ad8c6a46b29bfc80d06554df633b8274a6f71b649bcc155235b46b411d5197833e465a9bbc1d304754dd601b823aa6e706148dc52f3a5e6030a9b8c6d910220caa194c3d306514dbe04f8274a6db19e413a536b821e037a9b4c06300514d9e33e86c4a6cb1a94314536380be0432997d03504e90d4e1a98e889e1f01b403485149e1b125c7ff4e6f821643a2715ce2b1c7239d41a68f0c9c6b0104098932e9c5738ac71a83531cdd38ae1a383491c5539c67878353069239c2787ce79069a3c3a9b0c67d0d514d7e24e863d008e118a9aeca9120fa2a4a9adc3f92531494e2d09252a6b3374c731829f1dd53fbe36c8feea6af0abc02580e2a6ab05040a684eea6a703a4454535188f61992010c013004203729a7cecb1d060a34774534d9d0637c414c8ee8a6773a041498dee9d8f3b1c99d8dcd052a36f299dc29726753b1e6f98e8505263b326f5cf3f1d8e0a5c6f5534b803600748545349808a4d1e3228246a68b3cf41e98ecaa68702f409753418a6e17ea99fc64904894cf67408def05323b9a99dc29f1cb94ce605391fea66f1eec6af81f8a66b029c98780dc8407191412241f983f216dc1015333820e04040145331809a4cbe05080dea65b1b9c83e532b809e014c2b253298c26004c31281930e0641fa7d2c4070d6a3e920ddc5a503754c9e2dd8500a64b21bc84b527589661adc26992750ea14c8e3208702a643169c2f2931ba0ee4c6c83f531f8e06191c2b2531da0fe41dc0ad931b80a2064a98cc5c70b920fca98bc4bd00514c5628c85170b264c4e2e9821aa22f16a488b53118c2a1992987c049009a1592986d0a90ee14b8607980f700514aee02592e0a15b14bc95d476f8eda42b43b7530b9df6047470051b18ba213b241ac445106a1e6a07cc47701f214520f5c1eb23614c2639383af0e994c1e02080dea60b12cc28250a3a146134a981c59d21ad4c0613d83eca5ff17443b751c58d6e1d5a0d5c1ab238943fe29584b308d243fa97ec1e1230d4be634c92f8a5f702f42f081fea5f31cd43a450ed8e2243b295bc4bf0bad083e95b820ea5ef21c445b52f58e761dca979cfd90f294bc63508748a5d74bac97992f11d794bce14682991b994bc61498dd2a5d7398c9758e5ca5df0a3414d8ecca5db0a5477552eb851e36f2974c04f25cf1924125506d833e41b48c3449f893e123c2cb52e58cae19542cb52e38c921c1a970c6450592092a875c6f70bb243aa96fc4410ab94b764578c46a5b70ebc62352d98dee283a8adc6f30e5e456c3a952d78b4a21bc84487290afe06ea96ac27b07e54b4e13d82cc85070a0c31452d18dee1bcc55852cf83c6178c0ff52b3a56612927f8c72f081e46a47f88752a59b422484e52cba0e206e20cdc3cb00f606da0cbc19b0022065a964d1f90c514b1e3788726a58b1bc43a352c3a0821f4a960c1e3218d4afe42f87c4a39b03a48e652bd80960372039c0ab0051002e3c4807300154aee34c84d28c1318244194fe38d063f8a95cc15109dd4ade9078506a56b17142fd5135879644d2959c0471fa54ac621e85d6a45f1bcc91752af8c921c02956c07f0259)))) (q (q (ReplayFast.packedGroup 6 0x4aa643484b1255154fe22585a9205e0214253553d889612a27e1cfc30e4954ee459886f29fd54e62ed9050aa6f0f2483655358e6a50843a35533863e03a49e85329804a4ca2a98c457278554be0b18d70aa5b16cc3a3552b850e1a32a94c82910de1c923c5c6d50f16141aa93c3bf29fe549618d912caa4705cc8575521905e21aaa3bc71d28ed2a76a9085290a622a72a90c9c50a4a2722a11c6f3077e10bc414886f2412508c2db8d58a41315c4904551f8e56547618f9108aa371b0c8b85519879244f2443c565110e41faa8bc84d208245b4a5f8744a2db177c8b65515a1aa07fa936c0e9096649b40ff551384f60b42a88d0412831543e2888596aa1b457421a472b8b4221bc395857b212d542e6af9509904e427aa83d04125f154162908b1aa207440c41454f78a5653da450c59d0dee228290bc0bd242e4beaa81d071275d5326a6486d0914307844505501881236faa7fc3c10e4953f63d68896a8db1064a3654fb87822ebaa52d4a529e953e622094f4a9ef176422091a2a9eb16742ec855aa8f7068ca3d517b8e3e45eaa79c7190b2d53c682c81dca9df1c74a76c41924b51f4618d83c70fa13ed60d2871d079a143c2468fb4a9d7190c22e51a38b42468aa74c66f09014bc62ef92f0a28716848a154df877e07a420494df0ae23562a69c4b301d2534aa6fc40903d20efc6df8d5929be20a2a73c52b228550a60739428a9cb07a420490c1a182082aa71c5ad0a7617ea8d1c55b10ce3ecc337889d23451a2e39e943107e612fe34584be90b7148c42d54e1881a470a2b9c0e90966177c2f781e908121cd410585730fa615dc3c354df90de4822a6ed3df0e89536e44691bea9b310fc03894d0a9af03a409554d5911a1b5aa69c5230a051356a5f84d48eff169c3bf54d18b5a11bc29d84a6a05f10ec81754958de65252911c84d2082488aa67c7a3025553362d3930f2901532e05f8e04a993509421a54c78e223c22959c53b08de16b49599042a467190c31c84a48e5721bc8bf872b24661202a62c53b0d864964a61c5d122e31c748b851f587921694388840d23e943ae875889c8ae717bc2b9520f89661484266476b8e3a1daa2b9c4b301d2148c90782070ae61e1c3e940f98a7e03e2a60c9e70e3a51eaa5fc43f297b1b9c9e154bb8b4a01f40df87eb8fd61c92a5cc57524e552de38e84230ee152d65ce919f176952ce397873517b552c618d87d0a95f0e3c32093cca95b10bc6ac94ab904e16fc84354a98a7a3ea2a53c83b088d529642c8866a94712cc429885f0ae64682a50c6130c4a1c0aa4fc04b289549863059260a93b0f246a9549b8c22188c38154698c1651a2a4cc6110c321992a4bd2e50cc952563788bcca927184c30d8666a92306941da548f876a0eb438c8342a91b01fc4e5523d80a648f29f4c4b327d222faa45c3772913013c12451f58e4e226c7e8904d23ea461aa43c4a10cd9092e027824aa90b056c1a154839ffe4f0aa40c5a70efe46dc9d6547f892e4164230547d93ce165aa3dc4730a1d51e6341828889af08b411882cc89a313442d984d6a15742ac84b5021a04222d28d5c495235551de12883b6a8eb22443df547382b60fc2865c59d21953ce676e8f390d963cba340c6430d021aa2a38c645049151be2619278a8db1b0c92d546b8d061aa2a34c6150d51519e0cf90d8a8cb183430e8702a8c7513c991546180be023aa2ac72f28a9517e306861d0e0151761d683b503520d0aa2dc25107695166323804d1fa5515e38e8770a4f31cd49399278a8ab4f148e1545385861abaa28c6df2869513e307861d0d5149ce2f7927284971914125544d85020fcaa25c6490491456e388915aa8931f9c89e54478c821c02a22c27b060d43be38890eea88711bc2875441821200a2a1fc5d30a2950f620791dca5470c249518306a39f1bc435091cea87703a4938543988de03d2a1bc063012550d63248702a867190497ad36125ea1aa2a18c73d1f920fcaa17c6a10e8941ce1e19072a85b094c842542b845a0e12a14c4b10a29509e1d78724a84b224441550ef833e43baa11c42f1ab2209c2df90eba082433a839d0eb0afe41caa10d0f30861410e2d6853b20853cae2fc8f2a9f8b10348bc85711f891f460f487d0a41f12cc0748207241e140aa0fd0f3086950567e8904d2829495618984349e1310346ac85bf20893be678485f91df1430e0f48409218516d63a485b524a950761a183b6a0e71764839541b8e3e11d47df51798e22103421990c3104a16fc8bc54198de6505e34c8744a82b10348c085bf230d10b6205842d27a9504e77885f91dcd50467b185f91e9d3b8676c85f91dc1503e79d85f91e5d50367e8904d041616fc8c0540b882a45baa04c5a507921ca28cbc5a5232d501e78f85f91e512e5636b885111292cb65968b9501d22802a02c723075e1d0aa01d4030de61bc45d8540397661bdc60654019e7e3b341e98f14a7ff0a24306824aa7fb10ec2a88596a7f7033c06a8028a36b16748da53f9a05218e49cc53ef85ca0b843b940f781ee09449f753118c1a4c429fbc1a102c14fd6119822f07654fce7728eef27e3156471753ef88e601ba9f6c63d1fa54fae02f804101254fa62a685d90f0d24ae495892f00514c16982878b0da94436388910ca03f16842ef84410de2407c24047258e4a15bc39553e78a56) (q (ReplayFast.packedGroup 6 0x150caea84a7030e40bc06891da8f6705fc3d9844882f705540bd566d82b207d2b35d469205159a635b9652accf4054124863f0955544637995108c07180c1955665a8e20b4c1215663808a598631f8248acbf3c0c3658f78acbb429c283548987065222b2dc1d5011d4d660c4877ea4d34d6493456598ae215f424341b38b4615f40d98486a13316ac84c50698b5241a2b2bcf171d120d1c7935655a216088ab29c853209a1412b28c5e31abe41045bd93ff20a1593e3e288ad2b8f2dec8d493ff82c6571a98fc5ab0bd24c7c84043df86ca0ab41ef964f0686007c9ff563d86f2512ab00c09b018d4d66b009359053237cab00c29f0536374a934ce852c7a4d628d3c79724f905f68d3817ca3ef214c7e89600a293452488c475982b2064a383c54f0e0d142638e87728a0b141c282857b23ed0836106820b0afa15fc2de85bf0a12429c3ac485d8966148c07485e1017a0784103885d0fa61f5c42687a924d1593e008800f07be0ab4144861d0685593620683bd085d4abe9578388913305bc44c564b83d21024105540d881a5032b24d0852a892fb65f6840f0812302a5f6cbd5081a2fb2b23c8531fa2583a91cc0e91fa2214c8d984070ee21ad491c52418e324902340c4db0d014b7e2cd92dea7d704c49f548bd8bd622f2921c52924854cd62a79334a3ab166c8ea520b8b4a482a8efc59b23bd06f629081bcab37566c2775231a4621dc2b22c09700091a3625c868ca77707a48268fd10e6e4eeab21c3bb1dad2176074885d0a0959061dd8434ac7f50dc1da5189a312209a9dccfd1209a1d543ab85bf277158f614e8dbcac7701fc6d347098c821c22b1cc27b06420b4ab1bc43d087213d284ac72f0e91384e84a81be9b5b36b408e8e12ac6b1b0cb0f510f8a86443a848c63f212158ce14280b2a367214c7e880e9041a082c2be91b2ac63067c106562f8e3a108cae89544ac5b0efc1e48a78ab8314f4ae054398a7a50e2b15cbd321a22eb2b14c3b90761418e18e9062ac4f1bc4b115625897602ca958c5512561430e0cf83c92185588e1e38724a55f4abc1c247078aa61c1aa15c233285558862e89085089a13bab0fc0fd0a72587625b8516ac37067c9d748398812508a3d9c7b31071586639a96178d361d2284dc3bf2135585603881dca477214c7e885bf0b7648eab09c4590ac912d625a91aea883040ca20561184a60c22b07c0e92471423e03e908ea47348e42be8506ac1b1a6cb05c3170dad58263788722ac0f1b0c29a560580fe121a29ac4b70a6a49628e9d1d309e1424e31484af2125580e259960181d248eaaffc44d09d942ce37b911b21661c92afecd991d1a096c75a55fb88464fbc1da55f9a0fa112c81555f78dee53daafac4750b2d57ce1e08728abe34b9433351f3a02647cc01451958d6e2bfa823c415208d157e0b7855ea2cf067c1e19166a1ff16941e591952139038e05380e28b7314ac87f86b7096611a442b92290b7216022b5d07f0ad616a47ff55efa11244f27e9c6431fa557b61e583c114e957ae1e58a48abd3056caf3c04f033157963298302abc74b5c41455e1862a10c2aefc3bf07922912aeec16320e946de2b291b720fd576e07386b5082a5112a0ac409081a2be2880c3c90b421c44a0a9100abb3209c21a55d7864209ec18055d58b62063483452d386424b4aae9d0b920fd5746119822f076d573e6af9122ab9b0bac8b855cb86363f12ae4c1e11ab1553e197954eab8f1b9c3bf4fc386363f0aae2c3c7218951de0d79476ab870c6c36a55c188de4f7207bc085035e03daadfcaeb02e62c82adec23304620fb2addd5bb0792292aaddca4b1aa62bbaadcc5c70ed94a2639a9288ab6f0fe434d815cab6b058c5bd5511aa2253faad9c71d0832496c1db82f107ed5446a88889cab6322bc88d55af894e18f433355ad8c86190483b55ab80920652ad4c56317f5217642e87db040d550e20c9542ab4f17942d3856317a156965bd95a3a0de44f2ad0c419065e496c82d83b6ab3f14948a544818a4a1202acec4ef09e6566e32186aaa80b1cbc3889404ab2f178cacb5599a22e0dec83e55978d4255b4acad0d50e91564e22884a8a45b12cc91655918c2a1aaaac7c3af0e51367e8e18d9f2195563631086aaab1711642774f9b833e3e6c10355898a86112c277406780d6019aac3c6fd23f156169399583896213ca9efc43f27bd560602f8028a58f1674963557f8de253daabec43122ba07faabdc40d2af342ec9ea5577947628a42208a30a493492427755758dce1c92ab9d15d2ad955c60218194aadb1784ab6556f8b8a3e9aab6c0c103fd55ae2ed95698de24142ab3c3270f6b05543da55658dfe115c2b555638dfa1b92ab0c4b70a7213caaafd49d15e95086828831f284141861b390608bff10fc8da432d865a17fc11d47b58f6a2052aaec5db0de24f92aadc4cb149955660ff8745170302d45c055578c6e08eaaaac7e7106d554e05d81feaaa31ad4a77448188d21202aa7c4152a91553618a8434aa971a6c3a2554987f24c02a52c441294a492aa5fd30f01bd133626694bf0e8541a62299059261e4cac02a4209a0d20822aa3c6990bc602f429781ff0b6b1f2c3e7884f117216d2925c51f2495551682f9170aa870cbc94c83ed0462404a441d13d20de220a865c5db2195456e1df840d22b5550645688b724e6) (ReplayFast.packedGroup 6 0x42ec3aa51eb87922df251ed21309661adc93a8a3d1186044c8f556ef877a05cc89e56af83c25abc87156ed884a515a6f1c0bd1bc55bae37894a4a5cf4cac97352278b4601f491356e983c2224a334cf9f278618f43344f919f220fda74dc37f267d39d674d8ed91d46095c73a4e9b9d36399412e8e549d3709641318e9aa0df41bc0dc56e7850e0fdab72c0a11f155b8e837909cadc3376c6b256df8a22086a592c1e116494096040816f204922662ee8898a4db1784936508d83c2067c846506d83c241b2b3ccd5f230919a624a866884f3027c27f967904f15b761d08596adb711ec33656d985164e92b6bc5ab20ed40b601e902cadab0a2c7ee41cb80c2072c04753a182aa4e82b69c5590ef209cab68c37904055b3e265855915495b364ea86f313c55b2e14586ae8d63187435856c985160382b2cc47b0121469e12891a6a50320a48bf9089185359648504a33a48a07b23edcc29162e1f6c9408aa88fb71f6c5b183c9043e28cca848fb316de309cb63c3c9063201ec21a882910de422489a81b727fe4822940c3c72d8e1b9c3789281184d5b1e1108a3306325b1621a882f2773229cb1152818bca4ee43bf8163162e178c94085e521322f0ca7f93b98dce1bcc84c8bc2a23b20bc84f50a5831e1dfa60ac6f30e491f6e0f08c290b4a0f240cf87db211a2f0a3edcc29033e0f243ed8a33162e429461385a70bca158c60a8be78eea59ba3edd49d17ce067c1e4954f1722495488e91348faf10349dc45058fb6231c3eb885901d21adc28240798b5a14ec95a9258801701e4005442d879210b2b61c1ab0b2d5b0620696a2ad7f4eec833450788d2149c283475383c20824218857f104a209c8268d5f22461d4ab5ec16f0ab93e5e0cf81e1081a3e5a4fcc9f90e9113563e587cf109e22e43a487450b761352b5dd56d0b7e4bc22afc5dd0abd5ae61e49209275d46ee43285bf23755ade0b683bd2d6e07e43e48d5f2112209c0db812308695ade090811f2a7f10d488e81b6a66f227445288a71abe1f9c417816d077a07e4a9f81b6a5ff05b499b81b6a4634bfc91856b5832241a2b59c5dd02de07ea90dc3190259476629391d890b7178405e885a8367486c0b181b7036606e2b58d0d510c549b60f080bd0a4649b2b57d1db0f8954fe08e8434811b035c2e985c90a86445cac4808d02b21d64068953f0311035e2e985c90a86113c06b84eeabe318fcaf854898c925222b56c233045e0eb28a4c1ef0e7a107c1f947578966452428140338e221d5a018c03300615aae31c86a8ad5317a422584ecad4f109c08587730ba2175428d859304355a962ed86f121615a8e39790bb23015a860e7877ea21b14a4886569f82c61dfab2ec0a301bd591eb2e9646ad3b08cc11883f6ad37154c1a14fc19f824452b4cc31b06220572b23d6471675597637986f716d1591e3788b389faf068c7eb532f8cee4cbcb404e59852e3962ac8c60b2b21585ea2f87e8a5b34b6450655cb845e08c418252ef8de21bcc59c52d98de24b62976c5311de93c2e20681e10e5e41142bf8d589d67195424c866c9abb3d646ae8f4c9cbb397497792ed1d7939767318e8505223972457c6f1235222bc8654e6d9e523a2c12c8eb29bb7099c1308e52869f376c71b434b869e0d2c1aa8e6c869f39cc1a78f0a9bb7376c793544d8052404ca26420f88d2149c074820eab0714a4b2353bd83b207242cb413983a2010c09c9460a1471684293917f22953e4e35b965d242535362f180bd212a22dc3e68851214528f635b85290e5e46fc4458a3b90a641348d0857b0ea128862f19616941b170451047d98e6e07a420787d893e71cd47c945c1941a17043e889f2941b28ec5068a3d0b8227cc50ac72f081a1c441e39044941b285451d85c10446442c5068a358de6549a4fec3c72b95278629b961c8b8308742e049cb85a60df416845c193960f244f08a15218a28f42e08a3a93c328ec4e589e113fa28f4517c73d29de1c7420b90e903de06b417e95b3076a289e19783ce93fb0f248f68a0d1cde553c51a89fd24263534aa645c186360f1c21a882720824be451785e70e6a27842f187490d1e58644fe8d5f259e02d48288829211221bc4128819105e078c3798a0d277a0f344e588bb2812289c2bc85750a82560c2e053bd8e3a06b421383b1076a4ef417182e52ce95a5e81e85350aa64a0ab4ac3bb22215a4e38883c920894a969528772ad230f24862568f8f062012b46c32f07ed529e2f2905929014a6e11f86a705a2181606980db005117f621b929a83a717f430281d304754ea62a885530b9617349d4548da91a020403d8a26a91b523454f536f8cee4dba318c6310076529cb4146ad85161ab2b45c4ff2cf55a2624f866c865b20047ec881106595a1e15c837104895a1631f900ca94f1f842ac94a6ad070d6443a5681852a21d2b3fc2c106453c5e00b800f012538ce7198e291d120d447364e339e2e38cc1a78e469e2f0d641a68f168f6700f43d941db83b6128c04b417f82aa05fab3ec6d9065559ee04f88072cf303c43cf8804acef003c13e8246a6634cc471a84a6aceb06b428496738baa086ab38c4270d864c560859314acdf151cb01c5ad0bf542862d190a0a99f16c48178029010e129a910c0e92c8e533a8fec17323fa48828edc8531fa20784b01408d811a16c42f4844b222e))) (q (ReplayFast.packedGroup 6 0x230e4dc86f113751e1e3788858806700cc9da80330f0e220cabc8f7b03c6230c2d688db276e23241e494bc98af4b5c3e448db8bd623848f7873727aa4fa446d48c38b5a3decb398f87063e49d400a861f004618444618c572a724edc47b4f878792542c8c24f7b919a14a430f86112ce6247cb3a89330d521bc434c8f870bf23deab3ac5570c461844380557980661e1cabc892f2ce6247c260843927864eb430f86230c2224cc75c86a90e061a64471837b07020f2479155798066220c00a861f00461844abc8a0d2ce6267c62b89b2ace716b421c843b0a8258de9e384a498af178c0f184c1017a1a6446c80df0d52315aabcc787110610e43118611275a4f0c75c81630dce1c0c1bd83812af2266446f5579933223fc29483c9280d54e68f787da9f0b0f2484f48c38aa210ec4dd88c311fd26662f18b7b0f9e22e48284033a9321e1c4418439002a009c01996fd13324eb49e1819306f60e041e38f209333526431186110e0226647c288f311f623fc29286f113513e161e48f85136652f68c290a3a2be1f227c2d49d079247ac4cb8945043e283403e909f214620a24d4cf850bf23dda4ccc8e3126624bc1e486f1284e54e246cc7350bd612ccb7840338c3e186436294990f0e220c4cc89a908161adc46c8221297a245c01988e2a97b5a44a5e49a993522524204949d2a66240411088e093331e1c30f86190d8a52641e888830eea55e44cc85251ef23d74200821f11c2152418f85e71e060b0415f9636aaf3087c46cc6b711b214947c185f91ee9236620588d9063e55e2b2bc40b2d4952f647f85e30872240447f840b0e2245dc80594bd11f54ac603f8004a07301fc6cc4c5b8aa210ec2d5913093571ad481c48c38b6244c23c3c55108761e1c4618c5a8f0f26ac3c388d691530c7445449ab843e24e44d593b512e526ae48a822111e2067c1e585a5002a1864308801d08f602043358095037e369c3dd85f71abe41044d58992a16b4eb497493c2a073039c800c4252ce9316e4788993122a1cd421c81e30bc6431c4c593ad2786058c373903916f5230e2d7913090b31d1c82090b48f0f220c4ca86b70e6e479c460917f11862164448900112e622fc30f86190d8a043c2f58015004624540f191ef12f6037c25980bd0bc2316c3c351ef8eea3e8a800c5290b4211a48f749ad884a001c0d69672935710e45bd91a902c605bc373856913150d2e1a59656935307a40f1890493071adcb7549658e6a178c9678b7b0e9200d404e80c720024df23aac7370d6e1d52493c0811afd23e61e291109107249c4d596ff11f25a344c1888312ca0f2421c8b7b16fa1f244d4886f21124f0c49ec6e72d71220e441893d2dfe23e44c183c92e0226b439e92b10bca249c4d58b7d1351220eb7f88f90b4a260c1e489ab124e5a34441570383c241c489e570193565bfc47c89832e0626a4b8288b310de5c02b82d7031352176c3788c46ae0710e49e186e72e065bfc47c892710c61c442d290f6ae075bfc1e588f8ae030f2438892c6adff5bf44d68983043a27f449e56fd8b5e4eda944d2c70de24a2444e56fb8b561592958c1ef25613ae62f28eb8971316ac5c456c7835a4ff2b46c43902c605bc9d689a8ac1317342cb4dcb8de25ba26ddcdbb1b960a546f255a381d21e8c88c4d9d87863672a9fc5a507864232a58d5a303f1489e0cf9226a8eb052407053af854a4e72993c7c525f5490e2cd9608a3df490c8a551c383c6168c22080bd02de22228bbd1c30de247ba738c5a123151e2611386510f11394e6ad825f1ca538ee7388e3aa2c35094369514382da54fa884c4ad0952113c81745038f8a1f2442990890a0615f49d750bba0a642ae82c808e9e1311a429286b7264e479a614c07d0a62425c45188a50cde1f9c6144b9b863e1adc294965322c12e5e395885696ef096476d4b2ba776467c41f857d228529be2d2913d27fe1c9a4ffc737217500ce38883c9215600ca3abc15d16ee2e6c388875714de0f244ff8b2b033e3c2256cc1632c3527fe10f89ff15b21d5c53783c9063601ecb638435172e20a40b791769bf743a40f794ef0e7a43c417b968d08092e4e1e7940696ef1c74211875714de2b646fd94ef28ae2ddc0ae84010792354c595821f2d4e27fc2fc8b93063e14a41918ee69bf71b0c5c986b50eae29bc2d283cb1bf615fc0cf87291656228c10f889102ba27fc18d85290da937ee3618b930d6a1d5c5378dfb1656087c4ff8529226a51d45bf4dfb8eae29bc1e5815d29620c6c5bb83ef0bee17cc6fd9108ad7f174c2764dfb8eae29bc1e5886f22be4b5c9478fb7172d2e3e38c833d07612e260c785688eaf08844ff8b89171e14bc0ae831f15b202f4070821d16561d5c5c996fb17361dd420696bf082a37eab7dc71d08461b0c3b883230bf237525c4c15d043a2cacb7e8b890a823e8c2018b9b2df61f445bb56fb93fe057418f965529de101436183232df62e4ab7ed6fd08f605744ff8531063e0c8c3368ef4adfb087459589ff02ba14dc18f9353172557ee38e95faa0b7416c8b756bfad7e2ddab7cc5292df14c562109314adf714a4773485d81ce43a23abc0e9063e21742be8756adf3103410656f78a421a6439790950d6e28ec45656f59096134ab79c6e721315bc697b92f8a4eb102cabc420d8d6e1414074820c9a9b1a642978d4ca177) (q (ReplayFast.packedGroup 6 0x15442a785550b1a163c0318cc305c64d7c0598cbf2bf60b840148cbd04360ec40218369065e31bc6648559203a32fc62785cb0a9e170c66284f509962f8c613840f16bd4f0623d8092a68f4d1c9d2c26319694d1e1338c3b274a31bc9a38259193e0ee40a58cc305ca08bc2e785cd0a9e163c32c935f05c659fcafd8cbf27520b8431d8cbd043633242ac8bb116724efe2068bcca74b153c2aa819900864e861338c3aa68f0d141aa8cc919864c162a986a2a52f153c2aa8043252d4a9e1459616a54b01042a8855501425602951c54f0aaa4a5e0e68194a4bb31dc0da8c429cc331c40da8c3c9b9f13fc07893870f39370e7758dd3052e3af26dbcdb705320a741478e609b6f36dc6e1828d1b9d36de148829b1b6d490614c829d192d48be3ed8c049a4b132c69247078c821c1a714c4c91a510d4e2e58512869f0d3c1a98e2906aa391a1f4cbfb088230321f3c3e907cd486e0ad8194a42f07bc94b51cf8de253e2468c31711a146462f490769e3714ac78d518f8b3e5af28b5c5a7294d44160a5965aa14f0dd41e744498c6e1122847c29126dd3f8e1588fe2a0f30d449d0505b8cfa41ea018c0710061157e2cf855ea05b18cc8165047884651da7e1d3c100653ed6022963c9f2f0aec9d244bf85924d1a058c0b1097d3e268c880329ee3168484745edab964a8a2dcc5ed0b711a2e2e2868a9e3716748b54f0b8e7a56ca752c3c71f853a762f594a29caf177c8e74e4f8a424c12713c5a12be538962d2922e9b5f1c74ad04b89831e3ed25bbc1f3286129be2ed92a693771c7c82349b3878e57b24d4c5e92b11267e2f294cc889300fc22445078ea2429c28349978bc2265c2de85bb2b2a4bea4cbc5e1017a134c90b884f0b7e22d43a4496f83c2554a4b6c253076925ae020925c92c71cfc9204961809e0ddc121493b806e132408a80c692032a0453f8a7714f611a47c948e98bd2584a472ceb51d1a095c77a48e391ca238c73b825d1ccd239672b8ea504c63a72471c25716ed238612282430c1a003c14448cf9e3639341a48f3291932d54461c6f116a5220e30790788b831b0cb53451f884e1b0c08592312d4e1d6c952436f813603b4567403391ca238c0f080330b82147c4c988ff033e0f241b790bf13650dbe47f85a50872169c9d693c3128e43dc0b183810dce0dbca9b91f5080e230c4dd451f91ca238c2e084390a3e23c4a9f895311064eb49e190f702c60e041c1836f11c62394a9f89530bc60784019841528160fb416c83cb1dae44148a7488391e2372c4c5451f91ca238c2e0888300660814467851f12763c2c6cb83c91191147e31186110e02088c1f794ef0bf223a446d86b50a3e47ac4cb93e3133d233e47288e30bc617040f080330872169c9d693c3128e058c1c086e706f60dbc0fe8d970f9221bc84496b912021064461d05b29dd170644188e511c600cc10286230046184400e8eb90e02088408685c11326262c46b86f101d2389c2fc85291c4517061108eb91186170446f88a10de2233c6cb910b11c1230e07486230c223ae438085af2df24edc3ba88c31c4d256e37386f1171228324a5c72f2b2d24be0b2877c8a0b03a47c985050afa4a2a46dc61f0c22236a471c8e31229243618996c091c72394499890d126a1c44a7088c1078e238a486c8e50066252c4848933040a220c1f785f92a9e23a4a4d890d122e526437985251351238e499886f21124b1c4978eb914de238a4a5c933040a244449a83ef051624cc21c843d0c3e18442f985f90d5623a4276869b2932245c7e6891e92230c3cb6048f38b5e088a474d3b51f0e088a468c0bb025500ce47988e50066220c21c895b11a208842fc88e912220f249da949912da2584a9f8b7d0a4a252c4b590f71e5923ee3888f9691a300cc472888311a2256c10282230aa210ec2d796f9226225ba479c03312b6244447d88f3044214744748f9f12d647ac4b648f3806623cc47dc8e5006608144418023003a043446880e911f63e8ca4c8e2491f7234400a802301be542c6d748f38c3e18449da94991ef215144b686a912c61a647c048e5806623cc44188e51c9e2444474843912b60f2410f88d112da2df44b585a7275a4f0c4a3838106f614a4a0348f391ca393c21c841721d2087c47d88f30b4e4eb49e1894707020dbc1bd83ed12730bbc8b748fb835a1cf438e80070bee4ff2479c6230c221c04441861f0c3223cc362877512760054013819508721adc9098939118e262c47d85c1105e3e12479c015004e065444188ff11be24cc4d9852902de23ca49ccf8912723dc287bd3ad06f64f0a727c21d11c926e642b88c11e11265683b83830ac9251e21c8015004e064ca4d8568928b0f34a05493b932a26e44dd893523d6240249cc5591c9d23964a38939110610e400a8027128a4eb49e18eb903260e04472837b0792501c11193b50a4a24ea4a4c71121ee218a4a2c939078e24e44a2890523d623942d7918f276e252246dd3bf11b6486a106c5290419082e0f0820aaa17244405e8962a97b177cb7b53e982c658528e0c6e702c6470290dc439087a15142f384eea3df01ec90d4f878b6210e421d96369ef71cdc9034f6f82c61b9c4cc4e4b8f9a2dea479c8830c3e186436289bb0d6e393c2fc8e4a91b70364355451f887223dc47988ff11f6147c37884411edd232647d86f111fd) (ReplayFast.packedGroup 6 0xbec689460783a60f4c67882fb19f50d5e3038274864f0c9c196cc8b191a31ac1ba815519360a3c04e83452cfa1e04401937d26da325c64c93d919290c9e192828f013a0d1413b837106f231dc68b81552cfa1e04401937d26da343c68993d91a1509de2c6858f0765074e147809d064e074c13b832d18ea33bc1bf8c3d19f90cb61b8837918ee30f468b427799163234635837504e2326c400881120f1074e193828f013a0d1411a803703a605541ab8c7483a7074c196827686af0a3c04e834518ee31ac1ba8037190618d411d8c710fb90ca6620837118850c9e147809d068a0ca45c3832686530a3c04e864f04c631dc635837f170e320c36c834506ae0ca463682fb18f131c67fb82708c9f193c6408d1318e232d61318c9898e30a3c04e837f1a8230f683c8b878f02200c13849fb994a32cc1bf8c848c9f0274147936d1002193c63e8811068a1de44fd8c828ef3154c2a78fc68c9f0274147936d100220441a28326836b01d43278183013a18fc1148b870516091c0278cb5007210dc1a28c3d199e334463881b506ca156466681550ef205fc81687af00ee1dda65ac5830b1e18fc1458247009e077421f80b50b96153c2e18cb70ab232d41b28cef24ba294405d80c1141a4ae45524cb58b1e163465a83b2996f18fc123804f186a31d463b8365196a09846364cb58b1a163c9a34b8780ea193c21f863f0b1a163c65a8cb7048e013c65c8b870ab230d463a826118da0b841d8836518ed2e1e2c1858f03ba153c2c58a6d197a3104040807b170e28340a884a6997b160c2c781dd0a9e0f2c5364cb98b06163c0ee854f199e31c47308fda996f0b1c15e8cd0996b01d43278cb7196a30f415c8c42996b193c03a8cb7016a170c21f85cb09ea153c2c78583196a077465c8cbd199e336473096ce997b02d42e1843f0b9613d42a782b91a1e5b3c0da8cee996b0df41b58d0f0c6600e40c1809d099619dc66f86d9196a20049be4cb5886e18fc0c18229196932e663882b918ed32de31f822d0b1e160c123804f03ba1e146438c7518e209846368c658cb23192643c0b50b8610fc2e584f50a9e15645368b8d036a132c67c4785816a170c21f85cb09ea153c62593a1186901d6327843f016a18fc0c185cb0a9e170c186828f00ea13d46438c4b09961e141238b8d009e156461a47859896132c05a8183013a0b4c4e58365186a1e1461f4c87816a060c147830d190e0b4c4e5836504d2027467c8c7519ba132c3c24c87816a170c21f85cb09ea153c123804f04d231d49d08cf880eb08b481381830c9e01d46438cef0c9e08b4813818300ea21fc643c37d18ea09a461a4075851e00e421b809d0a9e163c2c181630ab207746378365058e29b403a83c502b901d61148c4119ba33ec03a81552d1e4db2637ccef10ff09a4621464f830608b49cf828b190e31bc813864f10fe131ca438d0690ff027427b88331fee4db4689464f98de321c3198437196e131c9cf828b030602741148cb90cf24db44008c771a0e0dac2508cdf20ca1b64327887e99770be40594cb9845a409c6894cb798de4e7c6438039030602741169027051618cc21b863f045231dc689836b0cf2337c13a86d9100232d67f3887f088a193c9a84c6f990e4e7c14581830b1a163c65a8c7706d631ba65acd0f0ab202741398c9f90663fdc9be4c87a73e0d94163858d0b1e31be1d9863f045a16342c786592752313e17d83b08f0b13dc41987791fee4df467c41838a9e060c6438cbb0f0a330c9cf966326be0b14163837f06e20df41b28cbf189e33146648cb918de5b4c65b4c3b808a596a3c2ccc30306321c65d8cbd19720dc461d8785196a172c2a785c30c7e33046648fdf21164054a458c4f058e32fc27a8c6f198a132c2ac8bbf04be0d4464f8393196d32f661d878504d232d25b8c13728c11e160c18c870f0a2dc2632c2e527512dc60c18c8716e23a6c65d4b7199922dc40c18c87009e091c31f8cc296e3060c6438b711972330c31f968719752dc65b88c6f0b1e160c1dc81dd16e230ec0da8183190e17342e5854f0b1616347ee8cbf0ab2098464f82e305ca4fbc663851b15661adc5554b718306321c3c28183190e4e7c6614785857232ea383c0471fa5060e6618ccb16e20a2c65e8cb90a9e4d7c65f803f0c6e1c1c6328c6f197633046648559141a0d6411d87e110761e1427b902d098211ec04b8f170362060c05e9307189d33061ba930498cb4a5c6654707999651dc2a7935f197e08d465e8cb916e2332ca4d8c6f189e043c01f828b029a052c09b8cc105a20b3463284c70e0e026c66480c71fd213daa4dc54f0aaa0744ab854778282332aa18c47b012d332e66585f92861409e3299026a86330ec2c5858304b6330c64f866d0cb256ba5b8c58b0b062dc4a188c3b04b6330c64f866d0cb20c8c2a395aea8632dc40a58322a74b18f425353a18ab2132c5c6537987a241e2383c3750e0d2dc665e8cb90a9e32ec5b88cc906ea1c125b8ccb5197a32e45b882990536313c662825704ca330c64f8c3b045e1964952902707320c1a5b8c7570c6a32ec65e8cb90a9e1bcc5b8835d06e632dc63786d900764de25b8c6f116e14a763b28774997b32f465d50278aa6154431c929c997b4e9465e82bf204d32f665e93a0a68f0b841d84cbda74a4d1c12c8c9f045e0ee42e785cd0b96))))) (q (q (q (ReplayFast.packedGroup 6 0x44c31b823b0fc23fac063832706cb1a0c89f41b58012060c1c581b518d6095c1788c6c836b00240c182f703690bd612b8c94836b0e2c19682f50012060c2a781b505160d94113825718c232341ea8c890136044c02e82b502aa325c12f8c37192a4d7c648843709962b3a1b2c1b505160e2c19682f50012060c1b282b507460dd41788c851966318c657809b02265a0c3f08feb018e24ec26084cb195632a41eb804704ca30e21ebd1ab195906d61c5832d05ea00240c181b506ca0d141d1835d06ea0bc46598ca1270232121d1c2f1194506d61c58009030606d411880b50b96153c2e1825704be323464a8c3706ea409c9af8c9b2482325c27a93a119210e2e1d183710012060c11886890716342a1d1c009030608c4344838b05ea33da1c5c5530aa2194c31f862886cb0bc4652432798fe132c63d42f5877200240c181b58b1a163c17882f5076901d61fc815c80130c9c0048075036a0e2c119902706ca098c64a438b80ea002419381b506ca0a3c137830d016a0b441c583a3085205721d1c263191d0e2e94e8263193906d619381b5074507de33e87e8836b00241b68327077207dc1378d170716340c0da8d0a8717153c7fe84951a150c9e004832707160f561b2835d19150e2e004832719de0d7c6464327801201d4193838b18ee00dc119828f013a0d1467783631a16409c3ab831d07aa1e547ec9681047618d469e43d5818e1a64687438b851e0c9c01b8009013a0d141b4835d19fa18d411d87dd0fc23fdc7f5815d063e031c9be84c10d5e33e2193c23503ee0024137830d016a0b341ae85f919fd07de00481f706ca0d74193838b04c633d43668cf88717325c3668c92865b00dc01a8c6a864f00240fb835d06ca01d41199027192a098c67b41f783ee341c3668d0e85ff131c71441f7801208cc03a90271a15002603a800918e6337c01a828f013a09bc0fb8c89064e1f847f582ff018604841968ce285ff0a3c01a826f013a07dc64483270fc23fac2a7858b0b060bfc1ea8ce30242031c26084c919ce3f4ca758013008e409c2564327864e0e2a1eac2ff04de027414781f7068a0f541eb864326c10f5e644932f19cd0f566448035051e0274137830d016a130426f82d119ce5a043f08feb02ba0c7c06342ff84de0a3c0fb8c89006a0d14670863704761f8441d82ff19d60dd41c5c26319b90cb62fc8cec85ff153c2ac84f7017a131c5068ce3029a099461f41f786e20dfc66e8ceb03ee33840da8ce483ef07dc1348c3e83ef153c9af8ce480eb002403a81f705fe0d941b88ca104ba337217fc00919be07dc03a835f194a097467741f780ea002417f81f7191a01d400482ff03ee095c65242ff9942095c64441f786ba07dc1968c8a83ef098c12b8ca280eb002403a8c7718e60bfc1b2826318d501d6004828f013a0d1401a838b00ea0d7c1b1835d1a26323468b936d0c6a40d203ac009006a0e2c03a81f707aa0da467e826319350f5667783a384c632320fbc36d06ca345a03ac009006a0e2c117826f0aa615442a781f706ca342c32c863f00ea4ea43148d03247a1a947ee41f7801200d41c5828f013a0d142e6858d07aa4db44008fd907461dcc1eb81f719150f5e131877519390f5665a8cfa87170a3c04e826f19d2337c9b688011fb20c9c66e8263191233941bf8ceb045e196431f8075275233841638fdc864f0d141b88375191207dc67542ff80120a3c04e834518e6320463a936d06be0d8c4008c6b19063f649ba41f78c6a08ea0e9c21907150026147809d068a074c1e98009006e07dc63b8c7905fe0dd4641863504761f747fb936d19020bec12b8c6c85ff07dc004826318e907de0048037051e02741a2815503ee4db49c2880083ef0bfc00481d3064e07dc12b8cb0871704dc11141f787a60e2c12b81f7194d0e2e01b828f068a095c6568ca3194a3304659863504761f747fb908f27b232ba193c2ff02aa002401b81d307a60a3c1a2832719e234041ba91ad1a450c9e17f82fb073233ea17fc263001107de17f8c6280130c9c00481f7065b097464241f7801231ac19383b9064a0e2c0e983d3191e0bec64c81f704d230da0fbc035051e02749b688051fd608bc37383d3191e30cc1ea83d704de02d42e785cb0aa2152c2a7855500c60be40598c610052044c80d8047018e07dc64884c10996130c2638871192622dc0a6874b141a55dc449808b139900260e983d300120cb4327832700120cb41dc81d3064a0d142c6858f06fe313c1e8828f013a32046a081550c0e09d49b888008c0f19dc69d82c708010cb619383b9064a09da004c327051e02741a2936d10022044004825d18da4e0c4fd4009813a0a3c9b688050d6a074c1e98009047e08f419686591a160b1c3648d34865b08b404e826f045202d42e785cb0aa615442a785550c524ea435282c71fa631dc6808d03006a055421b878300ae32ec0144009813a0a3c9b6880510020ee41378fdd04d200249cf8c43188a0dfc0da8c4c80130274114834518fa342c693803502aa0dfc0048d36864f0a3c04e8345064e0cb4303936d10022014408878118ea33bc0aa837f2cfa33f23c0cfeb051e02741378229061a02d41a2854f06e20de463b8d17006a05540048d03247a3f7426082d3018e137c0908d0680131b64408843700121e0a303c1d307a6181c1b8864f9a02) (ReplayFast.packedGroup 6 0x3bc21b2c3d7043e1e040d6842501f61ce439e85c70bee1e144df91eb141a0d94a4288868f0b0f5c0d684250baa086c38e873d07fe1ce418f83c7079e3b5c171945c8f030f5c2ea873d01f60ffc10e8a450792087c4ea851f15ca14a45c946778de22b9a1ebc73d01f60ffc2e886770f021e1455c949d07ae29148aa88251fa2592c073822113aa03a457284230a2e17e491847858f02178c33b80fb0e5a1e146af881b208227ccab487470fba06c483a92cf0f6b055401a87b52cf91f762f190412ad21f74b288b388fbb178c8209569293a594453e47858cee1e123c0c6770e7a03ec3968add165e07843c08785904e455233bc71d0e7a03ec39c872d0b8e101c33b8add165e07843c0889d0f76589c5d285a7110e058c2a5961b14e51e062f18d5f208207f43a381630dce1bc43bf8ba48cef03ec2048ab9078e0c6c2f18435104e4104b2895691671193e37983bf0e4918d637990cf116e22cc3f3886f241518b60d687390e7a52141b246078cb611e22a8c5a7110d03ee51a80fa8a970694a4281cf076113262d5888688574d1478944299e4e1c0c31d8f2087bf462484f43d58bc61cb42e38d5f208207f47db8746846f59bc11140fb81f6209cb4a40fb81f61cf411b83d508521c7420387390b8e3ecc88d8b6907be169c443948514ca16941e783b10636067445543df8e7a1ce42e383de8853101c39c873d0b8e10244508bef08522a341efc5ab110e52141ef442982da586c84488292d290f663ae8f9e87ab08dc39e83ff01f60f641df83d508460f3c78e43df839e352a1eac8a10e7a0f543e88bee87ab16bc1df87390b8e221c0e783d487b30efc1ef83d914ca1ce42e381d92c8e3a921efc4231e390f661df816d2bc636fa1ebc7690eba3d021eacf1d0ebe3ca20ecc1d907a7073c44340fb81f60eee21281ad043a0d9207dc5d50e7a0ffc11b8425035a086c08280fb0e3a1ce47ce948500220eec1da82e3043a023c1e38e371dae501c6bd816d024627321ddc21d079d0e2eacd86ae86cb1c741e783b0846f1c7421187390e7a0d94a2e83b915ee0ffc2ea872d046e278c18c838b158e06b41db8f9d290a00441dd8e2f07a6598477443d38e72398c1ac8ee90d463bba1ddc4230e3a1cb439e83ff15ee1ce4a2e83b913c60c641c58ac7035a0edc7ce80110baa086c07f80e70b822c6c17582dd28ae10d441587a911220eec1e9868f0a521b5a1e9c9e307a61d5c06e8ec687a70b5405a852902550eeeb3094710bf235721c5c205081207a42158825044620640d283d9064a0eda11bcaf707fe03ec563840907160c843ab82371cfa23841ea40fb835a03ec10d438b9d4e3b8c12b825f1cfa3cf4b318d8486cb108c39e8af707fe17541dd8365073e0e4c1c58ac708120f4c1eb831b1dc50f5e19082d90eae08dc73e83d58486080c0258dea87a71cf457b85d508460d941cf839307162b1c0f484090ba2278c18c8ee321820b9417180e928ae2c6c2fc85168717086c17180fb05de278c18c8ee31da60f4c75e43659e3a102456381ad04360b8c07d8ed70632278a194c5552d350c9e34c902125f10bfe17f8d251a610bd61e681dc856b154c2a78700855b132c6814273892e475a0dac6c91a2500260048183064e097412f81b504e60ac41964273836a0c9c12b800903060bd464682b506c906d61938257036a0f5c193825f04ba089c0da8009030602d419482ad18ee33bc6878d131a160d7c1bc86730ca20e8c66f8d171a061b643168559086e21cc41d8272855b0ab41b8939f19ed0d9631c9006865b4d241944327864e0cb465781b50d9232c2196c32d00123f8c0c1432d864e153c642829904c609946518cad18724d7c654832d098e521c655432d868a321463680350c6e08ec3f0883b09ee32cc1ba8ca4864f06d40048183068a153c1938035065a0e2c1ea82ef0cb20d9492083df04c60994214935f099221d436487e118d234ac7f5809b0226132c06344c9868a33e4694835d06ea18dc673937b1a7910a61a28c4118960d741ba8875187e4dfc62643df8cb20d941ebcc990d92325a1b2c2310aa615441b243d586220cb41c58327006a00240c182310aa6154412983d50c5218ac64a834504c608ec67b87dd06ba0dd44068ce5270634da1eac38b0012060c143827f08010e2e19690df0aa6153c7e38d0a865b0c9c0048183046202d42e5854f0b860cb41c583d707aa0bb413e96771fba192427a83df1a1e345c681829d27410f7e2a9858d0b1e0f7c9ca43d78012060c196838b07ae10a46218c4b189a0ab414e8fdd0f0a3112214c3d70012060c196838b064e163c2c1826908520ab41b88fdd19fa077467c8cf3053a321a214c035016a343c68b8cef1a160d7c17783a319be319c681822b02aa026c02c84370ab21ddc419827287af0dfc1bc8c6e87ab15442aa804526d10e8e2e5854f0b8648f47fe849509e50e2e11885530aa21a0c3228628865b1964196826919ee0dc4685432d8cb231243058009030608c42a88555008a018c9c98246864f0d140048183065a06d41938c3504d231d41b88c76864f08c405a85cf0b9a172c2a885550b1a163c2e1804500c600a417782ed050a09f4b3b8773043631e47ee864518fe0c9c27a829d16e62c9c2078b90865b08c42a985510a9e0cb4635829904ca31f461a82ef0cb24d7c62f8c7b0136)) (q (ReplayFast.packedGroup 6 0xa3c765483d907a39ec73582691ac520f641e8d8304c635d241ec2671079322e21d843d0a2600ca19ac33520093226052828884f319e413c4c878dee2c82642c1e1033e5b8cb594c839b86320c642828f1be532167668c83853a0a446e64c81867e0eda63fc52b0882134214acdb70529141e35b850698974b9c83b415f82be07d214acc4b052a0a7c72c42959b720a546e4401f803e004406e4c7d839a010c0c94c7b8b1e16341d84c79a616368263ac3c302da1694a584c73861a048c08b8dac98e313ec3ac92b698df0de499f4c6d8d7e1c6ca764c6b8e721b6c3b94c69865e09441d64c6398c6099c1348e6698c73b6c1328e7693f314bc34c89f88ceb1ccc33a874898c3058c61b4c5fa41a44943674c4f8bc6540a626c73d07ed312e6db8e691d7e0a4c6ec4c498bb61cbc1e487112319311605e87cd10a2480497d4c418bc614bc05e869913f24bea61fc19724360e1a61ecdbb052e0a7c72d4c398e1a15ec8de41898312445a61bc5e324ad30d69e191530efd30ce7d792de9727107c90b4b918c5e00e42224b8781d22d325b9c2bd1fb92c9e3059398959f17a48b2439b8736165a537c63f0ccd27e62de85bf13f2134a4fdc1e32a8d26a637f907e92a71ce439d905f261924ee0f185e32a2a46a2470c34f290a0d2a43ac5a7263521ce9d2866c90e30034908483ba84e46a23eec66d1ed91dc60bc816d152d1da6ad686a889f7003c8f24429a86a520a1ddc1a503b3469c1db40fb8e7a0ffc21483bb0ed2078c2f180fb0e721cec2e685c703b21d6c3af87dd101a254c4a784fb099216ac0b1948503fa1f3c45c91a925f21b9c5d69531034a1dc227dc80d0eba078c2f185d10e5a500c38290511eca346468a88ad0bf2088442f8f53140a13ec2988baf24b22eaa406c5e310071bcc3f0d53b21a11f763ee842907761da407d87390b8e178c868881d116e1f348728b7b152e058c2a847dd83b21d7c3ad842907761da40f185e301f61ce439d873d0b9a171c53a8953129e431c5d885a70aa2058ca4281fd0f9e22e48d492f90dce2eb498d953103521dc631487038f2e0eda0ecc73d07fe10a41dd876901f6171c38185af0bf61dc43ee85410a6e1f842e387390992070c39e85cd0e3a07623f0d40324f51f7639c873d0b8e1f7434c8f6328c649923eec5e32c56207445b8c010f9a56d426447818bc61e023b8c5c70b5e17ec28e822103c6178c5028771175a1e0697d8699017a16d23b8c5c70b5e17ec2a0866d1eb91c0e21483bb0ed2078c2f180fb0e72171c3b88a75218e2ec47cf85a70aa2058c0fe87cf1172414497c86e7175a54c42a287032dda088a3b8c42907761da40f185e301f6171c3b88fa32cde1e0445b87cd21ca07fc54980bd13851e0621483bb0bc603ec39e94192c551dc639e83bb07fe1bcc9338f6883b3469c26481d9290a0eca3b4c3bb0852178c07d87390e7a1cb42e38b9d0de61d1c45b88b30f9a1f9c434886f22362f5c3b48b3f0e7a2e7439c85c70aa2058c10e920b15051da65ce85e32a7e078454190b909911d9e0b6920a885303ec3b383bb0e7a2bb456f87690ebe1bcc2148a490e72171c6a594ff113a410453781d916011da607d8adf07761bcc39e8aed0852292439c85c7290a1324580953b14dd1d9e07d83bb0e7a0ffc2148a4915be1da4379891512261ce439d85cd034a1d9c97286290c763da23b4cadf0de616ac93d476787fe3d72214c0fb08522b7a2a5c6c300f110a60d883bb0e7a0ffc37983c3079e1ce421443fb82e62c021ddc0fb07762c0a1ebc6c316350eee1fd94b7077603ec1eb873d0e72171c3ad875f0a9518b631e863b20ed0eee1dd83d70c5a0fec07d8b5504461cf45ec816d033e078c4c9898f0e7617442e385a50786459c3c0906d181a1ee43dd84070b4e3f446af9457040e43940fc85f901ce178405a8c0309e656b43559085064258421ddc62d07ae03ec39c873d0b8e2f640f185a521ae30342a89485077518b607d8a9887f70fec3b3876907ae03ec39c873d0b8e2a642a5c54b099230340bc862c87f703ec39e8bd903621d9c3ae83d701f61ce42e387dd0b4e3e7c2a887030c1656b41fd87712682115c406477182da1d9c3b885e121ca1f248448c090a1658240ce87808ee31b0c61143fb8b8e1f742d381b10e72154438195ad0c161d743b887670d6a0f5c07d872d09f21f841fd8803180620362d385d10b9a171c7d184f5261e064c00c815724f9200e0f185e11d3a1f1487247e18c1617342e3931b20ee00640ab845124f91c0e2e39329128e1d9c39c8703210a4c6c32d81572c111f7639e83d70362065c0b680fb0c591e164d496a920fa03643f447718eba1dc23c0c3c303751dc628e83d702da06c407d873d1f3e065c316c70507fe500c72343d781f62eca1b2c011012503ee07d836507ae283c10f80fb06ca18b21ebc42301f60d941eb862d96761cf428fc7d1174d0f5e1eb836501f6175428f8bc715d21cf41ff87390b8e14a41dd821d0bee17e4a428a7f110e38fc0b78bca87af1cf41ff80fb06ca2ba42ea851f178e17ac5d381e30e5a0f5c7d18bc10bc212cc97d8d1b257d0f5e07d83650e7a2ba42e3821d14fe0f245d38739177601f48be8bcb0c5a15421b2c3d7043a0f5c2ea821f035a109410d871d0e7a0ffc39c85c706ca1dc431685510e0a3da496c82eb063e) (q (ReplayFast.packedGroup 6 0x2f5c5f7896912ce32d45a3963517d20f6e0cf8c4f02d605942f785e307920c6c21a8825104e20a47e8904110de4744947940901d603b437786e90aea1c4c33a91ae8017002c6068ab1293a0f245b4821f0657283411dd09f105207de4379089226a15fca0440e58b4a01f48a5400b83ee03946078ab316d626d44db800b195903960fb80b701ca08ec506871d0e6a078c2f3832b06e217041ed85eb0a520c7c5c68425035a178c41288271abe41040ff8749016a1a3c27984b10ba2174c42f921904360bac66943db955626944d3800a8657298c49f8943001508ee5a983710475041e2f3898b130e14c42948bf9180e16b423785351f5a40f408081070aaa154c014928301b648cc8b2423b941a1c745a985c1180e14a454b89410b5a08ec1ff870528063d4a11dc71d16a61704603852903c61cd45e68425035a178c1a2807b07960c74002914f107605940b586ef0dd208ec2098d211af23daa11dc7351042207c7ec88110ffe08ec195826d0fe21fcc3fc881920821eac1ed874926de04b24a0ca0d0a522a5c5fc807d2c890dc621281ad0e3a15042fc85f5000e5bb42ea96df2c11039605b8cc31282151410f8a6307923314594832112ca0d1418d8ee1282620ec66480e506e21bbc76a8e311cca0554b3e816b26ed25961ff870525de3d4a4a0c0b711b602dc2a285e7021e178c39a81e3043e298c4a083c92c6a2d942928b59198a2ca406c831b086a209441388191abe41044b290510e920f6c373868f064a13cc88790830ba25512662c5e32c3243ccaa64cc3843e2d4a0fbc1f7181e527455941f7840a07dc3eec10f044507de05b8a0d11b615142f385e3199607dc1dc87d1152e261c0cf85a52b4a058c41d86e70fba108cb1a8c07198a057419087c317f216b407b8cc91986164c0d4839f198e04dc0449393060133261c9835d06be3aaca0982571d011f0e65180810f862122662d6190d360c4481047dd99961f442a285e70fba17dcb1a83b90bc6078c54b8987180e1694ad2852502c62fe441d86e7198a05746668cc30b2606a46644ccd81b20c842928bf9130e0d74198833306be0b5c4978cc90d4e3ec2661c0d908461c7484183b7198646e42e985d509e61a9cb174cc58bc6586434d8311115a22d47e8889123a213fc36841f79996283405b81f70fa2108cb5688db0a8a179c54b8ccd0b5a03dc66285930352333c19080d9198e04dc04483cb005217b479684bb0d7e40a42794ccf88020f2ca034ccd8cda0f2c7964ccb89fa1024a4e942314f913f654b953f176107de50680b711b615142f387dd0bee1f4421196ad2c6a178c0f18a97180e14945fc8cc50b2606a4664815d0802586434d88ad1fa2474427f84fd24e63444686875d0d7e1aec0fb9233259133262928bf90b4a067c1e58cc700e23e6c0df919709fa52e43dc4cc781b20c840a984a7089e4b82662c4232d5a1c741d883b506620ccc12983cb19860574200869b1e4640a47904cc384a6108c06c962116bd1f767d18cc308461f72661c4070812515c5fc86c30a4a301a660c57b244932fe38c83b0997b12bcb738628947b1c4429786990e5e177c51e494b83c2252a65dc0bd0bc212cc8ed96f4997332cc05b4cb7a7764c9a65ac1e103c62d1a659c699132f14bc4cb4cb18ba2174c1f84ca9a082357cb5d4c2783c655b2612c0e908d2149c93845058a5214125dfcbbf16713006897812e97c7141c5554bcd8bc6288486a9552977f2b145318b6b23da2da25c6c31f23052d7e128871d0a124fbcb1782f125352c4e8798a20954b171c2e884ee93e70bdc0a9499d905e23e20f2c1e32aa503ce82081e481a3034425d81f301e658ca28dc51b0065266e6078b6b179a30c41de908c925f1a9413f82d28f6b05ac497471581a245a20f3d5530b7e2882092c3170176374205bc1e716be2c4c10e8aa5180230940928c270792087c506831f086a20a44ce899b00162f8c20f81ef25ae05b45df935b1bf5002e1e4909f1052422443788272082357c2f1873507be1ba483a92cf0e92059405b86910dde50242bf8713001620da339c31f1951079e0f38c008adf4c944dc41e78ade309c0f38aa5184a19cc58941e78ade309c1108a0d063e079c8858bbf146a30922b7d0dd0add19ce339840708122f8ca7786b5079254fc5df832f2a922e3437cc31b0d361bb6aa694250da119ce0f0819f079235622b7caa5043a27f45af41e797c6079c204821d16bd079e0d88431104a209c40c8d5f20822c4c61281e583c627cc2f191a916f64b3c89087b4805f067c206872f2c9a1bb437c83bd104a209c41490451ab23f443eb9041211215bc38a81e503ce58c484a8e13227a19cc02c802f235d32be18c957a824b0494656c21f14190496092969117c5049618c8421035a439c07383c923da10d45df882b2a9e1ea45c6807b01760492463d1e90792444c4634ca980fa4a0421a4ca785ae0b34ad6946a87cf02c41f345b98b4216e261acfff132928ee2f285a724c618b461a44cd8d6e1cbc2ef8699096628ec42588ad09991d5620787549947168c8a64ca18162175a64ec5a728c656b461a4c9b8e5622cca0c4c998bce438264bc0250026408a64ad3ad09c23e7a3b8c04b2cc10fee3b883fb149130f661e8ec31b760a4c73c4c939d123bbc14c8df681c7153c98780e2992316142c38662991f) (ReplayFast.packedGroup 6 0x25a610f8a5892cb07844b281fc92cf35b496f49658f920f14af74957843e2db24aac6fb186d250e3539364928301f42938da0927f12c427748fb835a109438e881906c20eda076c42501d9079e6af904103cd231e2f388818a6e4592410c6430951207e2ee909d1b36463a40dc43522ba46121aec35d076d206638e84252765204620f81ef07ed1ffe2918cba8ff300640d0927c8fe72d6c7d18b608fe31b0c019905e8f6b27d49e589e88ecf0dbc91d46efa1aa1d1234bc5251945193e2a28fa08c6b21a4261855a88670ef48a140f38bc605b431a400b80161bbc10e86970442283418f80f3078e10cc41388291abe410443787b5141a553c59481e716d110ceb20954d1672553c59440f3941a0f1c4fe831f0c9e03cc414886f2c46209c2199495186110ce8208d5f2a9e2e640f38c3081e710ccaa68767081a03ca327c31f29de442c35a86c323062094414958310de2f143278c2a8ecf59049df84328ddf1a5c0058221141a1bbc3b3821d168d1d9e18f92750ece08745b547678e3a108c3b383b9079a427c414886f043a1ed6b2396228ecf069418f85af043a0ed45b4824d078e178c84f88271052357c3fa907527d209aa377ca0d063e06942d781e10fa20f1c4fe8bf10e3a108c5f785e3213e209c4148d5f10de1fd40fe962302c61bcc5d283cd076a0774126807104d51bb60f084092af91ba64138b8c8d2f002c34b821d16a51a5e00585af181a07841108a0d0d2e303c3ba8505180e4d04376469780161a5c11086e914191bb6aa380b68dd353bc88586b50d862ec4a018c0729fe560c44d469797ae30341108a0d13f602dc2f381e10e6a2f340ae85af1316261c0d2871d08460c7434b86e907720f041d883b517620cc4199825316be17443ae9609210a1a9c37681a5076a094c1288a0d17f219b423c85310bf227841718da48dd3108c38e81a50bce30344c589871076500c1e690fb076a0cc4199825316be174484286a70dd21bb62a095fe8dd328345fc866d0a6217e479646979f464d045fc9353180d1a56ab9954c8ceb042c9898fa68ce71ee43dd904d1abe15d6891920689fb042c7dd41e78bc6079a209c41d0a7e1b0c9ee859124b50cae2b385871f4103ceaa78b988017002c195874f0eea1c440798ab12d220f245f790dd16d243a410f8e6f01ce2834615831f185214a435b8c1d2ca63e8c3d19119016d03ce005832b0e9e1dd4397871101e6104c4fe8a6321d2087c0738a0d1a9a02dc7d18e6f17c62a7a209c0f30e5e1c443a783c911f6104c10f8a0d1a9a0c7c61480b7118e3e8c35b8e6f182d104e5df954f06362ca4589843481e7104c545840b27aa22fc6af881b01e5104e39787112d220f2447d8b47043e28346a68c29016e3e8c5ef432b8e9e1dd454b8c0d23da1c443978bb106562f5c2d2954f02ba0f2cac78a2086571c444408b53043e28344fd80b71f462fe4083c3cb185103ae29889b922fe0392005c00b020e03ac506832b0eea2acc61883c9063e10d44138d5f188202dc7d18413183d0cae1f784190e7a283418f832b156210445b481ef21d237ec9ad85f9032e2f2c0b696b72b9a38c2195ca0d08220caa209c5310ce50cae18f94ef0d6a1b0c1958a6309fa29f455590e90e0a4b4429482eb1df10caea77871d08320f2484f882910de422419584130a6b06b487482fd079e0ed2209cb3925de1d9a195d4ef0d6a106429a80edaa9e37ea075c107001603ac5598c31136a26dc2d283c9043e2dac4cd81e12a9e2e64aa683db104e20a46168ca910de422407e80b711763eb460f40d781ae404a075c21f29de1ad41958ab116d216940cf86c3185603ac5e5831b115503ae1e489b1135e553c3ab831b2a9a2094414882b25ae3f44437889102ca05ac8e894090da203ac07687130e1e1a5434b91ae865715d419580b729de1ad436186750826544453e441383c254fc20946758d3213f418d83c9299116d634d86d08aeb53bc35a821f14c60f2429a8b3925de549a29ad54f0df22ca2195d4ef0d6a0cac27e8a7d25a2549a27ed54f14da0c6c34d83c70dd90caeb1a81e10a8a179ca9f832b08272f144aa895707b50cae0cf83c929de1aec0f085e308320cbcaa7831b086a209441388291fa2357c84491d103fe20dc07380b500e2054c16f8c4d0ba65672083c00b181a303c1958a0d1972283438e841908222d4c0d6837103de37ec9ad8107032e1c145d8940307f63932208c20504450cae6078c0d0656303405b869929de178c8a086c316a6301c0f084fd0a42553c0ae80c10b6a55b2195ca97198613f40f08c0f29de1ad42f18989130a0f44b1a954f180e057434d831107961b44445888d111e3f446af92d725fa47440ff8411013603b43da88208017002c1958a8b17ae2fbc5f886990826265c5064413843e1c7434c83c90bc232d45a3819f1ab2101c8888825104e20a47e88d5f208232a484491d103fe1d245ba883701ce02d4396832100e21db42fc81528657002c19581e30bc2104c50680bd03fe357c41389fb1f0a2ac2209c00b0656087c2098ab1293a2da2209d2f9117220bc47c87d114c50cae0f18c0d25f222b445b88b31fa21f343f3886f25f628346618a9703c64bec50687350b4a067c1039597259e039c0ae80b506420f2c45d81bf17f201c42a38152801702dc0058a8b17ae2fc41e4832b043e)))) (q (q (ReplayFast.packedGroup 6 0xc7c2d393411f463e7c28e85e5079210d441288271052079c39590e92a9e039c5c292371715237618f85a70eea4d047d18f9f0a3a237446f885d1201237e18f85e30bca169c1df86f32c820f7c414872f0e562a8a46ec5e50b4e0f240798435104a20a4826872b1772484c5de43e781620f9c111894911ba237c5f789cd137f3364507494981620f9c1118e6f01621dd47cf83e7044626fc2d385e503de2d1c28e8a37079216940798a0b14022524373877f1563058c6694a01a45e1a645588f6307f2280251bc9c7139213344e74a0b941628242668a10937f1dd42d38fa3268226fc4e68a37147e28a41e48c40937f1dd47d185a7268226fc3ba85a726822716019841714be2fba4dfcc4f137e273c4e283bf1ce1313e1e480f3141628445038c41956626e21f3c7751f3e17942d3864f2cde14fc0a8813d07cd307634c8c4087cf1dd42f285a70a9e21ec31686650cb2194c18283e7061110a68d290b481ff17942d3854f04f6544c60e8429236e187439f8c70816302c411180ed0162088c2f2854f01fe140e0f7873d21d202b4a7740ff8446107c39e81ef2d3a17942d380fe816302c42814b979abe4104a0b87490dce5a7c8914ab38bca169c53cc5250e5502c653c841914be1cf4197871d2ac6104c8238b75006602c437f81f326b129e620c8a5f0e7a0cbc38e956311b6330caa24a5fad5a265cade450394be32a40f08a790a062a9c53f83bf0bc253bc35a85e50b4e4ca44a38413155a2e5c55080f7156607f40b1855120d20cf4809824e956714843e588912b85140ea7786bb08260f241f785f914f207842f285a72652251c39e854f19b22f1c5e08cb50a4212cc2f0869502c631c463e85030eae4c3c65c4a79989e53bc35a85a7082628d453c8ab314f5333e37983bf198d313e0f083c9033e313c0b18cb58bca154419e877f28c61c7420c94ef0b4e4ca44a3873d049e411c809906914760f3c1d68f2127de0bc460e84049953297c65485a70bca4ca44a38cb502c631f466e8ccf14fd33762a2819f2c361ee43dd8fd11abe474407385a50792447c0fc830d226d31f627d85e50b4e416463e875913ce0cec7854ca983c2178c2d389470bca4ca465a816303fa1f244378ca919930f1caba4cb58e7a03e43bf926101a232d252fc21f1992297c5328b3b19b305b4669c3c92bc623e2281c0e7015a140c8834b978a4217942d38b972495297e10f8cd314ae544452f4cd3a9de1ad40798b350b4e104c59b8ab38a420c6c5594cc98bca169c9948cc91676333e6548ccd8dce549a665d11720fa357c82091c081e70f2437980f302da16fc61b8c4f113a4822664c5a70bca4ca44a3873d01f231b40688ca9078e1b9c65a8163198f30dc662c89d0e490da637f8451278502c62f2854f0bae02c41fb83f306cf0d9c1b4877e99871bfca984cbb86d61dfa1eac0e90bc6078484f8825104e47dc91d8d5f07aa0f7c3738b58995b4134b27499786e632ea127c73d083a313412783f091f7169c64a8421035a153c38e85c12d8e57444cb90f70896469c1db88fb06c61dfa64ac19111d1007e9878c95003e064a082c5e50b4e153ca98931d17e103fe874810501fe39bc01981ef084206b438e873d29de31b478595cd1bf632b417b833b067a250c60e8192997b069438e84230eda469c1da83cd01f510ce03e843299770dd43bf4cb98642054a65ac71d0bca169c2a88cad0dbe411a656c54f222e23a423c947c99531c74a98896316e91d567ca87548b831c742e04befa1d2041407f81ef084206b42f2854f065e4d6437e86ff17dd20b605e852f0bc2427c413882d1abe32a2442c5e303c210346cb872f0dce1dfc0b188849953311490e81f89947357c82081fd27fe1d12620c5e301821354ab64c338fa62154b074c31993211dc80940f98a8a17942a784b7193203e40f887152b16404a559c6990bc61b4c559888c985726a431445779fa227842bb903e983f1c7cafa4c1da61e4cac1684953887610f428d476f92a61dba60bc2eb1df530062f293ad03ba4164246809297e3258c20a8bef93762fa62578f910c512f8e2fc8f4c97bf4fec0a94bcba4d6404c64c4bc9aa6628325e2c32f281610541178cbc9787067c1de8d5886b7058c1ad4bbf831a23a2140d01300520a046264ba98d9e471c44685bb210d2e9621191712d5a1fc2538c3f914e12e669e98b758fe253b25b4c54f21752d9661b87ba8b7b420c3f843d58a9e16f425883d50bad15a6229856893f302f44fc954696b317240ef95d2968f153cad690089567357c426904115652ce6413842e9567505c373869915661d22594c51500652c4e8d28d94956745b4891843f1f792ac61878ca92bb12aae2288568953f445c7b7907c860308bc1188300951717a483e931b0a223e3a53ecffb0d55259e2ee896694db00cc9704a638e1a58a24f0c5eb24a126de373900a8317062c11e8384936302f44d849b58b9e086a4d8cc3303f126be1f8824f07ed269e9f88ee4934b196c7dc41e5980207924cdc31f167a2ea40f084090dda54cc05e8bc90a6e2f0a3d1c52911a21adcb2987a2932f10841d883b5066209445194753881a1d4a242c467090926264a184f109e611348fd49878a5e166c03f8441268645442444985aade538a385c5370e15224e2ee88932376157a4aac17912a9106e0f7841b25a9) (q (ReplayFast.packedGroup 6 0x196c3f943d5947e27f44fa43bb8b422162079c24f0eea3e7c28e80b1043a08842f285a7034a03cc84c818f079a1b9c9d681dd087e01c424b916b26820eec1ea83de838303a492981c08dd3168492984890faa19bc6b388a30e450f7e2f290990dce063c9d6843f079a06942d381dd00e20eec1e385e30dd10eee2f183bb110a28ac51c85a124a6452c459883f23521d1c3a28a1924761a6caa78b2c877727dc4f789f124a626e2079c5e3049e1dd47cf851d0162087411085a7077627e407988850fb64d047d183d5878e22142f285a70cb60f5460d40f38bc602c4110821d049e1dd41dd89f9063e3e7c28e83df1f4603cc42883bf133649d45974851a13e196c413965116810f7e2f1922f166a1cbc1df86f307bd1ba632d83df0e5e2d72079c0b104420874127877507763e7c28e841501e6058c1e3909f0cb6209c59986f3186d196e2f285a72a3d03ce2f18221043a0eec4fc81a50bca169c3bf84c90dce1c6436f80f307624d041dc922f0e5e0f7a1ddc5e50776221451a8a108777178c4f489f7077e1bcc8c58c470b4222b44f7904d29c6484c4f8424f816208842f285a70a9e1c7489888fb10a21f440588221043a196c12786e901f6169c2f28b3b077e20b41dd8b6090a302c4110821d0cb6093c37480fb0bca169c5d383bf105a0eec5f246e9942e27d45078409077e5404a6f88f52b9220a437385e10afe21bc9e18a31212e112c514465b81621ba432d82210bca169c2a7871d2262214447dc18f079a4eb491f8b8920b2414c0494851aca2209c5c680fb2ca2227411083bb10a2058c5bd8ccf0f9e282447bc8b925f12146664877e8cb702c432d818f0442169c2a7871d22620f340d2923f20a6300232dc6e90bc602c411088510cb627e451a8ba091cf029c27747f997c63d7232dc0b10dd203ec1ddc54f0b4e44c438e842322e21db432d86c30bf20eec88b844b20fa073481543bb834a169c2a791a707761fe4a478fe52d41214651a8a028dd3093c058457798da10745ba86290b2a0a1c0ee837506c60fb21e9c5a10a4a4f6a127c3ef0bf2069420c871d2ba253bc10e82212caa3ae42f285a70d8603ccaea947b2026093c19e888716ea0734316959281e706942f285a70a9e0eec8d3833d07a60ed2058c0f30eea02c40d38577156a571454645779f3e178c37481e30e6a593cb28904d10824f544288aa913f2273c10f853f14ce15dc55748518b4e193c7d19341139e2a8c88a8aae8dd3178c7cf851d0b4e2a3c442896913820c7c4fc8a872682240454440f381e617942d381a70dd2214455383c710592146079810f0446069c37488fb0bca169c53f83bf105a2a9c53f80fb0b4e1c7421281ad24323efc6668a8a8dd302c40d380f30bc627e442888e7150e594437448e7821e23ec1114851863e2144b2888271366427a428ca73077e1bcca949640908b445c83e8163127903ce07980b1034e211410f89c7139a27042f0869925f222dc3e6885116f6058c2e093ad139210fc90748458162069c42288e691eb5404a6f88270dce357caee877e908b069c07988452ca223d2422c0b1150e211447ac8272275211634c85e3172d0f6ead692f4834f0f2447c8845105103ce05885a70a9e069c10f80f3139a270454f85c10e3a23ec0d691a7079e2062079c1a7043e03cc47d89be81e702c40d3821f11f603cc2f285a714062a7c2b18a06834f02c40d383db11cf299446fc7d115190f6e058857507b652745ad8ab1222d0f6e5f08b49222e41f40b186e72c361e349dc41e78b4e158a0d3c22311b602c40d383db03ce088c46f8a9f0fa2297246fc5450bca169c54288e7089641f407b8189205612ec9aa41e7844658d41e381e711be59442048b3891bf2a2455988292221079e52c8a611566079a422c86f10734b5c9ff872487b7330c11184230aea0f6c88b844b20fa43dc37e87fd2d5a0eb4a16954487b758d441c81e1293a2f744ae895f07b520e65a09651104e23e22bac5a710890f9e829809483cf22cc3e495c6834f26cc0f388390aea178c2a29635034e14941f34839a22e2a7c0b18ccf14e515d65428a5d107229da1f3ca6114f62a2420490f483cf03cc2ba83e707921514b1a81a70a4a079a2bac0f3222e41f454f81630dce2cbc5b2961a87cf2e7ca4e8b3283cf2e8ca4e8b36834f0ffc1e78f1e81630f9c08782230162069c0f387750aea237c47e88ff17dd237e2d385e5079220b44d189a117dd15d62f285a70aea2a9c53f88dd877e20b22bac3c908660f243888c290bca169c416909f18262f04412882729c605b48268d5f0aea308a219c5e50b4e20b491741a783ce1dd47cf851d0bc60c7c4fc87db0e5e069c21988f711ea2fba219c711079210d4414886f2811069e2f181ef0bca169c2a78947265258b484f83df10521b9c379872b27864c7443a8bb708a2069c5f841e78b4e1dd49a089c503ce169c3ba93411f463e7c28e85e5086629fc5568ab515420efc455c72b137110ce2f285a726520c7c0f38775268200cc7d181ef07921694219871118522eec60c816d11564cdc33996b9033a1b9c0824433863e2f3c2198c2083cf1dd446e88df03cd240635b91272425079e66185a7268200cc7d181ef0bca153c20b832f14be079c1dc8b830e3e1c645f441e7863e3e7c28e85e50b4e10d4413882903ce1cacaa78a6a91bf) (ReplayFast.packedGroup 6 0x30243398c02942f1c6419e8b82942302c45da8c11141f1bcc0b68c37113a1eec9054a0b9f8253fa504c5a10a621c4428389b908d2268c8bf8117090d281e29780bd1bdd280e18e910c901b16ac0d284c920fe1c6436f83b080db280c03680b116622d544068b3e80db02c403688fd843a2a62036c21d0842087c0588a83138602c453a88fd116e21a488d8a970b4e17942a787cd03c623b447881ad16f64bec0b18a930efe154454f88e90e321b7c7df81eb00d9280e0588a0316622d544e68b56940702c410e8e6f153229d454d8a950de6218c456904d2425280637989f78bc642c24fac699152527c602684ec93df279ca21435d835a109438e835c93d31b9c37890990015273e35a8508939b178c39786f32a76433a4e0c0e10bd24cd24ddc62d0ccd259639d85c718b616ac0c78c2a92af14c439548fd8bc6434246fc52f1bc50a8e060869d05451ed62ee85e1016d1a567d9843f11fd105e29289a281630f1c058800b0b3a105c388831b220610d220bc7b50442105c4e088df0d2a1f4450b48df8f6a088420b89c10f6a08744fa47b58d2a27044dd85dd0f6a07844f888de8f6b27044dd89ef043e270420b89bb13d2273234ac6950442105c4e0869511fa1ed48858a0e91fb088451f469592ae07844dd85dd13e22594a7786b5139e104c38e895703c227044dd85dd0f6a23f453f8aad2a9e0c6c3ab83c70d2a553428f8aa7104e20ac3738d5f11222e640ff95c30da202d4292868f221e2a824b2c957138226ec2ee859d156a05bc4b249f182de41c42ce816f2a31273e4ab89c1082e26ec2ce87b5139a283c0b783c9227a4224414954f2a9a1d5a4abc9571382105c4dd87b5139e087c4f7ca6513d305bc66949cf941e03b44fa49579382105c4ab8a3e9393149436b49c193762286378851e8ddb21bc921451f863621ea20bc31f1142105c4dd89c10a3e1bb24dfc2e31dc1147e3da85dd0a3e108c38e81e1137e16bc0d283cd076a09341e3909f104e20a46af87f5139e07f24dfc7d113911bb64e088a1082e07844dd85dd17e626fc20486ed156a4f4405e85af01d21f6c6178775268127064508417138253bc36186b5040a043c3da9655178e271e294958322b1270620b88a103c226ec2ee87b5179e553c3ab83c72a1a554a40dc69b0dde221220bc31f1376105c45089c10b5e271c40d8b490f6a2cec2ee81a50e3a108c1e683b5078e093421a88271052357c3fa9075139f09ac0b18071049d27064e3881b1382299240dc31f043a17744e481e3139e0f2440d49cf8b822ab429483c7086a209c4158d5f112207fc97d95c30dae02d455386b50d1e179c1b89003243127264df8a8c86bb0d7440c49c7863e271c3da8b3b137e442c53249c7863e08743da80ed137e29fa4e2c70507fe3da2450c9bb0de20c7c43dc3c72d891cb67bc91e31ef9105e20b872d043a2db2396c417137617743da86f10eea087459e89f90fb63e8c43d872d169521ee087954f0cda0c8c43d4727a25a1c9a20bc9bb11421dd420b8ab513830c7c4df44178bba1ed437891eb150227e43ed8fa31546105c547872d878e20ea20bc1ad23d61bc42ee841703de0cbc3968827113a427c5319242937f0f2421a915f10511cb66af90410e8e16fc396955314e20fc2450ca6723d62db23dac0b10f6a228400547b58162002c2ce89bf068a270410e82210f6927061a280b10e0a002c1df86f702f2065c1e78e3c937f0efc058800b213e548488d49bb8162002a4d7c71d1849268e35b86d51116214c8268f089343174c92c499ba45a4eb2141c28307e519ce38884b30d6e148433981bb0afa468491495cf10a925be29196ae8d17174c345496b99164c5a4b4c52323b5204639e881092bf132c5c8495d826225aa4a4c641056924f61b6945092030af4b6848ff8bba463a47dc5ab177d06ce2d081b289ab177c26a48f5ab7a47ca46ec5311ee11a2e2e5868a8a4f149c91348858bc625ba43ac5e50b4e0b5c16780a5297d21461df83c914ad1c0e2f295d5082a3ae426487030e3251ec809482d8bca426437e86ff031e169c2a781a5079a0cbc52f824f22de0f5482c806320251fce36f84c88ea70cbc20a8c6913762f1452f90128e0717949d6877f0992114492f86df135d1ba605394be8cb716944379089253e4ffc0cd4571a22e0e0483e443399860f7e0f785e50b4e153c19781ad082e297c1ea81018e7e561a036c1ad076e01b48d38029020207b20ecc5e5275a1dfc0ec845724c2519417a43d597d21c7c38142f583e612ec84941058bca21d40f881a9020907662f285a70a9e1dfc2a888e90e321b7c4f381d8849f069417a41c198c22272079c42321f502c6079824f0eea3e7c28e80b1043a08842f285a7034a0f5418f83df03c210cc84c818f079a1b9c9d681dd087e01c424b916b26820704b7c927518322fac19786e8838330840e08c2e886702c410e824f0eea03cc11083d507be3e7c2f285a70ae21504a7184332df22f1c46e8c2288672f3c1df84328ae302c410e824f0eea03cc11083d507be3e7c28e81e1063e196c2068753086208240b188290ae24eb43bf886f087e1b9c94f9253077e2eea32dcbcf18420efc32d43df834a3e7c28e85e50b4e2db41ef9099031e0f3437393ad03ba10fc24b916b16b64d0492989b916cd0f7e7cf851d0bca169c59d83bf105a))) (q (ReplayFast.packedGroup 6 0x276461589c298fb270c638c563143531a605d816f0401318605884111481313e3788a009883002c5804c2f8bb64b123dec0b113ca278c61789bc867316941e4819f0f79058619c8160984702c46114c2f98922832615c6f11125308e4f289e32d82274260ccc191c1530862ed86f10b3a43e260dc5db0f0f16743c3427980b209e260cc1111b81304e145959097632ec47a64c01873e5b725f8cd491ad60a4c6ad4bef9d960a4c7414beb97de2fac5f84bf3808a0922594c28f1bdd10f621d843d16512fbe5f78daa97e3384408a8ee697df374c08d8dee97d704840898e1a85333234668829918a12d8e5b18cd097d336c46f685591bed2f962c781dc97433a0c6f882931d952d0e5d08b431d312e7e250914496972d2c7744b3d967a2e7c6b74017801a005c06e4be382824c1a5eec44b1f9d2f5e05282af25792e7e5cf8ee68397076c0e592e4979f0a2c06e4bc78b925afa5d0cb431742398a5e2c5c720050fee1fd8a749783172492742979ad6363414b8d48977f4974677451b8c4610f43f8851a977b050c020943686ab0d547a94bbb97765b847504bbb9776096c6ed8e729777356c12c8d7a977312dc7874bb79d5a3c8412c8e8297633d1423f8d8a974f3a0c6c5825b1d592e8e7a78e81053e37ba5d0c25b1add2e7e08c8e1083af075c0e38596972f2bec57e8b01294a2bfa5c8c35f0dc92e367ff8acf1ff92e2e2f4862c970b2a145814b838356086a59ecb3d1b12046c6a84b6d808a4e9a5b3c9e7076503362658a9281931c2c2c293408007032400180cc96cb277418c8afc96c700246284b61a47a12547cf4b5d9a2e340c2ac8c7696b70a6c7ab4b4b9d0609946c54b439ca6099412b8d64968311ec2a4451b8876146a230c47b08c12cf609181171c352cee020814303952ce602c811901e12cde145905a966b11ec83242478516091a599c49d0cd92cbe2508ab0965b018c55a4b138c7e404255ac041028a4e3a559c645057a4e72558c6531f95208635496ab10412abe2cf96ee805f00bc62390f32c992ab60209460955346545824aa7aaf62c72551c9c300fe2a42550caf922022bba547ca4115765a445644a8da82a2bb42078b04951727640748afe95130c7c543c52f064d2a163788b0095031bc4a13499d933a22e253fc6f115e929ee97c92c320d529de578949d149927ae20589ea94e7177c84a4a71969e1a645aa4a6ba7362d8a533ca65182129869178a611686102c5a74a65881e10345ec4a63a712201a530c40d081e2f4a1bfc37f0eae1a7458a437f8d364a121bec37f06fa15aa52fc60f0c3a1aaa3c3c7110e5e1e1a52ec0b10bc2178c601494b8162303405b894b16a5296618b89a294af46c427884ed0b964ce2100c5dd219621ac43287cf116608042df92c4947f1bc454b4a1997ae1bc45ec475981622d5449d8b3e89f702c44f680bd169d07660c9875928e501b61458322803f295c3ba8a0b03b206c403680b1003e13ec0cb8a19176113ee1458429147d007e0d8828b0162281427d80bb1c9237e40b780e11762179c00f4a5780da07640d88a0b0eea05b47248197051610a427d8a3f8b4e17947cf864f029205443c044fb8516065c2148e8b1f3e14742d384fb016247fc6fc80bb10c60a7c5128a231f464d042f18a1b143e1adc2348ba8947313c427785d314f928dead68a7c942303046f24a0ba06e01b2121d33f1626090a3c0c28b0f011ac630786b092db1c7c4b6401f8b4e007a500d6b1110927366f989c58d361a746014863816202ec0608a1c8fe73a1c6fa82931d9d1e0693492eb037756b47fa41058d423812036c06d01ff02c40ae406d80da07643c080b101fe2ecc08291670015041607f816d033e06c40f080b11326263c1e190ef0e2206ec86c8bd90f761b9c6af810503fa178460140ff833e06c40f08205016254fc86394b5176217942d3822306421dd47cf82370c9e14fc0a48c9d01fd1e0650881d88e0716ac3f9907e8dd3153c37441d980da02c40ec8a7501622ecc0f08221140a1c0caa38bac8e072ecc5da8221140a16bc3ba93410a0a2eba264c9f917a507665058775139a07640588221144607849818c0d0bca1c442648c0324da4bec60487c929c621bc7138bfa899316bc9a08fa318122fec18e841683b302c40ec84c928062712264c1e1016217947cf82210a3a28c450987030f022f4a0ecc5e303b2002c0bc90b683b3078405885e50442076451b84c9143507660f081d90bca28dc2648a3883b316bc0f093411f463ae42f280b11402218c51b8407039e25c40ec49cd8162273454c470383c202c438886f310c628dc7f881cf222e2f42264c5e510c6073c26486250e0528e60588bf50de65ac497d4a3790c616841dc918a87bb0f741f083b090c7178c50086f3080e218c40688b702c6413a505c0b115361dd42d780b11822178c3798221144a27e460293411f46302c5058bfc94634eecb2748818bce0b0415f8880945701ec0408a1a945330a42bf94ba850712bc1414a1982de3922339c53b08de26149988e00899b1484266406d80da19cc0588b3116aa47b45ab4673816219cc005940302de157c4358fb30f1a2274449920b176519ce0588a110ce62ecc2f187751f3e087c50289f9175a14dc7d18baf01d62eaa339c16d142202c438883c323da1dd47cf821f144630a45fd853b1f46) (q (ReplayFast.packedGroup 6 0x1be60588a35157116d61e3822111f226741fc80b129de1ad42da86f9148516d635a83f9016216940cf831b086a447c41581631122147c37386f10efe16d456b499d844202c466948f9816223e41fc8ab7062a1a6caa894c891f302c41108a4101622aec41cc8f90162209c414904110de55ac41c8ac48da7322c60a80ad0eea02c44ce86d3077e0f241108a448da702b43ba8c151916267436980b11a491b4e1ff94ef0d6a104c18d8699016210d4413882b20822244a0c86d30a422b924cec99d078e0fe4058837f29de1ad418d94c8933b0884058899d19a7334c686c7d1148d334e058949d0a3e334c37386f102c61dfc57a499d844202c468a899d1481322e10f8c15815a1dd46868c8b1a5202c41118d27078e1c741ff8419034a5744a7786b50b5e4edc18f80fb016210d4412882910de228460a8d369a771504a9e4d3795ce2ae42a788fb1f7e560c6188ae49a53322c1ff8775083e087438e853529dd322e645877518c31c743f28c6099171dd40768d0d0eea2d7e200835d0e3a10940d68cff08b60bf438e81ad084a0d7467f845b0eba34a41178371087a2d7a22dc22f06e2322c22d4d358e3a0d740d6842519fe34ae22d875d16be34a68fc833306ea0ec25afc425035a0bf47c78b5e88b706b41b885e7243240042fb85cd0ba2175439c873b00d21e5c8dc89430c522f14276845b272134360568d0d0cef0ffc3ba80b129de1ad433b8d27ad9a549c4ea4677816219dc692ca3515c519de18f867729b52146058841110a22b04691d09f104e19de82080b10a5e5064a0b8c870ced3436056877515131c745448d2318c331842d78d0c9a472a243f24d21863602c44e88ac1150e2aea68acac125f22aea544c0b1043a03b41ae824d1a2a29344de8a89148d345647c8a7f8162209c8208d1513ae2bc42979417190e29fa68ac8290fea209c82080b125f24a844ee4d118e3a34360d2824f084633fe1b9939684131a6c18a95e119fe0822680c6b7149d33fe2db94aa99f702c418a831f13a532868208c87194133e605894bd043a39bc52743bd8162087452640d781622c5c57189dd077a427c41290e91cde039c06b8b10994302c4539941715d61bec590442f816210bc21a840d063e2792643c6992a2d30e629583269787507cab549eb881a27aa550c4bb02190f961f28ca0951f07a4a994a79881a29e2539c69914e529e601785b7178521ce43785310e56321c392486d8a5246ca3f5c0b1195e278a056c0b1015a1dd43f5821d158e08844f1910b063e02c457483bf086a2094a7786b52b060f5a3f5c0b115ee08743e88ac68477087c4f140d78a5259a2056c0ad0476035a2b7caf915de2bcc388856e854f02c491790c515e108ee1e480b1043e08ea06bc0b114a502b63ba80b114a60f245638d5315ee035c58a87eb0eae0fe45749073163e169c2f294ef083217e411180ad0dce02c4a938ae8815b153c1fc873d263a4c6c0f88c4d015a0a9c15981528fd702c41e48d5315ee0c5421a882b1122554434e83150da10e6e1ce839a8d4702c452a8a4b149e0c5420b43d58162279486289d682e702c45478d531541035e0588a5302e60f5406b857b843e2b1a06bc54507921694058893312621dd42f3819f1aa62bdc2fb873d07f21d5c18a8435223e2094414816310de422406b857101f22c3453c8b1a81af02c458f854d01ae22ec58640d781620f246a98af7033e17bc2d2857b10da1c3419780b1126624c4068904701ae147c8dc8f0b0dce44242c9887317310f560588a53079208ee11d89e282e702c452983c90eea179c07d83ff15d21a8c10f81ef13c60c7c21a882910de42240b98b1f0a9e326458d85290b4e02c452983c9086a209442981ef083e03ec0d690e907aa039c61c41738dee05ca351c3ff0eea02c452985e7158e088c2a285f70fd61a8c2b18b0c8d4724cc498907d0896023425484a70d46164c19e8f0a8fd702c45298ae90792169458f86f70fd65bba2bdc57b281105ce0b996b88cb72c0c5ec81e303fe1f241e5865a99c71c4400f8adf1492338c57e4cf7831e093a679c163049d33c62d28cf10e5e1bc461788b310de0f2c94f4cf196062d54676c1e10bba05bc0cf81fd0f920f2c9664ceb95362a6452485e30f0e3102207c40f142533a6397871121d6426a673c0b114a2595c5234ce5816229046248ac499c71bcc71285df25b5285e2ef80b692c702c44b1824f02c6063c86d890d958a243456b49638162308c18789d2910f02c44e889d5081a508a3ebc0b1158e2ba420683bf085e2094a0695db0fad1a7e50b86a287ab02c4574893312620f242d284350e4e20a437386f72112258c58f85510a9e4c749e1816307aa11440db807d161905c61e4925510524224437882720823ecc2d286f10bb642bc9638c2f24121d14a17855b02e21c4c387873321421a7c2fe473f833e10d488f882502c63f4444382070e7e0cf40ef83f6942b02c45298a55142a2902670c0b11222332466c8ac915b6067c66e8b21061e0f242d28435223e20a40b1886f2aea1dfa66ec30f07921bc4b624cd98792169405887110e5e3124b49840d156e2b141878563086a1c9c55f88270dce410483e92f1158133261e480b11646332456349118162294c52a8a411222290a667c11b02423512666c11f1b5133260cf94c6996b2bf48e78afa9953) (ReplayFast.packedGroup 6 0x2a4c005854f19322a542948f3324c2331c0b193ad17ba3cb2140c5e313f22eb453a8c2b11f2002c6a28bab199622720fcc12514160ffc07d80ad0b5e08741408bb31326263c5118b5503c24c0c00585e50bf20afc47d837303f251949308163275a077422b8576857f288c37488df180507e62f281e10b5e0afc3e4885703fa07e42d980b506e611646aa811f1c71116647d898f1326061c2b084ef097612dca678c0917f614a493b43738a9e16bc3bf907d2a62070c5fd94970a623cb215fc5e510de255c62b8bfa850302b40928a0b07fe16bc20285f90be6116416082b90502281446b88d3103a002c15f81630efe4eb438181dd1c76519493086470346068434c837314390afe3798cc6850310141ff82bf1a523ae415c85e3141608742d789f91a4a058c3bf93ad0e060774a50946524c2191c0d181a106e62eb471585310a522fd45ff95d505020b9c7d54d45975a315c5d54d29a8061c146c08f33023e379a22cc5af08b2281446b88d30de620740058d2902c61dfc9d681dd28ca498432381a303420dcc50e8d3da84e5062694c6f3186e23de44e94fe88b323dc75c85e3043a16bc4fc8d2502c61dfc9d6870303ba1b9ca50946524c2191c0ce81a303420dcca318f3524c61c94aea889b05023f44203927f169d0dce22c83729a4b178c4fc8d250f9222cc0fe912303c21d1c3798b309a4b21bc4ab8d2918ae34945d64d299756349637994fe98af55d483e48f7a8061c1476f8d8102463cca2bbc1a303420dce17a8028824b02b4092837316050dd62948afe86e723dc11088f70aee0dd41b9877f001604940568a991916284610f8b5491ef15dc1ba83730efe002c09280ad11ee078c1e68a230bba2a640b7807b229d15de2bb812518ae087c11085f30bee02b43ba8bd916aa2a6439e83f91916057400595a90ae2300c35789c501c6284267bc5631699315e2bb821f044217cc2fb85f907a204940568993131e1dd42008b5515321694645800b0e3a56a42b896b514ba300cb8181630efe26a437e89ef1812148419084230fe23b8479886c928663ce24f7d43913dd15de2bb83670eea34f461ec5a719ed15de2bb88f7824a02b43ba8bd9221634da2bbc00b024a17dc2bb455d83fa10fc3e488650ab915de0f185dd015a1dd42bb8a9902de428c0fe4577a0c2093a092c0ad024a23dc1ba83730efe15dc1ba83730efe002c3788d2497bf3a4c5b748f7824a1dd405688f70aee17e4110821f14922af45ef8aed07f2057434d8c3d15fa1abca07852108262bfa5efc19f06ce244c48a83d103d2100438e8c3d15fa4be44568fd1230e081c20380e707620c8482381a917bd30f62f285a7182b15c42b18afa8aef02b42bb4a219fa202d460a48f79a52002c2f285a70a9e04943ba80ad0bf2088410f88f714420df45678c570e7a0fe4071815d0d5e30f46a0c3e319a7104c1f24c578b4a178c59f8bd3183b5c0c34c8cd2959f296c5498a8303c2307403a4a2191ee2b3c62b83f902ba1a6c5108cd382c61dfc3738cd294434b5c3e488b32246288262bc5712b4d2b3e46d8571098223b45418ca90e7a0fe407c815d152a1a6c2928f2d1e5e31b483248f7959e315c2d288f702c635043bf48f7ab4a2dec5a787cf11ed315e41d8a930dce4be43bf88b702c6392a567cacf1a821dfc0b18c5716f52b3e1e8840101b215c439a85e50b4e178c41d8a910dce1dfc0b18b7b0f921f3c39588b90a4a1d2454a868f159d34a63788125015a34961108b7d10762a0c1fc815d0d36334ea1387449973087c52d438197a655fc5e841258eea02b4092837506e61dfc1c0857796022a142ed942720a21d14adb8aec87030dd41b9877f001630ac1e68d371a4904962fb8775015a04941c08b01150a176c2bb83f915da509c8284577950a27641918cd287030d9c67b8d3c824b17cc2fb85f90eea02b4092838100160d9c2bb8d3c99532a4c2b88a908aef0e0467b800a870330ac19183f919520afc16083f90de216742f189f907022a0c54991a927be13c21c0c5e313f20afc16083f90de2167410e857717a62cfc44084f109e607845ea843f096214a42ad91f710c104962f985f70bf21dd4056812507f20e0400583671972284c6948d3da43e088a694cd41213132e62f189f9197234f46948d418dce20ea694c77f02c634a269eca8317a623e42b88bd09a53178c4fc8b7b0f924b5c4ab935c9973178c4fc821d2132063c37381dd033a20ec3928bd3167e226c44e857103c23f446af8bd1040e07fc29881131db10e0605687750bee17cc09283f9070232a65098ca90aef33cc4574381815a1dd461586f10bee17cc09283f91972093c37881630702080476f811d1b0104960ae84010e7a34a44e081250aee34de07682228aef234c46b9099031e1bfc37e85769a53002c3788c2b19a6442c4e14d258de232e268ac8b310de4a3a669c15d0d360c5c76e96171dbd32e641d8a829917067c0f090be982b47444cec0e719711d563aa922a91f314c403e8d7c8da72a4c4fc89c2815b02c40568775182a322c11085b52bbe30541108c8b015a1dd42da80b10da61cfe51a8a448da702b43ba8c1519161b4c2da83ff083223e42fb840501b215142f3832104f6054c073831b033e169405884350e7e20944138fd12082081c2db85bf219e30bc57348f9815a1dd460a8c8b0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267234fc59d0a9a178c8d4893b115a02d4939912b0d3d26762f191d523be1f24459843f2ab1260e211865d810e022c0d283cd0e3a4fd49db90fb076a0cc419980290976034c16584f3091a250cb04865d0a11132605885e309910b2e27682cb09dd255e058891e923725dc058891a92a32d4c0588ac4929b02c455d48f9942602c44eb48df93da02c44e848d3969a02c455f4893943602c44ed47678b42121a3a3ca9b15322a4c54a84cd15362a645498a91152e260c54a47038d86530c289450d8a1a270a377c7350a9a176c617869f0d1e5614456469f8e6a15342ed86f1185e49e495488b687bb14bc2988bf48417270c54d8a91152a2a7452c40ada4a6223a035c0ad04160f7403582212bd51a5e0d889b28bff002ca0196e88aef1cf40808ba4841701ac1e583dd043e0f7403580ad0eea17e42f9822114b6082c2bb83f9136515de1e8822114b6078454c815d080a1a6c2bb85bf959e2a4c51f86ef2ad915de34d873d0bc623c447683b9098215dc65480f9152a16ee29284692aa22ea22bbc1e111e223b451f8745065e1064a77904b115a0eb40ce81a9035e3f44103871501ce0b940a9420b95320ee41ff840115061c742bb8a9325f222b445b8fd10f9a21a496780b50b660d9c10545b38bc6002c51f854d29ea130c939457781b2116c1b3964f1fa2082e4ce81e10416081c20392aa88b71cd42f1800b147e15342ce954125890f76056845b00d60f74af58205106115864fc8a9288b70f74035845b043a26ca22dc45b07ba087403580ad07962a6222dc3dd043a01ac1dc80ad0eea116c4e180ed243e284c1b392c10015116e3ba83dd01da02b403583dd043a1dd42f189f90bee17e41dc8401084a06b440c921f0e3a5b1cb568cff06ce0ccc0058c2b0b3a1bc45418a93235224ec22d88b7016a1974434894323a5103e1b3921e87bb103c05683dd15be0f0403543dd881e01ac05683dd07822eca286c3c314090f76207806b015a14341ee83c11661143603580ad078228121eec1e10bc6103c50583ff01f601ac1dc80ad0bee17cc11181a50e3a53bc1ee81dd0d6a058c0fe87c50f92560c43290cb0016153c7df85d70a1a53ea23cca690d2d11660f08b3e881f088c2fb8d110ee90f4e57583c314a90dce5408c2e86df1514511434d93ea2a62092c12518210bd60fc8a24857f153c51b41f9881e27b2092ca6516a901ae056812500d62b7c0fc8a490eea03ec20283ff16061bcc2d285f92a462c0415f821f157a0d3457d82f50b4a315c88b88a502c651221a6c6f312262454392889d1146410433794190e8a2bf434780d901f213c457f843f09010afe5818adf1492548c580854f0be617dc2fc86f313b2088c5148afb2bf2140a0fcc0ad00d6049456f877507fe2c0c07d821d0de62af40fc85f9057e0bd669e8afc857f17941108adf16061bcc2d78913122a23ec15f8afb20fa112c69d911728ca4984253862d030e0bd481742bf8bca153c4ec8913122a14c44ab872510ae22cc44d8bcb13b22bfc54591d9247654b20fcc06b015a1dd4092821d157a08844ec8adf16061bcc58085db0bf217cca139419185e1d1457e85bf0b761a3c0fc8afb057e581c57f42bf8a5247dc44d872483f314c48da8725087e226c27691f7096e2bfa0b2d51115f901ae09280ad080a01ac110816517662a642d2816d0bf2087c5aa913d18ea28843dc4165815a0494505806b04420ffc20280fb0502169c2f293290bf2087c0b28a5b02eb283c598416582ca05d450781c1aa222a4a0bac5e314ea2eb42d28c1c82d734543a241658b4e251c2f285e3021e0a2c26080f901b205943798a0f11d623bc54a816782ce2a4462b81c1222d059e37981e10bc61494392872b113622743e488b3186e07fc3a3817502ce1d9a0b2c4c1129a254453a8baf0b4a067cb81816302ca05ac3bf93ad222e1b9c930843f17ba2eac292846924a637f41b788b080d704940fc806b079d0a06a01800b1126207453a406b83f2049450583ff01f602b42d7821d05022ecc5118b5503c24c0c005854f0bca17e40e481cf0efe4eb4381855124c21c5c9de806b0dd2300ca31852f017a49b46ee8db318120d34a218b8d1b8101ae9d6854f131e264c47d911717ba30c45fd8c0908f214c4074806b1c410a060928a0b07fe07e407d80ad0502281437985f3039e2074005854f0aa21c5c9de82bf2a22287215fc467275a10fc2a788d311ae23ec88b8c3114360f4c50f4281824a282c1ff81f901f602b42fc85f30392073c140881d0016153c2a88717277a207400585510e2e1dfc93094a10e064eb475c86f30bc608744fc82bf198e0dccaea947b20263c2a1b9ca3b17ea3ffc2988e8d069a3c6215fc81d00164eb42a786f30bc623ec88b8bdd186211e4662806b1abe41043a385bf03fe0afc5fb8529170e388215fc5311b3204447104281839e178c4fc8bad0502153c3bf93ad0aa2445c373843f0e2e2eac9de85310b42119c9ed42818bc6500c382800b057e0a042ff94d0850308745988baf0a5203a414042bf975614c43368f768503500c00587251136227491d9041185d07e60928a0b07fe03ec05681f905022ecc54c8a2302da17e42fb85f3044623e45fd8373057e34ec34f907c86e7500c38281971c790a061408a05141e270a140c0fb0bf2088c0f785e313f20a0450786f3103a) (ReplayFast.packedGroup 6 0x59c57e92f9116e1f9c1e581be82cf034457684010be617dc58180f31492305434f40d1840a03cc035807103c21dd4163840507fe0a2c0b385a50bfe067c111814b029a034452e92cb02c645ac3bf93ad093a518c85389b31e69034603580f3040a1dd416383ff080a0a2c0b385a50bfe067c11181370bca169c994894720b201c434b81bf0f723f4497e840704f6575c06880630052404c19d8c4c82cf2a6453a81c115320a04208810f0bca169c53a86f311da23ac47788f101f6130407c8a951366059a163c77503c203cc035807107ce0fe439e815d07ae052c09b814d0bee17cc0a0843d0b7e16940cf812d0016153c1638a5d0d5e0df4965829502c608c41f189a922d61dfc1f286fd250652a2163c5f30bee01ac0cf83f902ba078403885710aee56a434d82c68aef330c2d287bb037e0ee42bb45bf87f205741e881e1040a17bc54c869b0b7e0fe40ae8a990d3623b4035814d026e10f42f98071098217f416380f91952210454a85a12b3d17f6260815d15321a6c2f188eb028205340388a3f00161d142a6859d115a22dc4598d7110d221bc0bb855b087e4d542e584b1096e28e442f8a950c561cc4399865d0bfa1c4c391465d8a4a47521f3c77503c203cc035807107ae19742d2819f025a002c1f38a5d2596058c3bf86e725290f9e03580710cba07840cf812d001615c403881e1033e04b400585f30bee41642a7871d07cd1976035814d026e10f42f985f703c22a644768a830bc61c7432e8a9325f222b445b87cd10d24b3c5bd85b302c641648b593ad13de127454a85211a5e236232eca990e3a01ac0a681410be617dc22d854f09f741642b883e687af0814079822285971c745b442c78bc6328a096c59f21fa05bc837412781622a9c57940f3824e02c4079806b00e20ffc3ba821d058e0b2c5748b15158e0efc11089e3063e14bc21a882b0f5204b407483d729dd0b2e16380f3024e088433b42c781e60ffc3ba8127016201ac2f38221058e278c574831f077e07540e381cd0e3a53bc20c880d076a0b943828b1f0dee3b7a163c5e701e61dd407d83ff080a049c2d7806b0bf207540e6831b058e12dc44082cb0872011c4c1870509f60efc3798ede858f0b1c51a84fb8162228457343bd816206c41de821d15910ef61f08cf907790f860588ac1297a2b0a100c52f194105960588ae52df22baa093c22101e601ac038840507fe1dd410e83e102ca2c0c5118b551806078493680bd0a5e4bec60487cb0f524d0c093830d01ce1074361944482cb08040b28ade84031dd410e8201001617940e381cd0aa21c5c28742018402287450295b1283108062ce865d166213ec0bc82008cbb32cc5928bac87c303cc1ff8775043a03ec2d7806b0bce0f845d98b0313262d540f09303001641640e689a287c3179c07983ff0eea03ec20285af00d6197448a8adf0de617e40e683e1096e0b2c21f804713062c042ce85db0ab6233e7d988f687c301ac32e80f315be1bcc3ba83ff043a2af40e681d50bf227642f380fb15fe2a2c16385290e0a34cc4678e2307c2017c4ce465d8bce03cc3ba80fb07fe10142d7806b039a197446b8a05103a283482c89a393060b1a32ec06b039a17e42f3821d0cba022c0438f87222e500c382800b103a253c809831d1346220466d8c9893472cc45d7852901d234cc711899d9542175a32ec06b039a17e42f185e70eea08742d7865d096e0b2c21c843f008e260ca01800b103a2eac29891a29307153c98f90e10c4a1c5c7eb90128cbb01c41639403001620745d78b31175614a40f0899c858f07342a7931f275a185c38b93cf03ad0b065648ac313462afa079c2c1016203cc163821d158d0b1e16080b101e61dd416383f90fa22bda163d10b08010b0611080f316061dd488580f30eea2f6420081e3144601ac03882c1180614bc97d87cb0f520c749a142c180d6288c0e381d50bf216bc32e898f13260b1c16086a70d4a42a44c185310a522fecb4b8c0893070c7473a901d1de9197603581c703aa17e42f385af240a1c74211865d2c7d079605d81e481e708843ba910b043a03ca3acc0b1016e2834585831f187118d605881c7039a1c7445089830a1f4eb48b5848d0a1d03ce31a836701e61dd231ac7590c6a02c44a889838fa22bd23acc8a10c6b100431a8aed106227643ba806b1306275c3ac8b0093af2bf497c88b5112222dc43488ad0a5e177c0f4854d196a23649398aff096214ec8319258930727642d7806b00e2179c34f854f20b242640c78571275a1b9c57d843f0b4214c4244866f11461c8c3868fd701251a7e2f3873500d601c45428b010a9a16742ed8c2f115a22dc459927310d212c42ad843f059614742a091d515f518d610e877500d61a7c31a800b0eb3063c9d68b8922d518d63ba86f10bf21d641eec1c703aa1bc42ce854d0bc601c41c0808b0e3a4fd41ee88f9143a46a449d8699116e18d493c43dd9f0e0784378859d0bc61324aa38735235222b445b8fd110d221642ad857f1ace10fc103928b0662533c073881317fd0e06378859d0a9a178c1c091a9127622b445b88b324e621a42ad84c3143a2fd41ee91d48eb313ec3ac469f8eea1a7c005836701e51a7e2fc85e713d210043ba85af00d601c434f898313ad1a7e47c869f11bd275e4eb88d3167e14c40f1899c93af078434f8bd10a62)) (q (ReplayFast.packedGroup 6 0x82c26a80611f4613f4a5985e700c23e8c38880eb0866310428185071522282454a450391f2140c50f45078b4e158c5e88bf70a0732b47bd44338bc64b1461588b30dda2a42105c03309aa01847d1820b160a30445128a9b17fa302c615801f1882149c66183df16ad082e26a80611f4613f401980611f46082c620822301d610cc00f40eb95f629244ec80eb15fd082e39790db0bb64b14456904d23d22aa400f816f07f2082c0ae44fd9532288c60480eb17f501ae0358a4889ab018426a84fba682161427e822289ab02c40308fa309aa147428184fb0a0e0f2452390bd1379141e05890c50add140e0588b0f14aa279458e80e50792447442444fb89aa14740308fa30162140c27d872f016201847d18507137a292c5048a4e8a0f018438882230b4e02c42f38fa30792141c29a88931156277a29ac3c90b4a02c4614831f15c21bcc3934507806610ca27dc0611f4602c428187110a6a0fe405887bd09f61a8c52144fb8162141a26ac0611f4602c42818f9f09aa15c42b084fa8ae302c4038856114aa2c840718af88ac31cbc0588ce72d2631242058af489ab02c4281809709f60c6c33684d507f20c8c781453581621c443de81010a0f31241e48c291615140e5918b0d14a6278c0758b1a89f72c3c52a89e512822c7226ac3c7079e3084a468d82887b02c4208caf716465a4452943e5980a47745e9420f94462f645fd8c0914ce1cdc0f480e90d6e141c2bf820e87c7176c50b43d7a7ea4da45b343af8b6e176c5b58bc918590b2e3a7840d081629ac5a294bd16910a56197840707621c341e3872685031cbc0588281148233942d385e519b10a062069693122107066648a52820302c45288a45077e3082079c0b11219038e2d283c92ad64a2445b857f25250346a4e8af8812304043a9406b960a2c041e58c2080c3034403080b1012215ec030809101a201ac10f86f880d7024410f81c107f21dd439e809100c202c4068806b1206241455b871d08320cbc07180f3158a153c2d385e520b2414c8098cd307ed03ce0588ac10de2589c1d7942e81c71dd40e080610162034438e83f9156e1a6c07180f300d601c42f38281158a153c2d384fa850316941e485db0de24c243a2857f2aaa22da0e0c091043e018407180b101a206de55d83c91071038e03080b101e60244068821f148102463ba809107fe1064a77871d01e614d4111409180c202441e48775016203440718ac713c60d7484f824d10521fd495040e38eea03cc69b877500c202441e480f30802088c1ae824d01c606dc53f9110836f018405888cd0eea1c7421281ad19fe5744695835c81c71dd407980610122088c1ae824d0792427c5af8a7e81231dd403080b101a203cc5208a2f00c203cc05880d114821dd4529806b07fe291c38e8425035a33fc1e381ad0e3a02c44de831f012e02445e18a508123445c287406180c22c0c03080d101e601ac0718a0b16aa0ffc10f8a9917660f0c0b6898f132601c451192ff036e02f43dd8c031f66024488d8c0c82eb151427840e381a20184508817501c6018407987750382078c0768bd883831dd403583d700e217740b783cb229d05d603080d116a9038e03080f31531018606880f300d601c43ba8061122624545248abd01c62b7c1ff83c30be647f4620854f0122140a071c0d100c22af410f80d100c22af43ba80ed01e61dd403582cb00c22bb439a80f314922a1458085db1a2a4b12030c0d101e601ac03083ff01c6087c0ba8cb881c7178c3ba80e30502169c2f28947265205d40488a0f140a27e45d640e38eea178c47888ed14b6270c14085610123169c2a781ef083e03ec2f390590bae12ec5b88b8280c31dd40688061038202441f183f90e7a0574357869b07ce002c2d385e506fa038c10f85e50a9e1a6c0358b4f018213540a5956d052a077c66943e380c203440e08091043e29c459f8b4f07ce4be400588b711661f344378b7b02c60ace3bf86e7251d070603085e30eea034446d809103820fe439e821f02ba24dc34d83e7001615c407c88d30b762d420e0c061043e02442f380d1167e4b0400585a70ae233da048c06101a203cc65c40618eea03cc0e083f902ba1a6c03086af10c6038462c82b307ce002c2f28367044607bc40885f92ce20f92030c1c107f2057434d877501e601ac2f383e307ce002c2d390590ae24854048806100ca3efc3b190e704450f9e3788bde87c707043ba80d101e603b452d41c18eea03cc03581c1056630ac1ebc00b0597169c2f282ca8567178c36941c188021dd406880f300d6179c0e08c2b0016169c82c85711986024400d801d00c201947df875b0ec21c6c38b934b128612e434685f9056613ca0e0c77511e223b469a8a5a8373167c0b781b881a301ac03880d103820c6c19c41c181a202c40798a530e7e03cc3ba80d10162294c0e080b107f2290c34d831529de1ad4163c3c72991070607980d1016234320b5c5df0d32067c20683c52959059eb7c8b1a824f02c44ef831f024d0346079806b00e2034452485a5033e2c0c0b38adf0de60f0c0df878d114e53fa0b3c0d10eea2c0c0798a4900d60f5c0a585f30282059c1fc815d0d360704357816b0a9e0df46a0829483830344581816707f2057434d85f30bee03cc5248c1502d72a140b5416781a22c0c0798a49033e1694035807115da) (q (ReplayFast.packedGroup 6 0x2c7c57a93d52a0e22fa107c06b0162043c10e812715ee1fac56341278bb202c437893e127ca2aea075c0b100d603ac58f821d01e625441fc840d28462b9a075c01100d6018406b810f063e14bc10e80eb130a14ec60b807881d702c409380eb297a15ba104c0b1021e0384107837f0411083e05887572aba2ada093c0b10ae2557456140d781622c5405b83e30de24f9410e8ac080d7035c0358a49153200446598a9280d7043c11180d7024e01ac58280ad99663042035c711024e02b406b801100c20a0414a94b300d63e7c2f2851d041e0a9c03e85df0b4a4be442c88b70fce211c0d942a78bbe27e457d429597b22c0c5fd85e1017a470c32d8c408503079c107806b1f3e14ec4fd8a3d15fd083e2648aec83cf1c445ec8b0303c61cdc97d87c5209a46043a88407035a19d435b8570824f02b41ff80d7021e00440308afd18062f4c6158c410b4e1794b27899706ce41341f28407075a0f2c03d82512156360a06bc0ad01ae02c452a8a4727aa22fc8208011149a29cc52940d7802202b41e482a700c210f406b8f9f0a3a321ca8440d7887a02c42b08b2115f201ec07140ad815a004406b8a93149217844fc8a9881af02b400880d7024e338c5058b04824f004408783f901c202b40ae80d700c2049c3508208824f004408780e102ba018457e8c2b10c631044cb83cb1bd1035e05680d714162c0a06bc0ad021e004403083f91606300c0ae80e1017a1abc4e28e04815b02c40878011024e02b41e388511a46035c5264127824e02c40f342098d5e532a0f3cb1b14a639bc6644127802202b418f80b1078e10d4412904d024e348c9098b16824f14a40588a531646079c66440ad81620c7c087801100c20fe41bf86af06463c12009c31f10da419a008c061002216bc9a08fa3002632f43368d388027004c505801300c23e8c2f38011044216bc9a080b10bf614740568893143e28942d087111372105c437917f212e09a48a540ad802601847d185e70022088410e85af268202b42fd851d0162049c0ae83f9041e27a41048c0b17da27da104c0b12966178c0f082090b4214145ed8859235215fc8e688ac841f083c608420997fa14145fd41278162049c6058c0913d22802093c0b101d213f43d18c10815b02c44f688d316a22d5c504872f0add004e2f38061002216bc2fd851d268208741108fa30026276455e8afb15fe2a2c0938b05015a03ec38e83ef184a05960f48aec815b004c581801300c200442f385af0bf6147411089d9043a2af47d18afb26822bfc5458127160a02b457681e90e3a32f42e68c24815b0fe4056815d11165832093c4691f262c0a056d1b31f4a560a009c0ad0bce018400885af0bf614749a0821d04423e8c1ff83ef0026049c4f1888713c9049e0b283bf085e2094414904d024e53844398b0e824f41344298b0d16363c2459140ad815a018400885af2682179c2fd821d04423e8c6308cbd290e34e2056c5e700c200442d785fb0a3a4d0410e82211f46004c104818f275a1dfc21f86e7015a0fe4546812713ca2be45478b1c824f2a3438881272df247144ed9253118102b600982811646279458e8b0f15b61a6c18f80ad13910a062068cfb18465a8c0b34209802608241408a0d16425be458c4281951a03ac59189e515f20ebc37894208413004c1fc82c10b3a03ac1408b2313ca2b6c2bf86f1063e08241e681a505290b0658f8a0d01e62c82140c59d01d62c8c4f28b1d161e1bc42ed924301d2226c91d885881d71034b52816713c5004e46f831f05810046008806101d6193c2cc8587043e15147cf85e7002602c452d8a990502159c2008a8301b2116a140c0b119d5004e5208a4914a2294c37885db27ca29542b38401148e0364377401180c203ac00883ff0c9e161c10f85451f3e004c2b381b7836e3104005895115ce2c84494892d14f106de61585db0de205cc0cf8d9d15d6312456f4173957a339456440138a4e0fbc283401180c203ac32785850b06087c2a28f9f0bce3e8c0b9801100c203ac10f85451f3e0a040098c410016557c4a8401381d60184140840101b21514009864f0b32087c2f381b718562af43778aec836f004c37880eb00c20a0420080d91f4615147cf864f0b32179c05881b70dde2bcc57785250e5906de05880eb043e06da140c17300c203ac26a864e82e7004c03080eb043e15147cf8fa3019203d4035cc41185601aa07ac3c902e503260308f9f07f20324620800b05022c82064c6f101925ba407a8cf1160903d637896e90502337456d40c998562af41408ac88027018407585451f3e193c29385850b06087c2f38fa30a0e140c008c0c9096e03d435c86bd1f76236c099956109de49241c58643002600441fc908503ea3262281c06101d6087c32785451f3e149c28385871f4614d428185708aef2c0ca4e8af68a0715bc28185250cda3de22b8cb1b01623022281c50317f515be5aa80b1158d14d603085668a4f002c58f4507999233c4608443380fa168c1e484328a0752745f044fd910a44bc46844fb84a65792205c40b13fd04b60f0819f0259079e42e966881d7088c0f383ff01d6082e030820a89ab161c2b344338a62427c6148cc110510d761b88f9e84175bb44d682fd06b9079e075806107dd03ae03084fb09aa179c0308fa301d62c146088a9b17fa30ac0f38c4081d7) (ReplayFast.packedGroup 6 0xffa071c12704420404200801300c20c840718f9f0b4e17941b38997029214fc0198423296e0eb4b56876f05e256b44e589a881c7059c07180130022018438e8423296e1db435a86c30b8e59bc0b98577036e05da093c127002601840ddc6c3296d049e093801100c215247cf81ba824f059c10282230026049c0ddc167040a088c0808167037600440e089d915da275c58041c182ce06ec0b38013002218d454441bb95ee1f4458141b7ab7605cca4e8af52dd62bca0bbca85172d05ce5298a51149e5bac525416782ce087c5638abd0b6a004a0b8d1610869059e0b381051579059e0b3810100220414690416badda0bf44d64167958e04161058012820301841f7801281c700440718221043e2bf4009806107de05da071c1050022038c10282230b5e11ec0808167016d041607180130022041405b8205160e088c093c18f17124eb2082c0e30203155c0088afd162a0f8c378810107f22bc42048b652a690406009806107de1002071c0130022038c05b8367132e487c56040e380222b04008821d15fa293458a801113ba2464009817115a60fe457880e300e22a2207ac73503c6217a03ac0b10ade01d45fd40eb882a0fda064cd2d1a7e132c62e4079817e041203ac1e112cd01ae2ab80b102de0fea009c079002601ac00f80b1002248bc60880c9181e01d41108a9a819301ac00f801100c203aa03ac0b107ce4b04350807517b501e6009806b003e004403c80c90022018400580eb9f3e17941be899701a305340a8883c819329743c340798e22004c03580b1002201846018079181a3e7c2a3853f043e08845fd87470ae203242b7407980d6004c11080b11532087c678401380d6007c05880130022018452e8a25143a288c3888079141a3e7c2d385e5099a29cc50f88b30a7621bc44985a10e4627a463e40798162288c397854d21b64b14378816f115a22dc4e1904d10d208748f494f911be1ad450d81e100f2278450f40c9833e16e2035c0610022004c06480d101d603d40358f9f0b4e179428e853f0a8e0884080922f15d62c3c1e98c9a820300446718a15041205ac1f0406b8e0a049c0809495044201aa093c22103cd040611081b7020103d60e0812681d727944ec888713c503460648013043e00444ee89e513b227544f185df19d2169410e89bc819306ec0758013002201840688f9f0bca05cc29f854701922bf45548aff27c62bea064c221019203d450a417393ba27444f289d90446177cb7993e481a306ec075801301a208844e889e513b2557450640d1837603ac0b981e7019215840688a5483cf29245828cf1160103261fc8911019217d42f88ce08377004c0dd81c18442278a0ddc0eb024d05de53b8ac0824f070458140eb8026004403081271f3e169c2f2821d06fa265c10f89dd13b226f41e483d51cf60fe4075947513a637a435082931e7606ec7624127843a004c10f87bd13b103ae009823a815b16940b683c320d901ae0cb8a552b7e3942009c01300d602b206bc5a1017a178422089b129ce53e463f84cf02ee05a4235846d0dea1bac34984b4815b2c1400880ad180901ae00980610022035c7cf806b0e22007c57e8b0315be1cbc2ef86f3188e22b482691e901d60eec57d40eb8a762aa2035c06b00c2035c7cf85e50b5e0044070c18f275a26a4a3f85af049d035e008806b0026079c07080d705021ed414a89f900221ed45ec8bfb07d214b410e8b55287a311446240e1a806007c57e8b031602176496e8cb481af0044087801307f20574075886300d603840f38127043a035c0f0894b25f61f243e7917f1172395c43e8bfa824f02dc10e812683cf00440358013041e080414082950f6a27e45ec81e703c632dc5aa429597a6300c05b9177043a2982140cafd15da2c0c58085d9150a311c10e88ad27762af2107c01314162c0c5808adf07823082100c01300d60fe40758011021e0fe40ae886300c2038410e894b024e035c93681e125f61f3c45c8e571812261403c82fd1289035e0ae801100c22d5446180d6824f300c6278b4e81d70044087806101c2057457e8b03017e2a1406bc6a11c0e3814a2f86008027018403580b101ae08740758ac900221f6c7cf85af0026059c07580b100221f6c5918aeb077e348a009c0b1164624d428e810f0a762c7464385730026209c57c8407085e20b41df8aea81d701ac06b85af002203ac09383ff02cf063c8b5824e824f03ac10e810f0022049c0b382090bbe083ca708201117d083e0588abf15721684674420981622c1c5608ae30b42456a0b3c21d0b5e00441fc818f22d6258a093c21d0162004458a856f024e101457487d7077e0c347e2412787a2155c03081b1021e00441a283f906ce063c0708757290202fc0158ddf2ace36d2075c71100c208742f28f9f002214ec10780eb0bbe049c1ff82cb136e4262093c0eb00220ef4079c40d063e5a8a075c0b102ce15ba06bc0eb01ae00443ed80b1161e2c84abf8b2281af03ac058806b021e004406b80f30412049c58f875915e9049e0588127161a15bc57b852d1655082610e806a81e70044035806101ae03ac058821d01e616742ec820907f20a04abf8ce915c10a0658695f715d103ce0588b1f161603cc2ef85a107f233a457340eb816203ac59088a11645083e0588ac12df22c42075c0b100d6004406b80eb041e)))) (q (q (ReplayFast.packedGroup 6 0x247c34c89170a7e3f3200ac0151d72184400e861f0d52005421c80230022169c9d693c3128e3e2c1c180270a0e0d02013c0150872004485a8480802b0054308861f0d5200762bb81e6802b3e2400a859f2931005621d8f890162184401992b3122e3e242cc843b016200540138023003a15eca7b892a8b33255c21dc9930b3216cc4bd81e79f8600cc00a80270c4e10ec7dd81e70eea16d647993408b6715dc4bd8599898216642cfc61100664f1c9594599931655fc4b9457b802a009c011801d12661bc449545778066188c313843b0c221fc4385432186420182283c50705a9120603082d50a0e49a2169cc8305a601821c2c4e51f410b5616a8ec700c1057625c8ffb09d903fe20a838481f310544b6904881e71064a77838505e245ba030c75702ba228403040e1929234ca030c57700c2038410f815d0162274a070c0ff02ba15dc03087570162274c1108a4301c228d456540e1816215dc2d385e501c2158c56840e181f21bfc37380b10eae527456680f315b60fa403089d3120e1794b5a848102c6445c357873d00220382240c3c928ce1c345ba40f981621d5ca4e8acd01e62b6c1f4873d0b4a01844e9890700224f0c3bf816300a2586c3df866f01f215d456884510d5e038620e87f116ea0384209868b2a564d2a07cd3c3087e1cf4484806113a6241c07c907d15aa120456840f3a9c247d446086e721122b643bf406180c203cc07fc0ff156d03ce10e80f302ba02c456986af06fe14bc1c740f382ba02c42bd87dd14860f24568810f0b4e17942a78541089641f488b8a57035a19048bd859901e6109403a4599816224244838011218a2b340f790488af715d40ae80b1148503ce0ae80b115b501860ae810f016203cc0308adb0eae0814058965515961bcc67d887a80c303cc3ab80b1040a043c1118adb159a1024a118acb079a1c7421181a500c20ed2079c0f30ead15de0ae80b115ad15ce246849b0b2d15ae4a780b1121515a66d3825b1d7515866b495fd0d8e3a4475b825b1b451546b2f8f828a97152c77a8efd0d8e3bfa2a5cda50d961b347bf418d8b56063215fd2690fbe397203ac2bf2b5a175403a86aa8a6b3f744ca452d8d1e1bcc3a24527a34a312a28dc5e92b59141e16f82dd12a506360c694f08a0714ac81244fd81fa29b225ac4b525f9135639c9586899f4064537834c885f16ac80a932b28965b5a207d32b261e0b5a0b9c5a502e510160b685a5078610ba1a0c5e50b4e00441a0800f081d0d062f2801110ea10146534283895e404c01483f106820a0a0adc34d02b60cb21ddc3bb23511326ac19156896b067c3ea908903710fe629883f888db1cf480983f288d71fdc3df445b8ba6172427782c909d911064419056887b0ddc2b5442fa27a3e648e8419b82de066a0ecc04303b1105e98e90052635103ea5f8ca6880b59745a34401ab7a5132070c0112b7a1cf4070833511e90fa637e93d281c300cc07e83e880c306941de818f059616ac2a7879712ca1424127871d20a6316c1ff86c30dfe0184070809287ff25b4b2443fb85ae0b4c11f880e86cb00641b243f9863a4ab21fbd6090ee50fa6308851a866b004419a43e58a8619b204cd3fd03ce28cc10d85cf01310f86119822d06590f7633685b12be10f561198613045a1894380832c87a74cb400543bf870a24e487443bd866632fa1ddc6e7064a0d9a07ac5e301e907e64f581f8875f00443fc43ad8022550a139d47f04e50e3e0089410871b0044a034279823209e21c4cb611ffd062e008818a870f00446d7413182622ab21c2c01120a90e06008929886fb00441c6436780220e221a6c011071d0cb60088386864700441c242cb802250aa160c5e519390a9e00891328547254c2f64295863a261a140c32d040508de2a18784841f0044957420b802252ba104c0112799039629880e4840317942a841ff8022504a0f3c10b006649120e0c741251906de61382a310161f2a0d9c0b115f105de60880b1164505ce1e58728820b1fec453410180fa06ca070c54f0b56063c07091a681c71bc450640e18b5215a206bc5df11b1034629285a501ad01d633e850880c316a455540138bd25592008c10100c2038c009800b1f3e265c2f2801106fa034403a40d787961f0a03ac06101c6004c00585e50b4e3e7c082820500220384111401380ea08840b9810501c6004c03080d70de2167407185dd020a1a646598745115a22dc3e688690ab617742a681e1016255b40ff815d09860fe493988f881af0784058898d1322288c93692fb0a5e15c43e487cb22fe219442780d70a962fea0b9c0750b5e167407185dd020a078405880130022018460186f10442287440d8d7102ba058c1fc84c920a21c7412788ad00e20f741c0851d0a7648e45ff407581c617742ab810503c202c4009801100c205cc03a86f12dd20d343a288ad116e1f34434956d03fe05742d983f9150501d610280b1153205bc44c8075080e08dc0b3c71d2b71041607180b100220184082800b132e059c5a785e1036e08840bb88de836f17947cf822314b608dc0a688d30cda0f2c4934105820a088400880e30162041410f8a5b016215bc53883e6820b038c008810511be02c45a785dd02ef27e42b7417383c202c460190c71525059e0098997081d049e3e28861115a156c3a584cb259d038e07181018202) (q (ReplayFast.packedGroup 6 0x13ac051873090a3191402782468a6b14d4a23484582e22b7a410c4e52d911f5610e8b308f87007c56f46ab8b7245d4014440985e2009a0b8c0b10f862ae4355878503d210240b889d5108a03ec8b886c32a662b92355c0b102e227543e18ab9108a03ec38e917128da1ad44e38ae482e302c457480b110a21ad408788450f862ae403980110d861afc57287d5084652741e48add0d56208418a869b02e21f3c29286e70de22b8483e8ae690431d4406c833d0bfe1aba355c0b10f862ae408787d5293a2b7442280fb20ba17cc2fc84230e3a21443618ae50d761ad40088ae30d324f8c2908ae11a0e0e3c5bb96cb25ea19144108be30d552146422884f81f645c2422c0b115d61f0c4fe8ab88f8702c43e1821d14891f0e058884515d61f0c87480e7043e27541e48e6f17362b92422c7c3108343a40f78827802221e23e1c0b1043e275418f8785043a2ba4522843307922b8421a88271052410443790892ad64be4573884515c50cfe0ad833e8cbb599441c452780221f0a0d7c1af0cb9103e2078526907b04ccb72403f807e555a034c22f00d118a6118862890734bac16643e187c201ca165c2cb00e5070620a95bd095e0fc40e0833d0aed20b611986df0aed11e6292847885af13544b242a787c20a9a0c6d26905ad02464d481a5079a0634048482597ee02c45844291830633441488d0e9037002c57a4811a40a2dc2407c2d30e2a009a3e1c7c30d2520361a2801e901710541978b8f2a5e083a3fdcb0d01622fea037c06f0051092e1b5824a8ff3029c38a43d587aa01ca3f5ca2b15451f6e6468d0f053633423e2c01f13b10d967d4836512d50d2e1a580cb0fb61f146a747d5948a08844ea47c3865e32c23c0c34b000a1f143ea8d4e86971e043e1433f91c20cfc1a547e99b1a35bc14d8d5a81571bf4852401d815608c400e85b919011f7e28c85170b0a4ad2034c0a100d200a21fac5b307e91f6e3ea8c7301951f6666b85d68faf160c5f247d598e6333a314c6530c511f3ea1387450d9a5b1204ac47b01291f2e2bd87728f93098c6b947c5823604546a3478182321e023e1cdad02463332271c6570bfd136627184d88f771eec18347bf8e3a0eda3dec0b113791eee1cc83048f4702c452a478794122eaa3c2cadd01622e723c0cc731b5a04446ea476f8c8a1fba3b1c5450bce1d8a3b6c6450d611d8e27884ef0c8a12e43f747598cc615da356c27d01650ceead686ac8517098474c419384020cec98e8193264624f498782d481bb0a2c06e4757851631ba3a9c28b19111ac614590168a6b0a2c35845078516141a121c28b0485103e145853480c3103c03046278c4e018203ac28b00e9149e1458526857f0a2c15f42838506018222dc45b00c11d4698080608c0b18140304401880201823a6c28b225100861458020802f0a2c00b474b85164e8a3a3c28b14bd1d0614591fe86ff0a2c1bf473f85162702214c28b0851062e0c580608e67575c03045ff8bfe0182398c28b14f9106e20d80608e5b24bc030472785162c9a38bc28b26711c5614592bc8e1b0a2c4ae46f9851641ea140c28b05010e2e145838a8def0a2cb4c46f5851651e2377c28b12c10ff614583fc8ddb0a2c91a46eb85164e72153c28b054d1b4e14592908d7b0a2c84546b985161fa2357d63900c11aae969806084970a2c12542a3854601822ddc5bb00c11a9e14593f88d4b4eac03046a385164e7a34fc28b27ad080e14582028d2f0a2c974469385163f52345c6a500c10b261648060857b0af4030423d847a018215cc2b900c10b161628060855f0abc03042bb85760182161c2c300c10ade15b806081b7036c03042b185620182152c2a500c10aae155806085530aa4030427f84fe018213ec27d00c1034e0698060848b0a2c122428985160a2216bc2d700c10b4616880608cef1a9c030423f847e0182166c2cd00c1033e067806081ab035403043bb913e4eec3ec8163115a0eea33ac781194e018206cc0d900c10fee1fd80608ccb553c030465d882a516a06ec01701ba16cc05283f2851b060c668828d1919196e26b84e52699193e9f98be9053a390c7a385591ec118d67a78e8105363b9a314c6890aed005600a94c081f3005407c4627802a2622141c01505050fee00a83fa8c470054a204605802a181230fc01526650ffe00a83fe8c330054b244401802a10021ebc01507ad184600a89ee8c030054b6143df802a0f7a048c015012117fe00a89428bfb005438a4189802a06222f6c015248d023600a808c835700540d545e9802a533a2ecc0152a89172600a962e8b7f005484943ad802a0eb22ddc01527f516e600a89e68b6f00543a645b3802a404a2cfc0152505166600a90a88af7005484244af802a12ba0f6c01503d915de00a862880530054014456baa0a2c52283c6132b1911b600a846c89af3a0c5ad8ee884f709ec030448185aa0b7c934435586aa3a0221dcb4f01622b0221cc31b28050d0615d8fdc859f02c448741e78e3a08bc1198425035a0eda039c073192e00442b5822d0466528471940738ad608cc116801129420d2a019c231045a135c9758060804f0b3c72e80608047171c8d8401d802a08c40394015803a00cc30f86190c221aa400a93b50cca008c4b9899312f614ac34c853f1ee5008e05886110c3200549da8665003a187c35480331266) (ReplayFast.packedGroup 6 0x153c0c381c3039e028c22b9497075d028e25b85370bca153c03993c3232613bc32092bb014618141618bb91ce90a3e88b844b039a5342145cbb30442281442285a70bca2eb429780bd0d320a2c29d846f2baa0a3c6ff80df2662204a147c54f2b5a40249b089a0851708845028bb3175a1a6429782c114763dcc2fc8f8085032ed45d9872f0eea3e8c3c340bf90c602fa0fcc1f927160bd213bcbff01d22d3a05fc9d9017e2bf2124c22f271a16fa101c2090e0907a603f80ca836b0b7416a4097812e1fac00241a785be0b520cccd6f05163b5a0c1c6890cfa009a0bec9310162263a066c0b113c61cd405889e3019a03220a2c3cf243d03e62d385e5263a1b7c3fe8200819b0f241b981a7141903263de89c280ef017c014406f83d21cdc8e4943c8057235405888ca801b0044037802b001a153c0048ffd0b96170c27a80b700ee17e42a785cb0b8613d406480b680ef0bfc6298c59098a3152015c2bd10a20044559802b177e00ac55987d7001a153c43d400d802201dc006854f00123ff45ae8645056901de0068851057900362a78555001a01dc006854f00123ff400880cd06da2d72066c00d06520044015854f00123ff411685cf0b1e2d7432480f880ef013c1b58198801b004468785cb0b86153c0048ffd00ee13d40a28011019a31446819489099600343788d16819b00442e585c30a9e00247fe84f5005605f40668c5082fb0b64004814b10b903362a780091ffa1f5c0668d03177e556a066c54f00123ff405887d71a062efc066414584ee00ae0158077802201be7cb8d0a80570044015854f0aaa01dcaf3806e80ef154c2a792e280df00ac0378203057900ae1dc854f00123ff41a2801106ee0d7c1bc806f057a01dc0c1802b0162345c6818b5d18a2337c63b82810c6603040aa8bf901021eca03bc645057a091c00785cf0b9a1bd416d83f080571914123802b0a9e00247fe82291a062d746288cdf18ee0a0421b8b0b013a055403b808102f901be2e1854f00123ff42e584f5049100260048053036a4a8c004901500de153c0a2828e836b0024147854f247a08b426f806f0022162c2c184ad204e06d2147c0090a9e053c9af96d5051e48f411685550c0a01bc0088cd11886094412f8ca4851f00242a7923d0b96170c2a084f280df0024b6a80530a9e48f4325822d0b9e15545b98341051e0a941d1849700de0b9417193a92c4a4e32037c5cf05220bacb12806e8523162c2c682ac851f153c91e85cb0b862dcc15d84f2828b119415c403d8a9e060c1488465051d0026008803d00123342006cc0301622c52004c00d002200241bb836b028a0a9c677868f047e08b42a9825d1a16329432c8577058a09fc9d442c585f631ea153c00d00120dac1bb858d0b1e31ec1d982a705da060a153c00d00120ddc01e801119a233bc006800906d600441bb8145009e343c164826f0b1a163c1d98c7b0b9e172c2aa82f901660f5c43f41b599a2344c3658d06807b00340a2823f00120dac1bb822d054a0af401e8c6504ed00f601e858b0b0612ac00481450b9e0a9415d804f045a172c2aa806300520b8c0594145801a00241bb838306d605140a7c0111a15051631f82a6807b0034004837706d609da004c0090b06162c25380110bf23472004c009002200f45598cd0807b051432486eb00120514324801108f6340c6688d0f05764ebc628818312be027464f4009802211ec1168009029e060c0da92a5097e342c2508c771a06319c6878d07007a18bc84784c5250e20020dac00d061a0ae20a7c00d061a0b1415c4009801a05142c1858b09560024324801118a21d2c008800918a20c341648fef036905160a7814510fa162c2c18f97057612ac0a196c8829f053c1c8c01119a1053e0a2801116ba0e440a4822d0aaa162c2c184a7094a1a8c0a743918a9e0c7450642c590fa4d5a156c6632751053e04285ba828b003415c81450a9e00442c1858b055a129c255887d016e0b140a785f91a7d0b1635382bc855b00341568ab3057300445b142ad90fa0044124c54f028a02dc687814f855a31420a2c01116b900360a7869f0022154c2a792e3029e0114a388145001a053c022822d0aaa0b4c124808704fa00a2124c00d19a2153c21c83cf136633f20a7c5830b1612ac00884a7001a334498285f906361002006c54f0aaa579c11685cf0b9a154c2aa858b0b1a163c2c1814f0956129c31f86bd05720a9415e8249001a003c0a882c50fae087429d85f9021a0e441f9834311020b941db4881a75219641854391a60a0e44200888102e110062a794031a850b160a885cf0b9a088c20d919b0aa615541a1858d0b1e0b8c17383b6829f162c2c180452cc612940a782c528c2173c2c7919904450b1602285cf0d3e0a942e58145045a1554043802901660b8c00885cd0aa616342c782e7080250720a2c58b0b0605147cb82bb0d3e12aa0a2c04b0b16160cb33858b0b06598c252814510fa5b24162949f19a2345c2a78438836b343c0da8cd0851f31441478cd0910331dc68b835119bd21f62a085cb0b16170c2c184ed09de129c25286a3059121ee54b80b114a121e60b88a7490eb3b245948ee690e7340452a4731831e5bea23bc73109d65b2a084c47702121452436c6830df12196609902880df163c2c5855500dd21765de9437008a0b52051d6c9179e))) (q (ReplayFast.packedGroup 6 0x4a9c34183eb0df20df4a018f5a807b00442d7873f2d92179c0058021004e0a3438b84e9254e004437b93f280430044010801705f62f5c38a804b07ea029c1ac893d007a2d7221cc01121e2088a202c4f107e248cc153440180221bec7a943f180224cf21f4c01117610ca62c6832887bf004468e43d78022341a1dfc0111ea903e600880f88767318c6bf40778082028403b4143828601b21d1c67d0b7a1b121c3c6130c421aa40ca43838d061fba0c9c5a70bca004413d8751067a064a07cc0f91de107260e492e487033bbc14e8df686ff3d343668ee886ef37c46478ee886df0df4039435986d657a21a0c6830d710a6e14d8f60866b0d64742429b9d120a6c77743298b16154c3ac43238ec2543a17fc1cf20650bee00687f885f315147cf42d1a5ca40620b2c16503c611620b2c1651579061e07d85d882db10940b640af814e02bc16841798b321dca0b6c1ad0f7d03e607c8145802237e207cc29d00223d8a056c0f9015a303417d857116062ecc0bc94030e0a00447a98e47032e14a41108a2281f30bec07d8bb3160600442b880f9181a1c14a018179028a065c72341459606446c4308fb30a3a05142b78221144646cc6198407139d05162d7911b10c2214c28e80111a2e44c490c837108ce1ad48d08c0281f303e410e80fb028a546c2b841458a9e169c07c913108ce1c742b7822114462c0c0f0851d01f617e4a1d40f997662c0c54c816d0b4a0f0c0c380f9028a15bcb8182f914ba14dc2b842f9878616940b69703080a2974074836e830f17e41f740ad85f62ecc5818187153205b42d283c305f2087c2b79703227a02b452e878d080e229c5d980fb02fa142417f86e729fd0bfe2d385e52a624c742de42f997662c0c54c816d0ae203ec0088a2304460be42948e3f1e3e21c438e81ad24323efc30382f520f9061e17d857101f6169c2a78b030022088451182f90a52061c7a691310cae2e2c33542fb85f6007c58142fb81f6546a17cc5a70bca02c40088c030dd2281a0d5c1ab0bd90bd61bd8ff8815f02bc7e442c58b720eda0eec46b04d9067618d831d012106561168231004d03de2ca85870e9a1d040ee4049883a0044ade8c6d29da1aec0248b99105a0fb417880f706f245ba07bc567083a0044ade804916ea17e4a768c6d0d762e6441683ed05be51b417890cd19621b9c332874707d21cf419a818d032a08840a095ab0fd20c8c1dc819d28b2493407b85fc8483176c8da419d802218d427681f30482067418a82bf95fa148457f419d8162002c15f9163033a0e1a15fca950a422a4a120ce6904b63a7a0f9c9c501620dfa0cac18d057e27c4b644049a9da19941628049166e1bdc06ec0111dd101260ca8665058a159c2fc85f70be6107400895bd28da1cf463680490482192c32480dd09e207ca024c6f700220afc31a818d261e013402482f509ae004480c93f285eb2834005852916310b160ca82b380da19920cad4ed0cca065432486410c760acc160c01109ad0ad62b885250ff50656a76819505670b7c07f41958442159c2fc85f3083a53b4332873d066a07cc66181950566192c3b684ed0ba60e02159c34d144e0df20cac011032a0124021824113e620e20f9c41d002256f439e83352d960e0419781f3208e00a4120837d00920632156c52915850a9e294853117ed02464ec880d140a0a440488a0d0b3a276414089ed03c206941e68a23051e1bc440540918bca0a442d787c5051e063c048429184460a0610e828114260a9c148428193b20a0450682a7144a288c4068a05043a03240b790ed1b3e0ee420383be854f0a0450689d914460a9c10e80c901da14345be42a794260a0450689d914460a3c96080c885030a9c512828105590a9e4ec874f054e284c00f821d0192169c2f283df0dfe4f0c2288c70854f1d3c15382ad843a0322140c5a70bca27645118a0f140a03b45098281143a2a7c63842a783620a463ba89d9144603249608a0d0bca169c2b1889329c6032450f8a2513b23dec45f904d2cf22834b278a22851f276451185e314260a3c10e89ed0522200c5024291850228742f2854f0b5e27642f1818f079a1cc44f4824f222e0eec21f905100e2286c51288b70b4244c44238484851f27645118a13141a1bc42ce854d0b5e1cd42f18281115e30bc3e08a1d02c622b445b88b3140a179c12787cd10d201c42ad821d087e27b49679273016a12c4277851d0a82475450d412793c2049a140c9d925f222cc43788b710d21f34456904d03c6177c34c84c1259e07f40b18281043a27b4a1e8a250e3a0a3c506854d0de251bca7a428f834a16bc3bf850f0dce0774145c3b90e490a064ec92f9116621bc06492c105662832051c84501462ebc1408221140a14a40c38bad05161f520c3c5e52baa153c0398541222e112c83e8187039a12a42f4863b0976497c473428b8bc202f44b7896902c6212c4cd42818502088414580fb0f850a2e5028bb301462ebc5d58525108a169c2a7821d0bf22cc40f080e90a0a2ed489891710a2219b471042819756028c5d788450b4e179410e85fb04422cc4502854903c20a0407d89ae8147088450285a70a9e0a2c1478bab0a62028c0e681c7275a307c5ee83ae81470884502828b051e2eac29885a70a6e153c051877f034a307c7c6903881470884502828b051e2eac29885a711f6) (q (ReplayFast.packedGroup 6 0x13e427f878f1fd61e7c7a7960101de1304102854908f61f94041402b801e01da009c0370026003c5eb801100563c8c01d86b50f7500ae00880370026012c775803b0d6a003c687826904ba3d5c6c68eaf06b22db4a1b83070b62069424983ab0b2d004e0088eeb006e08b400782d300b636340098f2304ba3d5c75796630d462db432c82ed034a0ef41fd4013802200dc02d8d8d008a00ec70f8eeb1be6044c007801300d22fcca45834506be390c78a802b01620a040ea8222805705541158035022600ac04d901b0f2a1ec43be817b00ae06c40474069802200dc31f8f56802700447da8df31dd6003c37586ef2daa0c3c34f864f141a004c05f405b802200ec70f8eeb1be6044c1698037001e0164134825f005a3c8c7ab8eaf0c7e1964176948b00b6091418783cd0521016e0088e430076387c6f9809b006e08b435a827b04fe15dc1c980111e7e003c0158f15045605543bd879b01de08140fc8c6b210500ee008803700763634034805b1dd60a6c169405b802200dc01d8d8d00d20044007806d1b1a0b8c757805b027237cc16e8ecd0cf2027413a9387100101a6008800f00d23bac03bc06d057501a6008804b0142003c687826904be3c8c7ab8eaf0c7e1dc4034865929160e841cf91b90cd6127c24c8bc701bd00ee0088037001e017c02280931eae1284008803700763d5c1ac8011006e003c0229461045a01dc0d0805f012616c435a8d0f0c7e1dc4249849d25ca06142cb9331178e008c9fb868d0dc215da0dac143057500ee0088df3006e00ec0da800f00da0a94766809d1e9e0114a30805f012616c423d8d0f26da20047f38f57093a3d1c01c84c7088a18cc7b081c705a106d6008800f008a343c77582d305de3abc12e8f571e46072c537403b8022003c01b804500be024c2508f56806f004474280370076089c6c6805f050e06d40c6428780222ad47ab42278022099412d8286827300443288226809f14741c7403b802200dc35a804f1b1a0a2409c803b1ab904e6008832a8077004474281391c8600ec007806d1a1e2ccc7a3863705ba0b5402093eb039611ec80c8f61066a1f8c8164289802200dc7428f2304c60964143ceeb044f0b8c757404f8022013c77580371d0a0b8c1134279801e01b2027c01104f100de008804f1dd600dc6c682651d0900de008804f1dd600dc13cc6cb1e9d00de008804f1dd63a1401b82571d5d00de0088037165a3d5a027c011009e363401b827905523b3470f88071eae20047ec80411d0a003c68782870cb250dc24984a3093a30047a39019279200fa143c0110d6a003c6878eaf061609647918b3b03b619b41ce8d7884f300440278d8d028600da027c011006e387c742800f00da013a0bfc4ff1671013e00882a91eae00441338f2304b63abc1cf8ecd1a1e0e841cc8393280209e4b448f4e806f0044742818d05aa00dc0bf804f1b19089e12d8eae82ff521c196403780221ad46ae8011009e36340078e1f1be63d3c08a802b09fe08c401b809b044a1ad416c8eaf00ba03c43ce879b1fce1df43c98b331e8e13c42638a2d089203141b281690086390a027c01104b60b64757400f80220d04027801106fa003c16a834105b23abc063c25b1d09003e0088341001e013e0a58d8c801f00441438e1f06fa37cc04d834100b200b47ab863f018e3b3415282d905be5b5435e82471d5e3d7c7a3800f009e089c1308651086e390c791875706be3d8478a863302aa1b648d787830ce220549bc8288818f00447ab863f06fa37cc01682871c3e016404d810f2d0a3abc1308f232916390c0bf855706ae3d842ac8f47202a48f41af84c11e2a0554b6a8229018d0d5e1bc844082ff05fc190834082ff00447ab863f2d0a3abc1308f232916390c114837d1be600b41438e1f00b2026cb6a86bd0eae3d1c1a2835f1ec210dc78a81550eee1ebc419817f010240b2063c0c70f2a1e443be8ff706ad0df60a3834180220d047af8eeb06fa063436581491e9d0df60088eeb06823d7c1be8eaf04be36347ab80110d96521c7a74359adb20aba1a0c01106823abc1ac837dad0a0cb21acc01106821024757434180220cb41a08b1303190d060088eeb0282097c6c6432d80223d5a143c13d050d0cae7a786cb1dd50a1e008813b02660b4c7a78eeb05ee0a1a17dc6f10bb6537214dc01104be0bbc7574299802202c405f96c92d962732146c0b105020a3c11142878d963d7a0e8c5d10b8e15141c58bc4807b05242fd4021802201b401080b103a2063401e842928061c141c08f60807b0044036802103a2063421c803d050e00cc146859900910a3600880b10c96192437b8eef1ba602ec14641d1802202c421c802100da00f414385af0e7a3f8cb65834107061be414c851b1926500c0e883eb09b20a6c195876100910a6e00880b108720084036803d1fc65b2c14c873d06820a1c37c83830b5e146c64981d107d61364a01864329da16443858405051b256c51141d18022500c1be832d03a22d2a01ec01100661cf416988390c8a1d1c2ec402180da004439e84390b5e1cfcb6485e70016008401e80a5179e1d04026828d0fb64a9c5ae428d80221cf421c803d014a2f3c02687410b5e1cfcb6485e70016008414682fb0536442c38242fb80221bdc4d3428d802202943a0873d087216bc39f96c90bce002c01080b12062) (ReplayFast.packedGroup 6 0xa66010827a850b08f40c641d185a616f432286a8829f19b402b40f78d32000201bc0f70162053c5868037146a05c20a7c7d501ed00de07b80b1006e1f445774037806e03dc0588795161d00de07b80b1029e2bbc3a781d1082a1dd401b41d181ee10343ea414f829e0874110889301ee32bc469414f81ee02c452580f7016210b4877831f11a6087c4ed40f7829e03dc5a6821d07b5053e0e880f7169a2bec0a78bd104f61a7c40686651755053e0a78a1b01ee2d345fd8afb03c6087454890c7141e27ec5fc8bab17ea0be47cf837117f9074607b8b4d043e2bec50d80bb05322fec57d869b0002074454883db07ce05145fc85a70709074607b821d1699053e07b821f169903de57d81e117f625c40e885af01ee19b41108a1b063a0a145e8873513f6027c0a78bcd17ea17e41d79131054e11d4a8d86c30e7217fc34442858e3a53bca3686b5104a0a9c26440f783a206945fd8afb17fa08844068a1b17560f341dd8bd1082a199407f832f080602ec14283b101ee051217ccafb152207445a6821f14360f6c17c85f50fae3dec412934117ea27ec5fd47d78e222a44460886f02e50be610f8a1b1f3e2fe417c8bfa87b707445a6821f0bf21dd450d85c1054e025a17cd2c118d219945e841d195222bec1028bfb2a7e2eac6e58bf903a200f62d385e504460be461a803c83a32bec54881d117a22feca9f8bab08061e545fe41d195222bec8778bfd040a25c45fd953f25822eac5fc85e50b4e593c7e891d10e3a108c26a80e707b6330c2ec86190fe21cec129830904460c840a381d087b72fec5fa869907b600023eac7d50162292c10e88d28fab234c1e4821f1126547410f81f711251f1629896048f8717e404947c1862e01b414d403d8b4e17947cf803d02a219d23dfd5ad28d24d842bd91708f7b008433247b38a620eba3d8c52500ad1ebeb6580008f3f1dd47cf47958e3a0122255c29b044e11fc255478f808201140c64753831a1d4c013478780fe024a3bdc05b023a05121bfc2f1004d0046008837e870f00441c3429780220a5a3bbc0110fe50dde0088376832b00440ca477180221f6a3acc01110e910ae008842a833300440cc41838022060a3abc011176d1d460088ba0838300440e0474b80222cf23a0c01117e11cfe00887e8867f004419f47378022203a32dc0110cb5106e008841a89030044240446d802211b2396c01117450d5600883548067004401940618022018238bc01117750a0e008828287f700441fd46ff80221d420ecc01103b1105e00884168df700445f546f580222fba377c01116951ba6008872c8ceb004433a46df802230fa32ec0110cb91b16008926e8d730044b2142d380220b4a357c01117251a7e00891488d1300446ae466b802239b21a7c011069d0636008818c8c9f00443574635802256f2317c01116ed181e008934c8bfb00449a745ed80224cea2f4c011263116f600888388b77004445e4595802243322c6c0111a09161e0088dc48b0700446f8456780223ab228dc0111d05143e0088d088a1b00446fb44f980223d4a26cc0111a2d135e0088d18899700447a544c58022361a255c0111dc912660088f44890b0044754446b80223d0a22cc0111c3511160088f48888300447a8442980223bb2204c0111b1d10160088f6487eb00447ac43f3802237d21f6c0111e490fae0088e4487570044758439d80223a1a1c7c0111b790e060088e7e85ab004416a437d8022356a1b7c0111ce5009e008802686cb004478843598022355a1abc0111aed0d060088e3e866b004468d42cd80220b32196c01107e50cae0088d8a861f00447ad430780223c82168c0111ddd0b1e0088d90853b0044731429b80223b9a148c0111d550a360088dee851300446a4428780223a0213cc0111c8109760088e0c84b300446b24257802238b2122c0111e3d08ae0088dd2844f00446b741f9802238720edc0111c11072e0088d1e836b00441f641a780223b220bdc0111d2d04e60088eca823700447604113802235aa077c0111aa1038e0088e1681bf004476b40c78022378205fc0111af5027e0088f5c812700446c9408380223da203bc29d000101a634d800080b70044778405780223d32027c011174d012e119836e80770f1caf5403780223d02015c0111ecd004e0088ee904ae3a0a007c01116850006008801300023d7c007802b1eae194c80c90111ec218f451193c301c500ae18d8001058d004e027801100023d7c0098eeb1e9e04846f9811b1c3e048c6c6800f1c6a3d5c015821d026100ae00880a126c60bdc8c98027093a2ac2009c01100023d7c0158011002637cc0008f5f022a04447a78d8d006e2cbc7ab4037802200040d38f5e80570bac70f4013802200ac6c680131d5e003c03b80c6805700447b1801100263abc13c8011057601040008f5f001e343c01591051eae076c82980358ec21dd2015c0111d0a09647914013802200041728f5e80030044009803b1c3e00dc01581b51be6000408a838e80030044007801300da00ec70f8037054a3b34000967b09fe0e3a000c0110076387c01b8013001e00ac03682a51d9a201c4028feb036a37cc04d86b50002030c058809129de0a32015c011002600dc13c802b054a3b32015c011006e004c01d8e1f005609e46c68df3005a044402c800f013e201cb3d8801100a))))) (q (q (q (ReplayFast.packedGroup 6 0x191421b803902aa0d4414f8559098203040c086ed0f6e102433c878880bb092c1ab82c105120a4c089809d04521d0414b80f9098a10dc01c80170d2e24041ac80bf02aa0d241b7805d027603ba1b7c7830fda20543018fe084970b04149874101f2005c125836d0d7a048a125c2930e820a5c12583590582044c144829f09825b2a14fc0f9098a0b1c087809d002e13dc419879902a204ec1f4800501de017407884ff16261022149c01700da005c16e80ef05b2096402e82df08121944144809b021e091c6e78004848f054400b412382a20fa207cc01701f201b208fc005023e116207cc017028e5b5407c8001002e120409186c702a21cb2091c3f3053e0e7207cc29301f2048c32196cb0fde112cb6a824686b71dd41df42c180da005a149c0f90c86005c9d8844b002e0b64b6a82c081f3048c321801701f23ff422e84df09ce136c14982d9058319b402742938716091e988875082f705ec149858681f31b4c07c4189827e01b207cc1230c8603e4273818909b60e2c1c18ff30ea108ae378800a8313190c07c844f048d047e08c8111051903e60918643002e1c9c9d8923d20521d4200bc0f9023e005c091c4e92d95005e07c818901f2048c1f48017023e18e4010874b01421bdc2558391006e534423b82130219048e08f882101f1047e37b80f9023e5b6406e411f8582047c007873f0ee2048c010826500fe0e7c01b83a1093d048e08f802101f21d2c05087150e6e0bbc00741218a620a6a08fc18901f3047c09085f901f1047e09082d30002047c0a982f7051d048609083770246047c2a38123023e04f409085bd21222ac41824123824216f4b6a81210246047c3b185bc82471a9c1f481212daa16f2090cfe310da1bba015c3bf0d9600aa08fc021023e1dec01085f90239047e18b822681e703cc1fa411d8242047414d811f04550476091811d05190486113800502420a22192c37908790a76a448269831a19040b9411b817e038c02c811a8197032c14d411b81c6046cb4583ec8197032c1348244851f0d6c366829c8313051c0a0828f000205240088325028e050414781492d0a2c4c000835b06de10240c4842886df1b1c000435b86b60a6a192c14702820a3c0008149004e003c17883250d9a0d6e3648440864b051c0a0828f004e003c178800102920a6c14ec6c708510a3e25f800f203a1bba132c265051e089c133829c851f09a4131837c84cb02fc1b7826501bd0976077825d04b6076a0c4c25f0755004e009856681e71b2406e4015911e21bc00a8a9907964a3c8af86e720fa303200ac88f10de2234820828f002a31044aa86f114ea1c948d483b901e62a0a00ac28f11da179c2a085ad0a9e112c83e8a9f0dce40ac541872520b21cf489c89b3002a0622147c3cb251e2df41e9428185ee48620b9c18d28d616f2066c2bd09e103263e781fe812311bc01b4021819a024414089ed13b2288c0b98a052a7e1bcc064828f0042106437f8325067a0f04a7f90b3113a283440b835b040105ce066809113b21ef406681730192169414089ed13b2288c2f18a132582283421c877f02c60f2cb814439819a27640b980c914461b9c68a91a882e70334048910b051d03360b988f9019a05cc47c821d0fa2237a0b9c1730162184421c871113c91846058861113ca442c69346118e2205ce058817313ca1c740248d2682e71844309821d02e60322309c9fd11bd18461e395248beb1ff490f459b8b5a00da2c6d603006d161628e852b059915e617b82eb0b7915265a880b1158500f62f2966f0079144652680b11525136658e80b1181510ce21985df14ba2bf2264c7110de2176c219c72f278a4832216c54f00123ff20deca99181a06f4604440d8dba1b8c1b343e987d2100e25480368097184c11686250e02012a1f3caf301622f521edc71d035a40f2099c53f0bce12dc7d085850a2a039c09991d109de1a543e943bb8a7a11bc1dd871d0c210eee2d4808923e10ec697e84b50fa611fc7d988fe870b035c290858c86230c4433242438b56090c217827b0bd10d764b495a2864712dc166d259006d0a6639e841d04f60cb42e985e90dfe31b419080d90a8a193c16684ef0bfe24f49e9901484770b5c07d4171834a1c74a8d91e12c12039c23387c522a20fe204bc21d029e0a642e0810f012e0dc42a44097829e05c401b85c115fe1494087809682e3053c11d88fd029e08ec0b880370646300c10f8281238615d46064323843e06c40a78037050201f429883712c8908ee11d821d029e00dc0b8800b0b3615342f18735115e1bc49608c2f02c601ac45688b72afe21a4549837310b2156c2f383b90af210fc07a8371096213b427784bf041508ee10e823a8533087c140423b829e087c140823b006e14c42fc809684770d7410f8f9f0b8215220a7c21d01620a640b8823b006e087c0648531063e0c9c5268371029d0be63e180048533087c0b880370866033211dc0b1006e08745298433047505c64208299016205c457b429982e22f6407680ac82e300dc10f817111f20a6410e8a8305f2039607288490cde1e3445188ba85f317045ea429982e2087c47c8037016210cc10e8a4682e3087c14c81ad0e3a43a407694ef07de17dc288817106463efc379870509b10a6601b82810d3e0a642d0821d0d3e292403e85c104f61a6c18b884315fd) (ReplayFast.packedGroup 6 0x23402480b10bee088454c85e701a3158c01b4099811a025c2b780490162005401082211532067c01b80ad013200f4606813301a215c204cc049016200540108221153202342a285e7006e17dc04c8c0d024a13bc9aa801701b1049602480b1002a00841108a9902de153404680970ade067c01b85ef0b4212c42e884b70ae20ad423491710d6a140442a88571f664b5c2c087210abd02662f38562811b00540108049016202b40be85ad0a8e02642f381250016153c2258cc3011a325426a815d0aee08dc8bd84bb0b71049602480b1002a0084110821f0ade33b454c4099802a008410f80490162300c2d68015004202b40be856f04422a6404c81250be6059c005854f2d6a13543ca842317b20da43f8861904a645ec0d485b909fa0c2c184826f04fa0c340db416787963212092c015004259bc2e3905c81330124058856f1532026409288991819049602480b11806030400a80211532026409285710642148405a85ad015a179401e8675064a0f2c2118f2a824b01242b780b115320054010817d024a0eec005412583c2461c3e98fb3096a536447f4099809202c454c856f013217cc02480b1015a300c060871d080e02d400a80210a8e16b40be95c1064215c429083cb1916002c26a8675047e0c943f892f51db23cc43648f2e8133101c00a802102ce59ba00ac015013204942b8810f0446546c2e881bb006e16842d785f902e1049601b856f01db03a4454409988461c7402480b1002a15bc08780ad02fa53142b885290132179c2a08223034a0f3487d949112da0ef419882510f8218143134099809202c49368c02802b012405880ad02fa025c23d80ed17b2078c10e8a990b4a17042b88529063a01ec1e5801514ba300c0f280bd09664d0c3d287a71abe213443787f5211207ec42d84d304da06fc3189208802b06b438e80970b5a02c41b88015000a1b5436b80990ae61ad4347802322e103fe0bf802101fe06040bb8049016215bc092820c83030124058821d153205dc0bf8021033a16941e5910c81ff01240bf80210a5205dc35b818106220acc07f8665017648842b790e905ee1dd47834181803e01220bfc1770d6e01240588221043e2a642b7875517b205fc01b801f062211e20bfc04917ce10542ca832f003d05d64458b7e829f14ec01b4049809205d4581814f13fa05da0bdc2210041053e024814f02eb08742b7414f9606012438e87d115ee51b4a7685710d6a08844e380208093294c581817d029e05ec2b78223082a0f140bf81770e3a53bc20980490d6a15c40c087b921123f4442988292a9a0a640ba856b0b7505d60a7817b0ade1054529822302fe05dc38e804916060f141f78181211220a4aa686ff064217e418d873302ea0e4c76c4181908a294c0cf8b03155e20dc58f8071002e064a0bfd0dd160505ee0a78a531606087c87481ef0042039c1e28e6f104e15c45cd8176829f2bdc5298b030792053c10f8d530add053e0bd8021044617042b885290e3a2c0c111814f035a0084529807b02fd02660d684230e3a15542e685cf001202648b8919b008215e20bfc5ad05f20ebc24984a107ae165a0bdc411160505d6102822314a6067c581817d079245e4861817715ee104c2b58299002e05ae038833882d309fc07741558446017c5b68c3b103104fe0b58818824716c401b41138c6a0a0a07cc41d050503ce2978529162103be30e86150c1a188430c81830b7a009c07780f30f76009c30a90290eea3a5479b82631e0503ce71a870d0d1503be013861520521bba04ec3b318c61f246b0406d8cae194c28c405d831a009c02e873f014a05043a6405d80e2005a018c0f3000100b62de818d0d261a0c1c54017802e01b40168147002d00b607c805d005a044c04e812300620e040ed80ef027e0fa42f686390d621ddc263847f0136044427f817f0f42208c299413f806200b404e805d0246076c0888247004103be0188017022603bc347830d04de0a84404888d02e903be089868301f21be41f44031822604fc3418123013a017407c802d0062005c12d823900da0b6416f804f04ba12141d583fd013613041f280ef052104fe04e8113005a017412d86f5203a05ea091c0170312044c07c886507d1027600b809d018b043c036409d802e00840a8805d005a0e3c07c811307d2096c80e8586805b03e4160802d02aa0fa2016c113005a02742c1402d802e03e401680c502aa01b2062c0f9002e0fa4036813f03f100b602e80f9002e0444010812300ba04440108113005a02761f286a6805b044c353811300ba060404e80c5002e039c18584070d7a214434780f9061a00b4235829106821b5c1308897048a20bc480866d2b3210c40b484f8805b005c073830b080e214434780f9061a00b43688897105e11141d583eb08fe0984218803707da445c480840502d3156462040c582261914808402d89820444010809b00b200b435a817f09fe587c3ce879b201e3f9c3c980c5016226044be877d02d219447f04169890a095c23f8169088506067f1811282eb147436b41558cda29bc2a385ad072d044e00b80f9000201b40ba81f281df11fc41a817e813b03e404e801702a201b202ec0f9002e0a4c3a082c100ba09640a8809dad0a0fa202ec2c10526044c14b87410512092c1ab805d013a21441ac409d858e1b6407c84c50c66)) (q (ReplayFast.packedGroup 6 0x1c496542b581b209ce552917083ef03b42ba81908337158c0c0419181ca087c40d8223002a1bc40c88aed114200520c8d6e901d9039607681f7002a039440d8b6f10d61e340cd40e583ee09cc00a85c107ce03b42d38a0f0f0a0644072854f03f60a240d6871d09aa186411c8596832307dc139801501da283c3c285a70bca4eb483b90f70be90156987819120b24cac15a805484e703b4114c1b10fb907de07681b10fba2bb42e083e70a5203b40c1c1f70f4e223c8f789ab16fd05c6031834881db08a413981b302f603b411583b302e2005434c82d707ce087411180e90ffe2bb418f8423078e060c4e78e4e8307108c38e81a50baa03ec39c9373079a060c4df8e1885af09cc0d980ed04560054a8d871d045206941d981fb0b5e173407d960908ce024480f8c1f05ae206a0b8c22901da08ac13981b303f605c41f3814f002a55fc40d83ab034a506c11d9170875705c41f382730d8606ca0b8c015045205ec0b8822301d203b4115827303661a643ff8aed063e17e4a5b86b51c9d05c610e822881db08a40b8815d0a6e0f9c07683aa82e308a413981b3043a088c1db80ed07ce12dc0bd85a10b5e05c2076c22901da05ea1dbc22902f6179c10e822304e606cc1db83e701d216bc0fd8529063a116438e81a50a520eec89896092b9a33521ddc52908ce08e4123878b021a1ad425d80a122e213cc39c873b071617fa1dbc0910d861c2a1d9c2290a5e05ea139c3b315da1d3c00f8229076608740b2822304e630f41db427384520ecc10e81650446073413983b78452206c2ce8aed0bba1d3c2d7817b002a1dd450c8505280a0f9c34c9341045509ce3a782290b5e05ec2f28731135200543ba85050bf60f9c29b8272876708a44fe83ab843a088a1cfd0530b2e0d24149439d81220a5c28c40758d3601d400043978cfa0e2a1c9c31306720f9c266822a871f1ad419143818e8a00521bec2470b2d0dbe11c82c686d3024428c4331866203f409943598216466a1abc24b054215921a8c03727da0b021a5c0910a29043e08796588693043c9e04343821e2d021a0c10f179d023e087808e821b043c0864299821e50c2010c29900410a5e14b8020811302240104085810a008206cc0d900410c8619080208673151401043318a720082189c53f004104d609a8020827b04f40104149829200820a8c1510041051e0a38020827704ec010414b829600820a6c14d004103f607e8020843f087c01040cf819e008206ac0d5004105060a08020826f04dc01042658bbe488a0aac13702a901be2f7806e8197032c13242fb8b3a0bea0edc42303b50c4631a846c85ff0d8417f42f988f6118a167c47b08bd00de2568036858f129401b42c1894e00da15ac453006d0ace24a8036854f125c01b42a1889600da14fc44f006d0a662a18036852f14f401b4089811200da14ac491006d0a4e24680368523122c01b428988a200da141c44d006d09fe22a803684df124c01b4263894600da130c48f006d097624e803684b3128401b4257893600da042c085006d021e04380368117022c01b424b8b5200da123c473006d08e62388036846f01cc2bb422b97a602c45784229950602c45234223929a2cfa110ca950162293a10ac7a3153506ce0d98bda842325d40588918841b25f4058892083f70b3c4ac41ef92fe02c449141e792f202c448e41e5930202c4492401d8e3200720cac19507f5076eb5683fe837b09ec07541bba97a00520dbc5691d2905fe0bf8bac835305dc115419d81622cc400a8a0f14b5062605887852a7e2a0a04bc1ad0e3a079c04b85ad08de410ca6883db2c1218f42a9859f2431060e1da83b7079a0d0a0c0c0370a8e00820bfd10b17a505f6abf801482ef179405889e90de6028a0b3c6f1002905762a08036802300440004153869604ce0a98020824b1c6c2cb40098d46162c00492a50a2a049418982a707ad04962e785cd0fb103fe25480ff006d03ce10880f281ff3bd46b9847f1de503ce109821503d903462c789b4815b4d7c00b40998a5214bc07980b117fd01de06e80770b0502363518016809319143754015809202c400a81770e221dd4046802101fe15c404c810b130a087401b81071531026600a80ff0ae202343ba85b5009215bc0f080b1011a008400a80ff0ae21dd40bb8711180614bc05e8099006e1684056822301a210fc9d693c302c61b9c87187c70e45034602480b1002a1dd4056808d01fe15c40108c030a5e02f404c803702ee1c440688163031e480c5d9889d1c4d03464cf866d1c0502b602480b1002a1dd404680ff0ae20084601852f017a026401b8295181902662d68672811b00543ba8049016205dc388817f0ae2087c29f82210ade3e7c54c8c0d007b067c87f4015809202c400a8021011a00dc04c8c0304422a6401e8503181900f602480b1002a0084046803d04422a642f985f701a100f60468097002a008402480b1015a0494110803c824b0124058808d006e02646018015004204941108a98824b02c40d881bb037902660468037009202c404b856f0b42005401080ad04422a6404c843f024a00f4606813311fe15c415a886708d253a2092c099087e023404b856f009202c400a802104422a640cf85450bce078401b85a1015a05746068ffd02de207c0928889077202d492484f300a2082a0aec0150042) (q (ReplayFast.packedGroup 6 0x17ac01e87350e9222dc3e68b7b02c6021c00a868f0bc61cd43a488ad0bce002c17d854d087e24fc07a402d8bce0ce400c8017002a052c0a0869b000201bc2928089010a0494024802d075a1dd2037c3f11fc61d6200cc17b0162006454a806f03c6179c084406f80ea05ec0588019152a03f4189832100de015406c81330bce12dc8b2867709de011c17c406f82f602c400c8a9500ea2a5c04082150bba03f4189806514b62a4c0d9859d0a9a4eec037919f107e12c42be851529ce0242040c0b101fa0c4c8f086c3096e0e740be8a9280eb05ec0588019152a03f418985a70bca01d48f085d3096e00545a380f7152501d60bd80b10032025454a401980ea006404a808082130c4c00b81e3026e05040b5961c812b0c4c3cf4081803201d403280b116a2136404090ef0365020600b814d0f3d006603a80b10032301c26c903b0029006603a8065062603f400c8017064204cc06c80d5040e0204002866504c1006607e83130296050400c859b011201541b480910d820254163923d1fa6063204ad02914de063200cc14b028200cc03880fd062605ec032827903c608f404a8019021225ac2e885d30d0e1ad436081b904c205bc347818d047e4d441d741b980661a940de83370aed05be058803d04c205bc367819f111622549dd87e7037108f60f185a300e20194058823d0f1e16f413d803d04c205bc0cf82950a32119c243883f10924eec3c681b98372303a14ac6c105e22cd447242798bce49ac25b919d012905be0588951169e05bc9f34261816214ac5a780b714c20ec2103c59b01220d4203ac01504c2078403a90c7001501d6130819f03c2005405885a70bca09e439d873d007a593c7e8820725fa039c203829512fe01d4190837106721da407b8bfe86e317942d38f9f0eba0c241478253000256b42bd42958ba20c4c1ec851684f317942d38015016241742fc951b084613548b8807512fe1fc419095ad0c5a0042130c06501622d4418980fd23c21b0ca61412d883a0c42060c01700e204b400580c10d421bc400085350a1907ce1c2803c825b02c45a78511025a02da0f1c1f30f5d064630f805481cb0a849e1408785424eb2014c0870051035e13d803c80cb08740d6821f002a019400b8665007a035c3ba83df0126027c03d807f042a166c60d92e50016406433440d7843e06b438e85c101ca035cb6d81910b36096206bc1e30a1e0cac03d82210a52035c02b83710a21064611c858b01625a2480c902905224f0c000800b0d321bc49608511072e13e2072c31d01ba0e4411396db00f6166c11085970a52098414d4065843e08740d6806503221dd438e8299063a166c06e839101c9064610f831d00b5019610f821d01620a642cd81910eea041c12c829300ca0a54137808f00ae010c2948099072e4eb413c816f180d096638e8421035a165cb0495cd01a106462cd821f013e09bc12c81911f4202641df43ab85ba0b521cbc5290a622a540858054872b02440c843938aaa172c2e786ad00510df69b583208347068c1be43618de6020a198c6f123690c5611c803685eb14c41eb42d7818a051a162c531077d0ad6300829d80ce043214bc5890b260b1a139c02709d216f2115c24720a600da111c84510f2434c59840a5814a0d020fdd4ef007907de97293508377414c04a41b38cca00f20cdc415007906260488297058105ae29b84b7072e231a092c15d0b19041e048814f0e05032637980c881db1c743554055896e0d2a01ec10700aa06cc388803d01da04940b583e7012206240c89197044506461ac810b287d06261e580ec82d701540d9871101da169401e83cb232e088c501821e824b01540d981070302053c1f3815d045628f400a4107820e049402a81b301da00543ba8f9f043e206c111903b151a5a92092c05503660ce4189822b03760f9a083c05503661c4408380ec81cb09bc2cb403d807a0494111403d80aa06cc38880e5103603b40b5803d15d90496092821e82d7049402a81b301da437410f822281cb015407680e5045601ec19c879e81cb039400a412580f603b2072c055036603b4266877507ce3e7c1c9807d029d01560c880550d7e1b0c1f3819b024a03941508bdd0f61039609281fb03220154072821f0446169c2f293ad20ee1b9c17a816b19861bf43f8416b802a03b40d8878503120f0c1c687cf15d9049602a81910336005436183e70d761ad4072822b27c61a643d7832100c21aa400040618b4e1794316828908064eb483b81410539015607680e5043e088c0cf8191024a0f2402a833900c20c8406c816b066204cc1f381f70a4a0a8413941f781ce0ce42d385e503ee0a84234872b116107de2d385e5275a41dc17a824482d70c6c07680e5043e05ac1114061802e0c540b540558456015434e87ae80ab03b409283c90336213c11581910b4e005434c80e5064217940fd80ed05ae01842a58f390c5a3fcc87b846100aa15dc37e908306c21dfa0cdc0e50322169c2f2819b01d9049607281910b4e1794076812503363e7a092c0e5043e059457680ed0446067c0c885a70bca07ec0d885f9002a178c0c481f7056a08ac34c87af06420b5c2a5862d1fe6015426a857680ab0c842a5862d1fe6166402a854f0cb208e409283cb1e720c941ca86750846033c16242d783f61efa15ac5a505424eb40b182b5002e) (ReplayFast.packedGroup 6 0x46a42a685dd0106135c45688b701ea21a4258855b087e17e45bc893a8033003400f801500ca002c00c871d103a53b435a946d001a02c410e817b16622ebcac1852902e900660328019001a02c40cb805101f6500c382800b002a1b1420d89b30445019603a806b001a019402880190832064a035c06b00d9022e20e86fe80eb5b6c036c0490bce00342d380e524c226ec0328051001a0124072806d00e651942cc9261010e0a840ae85e70a9e03ec89c85a70032100c115804301f101b60248087054205742f38065001a014407d85a7003256b45c584f1080603640e681d9083e1f72032c049002a00f403280e51ede021a032c015007a1cd42f180490b4e155c2f384c10b42019431595ad2a622e2c22b864900021b9c24c851b0d22216421b822508921c4c387860880cb003401e8049002a169c2a785e700ca4d44972861724c208040b18157263605dc4cc406b8f6605ea032c051001a03ec02480150162546c3d9833902f61ec45d78a0f15290146006801e809301242f285a7001a02c400a8a5d00ca1a6402880a32832000445b8b4728c61f345ac405180ca005434c805080cb003402485e50b4e01cc00f80fb00ca0004a2795ad0bb1019600680b1175a007c00a86f314ba1a3c03287e10079019600680490bca153c00c827b083a18bc0c982430092169c2f2806500320b541be802680cb4cac98782d480a301242f285a7001a0004a318b470efe05649904049801a02c400a8049175a1a64058800d003e0004a018705001a03ec8b893d9061d012600680b12806002c467911a8033078c00a85e3001a1a6c00087470032087c0bd819d03c2012445b87cd03fa058c03582010015012600c817b001a005434d80010e8e4c8c00f80fb0bce178c05896192a9600f4a0185a7083a105a00cc0150d36005c03880bb00320c5c05d800d002a1a6c0008747264602c4072940305a20b5c2864019862e14c409794fd2c15003600c800d00920c5c29880c503fd012600681e3001a005400b801900ca1f740ea81cd0d36021c00080490415003600680148053022c014402d84de44c2006c0c1005a179c092800d0ee9012e2c981c7006d003600c8065018200b43ee815d001a19940d4803d133224ec0b180b5010e012c03a82b90dd204742cc81d704de02aa016c02d0a3a006418e800d03fd00b6060806d0122049c02881c7039a00b42cd80bd099e194c1a992e4817b006400680ab863a0372036c00d00320c7404c829a80a30064016800d00a203042cd8091006e0b0431e86670182166c0488037005a006418e800d0cb20662028c099019500b600c8065079a1f72006c00d00a200b421f80ab00320194058801502de02f40b58b5316a223242ce85232395003601680c10b36006403285e702ba049414187dd00da0a4c0e681d5038e0b2c094800d057a0aec2cb84f3097205fe2cc87748253030400c80650fba01b40ea81cd005a0a0c055820880db006403280c102ba0144058806d16a214a40bf406d8032019406087dd0b3602ac0f0800b19e616742ee855d0059014606081b9005a02ac91e80c10122053c2cd806d040e00dc026827f00a204a480883688253006403282eb05ba144c16a85cb0fba199c0e4820a80db48f4383806d1c6a0eaa036c091029e14541b484bd05be2f8c16a402d8182166c01680b1025206540a7809105820b1c0dc851112ee022c0c2806d039a06f20c2c6230aaa06840c292e5037b075426741b98122053c02a82eb0e1504ae3d4889102562e0436b4195803201940608129002a05bc2f387dd024a05740d487750cca00f441d893b077202d40d28aa52bf505fe00a801900ca1f740d480ab09f243241d7416f815600b400c8065068a02c405b8511169e2ffc13b809903c2141491781a90b3a05bc45691a902fd05be00c806501622d3c0f085e31fa248ec945857f10b104a61868065016205bc0948b510966006429780bd0bc2130403280b1002a29c45ca90ac825305bc18680c10b36053c04882c100e2006429780bd0bc2130403280b1002a29c436b888d112a21343d590ad285204a20b7c30d024e03042cd801902d6053c04882c1058e14bc03881c726861eb444b80190a5e02440a784c1061a1b5c36a868f0d6a0da42898e3505ba172c1ee82d482d70c3400c835d017a02ac0588c070a5e0054378869904ca5352093c01900ca1f72055c01900ca179405587310fb902ae00c80650fba030414482a1087e0c3400c8065016202ac85280150dce049c5a78665007a28c441d922f077206940ed4127817a14bc34c8b9509a1030600c8061adb61eca016c01900ca08a200cc0c1016200b400c832102f614440328b4f12ee05ac0c081270cca00f4877922f09aa1c7421180610fe24bd40b2c28f000100660608065016219940b2816b0302005406080190cca07ca093c17b001615342ce802d0f6a030400c80650162199401e8165002a1cd437890c7024e2a4a060c16b0b3600b40bd8065002e00540a5814101821794207805d0b7a1a0c19d416badb6006429283ae821300f413d8026812b03541424081883a00f2016c019005a0ce4b6d87b080eb182c3078677032901be2f38775024900b601680d9067200640328665002a178c2f385eb016200f40b2873500de13c427982a10962002c2a692f7185d01be00a85e30d1e)))) (q (q (ReplayFast.packedGroup 6 0x3c01b82dd008e0c8408a800d02060244289936b02d500de01b801d001e0c8408a800d009a0c2c15582a90d122ccc002806304b63062031ce0f0222371a026c00f05b600dc00e8115001a01347478e0b1caa298c72f404d806e00740238115009a18f4b6d829100d60974002825b04ce32ac1cd8ea2809b003c16d801d022a00dc7ba8eb51c42298c7684037803a003c1908037009a0c2c21087dc809b045400783210a620da4023823104fa0aac16d82a9009a3e3c0d58bc10131013600780370fba0c8201bc115001e0c842988369003a056410e8129006e09ec3e8803c806f0c2c031819a803b003c190811505c601342988369003a00f401b821d00c705643e88128806f094c00782e306420134170804700c6199c298859b04a2058c1178115006e164c0f687dc80c7003c1718115064201342988369023d007600782e3022a0c84026853106d20b64170822f008e17a4031860b0c2a196433082550cbe00742d9816304ae0cb42e8960901660684302809880c7003c17082d905c60454190804d0a620da4117804700c6059c00e863d095e0cb412885b282cf14c411782470b66070408fc2830131018e0da822f00c6058c12b82930b6606941d3960906590136007804d05860454344863d022a003c02682c3201a1a22026c00f008e0c8408a811f02e2013208fc00f05c6045400682d905aa190c11780470642047c345804d00c6095c149839302c608bc0b38577034a53ca0b3c65f03ad02ce11783930b6616fc059824903421e5a08fc00d001e0b6416a8643022a08bca34944f0c320d6a026c2e3023e0c82023c00f06420454006804d008e059c17182d905aa061c0c28004830f14c414f83690131061680e8e21022237f20b3c047001e0c8408a8167053e14c49584167801a0454007832102ce011c02681852cd60b5416e811e830b14c404c829106d2144c16e816b8d020b520b3c00f0642045400680472bfa14c414f8099012200762cd8036801f0454006800f003a011c0c38876803b003c0068169003a094c30d811502ce003443b88e319220ca438f866303aa06ec11c401d801a003c0b588e310ee04540b38169032e154c0cc85bd030a0c2402f801c830b003c08a842303090666006800f11c621dc08a854b02ce13a423282b708c20c0c12582930735065e2bb82370066572c1e6813082d704540b3800d02d208bc2bb8719001a0454007816702d208bc2bb855300d6065c0b58184832f0bb41d4839904e6165c04e84610525003e08a81672db64034006825d001d06562e3875f0bf5064e02680d900d60ad2015c7750056016a0c8c2b705e601b20c3c04d008e16f4177806c830b1dd42a8416b8b321f2a0b3c6430c7a152a09dc2e506fd04562fc81150566027a08dc34f069a049a08ac51d03090416b6d832a818f0754335400d801a4052029c0750146133405d401f80ae037436583f480330f1c18c80de801b003491e80190bca192c0298461049610b400f8f0d052617ec8988774803f003491e8c3d0033003491e8235003200ec3ee85e5018e0c9400f80150eea0c7408286af0a222a1c01e401f87123cda00cc22d0c96014c006923d08c2007c332803b0302087c00c838d0c96014c006846106360c1c06f825d16260a9409d811a803300f4041807321de01d426a871d0fe20c8421192f50031031e1b68cba803f003491e80532c7a192ca45877e801b014c325842d087e199401e800d00d6031ca45816b05f204540ae835f2c7a08b411a87dd003e06b408295f110f6088429481671eed031e0068665007a10fc0c382a1018e045610f803b002a038c3e888a112a1041603d831d0796169408a857f0209045603d831d0796077489a40c7830e0a840068665007a014c21f8015063a1cd401d80e3018e0dcc43d40e3802a310407c8240818f01ec1e280df071a02fc15d8b71018e04540714187adb6003401d8306820b09b4082872880c3120c2b68488801b05ec030800c830b5b6c1d7400d801a179c3258665085a08b415082a70526097410e81d503ae073438f8185081a17fc2bb8bc50d0a0aec2a54185845a06141b386e10bfe15dc25c85d709e6034c0af41858db60db4107400d8bce192c029800d02f60c740c28187032205740928315006e16440c9923f29120dac3728ba50ee9064e11681770bfe15dc25c84f3057603720c8c64b00a630f417c41878c96014c006824f085a06520c2c17b0bce192c029800d085a08b40c282c9057613840c38193032106560e183dc8327192c11688830b6e05920c8c5d5062a00dc2a5857b012226920c3c53103d106163258053001a093c0bd864b00a6063c17c815d178a0af408e4177ac7a2e420bac2f70df505be18e807f044d05aeb1e948b2101058e031808e8017002c979415980160dd201dc00b0075055e00582be825f002c439412980160ab2093c00b108903e60058b8481eb002c55440cb80162a12061c00b106103060058912817b002c06140038016000a05dc00b15fd02c60058b188147002c57e40838016292203ac00b160901ce0058abc80db1e04099406b8b36169c17c406580d20052028c60b0c2e01cc02881870ee901460058015108a49841b0404985e2004a00fc1eb032100661478f38801b048c2d582f88017006401e80650092179c00680b128061c1400580150b3a) (q (ReplayFast.packedGroup 6 0x3b62016c05900861de4b6d802d0ee9010e00d8003063a00f4028826f0722075c32a877514de3fcc81485e70eb6010c09980ae80a3006c001831d0026048200dd6db009a0164009825d04de006c03b806309e218e4028811b00c2071203bc25d0036000c062804d007a034c0218051a032432402885e70e61010e1f080290222056c093401b8006031402680590026010c15480db0586023c011801b2322028200dc0590c763fbc3bc868d0035010e00180c5009a0164009806309e218e4345801b011e010c08d88e9040501be00d808e80b3000c13185af0531012600988832926166c024863d0115013600980031f2e0314023403d809a016404680c7007a000c298806e807b000c298801301ce022401e8081046602cc03b85cf0ba6026c092859b0fba1d840d1810d0c0a0a7c27740c78006013429885e7024a02b60fd8774811b016406b40678026003415884f080b3013402c886d00ce005c351805c80cf0b5c02c886d000614c400984f1054202b202cc00300b20314046802680b3000c06286f9002e1a8c077404d8026000c026831700620a6a026c04d00b20aec033806b8366049a033c013068a09141438355068e18ec7f6836480b3004c14d831d000501360268067019a031c09380130562003422d8aa500b201aa066c067009a004c0018345018e0ac4006845b2cc6018c552807700d6054c63c82190bce32641d285f7023e0a72033c04d0d1e0c3436b888d2082019c296801480cf04e402682ab020a1a2c31c81270eea0224076800326a2166c3ee80670596063c1ea406782fe15dc2a9806700d6062c0d180cc82730134155810501ce1dd2082c013077d031e06b85bc81174044007404d802613c400680d705a900ae2cd82c68027004c045804d0056036c00182bb02ba17e43c38171018d022e0ae807f800601fc14c8104807b022c01e412d825a00f2099c3d10ea5047e89c803c82270f440af411187a20cfa087c1af00790436188803c8207044c01e40f18dfe00f2076cc6d007903aea76803c81cf1a7c01e40d987a259b2066c5b3007902ce2f4803c81570fbc01e409b83e200f2049c3d103e9022639e803c80ef0cb401e406b81d600f2033c3370079017e19e803c80b30cbc01e40138026000c0b7815c802705740158059009a036c00181712db6004a02cc0590056013406d8003055e05740b88305165e02aa02cc04d0056036c001805f06920572026c02b022a013433b800300b205742fc807f00ce18ec04f40678c9a024c5cf81cd03aa046a02cc04d0c7e17e404f404d82ba000c02696db0bf258ea026c53702ba179c08a851d000601c4026868f002a0a6418e81cd0dae5bec44a888f108e475488a80b08037006c0bf9052809b17e40ae804d0b5e179c08a84f50b96071c0fb809e809b057414c80028057005c02686a300ca1a3c018802a809b019401880670cb500c606280028057000c18b806b09ca3bf2010c0170641000e0448077005604540a48151027a053402680210a3a130406e832b0b0607e424c847d0006026c02c87911fee1e6401882d302721a3c40380f104ea19ec8e34031856200c4178825f0acd02260158151029a013437740778056053400b406b86ee3f8c03b404d80565b6c010404989e2138c1604047801a0332015c02b00d6007c04480470cee0364019817b0bce02cc02681250eea1d843ae876500761fc418383cf0cca0ccc0bb803d009210aa059c01f0f62037404f87750d860c6c05d408980d600ac00b8011003e1db40a0860680d705ec2f3802b0642005401d869b00d61dd400b8001060e050c55983cf0ea2108c3418527071501ae015809e80c7170c2e584ee805701ac031802b056205ec19086392d0a0224537901109f6074c182408980d600ac006808594de5b6c32b859b058100ae035832101b200cc03185bd04fa00ac054877520525b6c11c859b010a022407640a98bce5b6c09240a18dbe046a015c06b01b20c842de806300661a2c31c8133032215e40078aa502f200aa035c06b0296005a035c063011a019e31c87ef070603ba031c063008f0364190804709e1018e0318141002d018e2788b33002d018632a8666809b022414f8402808f00340c64037a0a6043a00ec07b079602fa007c04d001e0c8400e803705ba01840dc82a1001a045421f801500ce14a4058804705aa028403180a8808f01340078321008e007401b8061054206e40338529016207bc00680150506179c092843f0d1605fc03580a98e2e176c1dc833080d709741498b710652075a033c00f009a0c84023801d006e0b7403082830bce04942cd800d00ce0b54345806b04ba2dc40e681d5038e0b2c0bf8329073d01ae026800d001e00dc16e806705aa1a2c2f38321003a0b9c03081250506166c08a95fd0522524c3ba817f0ee60fdc2e6821722621f72033c04d0bce003c190801d006e0b9c030812503720a0c00681150586028403185610522524c7f9877502fe1dcc2e6819280c7017c408821d02190186073843f0a620fe43d3807f22fe0182026c00f006e0b74023800d009a118416786430c8e0b5441e877e809b003c01b82dd003a011c1908115001a01342cd809900c657f402f808f1c6a0b547e985e5168e0874054810c80c7166c31e93ed0a9e179433386551d66019c10b810d014202a45a382d4809b) (ReplayFast.packedGroup 6 0x3dc0434021804201c40278379291240549d6870480430e64010808f079a00d438280fb0bca1424217813a804301c41e78379009e01c41e783790126027c3ba837b0dce0ee404083990092008409d917100de152c02e80950baa04d48dc82a281270e8438e8775036d01c6038871d011f1dd404f4081863a023a038c1d5079e0d8c03886e707720054392889d1146229482087f70fce027c3ba80930d32177c3a180010e6a1904040803c8127008c012831b0b4a09ac126816d0036067c0df408f802a021c39286990a5e451a046c0550641022e00b8320810f005c011402b812200aa042cf070bf23bda029c6430d0200c41664017802e0f1c1d7838d00a602141e787dd002a06cc18f9275064e00940c1801c810b0054042821d010e010c07b4087863e006c7e287d101560072042d6db0b360e3400a80430be6073c450851f00021b9c34c907f0051014e00c80148007000c029407f80060d0a03dc00303cd01de001821080df000c134406d800610ca033c00302e5018e00181d080c3000c1c340598006055a02ac0032d95014600183e2809b000c48d404b800619d2024c0032865011e0019008808b000cb554043800659aa020c00328d100f600192f4806f000ca2740358006518a019c00328a500c60019360805b000c3544029800602da012c0030a21008e00180a2803b000c917401b800610ea00cc0032d9601a200bc0030a62147400b87dd072a026200bc0030a5e087421d8017245e000c4fe80a2802f000c29881070131004e361951b0ba20b32004c72f002900160cd80f08007004c00b8009000a179c00185af003a012c00c822d001a011c033845b09e213bc201836f097601140e685ff0052058432e4019802e004c002801b003216f4178801e8033006c001801903aa073408d801d0bce0d5c002800905b20b5433b8202803700b40014019803a001400480170026100c007857900da0b9402740038046002400c800d001e006c1728017009e006401880090036087403f829f0bee0034002800f05be0b5434586770af20ba4068806f0005006e00280090032003c006857900261bec00140198012004c0028aa5002e179c10e84ef0ba60064023807f00360a5c0128591084e1dcc2bc821a804b1dd401840198032001400980030df6001400b80130af2007a00cc013000a179c27785d3043a005c00c8427003a100c14b81550435007600b8013000614c402b40198012004c00284f10d1600c433b803302fe17dc10e80630006006408e8045006d006600280130bce13bc25b85d300c6005c00d89a5003d001600b8019002600142748010800b007400c8009002e004c00180410592009420188770a620bf400240258032005c0098003004a0c7497640258062007401a875d008200f40048043206219dc35f87610032034c06d80170026166c11581030092009418082130125012600480d301b600f40208677003a00d435f8013002e166c02180310ec208ac081875d20620b2436180f30046044c06c81d507464eb41014043802e004c001858b05ea00aa01ac003063a1dd401a40418032005c0098010807b0074001831d253a00d600c80171e05001600b8013000603fc00281171c4100c600b809e803b005c009801f00330024161801d00120aec00c82e5005b005c01681d50ead00b600b804e8033002400982c3002e1a2401182e90031008e3ee80028033002400c82bb002e0344172804f0bce002406d80170026000c0478299024a166c01a822a803b004c00b868880330b8c00482c30576005c00982eb02621582004c0310026005c00880190026000c18b801709d203fc02080a5002e00242fe401b802e004c01540098032004c0018317002e13a407f804109ba13ac283876f001219fc05383408033005c00980110026000c00c876d02ea16f200cc0170026007a00bc003002e02a43ba96db0b361c743ee81ad084a006481493d90cae0fda00cc0170152000cb6d87dd035a1dd438e859b1106006431e82912c12172200cc01b002e02a400988110eea000c3ee8019010a008c1408026803702a43ba801700065b6c3ee8425035a179c38e859b0026034410d900125ca174c9ec86b309d90066001801700261dd4b6d859b08461f740d682590cae0a448148023178e573410d40178036005c001831d00320ee400996db0246073c061808701c603e421f87250582228c04880bb02b203a4095401b83aa006200bc21d002a00640ea8017039e000c18e83b92db6021c00d8049037202d421a88a11056254405887a90a52535a00dc0190006073cb6d8087002a075400b831d0772032409388a112a21f440d94019805a006c00c80170026000c2d7801d0a620564191805501220bdc160800d037209ca00ec01300320014001831d00260a6c00e8244805b00640098003063e00b400c803d078e02fa01ec01b043a000c298803d063e04641e380df29ca06e4094401b8032000c00d808300f600ec05f401b80060c7400c803d0026006c016c29b048a001400ec04d04ce0a1a00dc003003a0c7400985290a62006c10a8221071e102a00ec3c500f602fa00dc0030a52007400187dd012e088200cc0130006006416280190026098c7d0401980060c7400d802d0532010c07280030076006407c8ede8087000c18e80131fde0c8c01d801902b2))) (q (ReplayFast.packedGroup 5 0x22005c005000601d400a86990002164c04880590016003c0c0871d08460ed401d8f2f203a3cb2007c00b01220164001807500021f7409f803b0bf20912005c005012202ec02c8467002a1a64061817b29a6214c445831d0dad00267978cf5007a165c3218639052d000e00180830012002c10e93bb00e5002e0028015115a29ca004c0050006020c0bd852f0b5e1d3c38880150eea1a642ef8a3d001602ec06b8c5f0d6a003c004940528aa1684203814f016617ea004c6e70101000e002874f001203d400a869900061324620400980120c4c0a781b10e2200ec6144009801206c400d93150fb9006e004874f01fa1dd43ef40098d6a001400d801d00e6087c00491e7118221bc8bf9089004217c40a7807d11ba040478d8c4080430074039800923ce23048bf810b043e006c01085d306b100861a5851500fa119c3b3401d836208143ee8313000a1c443a780150eea1a640368f9f0195006e002852b0b36016428e874f002a1a643ba85fb1f3e171462085850d6a1322002c0150046008400d8005003a5274012401d8046005c0bd4005809a008c00b80010032035c190800500be007404485d90e3a1834087806301aa04b200ec023003206cc0938021003601dc03d8017003a29e40bd80248043008c008c017043d002e34c8055062e01e416b8f048003000401a808b0085000601a80110016008400093c30efe169c2f2863d001a045402580270bf60bfc3ba908300b900060218017006a002c00a83b900a2000434c80290de21c9444e904120a20122000c00b00010126037804300222c4c18d80ad00b5010e005804e806b002c03240118016005401a80150016010c03481150021010e00580150092010c01080150032005c18d86f100e101be19081088087002c0108015278603dc014400b810e002c02a82bd00860c6c06e400b80aa002c35a800f011e010c0378021278603e418d808d01b9023e00a801700de0084040400b80160154016c6430062003a005c06f002a0084047808d004200540378043005a015415b80670c56190c005808f802e0202005c6f300aa0adc005831b0101002e6eb8eff1cce0bdc0058e14805b16f40218087005a023c1f480170281023e00b8148810f01bc00a8021010e00c43218080810f005403780550042003c040d3c3019501c61908f0080df01bc44e828a80df4104347838080c305a4022402d80aa190c016405d8c520592010c07100c2008431d86e70772010cb6d90c90cce0204125854f24c2195432b837900ba165c0378095019e16e2038c6e70772008400a8043010201a60348320805b05a4016404f802a012607b8022806b) (q (ReplayFast.packedGroup 4 0x7600c84bf0066018400f401b801600c431c80568027002c00981a6802f00640164013800a0064138827525f219c433c88b500c6224418691bf0641003e0018039006e006440088051fb23f9c7f580bd063e0a6c15e82870c6e00fc22383450aae1c24200400b80260014005807f001e4be439a88ad000a04542ef85f90be2052419a81cb099605141ef809f098618e442f81df008d003e001801900fe0c8400781fb06360214001831b000205ec77083c5025d004607780450139002e0058002801f000c08a8041006219049e180130022003c00286b50d864f8c05840138006005c0c04011aafe0012007d3670017005c18940098022000a003c0f70009000e00280070006020c00a957f0aea3102001c17b000a001c00180750182002400580152afe3104007951b000a000c03a80bb22e64f8a007c5af00021c740ca823b0cc25242005c0050012001c0018075018201fc2fc84750a161dac00a823b2afe3102004c005034a001c00180750e3a3efc0be8c40800f001400180750e3a005434c859b0016001c0d2817b22623efcb04852f0196003c2fc905c800f0014005859b000601d400a86990e3a002429787dd035a3efc2cb96090196001c2fc800f81c234c2004c0050016000c03a859b002a1a64000871d0302004c21180590076) (ReplayFast.packedGroup 3 0x2a001407b8005001614bc00c8321000a002c295852f0a3a001c09b800100a60e749ec802a80030014001800b0a5e0c6c00086b9024e05ec2908009003208842a48a7b0365001e0028003000e002c297817b0a56166c290851d001200642ef800f001a19140c482c1006208840f2820d0a92164453d80eb09b200bc035400f8002019c31c809c800f0014005852f000200640a08147000e12fc15b80108017001c001800b001e0c6c14d400f800a002c00d801f003a0a3400b846b00320c8415580b9001e004a00fc0030032022c0208b35003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38093 : (runProg 6 (evenMask 217) (s38093,get4 s38093 0) p38093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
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
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h80 h84 h87 h91 h96 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have good : Claims4 f s38093 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z696 u30 30),Z4812,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5762 u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2495 49),(R Z7026 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3773,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1076,Z4990,Z1076,Z1076⟩,⟨(R Z1858 u52 52),Z6222,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2713 113),(R Z7455 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z341,Z4120,Z341,Z341⟩,⟨(R u87 Z1195 87),(R (R Z5151 u78 78) u96 96),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2017,(R Z6570 u30 30),Z2017,Z2017⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7680 u52 52),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z484,(R Z4563 u96 96),Z484,Z484⟩,⟨Z1352,(R (R Z5471 u96 96) u126 126),Z1352,Z1352⟩,⟨(R u43 Z2225 43),Z6846,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3324,(R (R Z7845 u52 52) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u112 (R u80 Z821 80) 112),(R Z4862 u96 96),(R u112 (R u80 Z821 80) 112),(R u112 (R u80 Z821 80) 112)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5816 u126 126),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2517 113),(R Z7158 u52 52),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1117 u30 30),(R Z5027 u126 126),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1882,Z6358,Z1882,Z1882⟩,⟨Z2754,(R Z7522 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z369,(R Z4161 u78 78),Z369,Z369⟩,⟨(R u87 Z1230 87),(R Z5182 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2052 56),Z6606,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u60 Z3056 60),(R (R Z7736 u30 30) u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4642 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1395 91),Z5600,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6873 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z929,(R Z4904 u78 78),Z929,Z929⟩,⟨Z1742,Z5990,Z1742,Z1742⟩,⟨(R u113 Z2553 113),(R (R Z7260 u30 30) u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z1136,(R Z5065 u78 78),Z1136,Z1136⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨(R u87 Z2832 87),(R Z7588 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u80 Z390 80),Z4230,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1299,Z5259,Z1299,Z1299⟩,⟨(R u112 Z2086 112),Z6702,(R u112 Z2086 112),(R u112 Z2086 112)⟩,⟨(R u109 Z3151 109),(R (R Z7775 u30 30) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z591 u16 16),Z4740,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5630 u126 126),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2312 45),Z6940,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3707,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z997 20),Z4930,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1780,Z6110,Z1780,Z1780⟩,⟨(R u113 Z2617 113),Z7419,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4048,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1179 87),(R Z5118 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1982,Z6506,Z1982,Z1982⟩,⟨(R u113 Z2934 113),(R Z7651 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,Z4520,Z455,Z455⟩,⟨Z1336,(R Z5290 u126 126),Z1336,Z1336⟩,⟨Z2201,(R Z6788 u52 52),Z2201,Z2201⟩,⟨Z3242,(R Z7792 u30 30),Z3242,Z3242⟩⟩,⟨⟨(R u45 Z622 45),(R Z4762 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1498,(R Z5723 u126 126),Z1498,Z1498⟩,⟨(R u45 Z2338 45),(R Z6992 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),Z4830,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R (R Z5772 u96 96) u126 126),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R Z7073 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,⟨Z1093,Z5005,Z1093,Z1093⟩,⟨(R Z1863 u52 52),Z6306,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨(R u113 Z2720 113),(R Z7459 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4132 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1199 87),(R Z5158 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,(R (R Z6581 u30 30) u52 52),Z2022,Z2022⟩,⟨(R Z2997 u126 126),(R Z7687 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z495,(R Z4567 u96 96),Z495,Z495⟩,⟨Z1356,(R Z5479 u126 126),Z1356,Z1356⟩,⟨(R u107 Z2230 107),(R Z6850 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3328,(R Z7852 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4874 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,(R Z5837 u126 126),Z1630,Z1630⟩,⟨(R u113 Z2521 113),(R Z7193 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3866,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1124,Z5035,Z1124,Z1124⟩,⟨Z1886,Z6374,Z1886,Z1886⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7532 u30 30),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z376,(R Z4165 u78 78),Z376,Z376⟩,⟨(R Z1276 u27 27),Z5216,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2059 56),Z6638,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7740 u30 30) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4652,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1403 91),Z5607,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u107 Z2270 107),Z6889,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3660,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z933 u84 84),(R (R Z4911 u78 78) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1756,(R Z6010 u52 52),Z1756,Z1756⟩,⟨(R u113 Z2557 113),(R (R Z7264 u30 30) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z271,Z3976,Z271,Z271⟩,⟨Z1140,(R Z5072 u78 78),Z1140,Z1140⟩,⟨Z1959,Z6442,Z1959,Z1959⟩,⟨(R u56 Z2844 56),(R Z7599 u30 30),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u80 Z394 80),Z4252,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1310,(R Z5266 u126 126),Z1310,Z1310⟩,⟨(R Z2098 u120 120),(R Z6722 u30 30),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7779 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z597 80),Z4744,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u60 Z1432 60),Z5637,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z6959,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1006 20),(R Z4956 u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u43 Z1789 43),Z6158,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7430,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z309,Z4080,Z309,Z309⟩,⟨(R u87 Z1183 87),(R (R Z5125 u78 78) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1988,Z6522,Z1988,Z1988⟩,⟨(R u60 Z2947 60),(R (R Z7655 u30 30) u52 52),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z466,Z4531,Z466,Z466⟩,⟨Z1340,(R Z5301 u126 126),Z1340,Z1340⟩,⟨Z2205,(R Z6801 u52 52),Z2205,Z2205⟩,⟨Z3252,(R (R Z7796 u30 30) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u45 Z634 45),Z4771,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1507,Z5732,Z1507,Z1507⟩,⟨(R u109 Z2360 109),(R Z7000 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3557,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z751 80),Z4837,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5788 u96 96) u126 126),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2509 113),(R Z7109 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3829,Z189,Z189⟩,⟨Z1099,(R Z5012 u96 96),Z1099,Z1099⟩,⟨Z1870,Z6322,Z1870,Z1870⟩,⟨(R u56 Z2736 56),(R Z7479 u52 52),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z354,(R Z4148 u78 78),Z354,Z354⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5165 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2041,(R Z6589 u30 30),Z2041,Z2041⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7699 u30 30),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z505,(R (R Z4583 u96 96) u126 126),Z505,Z505⟩,⟨(R u91 Z1387 91),Z5487,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u107 Z2238 107),(R Z6854 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4881 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5862 u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2529 49),Z7232,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,(R Z5045 u126 126),Z1128,Z1128⟩,⟨Z1890,Z6390,Z1890,Z1890⟩,⟨(R Z2785 u126 126),(R Z7536 u30 30),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z380,(R (R Z4182 u78 78) u126 126),Z380,Z380⟩,⟨(R u91 Z1283 91),(R Z5237 u96 96),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2068 56),Z6658,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u45 Z3111 45),Z7756,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z565,(R Z4687 u126 126),Z565,Z565⟩,⟨(R u91 Z1409 91),(R Z5611 u96 96),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2277 107),(R Z6908 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4915 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1771,(R Z6066 u30 30),Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R Z7292 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z277,Z4008,Z277,Z277⟩,⟨Z1144,(R Z5093 u78 78),Z1144,Z1144⟩,⟨Z1966,(R Z6458 u30 30),Z1966,Z1966⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7618 u52 52),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4431 u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1317,(R Z5270 u96 96),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z3232 u64 64),(R Z7784 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z605,(R Z4751 u78 78),Z605,Z605⟩,⟨Z1466,(R Z5708 u96 96),Z1466,Z1466⟩,⟨(R u109 Z2325 109),Z6972,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R Z1063 u23 23),Z4965,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1818 107),Z6186,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z7440,Z2681,Z2681⟩⟩,⟨⟨(R Z323 u23 23),(R Z4084 u96 96),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1187 87),(R Z5140 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1992,Z6538,Z1992,Z1992⟩,⟨(R u60 Z2958 60),(R (R Z7659 u30 30) u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z474,(R Z4554 u96 96),Z474,Z474⟩,⟨Z1344,Z5437,Z1344,Z1344⟩,⟨(R u43 Z2214 43),Z6823,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3262 u111 111),(R Z7831 u64 64),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u109 Z663 109),Z4777,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1515,Z5742,Z1515,Z1515⟩,⟨(R u112 (R u80 Z2476 80) 112),(R (R Z7004 u30 30) u52 52),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z758 80),Z4858,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1611 91),(R Z5800 u126 126),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2513 113),Z7131,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3854,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1107,(R (R Z5019 u96 96) u126 126),Z1107,Z1107⟩,⟨Z1877,Z6338,Z1877,Z1877⟩,⟨(R u56 Z2748 56),(R Z7503 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z360,(R Z4157 u78 78),Z360,Z360⟩,⟨(R u20 Z1218 20),(R Z5172 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R Z2047 u111 111),(R Z6595 u30 30),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7718 u52 52),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4620,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1391 91),Z5498,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R Z6869 u52 52),Z2242,Z2242⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z896 20),Z4888,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5974,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),Z7251,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z251,Z3879,Z251,Z251⟩,⟨Z1132,(R Z5060 u78 78),Z1132,Z1132⟩,⟨(R u109 Z1924 109),Z6410,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2827,(R Z7558 u52 52),Z2827,Z2827⟩⟩,⟨⟨Z385,(R Z4216 u96 96),Z385,Z385⟩,⟨Z1290,Z5241,Z1290,Z1290⟩,⟨Z2079,(R (R Z6686 u52 52) u64 64),Z2079,Z2079⟩,⟨(R u109 Z3143 109),Z7763,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z587 u16 16),Z4692,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1413,Z5618,Z1413,Z1413⟩,⟨(R u45 Z2307 45),Z6934,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z991 20),Z4926,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1775,Z6086,Z1775,Z1775⟩,⟨(R u113 Z2605 113),Z7411,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,⟨(R u87 Z1175 87),(R (R Z5100 u78 78) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,Z6478,Z1972,Z1972⟩,⟨(R u49 Z2902 49),Z7646,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4514 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z5279,Z1327,Z1327⟩,⟨Z2175,Z6758,Z2175,Z2175⟩,⟨Z3237,(R (R Z7788 u30 30) u52 52),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4758 u78 78) u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1489 u30 30),(R (R Z5715 u96 96) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),Z6978,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,⟨(R Z1068 u23 23),Z4983,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1833,Z6202,Z1833,Z1833⟩,⟨(R u49 Z2694 49),Z7449,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z333,Z4096,Z333,Z333⟩,⟨(R u87 Z1191 87),(R Z5147 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,Z6554,Z1996,Z1996⟩,⟨Z2964,Z7676,Z2964,Z2964⟩⟩,⟨⟨Z478,(R Z4559 u96 96),Z478,Z478⟩,⟨Z1348,(R Z5464 u96 96),Z1348,Z1348⟩,⟨(R u43 Z2220 43),Z6833,(R u43 Z2220 43),(R u43 Z2220 43)⟩,⟨Z3318,(R (R Z7836 u52 52) u64 64),Z3318,Z3318⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4803 u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1550,(R Z5755 u96 96),Z1550,Z1550⟩,⟨(R u112 (R u80 Z2481 80) 112),(R (R Z7008 u30 30) u64 64),(R u112 (R u80 Z2481 80) 112),(R u112 (R u80 Z2481 80) 112)⟩,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4827,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5766 u96 96) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2496 49),(R (R Z7030 u52 52) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z163,Z3774,Z163,Z163⟩,⟨Z1077,(R Z5002 u96 96),Z1077,Z1077⟩,⟨(R Z1860 u52 52),Z6226,(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u113 Z2714 113),(R (R Z7456 u30 30) u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4122 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1196 87),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2018,(R Z6574 u30 30),Z2018,Z2018⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7681 u52 52) u64 64),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z485,(R Z4564 u96 96),Z485,Z485⟩,⟨Z1353,(R Z5472 u96 96),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z6847 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3325,(R (R Z7847 u52 52) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R Z4866 u96 96) u126 126),(R (R u80 (R Z824 u78 78) 80) u96 96),(R (R u80 (R Z824 u78 78) 80) u96 96)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5821 u126 126),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2518 113),Z7161,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1119 u30 30),Z5028,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1883,Z6362,Z1883,Z1883⟩,⟨Z2759,Z7525,Z2759,Z2759⟩⟩,⟨⟨Z372,(R Z4162 u78 78),Z372,Z372⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5192 u78 78) u126 126),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2053,Z6622,Z2053,Z2053⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7737 u30 30),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4644 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1397 91),Z5601,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2251 43),(R Z6874 u52 52),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z930 u84 84),(R Z4906 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,(R Z5994 u30 30),Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z7261 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨Z1137,(R Z5066 u78 78),Z1137,Z1137⟩,⟨Z1950,(R Z6430 u52 52),Z1950,Z1950⟩,⟨(R u87 Z2833 87),Z7593,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z391,Z4231,Z391,Z391⟩,⟨Z1305,Z5260,Z1305,Z1305⟩,⟨Z2088,(R Z6710 u64 64),Z2088,Z2088⟩,⟨(R Z3179 u64 64),(R Z7776 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 Z592 80),(R Z4741 u96 96),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u60 Z1429 60),Z5631,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2314 109),Z6942,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1000 20),Z4931,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1781,Z6114,Z1781,Z1781⟩,⟨Z2626,(R Z7425 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u78 78),(R Z4052 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1180 87),(R Z5119 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1983,Z6510,Z1983,Z1983⟩,⟨(R u113 Z2937 113),(R Z7652 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z459,Z4524,Z459,Z459⟩,⟨Z1337,Z5291,Z1337,Z1337⟩,⟨Z2202,(R Z6792 u64 64),Z2202,Z2202⟩,⟨Z3244,(R (R Z7793 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4766 u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1500,Z5726,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6995,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),Z4831,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R Z5773 u96 96),Z1576,Z1576⟩,⟨(R u113 Z2506 113),Z7076,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3826,Z182,Z182⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨Z1866,Z6310,Z1866,Z1866⟩,⟨(R u113 Z2726 113),(R (R Z7460 u30 30) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4138 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1200 87),(R Z5159 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2028,(R (R Z6582 u30 30) u52 52),Z2028,Z2028⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7688 u30 30),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z499,(R Z4568 u96 96),Z499,Z499⟩,⟨Z1357,Z5480,Z1357,Z1357⟩,⟨(R u107 Z2232 107),(R (R Z6851 u30 30) u52 52),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3337⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z4875,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5841 u126 126),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨Z2522,Z7196,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1125,Z5036,Z1125,Z1125⟩,⟨Z1887,Z6378,Z1887,Z1887⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7533 u30 30),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4166 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1278 u27 27),(R Z5220 u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2061 56),Z6642,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z7742,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4668 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1404 91),(R Z5608 u96 96),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R u107 Z2272 107),(R Z6892 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z934,(R Z4912 u78 78),Z934,Z934⟩,⟨Z1768,Z6014,Z1768,Z1768⟩,⟨(R u113 Z2558 113),Z7280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z272,(R Z3979 u78 78),Z272,Z272⟩,⟨Z1141,(R Z5089 u78 78),Z1141,Z1141⟩,⟨Z1962,(R Z6446 u64 64),Z1962,Z1962⟩,⟨(R u56 Z2850 56),(R (R Z7600 u30 30) u52 52),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 Z396 80),Z4428,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨Z2102,Z6724,Z2102,Z2102⟩,⟨(R Z3183 u30 30),(R (R Z7781 u30 30) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z599,Z4745,Z599,Z599⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5641 u126 126),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2322 109),Z6961,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u20 Z1014 20) u52 52),Z4957,(R (R u20 Z1014 20) u52 52),(R (R u20 Z1014 20) u52 52)⟩,⟨(R u43 Z1792 43),Z6174,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7433 u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z315,(R Z4081 u96 96),Z315,Z315⟩,⟨(R u87 Z1184 87),(R Z5126 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1989,Z6526,Z1989,Z1989⟩,⟨(R u60 Z2949 60),(R Z7656 u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z470,Z4532,Z470,Z470⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨Z2206,(R Z6809 u30 30),Z2206,Z2206⟩,⟨(R Z3258 u111 111),(R Z7803 u52 52),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u109 Z657 109),Z4773,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1509,(R Z5736 u126 126),Z1509,Z1509⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7001 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z752 80),(R Z4849 u96 96),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1597 u23 23) u27 27),(R Z5794 u126 126),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u113 Z2510 113),Z7112,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1101,(R Z5013 u96 96),Z1101,Z1101⟩,⟨Z1873,Z6326,Z1873,Z1873⟩,⟨(R u56 Z2737 56),(R Z7480 u52 52),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z356,(R (R Z4150 u78 78) u96 96),Z356,Z356⟩,⟨Z1215,(R Z5166 u78 78),Z1215,Z1215⟩,⟨(R Z2043 u111 111),(R Z6590 u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7700 u30 30) u52 52),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4584 u96 96) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1388 91),(R Z5492 u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u107 Z2239 107),(R (R Z6855 u30 30) u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4882,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5895,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7239 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1129,Z5046,Z1129,Z1129⟩,⟨(R u45 Z1892 45),Z6394,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7538 u30 30) u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4184 u78 78) u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u91 Z1284 91),Z5238,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2071 u48 48),Z6666,(R Z2071 u48 48),(R Z2071 u48 48)⟩,⟨(R u45 Z3113 45),Z7757,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z573,(R Z4688 u126 126),Z573,Z573⟩,⟨(R u91 Z1410 91),(R (R Z5615 u96 96) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2299 45),Z6911,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z4919 u78 78) u126 126),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1772,Z6074,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R Z7402 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,(R Z4010 u96 96),Z283,Z283⟩,⟨Z1145,(R Z5094 u78 78),Z1145,Z1145⟩,⟨Z1967,Z6469,Z1967,Z1967⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7634 u30 30),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z402,(R Z4432 u96 96),Z402,Z402⟩,⟨Z1321,(R Z5271 u96 96),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6742,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7785 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z607,(R Z4753 u78 78),Z607,Z607⟩,⟨Z1477,(R Z5709 u96 96),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z6973 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3462⟩⟩,⟨⟨⟨Z146,Z3735,Z146,Z146⟩,⟨(R Z1064 u23 23),Z4980,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1819 107),Z6190,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2682 49),(R Z7444 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4088,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1188 87),(R Z5141 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1993,Z6542,Z1993,Z1993⟩,⟨(R u60 Z2959 60),(R Z7668 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z475,(R Z4556 u96 96),Z475,Z475⟩,⟨Z1345,Z5456,Z1345,Z1345⟩,⟨(R u43 Z2216 43),(R Z6824 u52 52),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z3263 u111 111),(R Z7833 u52 52),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u109 Z664 109),Z4778,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1516,(R Z5752 u126 126),Z1516,Z1516⟩,⟨(R u112 (R u80 Z2477 80) 112),(R Z7005 u30 30),(R u112 (R u80 Z2477 80) 112),(R u112 (R u80 Z2477 80) 112)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z776 u111 111),(R Z4859 u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1612 87),Z5801,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2514 113),(R Z7139 u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R Z5020 u96 96),Z1108,Z1108⟩,⟨Z1878,Z6342,Z1878,Z1878⟩,⟨(R u56 Z2749 56),Z7506,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z363,(R Z4158 u78 78),Z363,Z363⟩,⟨(R u56 (R u20 Z1219 20) 56),(R (R Z5176 u78 78) u126 126),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R Z2048 u111 111),(R (R Z6597 u30 30) u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u107 Z3042 107),Z7721,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z511 u78 78),Z4625,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1392 91),(R Z5508 u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2244 43),Z6870,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z4892 u126 126),Z908,Z908⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5978,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),Z7253,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3880,Z261,Z261⟩,⟨Z1133,(R Z5062 u78 78),Z1133,Z1133⟩,⟨(R u109 Z1925 109),(R Z6414 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u87 Z2828 87),(R (R Z7560 u52 52) u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u80 Z387 80),Z4220,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u91 Z1292 91),(R Z5245 u126 126),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u112 Z2080 112),Z6690,(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R u109 Z3145 109),(R Z7765 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4732 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u20 Z1424 20),(R Z5623 u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2309 45),Z6936,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z992 20),(R Z4927 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1776,Z6089,Z1776,Z1776⟩,⟨(R u113 Z2613 113),Z7413,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z4020,Z292,Z292⟩,⟨(R u87 Z1176 87),(R Z5101 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R Z7647 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4516 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1330 u30 30),(R Z5283 u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2176,(R Z6784 u30 30),Z2176,Z2176⟩,⟨Z3238,(R (R Z7789 u30 30) u52 52),Z3238,Z3238⟩⟩,⟨⟨Z611,(R Z4759 u78 78),Z611,Z611⟩,⟨(R Z1491 u30 30),(R Z5716 u96 96),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),(R Z6981 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3763,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u87 Z1070 87),Z4984,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1837,Z6206,Z1837,Z1837⟩,⟨(R u49 Z2700 49),(R Z7452 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z334 87),Z4100,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),(R (R Z5148 u78 78) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1999,Z6558,Z1999,Z1999⟩,⟨Z2965,(R Z7677 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z480,(R Z4560 u96 96),Z480,Z480⟩,⟨Z1349,(R Z5465 u96 96),Z1349,Z1349⟩,⟨(R u43 Z2222 43),(R Z6839 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3319,Z7838,Z3319,Z3319⟩⟩,⟨⟨(R Z693 u16 16),Z4805,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5759 u96 96) u126 126),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R Z7015 u64 64),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z724,(R Z4828 u96 96),Z724,Z724⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z5767 u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2499 49),(R Z7033 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3810,Z174,Z174⟩,⟨(R u87 Z1082 87),Z5003,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1861 u52 52),Z6294,(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u113 Z2718 113),(R Z7457 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4124 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1197 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2020,(R Z6577 u30 30),Z2020,Z2020⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7684 u64 64),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z488,(R Z4565 u96 96),Z488,Z488⟩,⟨Z1354,Z5474,Z1354,Z1354⟩,⟨(R u107 Z2228 107),(R Z6848 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R (R Z7848 u52 52) u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4867 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u91 Z1617 91),(R Z5826 u126 126),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2519 113),(R (R Z7166 u52 52) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,Z5030,Z1122,Z1122⟩,⟨Z1884,(R Z6366 u30 30),Z1884,Z1884⟩,⟨Z2770,(R Z7526 u52 52),Z2770,Z2770⟩⟩,⟨⟨(R Z374 u16 16),(R Z4163 u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1254,(R Z5212 u96 96),Z1254,Z1254⟩,⟨(R u56 Z2055 56),Z6630,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7738 u30 30),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4649,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1399 91),Z5602,(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6875 u52 52),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z931 u84 84),(R Z4908 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,Z6002,Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R Z7262 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨Z1138,(R Z5067 u78 78),Z1138,Z1138⟩,⟨Z1955,Z6434,Z1955,Z1955⟩,⟨(R Z2834 u120 120),(R Z7596 u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z392,Z4232,Z392,Z392⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨(R u112 Z2090 112),Z6713,(R u112 Z2090 112),(R u112 Z2090 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7777 u30 30) u52 52),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z593,Z4742,Z593,Z593⟩,⟨(R u20 Z1430 20),Z5632,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2315 109),(R Z6950 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1001 20),(R Z4935 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1782,Z6118,Z1782,Z1782⟩,⟨(R (R Z2675 u120 120) u124 124),Z7428,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4056,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1181 87),(R Z5120 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1985,(R Z6514 u52 52),Z1985,Z1985⟩,⟨Z2942,(R Z7653 u30 30),Z2942,Z2942⟩⟩,⟨⟨Z460,Z4528,Z460,Z460⟩,⟨Z1338,Z5292,Z1338,Z1338⟩,⟨Z2203,(R Z6797 u30 30),Z2203,Z2203⟩,⟨Z3246,(R Z7794 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u45 Z631 45),(R Z4767 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1501,(R Z5730 u126 126),Z1501,Z1501⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6997,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z749 u16 16),Z4832,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1582,(R (R Z5777 u96 96) u126 126),Z1582,Z1582⟩,⟨(R u113 Z2507 113),(R Z7086 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3827,Z185,Z185⟩,⟨Z1096,(R Z5010 u126 126),Z1096,Z1096⟩,⟨Z1867,(R Z6314 u30 30),Z1867,Z1867⟩,⟨Z2731,(R Z7474 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z348,(R Z4140 u78 78),Z348,Z348⟩,⟨Z1201,(R (R Z5163 u78 78) u126 126),Z1201,Z1201⟩,⟨Z2034,(R Z6585 u30 30),Z2034,Z2034⟩,⟨Z2999,Z7691,Z2999,Z2999⟩⟩,⟨⟨Z500,(R (R Z4581 u96 96) u126 126),Z500,Z500⟩,⟨Z1358,Z5482,Z1358,Z1358⟩,⟨(R u107 Z2233 107),(R Z6852 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5842,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7206 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1126,(R Z5040 u126 126),Z1126,Z1126⟩,⟨Z1888,(R Z6382 u52 52),Z1888,Z1888⟩,⟨(R Z2783 u120 120),(R (R Z7534 u30 30) u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4167 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z5221,Z1279,Z1279⟩,⟨Z2062,(R Z6650 u64 64),Z2062,Z2062⟩,⟨Z3105,(R Z7754 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4672,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1407 91),(R Z5609 u96 96),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6895,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R Z4913 u78 78),Z936,Z936⟩,⟨Z1769,Z6022,Z1769,Z1769⟩,⟨Z2574,Z7281,Z2574,Z2574⟩⟩,⟨⟨Z273,(R Z3980 u78 78),Z273,Z273⟩,⟨Z1142,(R Z5091 u78 78),Z1142,Z1142⟩,⟨Z1964,Z6450,Z1964,Z1964⟩,⟨(R u56 Z2856 56),(R Z7601 u30 30),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4429 u96 96),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1315,(R Z5268 u96 96),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6725,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7782 u30 30) u52 52),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4749 u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1442 91),Z5642,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2323 109),(R Z6962 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u20 Z1015 20) u52 52),Z4960,(R (R u20 Z1015 20) u52 52),(R (R u20 Z1015 20) u52 52)⟩,⟨(R u43 Z1793 43),Z6178,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7435 u30 30),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z318,(R Z4082 u96 96),Z318,Z318⟩,⟨(R u87 Z1185 87),(R (R Z5138 u78 78) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1990,(R Z6530 u64 64),Z1990,Z1990⟩,⟨Z2953,(R Z7657 u30 30),Z2953,Z2953⟩⟩,⟨⟨Z471,(R Z4548 u126 126),Z471,Z471⟩,⟨Z1342,(R Z5312 u126 126),Z1342,Z1342⟩,⟨(R u43 Z2212 43),Z6812,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3260 u111 111),(R (R Z7811 u52 52) u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4774 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1513,Z5737,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7002 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z753 80),Z4853,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5795,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2511 113),(R Z7113 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3831,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1102,(R Z5014 u96 96),Z1102,Z1102⟩,⟨Z1875,(R Z6330 u52 52),Z1875,Z1875⟩,⟨(R u56 Z2738 56),(R (R Z7482 u52 52) u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z357,(R (R Z4152 u78 78) u96 96),Z357,Z357⟩,⟨(R u56 Z1216 56),(R (R Z5170 u78 78) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2044 u111 111),(R Z6593 u30 30),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u43 Z3016 43),(R Z7701 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4588 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1389 91),Z5493,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u107 Z2240 107),Z6857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z883,Z4883,Z883,Z883⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5962,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),Z7242,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3877,Z247,Z247⟩,⟨Z1130,(R Z5056 u126 126),Z1130,Z1130⟩,⟨(R u45 Z1899 45),Z6402,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2787,(R Z7552 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z383,(R Z4188 u78 78),Z383,Z383⟩,⟨Z1286,Z5239,Z1286,Z1286⟩,⟨Z2076,(R Z6674 u52 52),Z2076,Z2076⟩,⟨(R u45 Z3115 45),(R Z7759 u52 52),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z579,Z4689,Z579,Z579⟩,⟨(R u91 Z1411 91),(R Z5616 u96 96),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2300 45),(R Z6916 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩⟩,⟨⟨⟨Z87,Z3682,Z87,Z87⟩,⟨(R u87 Z981 87),(R Z4920 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1773,Z6078,Z1773,Z1773⟩,⟨(R u113 Z2603 113),Z7405,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z285,(R Z4011 u96 96),Z285,Z285⟩,⟨Z1146,(R Z5095 u78 78),Z1146,Z1146⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),Z7637,(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4445,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,(R (R Z5275 u96 96) u126 126),Z1322,Z1322⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6754,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7786 u30 30) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z608 80),(R Z4755 u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1483,(R Z5710 u96 96),Z1483,Z1483⟩,⟨(R u109 Z2327 109),Z6976,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3739,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1065 u23 23),(R Z4981 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1827 107),Z6194,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2687 49),Z7447,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z330,Z4090,Z330,Z330⟩,⟨(R u87 Z1189 87),(R Z5142 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1994,Z6546,Z1994,Z1994⟩,⟨(R u60 Z2960 60),(R Z7673 u52 52),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z476,(R Z4557 u96 96),Z476,Z476⟩,⟨Z1346,Z5458,Z1346,Z1346⟩,⟨(R u43 Z2217 43),(R Z6828 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z7834 u52 52),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4782 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1517,(R Z5753 u96 96),Z1517,Z1517⟩,⟨(R u112 (R u80 Z2479 80) 112),(R Z7006 u30 30),(R u112 (R u80 Z2479 80) 112),(R u112 (R u80 Z2479 80) 112)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R Z4860 u96 96),(R u112 (R u80 Z810 80) 112),(R u112 (R u80 Z810 80) 112)⟩,⟨(R u87 Z1613 87),(R Z5805 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2515 113),(R (R Z7140 u30 30) u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,Z5022,Z1111,Z1111⟩,⟨Z1879,(R Z6346 u64 64),Z1879,Z1879⟩,⟨(R u56 Z2750 56),(R Z7507 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z365,(R Z4159 u78 78),Z365,Z365⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5177 u78 78),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2049,(R (R Z6598 u30 30) u64 64),Z2049,Z2049⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7733 u30 30),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z512,Z4627,Z512,Z512⟩,⟨(R u91 Z1393 91),(R Z5598 u96 96),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6871,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z926,Z4893,Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5982,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),Z7255,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3881,Z262,Z262⟩,⟨Z1134,(R (R Z5063 u78 78) u96 96),Z1134,Z1134⟩,⟨(R u109 Z1931 109),Z6418,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2830,(R Z7569 u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z388 80),Z4228,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u91 Z1293 91),Z5246,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2082,Z6694,Z2082,Z2082⟩,⟨(R u109 Z3147 109),(R (R Z7771 u30 30) u52 52),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z589,(R Z4733 u78 78),Z589,Z589⟩,⟨Z1425,Z5624,Z1425,Z1425⟩,⟨(R u45 Z2310 45),(R Z6937 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3688,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z994 20),Z4928,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1778,(R Z6098 u64 64),Z1778,Z1778⟩,⟨(R u113 Z2614 113),(R Z7414 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4042 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1177 87),(R Z5116 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1979,Z6494,Z1979,Z1979⟩,⟨(R u113 Z2924 113),Z7648,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4517,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1334,Z5284,Z1334,Z1334⟩,⟨Z2177,Z6786,Z2177,Z2177⟩,⟨Z3239,(R (R (R Z7790 u30 30) u52 52) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z615,(R Z4760 u78 78),Z615,Z615⟩,⟨Z1495,Z5718,Z1495,Z1495⟩,⟨(R u45 Z2336 45),Z6986,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩⟩,⟨⟨⟨Z159,Z3765,Z159,Z159⟩,⟨(R u87 Z1071 87),Z4985,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1841,(R Z6214 u52 52),Z1841,Z1841⟩,⟨(R u113 Z2708 113),(R Z7453 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4114 u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1193 87),(R (R Z5149 u78 78) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2000,Z6562,Z2000,Z2000⟩,⟨Z2982,(R Z7678 u52 52),Z2982,Z2982⟩⟩,⟨⟨Z481,(R Z4561 u96 96),Z481,Z481⟩,⟨Z1350,(R Z5466 u96 96),Z1350,Z1350⟩,⟨(R u43 Z2223 43),Z6842,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3321,(R Z7842 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4807,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z5760 u96 96),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u49 Z2491 49),(R Z7022 u52 52),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4829,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R Z5768 u96 96),Z1572,Z1572⟩,⟨(R u49 Z2500 49),(R Z7036 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z176,Z3817,Z176,Z176⟩,⟨(R u87 Z1083 87),Z5004,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1862 u52 52),Z6298,(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨(R u113 Z2719 113),(R Z7458 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z344,(R Z4130 u78 78),Z344,Z344⟩,⟨(R u87 Z1198 87),(R Z5157 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2021,(R Z6578 u30 30),Z2021,Z2021⟩,⟨(R Z2996 u124 124),(R Z7686 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z489,(R Z4566 u96 96),Z489,Z489⟩,⟨Z1355,Z5475,Z1355,Z1355⟩,⟨(R u107 Z2229 107),(R Z6849 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3327,(R Z7851 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4870,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),Z5827,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2520 113),(R Z7172 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1123,(R Z5034 u126 126),Z1123,Z1123⟩,⟨Z1885,Z6370,Z1885,Z1885⟩,⟨Z2779,(R Z7531 u30 30),Z2779,Z2779⟩⟩,⟨⟨(R Z375 u16 16),(R Z4164 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1275 u27 27),Z5214,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2056,(R Z6634 u52 52),Z2056,Z2056⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7739 u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4651,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1401 91),(R Z5606 u126 126),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z6877 u52 52) u64 64),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z932 u84 84),(R Z4910 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1755,Z6006,Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z7263 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1139,(R (R Z5071 u78 78) u126 126),Z1139,Z1139⟩,⟨Z1956,Z6438,Z1956,Z1956⟩,⟨(R u56 Z2843 56),(R Z7597 u30 30),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 Z393 80),(R Z4248 u126 126),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1309,Z5262,Z1309,Z1309⟩,⟨(R u112 Z2093 112),Z6719,(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7778 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4743,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5636 u126 126),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2316 109),Z6953,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1003 20),Z4936,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1784,(R Z6134 u30 30),Z1784,Z1784⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7429 u52 52),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4078,Z300,Z300⟩,⟨(R u87 Z1182 87),(R Z5121 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1986,Z6518,Z1986,Z1986⟩,⟨Z2946,(R Z7654 u30 30),Z2946,Z2946⟩⟩,⟨⟨Z465,Z4529,Z465,Z465⟩,⟨Z1339,(R Z5296 u126 126),Z1339,Z1339⟩,⟨Z2204,Z6800,Z2204,Z2204⟩,⟨Z3248,(R (R Z7795 u30 30) u64 64),Z3248,Z3248⟩⟩,⟨⟨(R u45 Z633 45),Z4769,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1506,Z5731,Z1506,Z1506⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6999,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z750,(R Z4836 u126 126),Z750,Z750⟩,⟨Z1588,(R Z5778 u96 96),Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z7089,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3828,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1098,Z5011,Z1098,Z1098⟩,⟨Z1869,Z6318,Z1869,Z1869⟩,⟨Z2734,Z7476,Z2734,Z2734⟩⟩,⟨⟨Z353,(R Z4146 u78 78),Z353,Z353⟩,⟨(R u20 Z1212 20),(R Z5164 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2038,(R Z6586 u30 30),Z2038,Z2038⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7693,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z501,(R (R Z4582 u96 96) u126 126),Z501,Z501⟩,⟨Z1359,(R Z5486 u126 126),Z1359,Z1359⟩,⟨(R u107 Z2234 107),(R Z6853 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4877,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5852 u126 126),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7229 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,Z5041,Z1127,Z1127⟩,⟨Z1889,Z6386,Z1889,Z1889⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7535 u30 30),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4168 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u91 Z1281 91),Z5236,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2065 56),(R Z6653 u52 52),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u45 Z3108 45),Z7755,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4685 u126 126),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1408 91),(R Z5610 u96 96),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6900 u64 64),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4914 u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1770,Z6050,Z1770,Z1770⟩,⟨Z2575,(R Z7291 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z276,Z4000,Z276,Z276⟩,⟨Z1143,(R (R Z5092 u78 78) u96 96),Z1143,Z1143⟩,⟨Z1965,Z6454,Z1965,Z1965⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R Z7602 u30 30),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z398,(R Z4430 u96 96),Z398,Z398⟩,⟨Z1316,(R Z5269 u96 96),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6736,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3211,(R Z7783 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u80 Z603 80),Z4750,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),(R Z5652 u126 126),(R (R (R Z1465 u84 84) u96 96) u124 124),(R (R (R Z1465 u84 84) u96 96) u124 124)⟩,⟨(R u109 Z2324 109),Z6967,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3458⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨Z1042,(R Z4964 u126 126),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z6182,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7438,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4083 u96 96),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1186 87),(R Z5139 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1991,(R Z6534 u30 30),Z1991,Z1991⟩,⟨(R u60 Z2957 60),(R Z7658 u30 30),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z472,Z4552,Z472,Z472⟩,⟨Z1343,(R Z5433 u96 96),Z1343,Z1343⟩,⟨(R u43 Z2213 43),(R Z6820 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3261 u111 111),Z7821,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u109 Z660 109),Z4775,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1514,(R Z5741 u126 126),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7003 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z755 80),(R Z4857 u126 126),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1610 91),Z5796,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2512 113),(R Z7128 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3832,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1105,(R Z5015 u96 96),Z1105,Z1105⟩,⟨Z1876,Z6334,Z1876,Z1876⟩,⟨(R u56 Z2747 56),(R Z7492 u30 30),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z359,(R Z4156 u78 78),Z359,Z359⟩,⟨(R u56 Z1217 56),(R Z5171 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z2046 u111 111),(R Z6594 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u107 Z3037 107),(R Z7703 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z508 u78 78),Z4600,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1390 91),(R Z5497 u126 126),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R u107 Z2241 107) u111 111),Z6863,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z894 20),(R Z4887 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5970,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7248 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨Z1131,(R Z5058 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1918 109),Z6406,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2795 56),(R Z7557 u52 52),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4214 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1287,Z5240,Z1287,Z1287⟩,⟨(R u112 Z2077 112),(R Z6682 u52 52),(R u112 Z2077 112),(R u112 Z2077 112)⟩,⟨(R u45 Z3121 45),(R (R Z7762 u52 52) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z586 u16 16),Z4691,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1412 91),Z5617,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u45 Z2301 45),Z6933,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3420⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨(R u20 Z990 20),Z4924,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1774,Z6085,Z1774,Z1774⟩,⟨(R u113 Z2604 113),(R Z7406 u52 52),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z286,(R Z4012 u96 96),Z286,Z286⟩,⟨Z1147,(R Z5096 u78 78),Z1147,Z1147⟩,⟨Z1969,(R Z6474 u52 52),Z1969,Z1969⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7643 u30 30),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4447,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5276 u96 96),Z1323,Z1323⟩,⟨Z2155,(R Z6755 u30 30),Z2155,Z2155⟩,⟨(R Z3236 u64 64),(R (R Z7787 u30 30) u52 52),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u80 Z609 80),(R Z4757 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1484,(R Z5711 u96 96),Z1484,Z1484⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6977 u52 52),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3464⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3741,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1067,Z4982,Z1067,Z1067⟩,⟨(R u107 Z1828 107),(R Z6198 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R Z7448 u52 52),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z332 87),Z4092,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),(R (R Z5146 u78 78) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1995,(R Z6550 u52 52),Z1995,Z1995⟩,⟨(R u60 Z2962 60),Z7675,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z477,(R Z4558 u96 96),Z477,Z477⟩,⟨Z1347,(R Z5462 u126 126),Z1347,Z1347⟩,⟨(R u43 Z2218 43),(R Z6830 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3317,(R Z7835 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z689,Z4783,Z689,Z689⟩,⟨Z1518,(R Z5754 u96 96),Z1518,Z1518⟩,⟨(R u112 (R u80 Z2480 80) 112),(R Z7007 u30 30),(R u112 (R u80 Z2480 80) 112),(R u112 (R u80 Z2480 80) 112)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 (R u80 Z812 80) 112),(R Z4861 u96 96),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨Z1614,Z5806,Z1614,Z1614⟩,⟨(R u113 Z2516 113),(R Z7141 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,Z5023,Z1114,Z1114⟩,⟨Z1880,Z6350,Z1880,Z1880⟩,⟨Z2752,Z7508,Z2752,Z2752⟩⟩,⟨⟨Z366,(R Z4160 u78 78),Z366,Z366⟩,⟨(R u56 Z1221 56),(R (R Z5181 u78 78) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2050,(R (R Z6599 u30 30) u64 64),Z2050,Z2050⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7735 u30 30),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4628,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1394 91),Z5599,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2246 43),Z6872,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z927,(R Z4903 u126 126),Z927,Z927⟩,⟨Z1731,Z5986,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R Z7259 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨Z1135,(R Z5064 u78 78),Z1135,Z1135⟩,⟨Z1939,Z6422,Z1939,Z1939⟩,⟨(R u87 Z2831 87),Z7574,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z389,Z4229,Z389,Z389⟩,⟨(R u91 Z1296 91),(R Z5258 u96 96),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u112 Z2084 112),(R Z6698 u64 64),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R u109 Z3150 109),(R Z7772 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z590 u16 16),Z4738,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1426 60),Z5626,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2311 45),Z6939,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z995 20),Z4929,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1779,Z6102,Z1779,Z1779⟩,⟨(R u113 Z2616 113),Z7417,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4044 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1178 87),(R (R Z5117 u78 78) u96 96),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1981,(R Z6498 u30 30),Z1981,Z1981⟩,⟨(R u113 Z2928 113),Z7650,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4519,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1335,Z5286,Z1335,Z1335⟩,⟨Z2178,Z6787,Z2178,Z2178⟩,⟨Z3241,(R Z7791 u30 30),Z3241,Z3241⟩⟩,⟨⟨Z618,(R Z4761 u78 78),Z618,Z618⟩,⟨Z1497,Z5719,Z1497,Z1497⟩,⟨(R u45 Z2337 45),(R Z6991 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3769,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u87 Z1072 87),(R Z4989 u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1850,Z6218,Z1850,Z1850⟩,⟨(R u113 Z2712 113),(R Z7454 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4116 u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1194 87),(R (R Z5150 u78 78) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,(R Z6566 u64 64),Z2006,Z2006⟩,⟨Z2992,(R Z7679 u52 52),Z2992,Z2992⟩⟩,⟨⟨Z483,(R Z4562 u96 96),Z483,Z483⟩,⟨Z1351,(R Z5467 u96 96),Z1351,Z1351⟩,⟨(R u43 Z2224 43),(R Z6843 u52 52),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3322,(R Z7843 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4811 u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5761 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u49 Z2492 49),Z7023,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38093 ok38093)
