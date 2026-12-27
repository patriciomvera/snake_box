import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s22536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335354) (lf 57349) (lf 57349)) (node (lf 103365905588388) (lf 927833887450021928) (lf 103365905588388) (lf 103365905588388)) (node (lf 100949364644900102929432590) (lf 12616957964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783)) (node (node (lf 11476885643) (lf 1144026468625399884) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950966112276) (lf 1008916274136809530) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406084) (lf 127553281785876) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783927)) (node (node (lf 1810581) (lf 14227767342) (lf 1810581) (lf 1810581)) (node (lf 35738356244535) (lf 122608163454988) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321741) (lf 828755797172748330) (lf 6510321741) (lf 6510321741)) (lf 3408159)) (node (node (lf 92919941079177) (lf 15033401440) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 6567788562548890320904) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 134153036005436) (lf 7449927719) (lf 7449927719)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 1335420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 100059450884142) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 7674611224670521081870) (lf 44535523156041) (lf 44535523156041)) (lf 62129722499121)) (node (node (lf 113259295359110) (lf 136352529088632) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802102669479) (lf 131949717749818) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827033) (lf 96768029491236) (lf 1827033) (lf 1827033)) (lf 1121531562716496056)) (node (node (lf 1843393) (lf 139650191573046) (lf 1843393) (lf 1843393)) (node (lf 34638307647519) (lf 14966636582) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 9002812845468741419056) (lf 1827023) (lf 1827023)) (lf 3244331)) (node (node (lf 8560118009301034123428) (lf 9371702681051725103134) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 114358336749576) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820872) (lf 1099005860212736104) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3228009))) (node (node (node (lf 13221666949) (lf 10939220014) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766697) (lf 1117002666804314158) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 9530343438) (lf 62128917192777) (lf 62128917192777)) (lf 111830139851395719213236274)) (node (node (lf 10134659219) (lf 10604216350) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 1116998269026631744) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 114360215797796) (lf 8120901717) (lf 8120901717)) (lf 114852565098911132447113276)) (node (node (lf 1026913085091496068) (lf 131954281152576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702584) (lf 12617244732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 11812044848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 1053936882281627786) (lf 864777994169171998) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663051) (lf 792723697592205324) (lf 1663051) (lf 1663051)) (lf 132506789159081) (lf 3506547))) (node (node (node (lf 4899282953) (lf 139648916504634) (lf 4899282953) (lf 4899282953)) (node (lf 3825623061) (lf 864791188308705334) (lf 3825623061) (lf 3825623061)) (node (lf 1080987069898670284) (lf 6789194534027151147028) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 136355885498596)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 8855446074954330406990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 614427) (lf 104464745218086) (lf 614427) (lf 614427)) (lf 3227907)) (node (node (lf 31338833174565) (lf 136353133035596) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 846751500762972168) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 103366441533496) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 33538393350157) (lf 9371864810638310735902) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 801737494051029004) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930637) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 13087801408) (lf 1138821) (lf 1138821)) (node (lf 61026184060971) (lf 8265006128515753967656) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858267791) (lf 114356457701388) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262788374758)) (node (node (lf 5167489029) (lf 1080980471888609364) (lf 5167489029) (lf 5167489029)) (node (lf 93694038668630720082395158) (lf 1080976068271767610) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729171) (lf 134150351650836) (lf 729171) (lf 729171)) (lf 13872496543863466164280)) (node (node (lf 1302559) (lf 1015854) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 778252) (lf 35738356211759) (lf 35738356211759)) (node (lf 8389369933) (lf 104465013653546) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 128104984289447) (lf 139654083887216) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 93467615510536) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 130854635290686) (lf 15638257831) (lf 15638257831)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 89620801241118) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622121) (lf 1144014369366392878) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 96766553096206) (lf 53331750412361) (lf 53331750412361)) (lf 13577312604388730732592)) (node (node (lf 3288457229) (lf 94568603549726) (lf 3288457229) (lf 3288457229)) (node (lf 105015642742935) (lf 7600959383852160712768) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 801730900873592868) (lf 1728711) (lf 1728711)) (lf 8389615731)) (node (node (lf 352291) (lf 13825065018) (lf 352291) (lf 352291)) (node (lf 140200686117047) (lf 14161412144) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944728738600517712) (lf 101166881374256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244337)) (node (node (lf 8560118009301034107016) (lf 900806791724908574) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 134149546344456) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803303) (lf 15972810860) (lf 136905372803303) (lf 136905372803303)) (lf 3195245))) (node (node (node (lf 2617368583) (lf 13087244334) (lf 2617368583) (lf 2617368583)) (node (lf 105564995944616) (lf 1080976068271767598) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858317001) (lf 6567779561946705330196) (lf 114912858317001) (lf 114912858317001)) (lf 16577880243)) (node (node (lf 7748434236364146507923) (lf 11274764328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719529) (lf 8855355999663247949896) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272277) (lf 134151425392676) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 112163608428616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421881) (lf 14161526846) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876163) (lf 7010591508201761865778) (lf 1876163) (lf 1876163)) (lf 3473729)) (node (node (lf 33538393350187) (lf 1116979577060016158) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772262603) (lf 90167201529868) (lf 15772262603) (lf 15772262603)) (lf 8855486620552901755048) (lf 3424633))) (node (node (node (lf 900812293645844612) (lf 1080971125838446656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3422855189) (lf 918834387863830582) (lf 3422855189) (lf 3422855189)) (node (lf 942163) (lf 6789203541226405904404) (lf 942163) (lf 942163)) (lf 136355885383892)) (node (node (lf 3959676955) (lf 112161729380396) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026797) (lf 9372062995410194464846) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 11140956198) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 57727649128487) (lf 123159127523406) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 6124958618387998687240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 127555697705016) (lf 7852564549) (lf 7852564549)) (lf 3440975)) (node (node (lf 59927477723173) (lf 9150593953745941037086) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912724082885) (lf 1044931877552914444) (lf 114912724082885) (lf 114912724082885)) (lf 110016824881924623630630988) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 13826023502) (lf 1138823) (lf 1138823)) (node (lf 34637770743847) (lf 8855446054063609479208) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532717199) (lf 884748) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712696983758)) (node (node (lf 3154370575) (lf 1144030866671910996) (lf 3154370575) (lf 3154370575)) (node (lf 105015777091763) (lf 1080977167783411770) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 6936741473815424745508) (lf 680007) (lf 680007)) (lf 136905775554745)) (node (node (lf 10551960982613777367054) (lf 109963377180726) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823350956079) (lf 950356289404665892) (lf 69823350956079) (lf 69823350956079)) (node (lf 14832804045) (lf 1044928579286925354) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 97318121808009) (lf 756691601904173086) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 8560090965708674318344) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 13154222148) (lf 16577781927) (lf 16577781927)) (lf 3539297))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 7583703087) (lf 131948912001070) (lf 7583703087) (lf 7583703087)) (node (lf 6510223439) (lf 104463134605326) (lf 6510223439) (lf 6510223439)) (lf 132506789224625)) (node (node (lf 3288440841) (lf 105563719991326) (lf 3288440841) (lf 3288440841)) (node (lf 9076653869361651925142) (lf 9371864829330008408128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023647) (lf 7010591500505180471332) (lf 2023647) (lf 2023647)) (lf 17114816755)) (node (node (lf 1400995) (lf 16643981370) (lf 1400995) (lf 1400995)) (node (lf 139650863194294) (lf 14161428530) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457315920) (lf 8781505959779352690736) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 58827026571307) (lf 1144001175226794014) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107668971721) (lf 765693303332175884) (lf 128107668971721) (lf 128107668971721)) (lf 128108608430249) (lf 3162479))) (node (node (node (lf 13355786375) (lf 107214598537270) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 116556554731566) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 9002749779680795328532) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867123)) (node (node (lf 116558232961156) (lf 113260972589096) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897448) (lf 9371954905720602493000) (lf 105565532897448) (lf 105565532897448)) (node (lf 16711950553) (lf 7010555472807673069606) (lf 16711950553) (lf 16711950553)) (lf 140204578889919)) (node (node (lf 100616656707719) (lf 131954818023496) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115557171377) (lf 15571083368) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990891) (lf 7010609522600271380530) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 24741897609229) (lf 8855301933377975222302) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 11140382732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449976939) (lf 3219847))) (node (node (node (lf 1138699) (lf 1008916280780783688) (lf 1138699) (lf 1138699)) (node (lf 4094107669) (lf 9372062982216054931510) (lf 4094107669) (lf 4094107669)) (node (lf 1728659) (lf 97866467393556) (lf 1728659) (lf 1728659)) (lf 8523800679)) (node (node (lf 1269907) (lf 11543740460) (lf 1269907) (lf 1269907)) (node (lf 68723570860077) (lf 9150666047623862812768) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 6936768498711723900970) (lf 1728715) (lf 1728715)) (lf 3244301)) (node (node (lf 31338833158153) (lf 139651802185806) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377247941) (lf 6936615357632695353352) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 134152767569976) (lf 15638241477) (lf 15638241477)) (lf 3375445)) (node (node (lf 103915728511147) (lf 92362869424168) (lf 103915728511147) (lf 103915728511147)) (node (lf 114362968260804) (lf 828760191729549324) (lf 114362968260804) (lf 114362968260804)) (lf 69826572574799) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 16107462768) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 9372062974519473537064) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 6936714440123032567822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946225)) (node (node (lf 113810124955787) (lf 123158389555296) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015777091751) (lf 116556554731578) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 6789194542823244169252) (lf 581655) (lf 581655)) (lf 136904835801273)) (node (node (lf 105014032031887) (lf 123157516910646) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 116009483468836) (lf 69823216705591) (lf 69823216705591)) (node (lf 778319) (lf 130853293113386) (lf 778319) (lf 778319)) (lf 3227943)) (node (node (lf 128104447385737) (lf 7600815249972386922526) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 8560136001704948105224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642343) (lf 127557308317776) (lf 66528037642343) (lf 66528037642343)) (lf 3309923))) (node (node (node (lf 10000343173) (lf 918841537910636588) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446953) (lf 927847081589604398) (lf 62126769446953) (lf 62126769446953)) (node (lf 5436448841) (lf 8781587005880947834894) (lf 5436448841) (lf 5436448841)) (lf 1085498367650955440)) (node (node (lf 1225023082331226120) (lf 116558836432926) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1515577) (lf 8855446067257749012544) (lf 1515577) (lf 1515577)) (node (lf 9076798002143725928598) (lf 846766897147379748) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020088513050675347548)) (node (node (lf 125905692598437) (lf 112163071557696) (lf 125905692598437) (lf 125905692598437)) (node (lf 139650796011678) (lf 14966784056) (lf 139650796011678) (lf 139650796011678)) (node (lf 876645) (lf 114361021104176) (lf 876645) (lf 876645)) (lf 3522871)) (node (node (lf 129204227498123) (lf 8264961087021922041886) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560226109437932765320) (lf 81371108376588) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835899561) (lf 3441009))) (node (node (node (lf 11208417415) (lf 123156241842234) (lf 11208417415) (lf 11208417415)) (node (lf 1089971177395601554) (lf 1144037459110920238) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353741) (lf 6494019607249497178132) (lf 132506252353741) (lf 132506252353741)) (lf 8389566549)) (node (node (lf 3691241495) (lf 136350717116456) (lf 3691241495) (lf 3691241495)) (node (lf 136352328261800) (lf 8855446073854818779212) (lf 136352328261800) (lf 136352328261800)) (node (lf 761883) (lf 97867675353126) (lf 761883) (lf 761883)) (lf 1148555359906676926)) (node (node (lf 1035920284480454790) (lf 113263388508236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 869299194305118384) (lf 16376291444) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 127555295051826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 59926403964941) (lf 8265042151815214858270) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 846770192460890124) (lf 42336231399437) (lf 42336231399437)) (lf 16040943819) (lf 3441021))) (node (node (node (lf 2885804043) (lf 1008918479804039244) (lf 2885804043) (lf 2885804043)) (node (lf 7852204053) (lf 1008911876090232890) (lf 7852204053) (lf 7852204053)) (node (lf 102762089264516544363790356) (lf 101165002326036) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130791)) (node (node (lf 1269909) (lf 12885426222) (lf 1269909) (lf 1269909)) (node (lf 8389107757) (lf 122605478772748) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 9002803834970951778346) (lf 1663131) (lf 1663131)) (lf 3457297)) (node (node (lf 57728186064937) (lf 14228095060) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 78074452492296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 127555966140476) (lf 15369543845) (lf 15369543845)) (lf 3490133)) (node (node (lf 846773498580123812) (lf 8264961092519480180776) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 101162317971468) (lf 1695823) (lf 1695823)) (lf 110621361578709332567834702) (lf 1597486))))) (node (node (node (node (node (lf 90119) (lf 548922) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 954855485616898088) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 12751192076) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203907735759)) (node (node (lf 13624500363) (lf 113260637421646) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950965997588) (lf 1117002666804314170) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 8117540287063797563540) (lf 1098959680724369428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781943)) (node (node (lf 1810621) (lf 15033172014) (lf 1810621) (lf 1810621)) (node (lf 35738356244527) (lf 14966161420) (lf 35738356244527) (lf 35738356244527)) (node (lf 8389402717) (lf 101166478721066) (lf 8389402717) (lf 8389402717)) (lf 3440927)) (node (node (lf 128104447402149) (lf 139653010145376) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503794375) (lf 6936723444023752441864) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 114361960628286) (lf 16040927463) (lf 16040927463)) (lf 3318163))) (node (node (node (lf 1089541) (lf 1597564) (lf 1089541) (lf 1089541)) (node (lf 35737416622125) (lf 864791188308672558) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 93468018163726) (lf 53331750412365) (lf 53331750412365)) (lf 62129454063665)) (node (node (lf 113260302033034) (lf 1144050657881211000) (lf 113260302033034) (lf 113260302033034)) (node (lf 105015642841239) (lf 1144046255204073530) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 6789203550022498926628) (lf 1777863) (lf 1777863)) (lf 1121530463204868280)) (node (node (lf 15033958558) (lf 12885426234) (lf 15033958558) (lf 15033958558)) (node (lf 69823216672815) (lf 14161362986) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 97868346441776) (lf 2089183) (lf 2089183)) (lf 3309867)) (node (node (lf 8560081976655523119240) (lf 819741997224280094) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 127552476479496) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487820840) (lf 15570141288) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309929))) (node (node (node (lf 13221798021) (lf 107215269134382) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833321) (lf 1144024264971190318) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510223433) (lf 130851414065166) (lf 6510223433) (lf 6510223433)) (lf 16577896691)) (node (node (lf 12013707411) (lf 139648580960286) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 1144019866925105216) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 127554355527716) (lf 6510288969) (lf 6510288969)) (lf 14020088509751603462204)) (node (node (lf 1026915284114751620) (lf 136352327729216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 14966816828) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 130853695766576) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 128654337392778) (lf 918821190502924318) (lf 128654337392778) (lf 128654337392778)) (node (lf 5302231115) (lf 801730896981164044) (lf 5302231115) (lf 5302231115)) (lf 136904835670185) (lf 3252619))) (node (node (node (lf 9740205152082650513412) (lf 900827140743299136) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7852204083) (lf 1008906378532044854) (lf 7852204083) (lf 7852204083)) (node (lf 1080987069898670280) (lf 792714905525813268) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 136355885498580)) (node (node (lf 12282159239) (lf 11543199788) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150593980134220103758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007643) (lf 107763280150566) (lf 1007643) (lf 1007643)) (lf 3252619)) (node (node (lf 22542605918217) (lf 13691224140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 9126903816) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 104465953177656) (lf 7852630117) (lf 7852630117)) (lf 3457357)) (node (node (lf 59927477755949) (lf 927828392979054622) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928551661581) (lf 828759092217905164) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930605) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (node (lf 34637904994343) (lf 9371810772940340330536) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 13959299084) (lf 131405666967695) (lf 131405666967695)) (lf 1080995317913796814)) (node (node (lf 5167751181) (lf 1117009268907638868) (lf 5167751181) (lf 5167751181)) (node (lf 93696104730989123407855654) (lf 112158508154938) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 6272640672762163413028) (lf 729159) (lf 729159)) (lf 13872496543863466033208)) (node (node (lf 10551960965571011592206) (lf 17046683694) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 9530138638) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 882798992701292586) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 101716168335497) (lf 16644014200) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503777927) (lf 6936768480020026228744) (lf 15503777927) (lf 15503777927)) (node (lf 16577847527) (lf 134153170223166) (lf 16577847527) (lf 16577847527)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 89620801339422) (lf 4630585349) (lf 4630585349)) (node (lf 3288719401) (lf 105557411708974) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434569) (lf 97866064740366) (lf 62127843434569) (lf 62127843434569)) (lf 132507192074449)) (node (node (lf 5435940877) (lf 10603577374) (lf 5435940877) (lf 5435940877)) (node (lf 135802505322663) (lf 8265042170506912530496) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 9002812838871671652388) (lf 2023635) (lf 2023635)) (lf 8389615723)) (node (node (lf 417827) (lf 14227767354) (lf 417827) (lf 417827)) (node (lf 140200686117023) (lf 14966718512) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 7674692308155511570480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326257)) (node (node (lf 1400875) (lf 918821190502826014) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 846754799297871884) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789404841) (lf 16375513196) (lf 132506789404841) (lf 132506789404841)) (lf 3244397))) (node (node (node (lf 9597689991) (lf 100066497347638) (lf 9597689991) (lf 9597689991)) (node (lf 131953275011240) (lf 1008919572671741998) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709085573325) (lf 6789140490831622602772) (lf 123709085573325) (lf 123709085573325)) (lf 16846315699)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 9371864833728054919240) (lf 136902151184567) (lf 136902151184567)) (node (lf 14564368585) (lf 6567806593440074252326) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952419553314) (lf 113263120072776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 106115691389105) (lf 14966833214) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 828760195219259442) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 26941055131661) (lf 1144001175226892318) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 1098968476816801804) (lf 13758980235) (lf 13758980235)) (lf 9150634525732254580904) (lf 3449251))) (node (node (node (lf 900812293645844612) (lf 1116999922857476160) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7852154917) (lf 954863184882860086) (lf 7852154917) (lf 7852154917)) (node (lf 1745107) (lf 7010564470111323176980) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 3959644171) (lf 116559775957036) (lf 3959644171) (lf 3959644171)) (node (lf 68723839311931) (lf 9371954912317672259668) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 134151559610406) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 57728185999399) (lf 131955220676686) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 6272532570977943535624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 1098979471933669432) (lf 7852564517) (lf 7852564517)) (lf 3457359)) (node (node (lf 59926403915789) (lf 1008893186271871006) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 96764271394828) (lf 121510062301381) (lf 121510062301381)) (lf 110016824881924623630630956) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 14228676692) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 9150593959243499175976) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532684431) (lf 15972810764) (lf 131405532684431) (lf 131405532684431)) (lf 1974385)) (node (node (lf 5301854223) (lf 1080987068958376032) (lf 5301854223) (lf 5301854223)) (node (lf 101717107957927) (lf 1117005965339246650) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 765702103854563364) (lf 679959) (lf 679959)) (lf 136905641238745)) (node (node (lf 10671546511) (lf 112162400469046) (lf 10671546511) (lf 10671546511)) (node (lf 69823350956063) (lf 1004399484933111844) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 127554758180906) (lf 1810645) (lf 1810645)) (lf 3326245)) (node (node (lf 128104984289445) (lf 756691602709479454) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 97865662087176) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 130855037943876) (lf 15503777959) (lf 15503777959)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 1116982328389730334) (lf 2483200005) (lf 2483200005)) (node (lf 4362477613) (lf 8321974318) (lf 4362477613) (lf 4362477613)) (node (lf 7583965263) (lf 7674728318260832927758) (lf 7583965263) (lf 7583965263)) (lf 132507124957392)) (node (node (lf 5435924489) (lf 109961766567966) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 8265069192104676802624) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826967) (lf 828752498637864996) (lf 1826967) (lf 1826967)) (lf 17114816747)) (node (node (lf 1466531) (lf 1015866) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656606) (lf 14966734898) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101272273) (lf 104465416306736) (lf 15101272273) (lf 15101272273)) (lf 3408183)) (node (node (lf 90068884532267570048622626) (lf 819741997492781086) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107132035209) (lf 792714901499052044) (lf 128107132035209) (lf 128107132035209)) (lf 136905372803301) (lf 3244399))) (node (node (node (lf 10134610055) (lf 109964249595962) (lf 10134610055) (lf 10134610055)) (node (lf 7717969971) (lf 1080987063388209198) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353743) (lf 90169885884436) (lf 132506252353743) (lf 132506252353743)) (lf 68727597867093)) (node (node (lf 1237015) (lf 116559507521576) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780456) (lf 1117002667073142856) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711885001) (lf 792724801130463270) (lf 16711885001) (lf 16711885001)) (lf 140204578824383)) (node (node (lf 127005875314855) (lf 136352864600136) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953559225) (lf 1728620) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 103366038880306) (lf 1925315) (lf 1925315)) (lf 3195205)) (node (node (lf 59926403964965) (lf 864777998195752990) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679437) (lf 792726996127137804) (lf 1679437) (lf 1679437)) (lf 7315742763) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1117002671837872200) (lf 1006739467) (lf 1006739467)) (node (lf 7852236857) (lf 1144014369366966326) (lf 7852236857) (lf 7852236857)) (node (lf 1744981) (lf 7010591491709087449108) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 1269899) (lf 139649520484396) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1080987064193646688) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 7010555475006696325162) (lf 2056403) (lf 2056403)) (lf 3293453)) (node (node (lf 57728185999397) (lf 123159530176596) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 7674485120582419595272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 104466221613116) (lf 15638241445) (lf 15638241445)) (lf 3391829)) (node (node (lf 103915460059301) (lf 918826688060964904) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960239378634) (lf 97863783038988) (lf 120960239378634) (lf 120960239378634)) (lf 69826572574767) (lf 13087604776)))) (node (node (node (node (lf 1335435) (lf 16107724912) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 918828887084220460) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 90169483231246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856913457)) (node (node (lf 113810124955783) (lf 1117024662070427760) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015777091735) (lf 1080987063388209210) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 6936768495413189017636) (lf 974871) (lf 974871)) (lf 1121531563521933528)) (node (node (lf 8191210140077751713934) (lf 131953610063926) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576082975) (lf 122606553235492) (lf 34638576082975) (lf 34638576082975)) (node (lf 1040479) (lf 134151828045866) (lf 1040479) (lf 1040479)) (lf 3326247)) (node (node (lf 101716705222793) (lf 8264898036627138740254) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135754527527676485877768) (lf 103363220307976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642341) (lf 13959528528) (lf 66528037642341) (lf 66528037642341)) (lf 3342691))) (node (node (node (lf 11074084997) (lf 1080971124496269356) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 1008911876090232878) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 114358739402766) (lf 62128917192781) (lf 62128917192781)) (lf 132506722107568)) (node (node (lf 1204243) (lf 123155906297886) (lf 1204243) (lf 1204243)) (node (lf 4362543159) (lf 1008911877969543232) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 103365099356196) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 774711505958748292) (lf 113262583201856) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1581121) (lf 122608163848252) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1044931877821808688) (lf 876647) (lf 876647)) (lf 3359035)) (node (node (lf 94569476931722) (lf 9150404802561591132190) (lf 94569476931722) (lf 94569476931722)) (node (lf 8560262138234951729288) (lf 1098959680723648524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 128108474212521) (lf 3457393))) (node (node (node (lf 13356032135) (lf 123158389325882) (lf 13356032135) (lf 13356032135)) (node (lf 133052920774802) (lf 131949717749806) (lf 133052920774802) (lf 133052920774802)) (node (lf 132506252353737) (lf 765693307761541140) (lf 132506252353737) (lf 132506252353737)) (lf 136905641320661)) (node (node (lf 10671546515) (lf 11275305000) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1008918475039309900) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007699) (lf 101166210285606) (lf 1007699) (lf 1007699)) (lf 1148553160883421374)) (node (node (lf 1035927981061849222) (lf 116561923440716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 16376389748) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1098976173398786098) (lf 7315726437) (lf 7315726437)) (lf 3424585)) (node (node (lf 33538393350181) (lf 9150485867354883948574) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710733) (lf 93465736462348) (lf 59928551710733) (lf 59928551710733)) (lf 16040943787) (lf 3473789))) (node (node (node (lf 10403045515) (lf 1080976073842098252) (lf 10403045515) (lf 10403045515)) (node (lf 4093943829) (lf 1080969471201902650) (lf 4093943829) (lf 4093943829)) (node (lf 102762974726248130400632852) (lf 103364025614356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130743)) (node (node (lf 1548443) (lf 13422362670) (lf 1548443) (lf 1548443)) (node (lf 12953559213) (lf 116009482878988) (lf 12953559213) (lf 12953559213)) (node (lf 2056347) (lf 96768432144426) (lf 2056347) (lf 2056347)) (lf 3522833)) (node (node (lf 57728185999369) (lf 139652204838996) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670172895966150788) (lf 6124985639985762959368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1098981670956924988) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 96768634470564) (lf 864783491727310888) (lf 96768634470564) (lf 96768634470564)) (node (lf 100949364644900102929465414) (lf 1098979471933243404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110620845065368920025317422) (lf 12215148598))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1597498) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994347) (lf 1008898681950650408) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967755) (lf 107759387836428) (lf 131405666967755) (lf 131405666967755)) (lf 140203773485263)) (node (node (lf 909820593553129611) (lf 113262784905294) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1499191) (lf 109959484866618) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 9932996628) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2039929)) (node (node (lf 14832607381) (lf 16107044910) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244511) (lf 679948) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 846770195682263082) (lf 6241820749) (lf 6241820749)) (lf 3473695)) (node (node (lf 101716705222823) (lf 136355548954736) (lf 101716705222823) (lf 101716705222823)) (node (lf 13490512007) (lf 91268592222216) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 127556100358206) (lf 16577798375) (lf 16577798375)) (lf 3375457))) (node (node (node (lf 872488965) (lf 17046986878) (lf 872488965) (lf 872488965)) (node (lf 3288719405) (lf 1008906378532012078) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 6936768483318561112078) (lf 62127843434573) (lf 62127843434573)) (lf 13577312605488510795824)) (node (node (lf 113260302033030) (lf 139651063988348) (lf 113260302033030) (lf 113260302033030)) (node (lf 135802505322675) (lf 139646433460282) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 6936777502612443775012) (lf 2023641) (lf 2023641)) (lf 2056315)) (node (node (lf 303139) (lf 13422362682) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 1004400585250062384) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826975) (lf 828759095707631664) (lf 1826975) (lf 1826975)) (lf 3326251)) (node (node (lf 8560118005452542083208) (lf 86865311285278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 9127690248) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 130857453863016) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342697))) (node (node (node (lf 1105927) (lf 131954482479150) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 927853678659469358) (lf 132504104607917) (lf 132504104607917)) (node (lf 7583965257) (lf 134149948997646) (lf 7583965257) (lf 7583965257)) (lf 16846332147)) (node (node (lf 12013723795) (lf 11274666024) (lf 12013723795) (lf 12013723795)) (node (lf 8120705081) (lf 7600977402648716738632) (lf 8120705081) (lf 8120705081)) (node (lf 8120967257) (lf 1098968476817391652) (lf 8120967257) (lf 8120967257)) (lf 2089087)) (node (node (lf 1368103) (lf 12885917760) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 1099000917376532542) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 134152230699056) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 1417261) (lf 1008893184392511518) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 828752495148040204) (lf 5167996939) (lf 5167996939)) (lf 9150666052579048063176) (lf 3375481))) (node (node (node (lf 92368171745412) (lf 918841539252813888) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094058533) (lf 1144014369366425654) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898653896) (lf 9002803822876323872788) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1117027414004498644)) (node (node (lf 819742003734659206) (lf 105564659515436) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 9371954909019137376334) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 114360350015526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293443)) (node (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 5460875831733246869512) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 107764488110136) (lf 7315693637) (lf 7315693637)) (lf 3359055)) (node (node (lf 59926672416781) (lf 8265096195010743402526) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 846773490995822604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722466349) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 13691543628) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 8265060171711282511912) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532717255) (lf 15570108428) (lf 131405532717255) (lf 131405532717255)) (lf 1144046262788374734)) (node (node (lf 9887797121270128132100) (lf 116556554731587) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 1144026463994478650) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 91270471270436) (lf 974937) (lf 974937)) (lf 13872496542763149099064)) (node (node (lf 10551960982613777399830) (lf 12214288438) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 14161182740) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 107763548586026) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 128104447402121) (lf 139654620758136) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 792708308456046600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 114362363281476) (lf 16040911047) (lf 16040911047)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 954852741804097566) (lf 1409392645) (lf 1409392645)) (node (lf 4362477615) (lf 112155286781998) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 101164599672846) (lf 5436465225) (lf 5436465225)) (lf 132507192074417)) (node (node (lf 3288457225) (lf 100066161770526) (lf 3288457225) (lf 3288457225)) (node (lf 7010591510958326464662) (lf 900825486912454720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 97867541135396) (lf 1728663) (lf 1728663)) (lf 8389615675)) (node (node (lf 1351843) (lf 15033172026) (lf 1351843) (lf 1351843)) (node (lf 140200551833759) (lf 1004407182454145074) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 846773494217146416) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391797)) (node (node (lf 32438747504683) (lf 1008893184392413214) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 9529573388) (lf 128107668906181) (lf 128107668906181)) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 10134560903) (lf 1008906383028650038) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685164) (lf 1117005965339246638) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178595533) (lf 7010501419716539875348) (lf 132505178595533) (lf 132505178595533)) (lf 9224480056519836713138)) (node (node (lf 14295408787) (lf 109962437656616) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297257) (lf 927851482723237960) (lf 136901614297257) (lf 136901614297257)) (node (lf 16711885013) (lf 765703203366191142) (lf 16711885013) (lf 16711885013)) (lf 14093884494345342271550)) (node (node (lf 88859811084653856798556166) (lf 116561655005256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 14161576004) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 9002839868166017318962) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 59926672416811) (lf 7527136360068471586846) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772278987) (lf 11006148620) (lf 15772278987) (lf 15772278987)) (lf 9150666052579047833768) (lf 3506553))) (node (node (node (lf 109962438189190) (lf 107215269625920) (lf 109962438189190) (lf 109962438189190)) (node (lf 7852154901) (lf 1008906380411404342) (lf 7852154901) (lf 7852154901)) (node (lf 1728707) (lf 801722104780570644) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 10404224882845061103626) (lf 123156845821996) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124077) (lf 1080980467123880020) (lf 4094124077) (lf 4094124077)) (node (lf 1827019) (lf 6567833617236861780010) (lf 1827019) (lf 1827019)) (lf 3178765)) (node (node (lf 57727112241161) (lf 136353267253326) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747322053) (lf 6493893499862860808200) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 12348915768) (lf 6778560549) (lf 6778560549)) (lf 3490127)) (node (node (lf 59927477723149) (lf 9371954882630858309662) (lf 59927477723149) (lf 59927477723149)) (node (lf 990906280989769924) (lf 1098975073886666764) (lf 990906280989769924) (lf 990906280989769924)) (lf 110016382146554406048989228) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 1008898683830009896) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 16375513100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856946281)) (node (node (lf 5301985295) (lf 1117015865977405536) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 113258019799098) (lf 101717107957911) (lf 101717107957911)) (node (lf 778263) (lf 93469494558756) (lf 778263) (lf 778263)) (lf 136905641238713)) (node (node (lf 12819095703) (lf 113261912113206) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148527) (lf 1004406082002976804) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810637) (lf 1098971775352274986) (lf 1810637) (lf 1810637)) (lf 3162407)) (node (node (lf 101716168319113) (lf 7084306415907579953182) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 6936804508817045258248) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 134153572876356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 89620801880094) (lf 4630683653) (lf 4630683653)) (node (lf 7583703085) (lf 139646432919598) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395977) (lf 8781532962685419290638) (lf 53331750395977) (lf 53331750395977)) (lf 132507124957360)) (node (node (lf 5436219405) (lf 112160789856286) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651826838) (lf 9150539929242110165056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023623) (lf 9002839860469435924516) (lf 2023623) (lf 2023623)) (lf 139654823035114)) (node (node (lf 88255274378863047984037892) (lf 17046683706) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650863194270) (lf 1004407182856798264) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714764496) (lf 882802291236175920) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424567)) (node (node (lf 90068884478223274941366282) (lf 7084369466302363254814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769540) (lf 801722100888010764) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 11208351879) (lf 112163272884282) (lf 11208351879) (lf 11208351879)) (node (lf 100067571941522) (lf 1117015860944044078) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085556937) (lf 8560036929110215540756) (lf 123709085556937) (lf 123709085556937)) (lf 8389599349)) (node (node (lf 2080563219) (lf 123156577386536) (lf 2080563219) (lf 2080563219)) (node (lf 136352328261814) (lf 8265069198701746569292) (lf 136352328261814) (lf 136352328261814)) (node (lf 761931) (lf 96768163708966) (lf 761931) (lf 761931)) (lf 1148555360443678942)) (node (node (lf 819747502366670982) (lf 13422788680) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12953559217) (lf 1826924) (lf 12953559217) (lf 12953559217)) (node (lf 1925283) (lf 104465550524466) (lf 1925283) (lf 1925283)) (lf 3227973)) (node (node (lf 33538124898317) (lf 9371810767442782191646) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162635) (lf 801734195516096524) (lf 59928820162635) (lf 59928820162635)) (lf 7449960491) (lf 3391869))) (node (node (node (lf 1812045835) (lf 109964250021960) (lf 1812045835) (lf 1812045835)) (node (lf 3825508373) (lf 900825483422728250) (lf 3825508373) (lf 3825508373)) (node (lf 64327135043605) (lf 828743702544842772) (lf 64327135043605) (lf 64327135043605)) (lf 16712130803)) (node (node (lf 10671579283) (lf 12214255662) (lf 10671579283) (lf 10671579283)) (node (lf 8389140541) (lf 1117015861212676192) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 7231916403891613597738) (lf 1728667) (lf 1728667)) (lf 3326221)) (node (node (lf 57727112224777) (lf 131955623329876) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 8559928836122088685576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 107764756545596) (lf 16443547845) (lf 16443547845)) (lf 3424597)) (node (node (lf 103915728511141) (lf 1008898681950552104) (lf 103915728511141) (lf 103915728511141)) (node (lf 120960038027460) (lf 1098976173398310924) (lf 120960038027460) (lf 120960038027460)) (lf 62129856700463) (lf 11544059948)))) (node (node (node (node (lf 1597579) (lf 16644333688) (lf 1597579) (lf 1597579)) (node (lf 61027123585063) (lf 7527172396562072010796) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 7674593210272011567118) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695761)) (node (node (lf 86871016292486) (lf 131954482577520) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802505339063) (lf 123153624596538) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038938879508502) (lf 792723701618835492) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1121531563521933496)) (node (node (lf 1581215) (lf 136351656640566) (lf 1581215) (lf 1581215)) (node (lf 69823216705583) (lf 14161313828) (lf 69823216705583) (lf 69823216705583)) (node (lf 778271) (lf 6789203556619568693296) (lf 778271) (lf 778271)) (lf 3162411)) (node (node (lf 128105521225897) (lf 9150341752166807830558) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614661) (lf 104462731952136) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 130855843250256) (lf 66528037642313) (lf 66528037642313)) (lf 3178857))) (node (node (node (lf 13221568645) (lf 107213927448620) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 1144019866924613678) (lf 7583834161) (lf 7583834161)) (node (lf 6510223437) (lf 8781695092272004923406) (lf 6510223437) (lf 6510223437)) (lf 1990771)) (node (node (lf 3422724115) (lf 131951999451166) (lf 3422724115) (lf 3422724115)) (node (lf 3825655849) (lf 9371954901322555981888) (lf 3825655849) (lf 3825655849)) (node (lf 6510288981) (lf 104464611000356) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675216444)) (node (node (lf 1026915284316102818) (lf 116561118134336) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35738356260921) (lf 12617146428) (lf 35738356260921) (lf 35738356260921)) (node (lf 843843) (lf 127555160834096) (lf 843843) (lf 843843)) (lf 3391803)) (node (node (lf 128654404575394) (lf 819742001921966110) (lf 128654404575394) (lf 128654404575394)) (node (lf 8560262142083443769480) (lf 9932275724) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136905372803273) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 131954482479162) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094107699) (lf 1144050653250650158) (lf 4094107699) (lf 4094107699)) (node (lf 1008921229322191048) (lf 93468420816916) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905641205973)) (node (node (lf 12282159251) (lf 139649252048936) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 1080976069077368908) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 679963) (lf 8560136018197622521894) (lf 679963) (lf 679963)) (lf 9408965512754617893054)) (node (node (lf 1384489) (lf 123158993305676) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 639585914816921608) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 11946262578) (lf 7852597349) (lf 7852597349)) (lf 3457353)) (node (node (lf 26941055082509) (lf 9371846796239801221150) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 1098971775351734284) (lf 59928820162629) (lf 59928820162629)) (lf 16846250155) (lf 3506557))) (node (node (node (lf 11476787339) (lf 1117004870861127756) (lf 11476787339) (lf 11476787339)) (node (lf 7852236821) (lf 105561438289978) (lf 7852236821) (lf 7852236821)) (node (lf 134704738771141) (lf 104463537258516) (lf 134704738771141) (lf 134704738771141)) (lf 17114783987)) (node (node (lf 12684845205) (lf 13690830894) (lf 12684845205) (lf 12684845205)) (node (lf 12886450348) (lf 122606552645644) (lf 12886450348) (lf 12886450348)) (node (lf 9224371956932425629850) (lf 801734199408476202) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293467)) (node (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302198343) (lf 81372987424776) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 12617351228) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 103365905588394) (lf 900812289283145768) (lf 103365905588394) (lf 103365905588394)) (node (lf 100948774286038799349235726) (lf 12348489740) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 110621361574202983892762670) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 12886237248) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 7822284270745919422504) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 13153894412) (lf 114912858300559) (lf 114912858300559)) (lf 140203773452495)) (node (node (lf 5167489035) (lf 1008922877850550356) (lf 5167489035) (lf 5167489035)) (node (lf 34638307680295) (lf 1008918473160097850) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 130851816718356) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13872496543863466164312)) (node (node (lf 120958896783508) (lf 16643981358) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823350956091) (lf 1728524) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 103365502009386) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 97318121824393) (lf 16107143280) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 765686710691774472) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 12751568958) (lf 15638257863) (lf 15638257863)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 17047249022) (lf 1409359877) (lf 1409359877)) (node (lf 62125695688749) (lf 100063880069166) (lf 62125695688749) (lf 62125695688749)) (node (lf 5436465229) (lf 7010555459613533536270) (lf 5436465229) (lf 5436465229)) (lf 13577312605488242360368)) (node (node (lf 1006739465) (lf 92369580261406) (lf 1006739465) (lf 1006739465)) (node (lf 135801968418983) (lf 7527172407557188288576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777815) (lf 7010564478907416199204) (lf 1777815) (lf 1777815)) (lf 8523849851)) (node (node (lf 319523) (lf 13690830906) (lf 319523) (lf 319523)) (node (lf 69823216607263) (lf 1004403883784994864) (lf 69823216607263) (lf 69823216607263)) (node (lf 1843297) (lf 9002839867066505691184) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 8560118009301034123400) (lf 864777994169073694) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013061) (lf 130851011411976) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 134155988795496) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 136352529055790) (lf 2617319431) (lf 2617319431)) (node (lf 132504104607913) (lf 1008918473160097838) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096337) (lf 6493992585651732906004) (lf 7584096337) (lf 7584096337)) (lf 16443662515)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 8265060189303468556360) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 11006738468) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529118)) (node (node (lf 30239724216359) (lf 139650862661696) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187618913452080) (lf 12751364158) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 6936804531906789441586) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 26941055131685) (lf 1080950779504181278) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 846766893925957644) (lf 13893214411) (lf 13893214411)) (lf 9150666052579048063144) (lf 3408249))) (node (node (node (lf 109960357789828) (lf 954870336271843392) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094058517) (lf 9371810780636921724982) (lf 4094058517) (lf 4094058517)) (node (lf 696403) (lf 96766955749396) (lf 696403) (lf 696403)) (lf 134706416615636)) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 1117005965608026190) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 127554489745446) (lf 1810643) (lf 1810643)) (lf 3350935)) (node (node (lf 26940786663433) (lf 116562057658446) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 6051171642093026263048) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 114361557975096) (lf 7315693605) (lf 7315693605)) (lf 3408207)) (node (node (lf 33538124849165) (lf 8855446048566051340318) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 882802288551657484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68726792233005) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 13691805772) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 9371900844932887904296) (lf 61026184060967) (lf 61026184060967)) (node (lf 113813078204559) (lf 134148204101644) (lf 113813078204559) (lf 113813078204559)) (lf 1144046262788341966)) (node (node (lf 1171471) (lf 116561319788628) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1008919572671742010) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 6494019616045590200356) (lf 729111) (lf 729111)) (lf 136905775554793)) (node (node (lf 10551960982613777399822) (lf 105565330604086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356146207) (lf 14966489108) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843421) (lf 114360618450986) (lf 1843421) (lf 1843421)) (lf 3227941)) (node (node (lf 101716705222821) (lf 17046683772) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 96766150443016) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 127556503011396) (lf 16040911015) (lf 16040911015)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 954870333990141982) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 123151745237038) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 103363622961166) (lf 62128917192783) (lf 62128917192783)) (lf 132507191877809)) (node (node (lf 5435940873) (lf 10603675678) (lf 5435940873) (lf 5435940873)) (node (lf 9076653869361651925158) (lf 8265060184905422045248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 6936804524210208047140) (lf 1827015) (lf 1827015)) (lf 8523833403)) (node (node (lf 1368227) (lf 16107044922) (lf 1368227) (lf 1368227)) (node (lf 105565935550622) (lf 122607492759602) (lf 105565935550622) (lf 105565935550622)) (node (lf 1585320401457348688) (lf 103365904662576) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522869)) (node (node (lf 25841543503883) (lf 86869740470302) (lf 25841543503883) (lf 25841543503883)) (node (lf 128106595131529) (lf 738671705165299724) (lf 128106595131529) (lf 128106595131529)) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 131954281685160) (lf 113258019799086) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 738671709997269012) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 14295408773) (lf 112161460944936) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184553) (lf 8855446071655795523656) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101272265) (lf 93469628776486) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718)) (node (node (lf 88859811120682653817520134) (lf 123158724870216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 15570985064) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 101167015591986) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 33538124898341) (lf 7600923336363444011038) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893197963) (lf 792724797103849484) (lf 13893197963) (lf 13893197963)) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 109962438189188) (lf 918844280247222307) (lf 109962438189188) (lf 109962438189188)) (node (lf 4094107685) (lf 9371954895824997842998) (lf 4094107685) (lf 4094107685)) (node (lf 1990867) (lf 9002812830075578630164) (lf 1990867) (lf 1990867)) (lf 8121147447)) (node (node (lf 1302683) (lf 136350985551916) (lf 1302683) (lf 1302683)) (node (lf 8389107771) (lf 1144030862041382996) (lf 8389107771) (lf 8389107771)) (node (lf 2056415) (lf 6789194546121779052586) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 57727649128485) (lf 13825441870) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840344261) (lf 6567680476157833232392) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 130854232637496) (lf 16443580645) (lf 16443580645)) (lf 3539279)) (node (node (lf 97318390292645) (lf 9372026940224896368670) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769924) (lf 11811553292) (lf 990906280989769924) (lf 990906280989769924)) (lf 1957999) (lf 10940039198)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (node (lf 61027123585067) (lf 1116985074887098408) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 81373390077966) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946257)) (node (node (lf 43433863667727) (lf 123156242071648) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669491) (lf 1008922871206674490) (lf 135802102669491) (lf 135802102669491)) (node (lf 974919) (lf 6567833613938326896676) (lf 974919) (lf 974919)) (lf 136905641107641)) (node (node (lf 12819095695) (lf 116560447045686) (lf 12819095695) (lf 12819095695)) (node (lf 34638576148511) (lf 1004407181514620964) (lf 34638576148511) (lf 34638576148511)) (node (lf 794719) (lf 11409391658) (lf 794719) (lf 794719)) (lf 3211559)) (node (node (lf 128105521160357) (lf 7379454321087469649950) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 101164197019656) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 1044949470007853136) (lf 1908841) (lf 1908841)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 107212987924510) (lf 4630814725) (lf 4630814725)) (node (lf 4362477609) (lf 918839882200645678) (lf 4362477609) (lf 4362477609)) (node (lf 62127843418185) (lf 8560226076996030562318) (lf 62127843418185) (lf 62127843418185)) (lf 132507124760752)) (node (node (lf 1225023082331226124) (lf 113260301500446) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 9076653868811560468630) (lf 954868682440998976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 101166076067876) (lf 2023575) (lf 2023575)) (lf 68727329366077)) (node (node (lf 95119098552453) (lf 109964048269376) (lf 95119098552453) (lf 95119098552453)) (node (lf 1144019871287656606) (lf 122607895412792) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 107763951239216) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 90068884532266470469812234) (lf 7379517371482252951582) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7969930299079227113608) (lf 828743699054886924) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136904835899593) (lf 3408241))) (node (node (node (lf 13355835527) (lf 116561319460922) (lf 13355835527) (lf 13355835527)) (node (lf 133053122240674) (lf 123153624596526) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178579145) (lf 91269397528596) (lf 132505178579145) (lf 132505178579145)) (lf 8121131093)) (node (node (lf 2080563207) (lf 131952670539816) (lf 2080563207) (lf 2080563207)) (node (lf 136351858475176) (lf 8855365009061525962828) (lf 136351858475176) (lf 136351858475176)) (node (lf 1007709) (lf 8560090982201348735014) (lf 1007709) (lf 1007709)) (lf 1148555360443547838)) (node (node (lf 1035927981128999074) (lf 139651399532616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12953526449) (lf 15973638254) (lf 12953526449) (lf 12953526449)) (node (lf 1990851) (lf 114361155321906) (lf 1990851) (lf 1990851)) (lf 3293509)) (node (node (lf 59927477723179) (lf 7527172388865490616350) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 828755793682972684) (lf 59928551710789) (lf 59928551710789)) (lf 16846282987) (lf 3416479))) (node (node (node (lf 2885787659) (lf 1144024269602144328) (lf 2885787659) (lf 2885787659)) (node (lf 7852204069) (lf 918839882200645690) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400632900) (lf 9002839851673342902292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114800375)) (node (node (lf 10671579275) (lf 475182) (lf 10671579275) (lf 10671579275)) (node (lf 68723839311917) (lf 14966390792) (lf 68723839311917) (lf 68723839311917)) (node (lf 2056395) (lf 792727000153718826) (lf 2056395) (lf 2056395)) (lf 3375377)) (node (node (lf 31339370061833) (lf 136353669906516) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 8781289765007005958152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 114361826410556) (lf 16443547813) (lf 16443547813)) (lf 3473749)) (node (node (lf 846773498580123812) (lf 92367298609192) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960239378628) (lf 11945787404) (lf 120960239378628) (lf 120960239378628)) (lf 69826438094895) (lf 13087637548)))) (node (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 8855355984270085161004) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 91268994875406) (lf 1712209) (lf 1712209)) (lf 62129722695729)) (node (node (lf 927828394254614662) (lf 136350381604984) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 101717107859607) (lf 1144037459110920250) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777875) (lf 9002803831672416895012) (lf 1777875) (lf 1777875)) (lf 1121531563521802424)) (node (node (lf 1843359) (lf 12214829110) (lf 1843359) (lf 1843359)) (node (lf 69823216705567) (lf 14966620196) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843423) (lf 801737497943359536) (lf 1843423) (lf 1843423)) (lf 3195179)) (node (node (lf 128104984289417) (lf 756691607138664478) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642281) (lf 134154378182736) (lf 66528037642281) (lf 66528037642281)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 100066497314862) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191848) (lf 918844280247222318) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 7583965261) (lf 127552879132686) (lf 7583965261) (lf 7583965261)) (lf 7852679219)) (node (node (lf 1812127763) (lf 136350046027806) (lf 1812127763) (lf 1812127763)) (node (lf 8120639543) (lf 9372026958916594040896) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 107763145932836) (lf 5973385289) (lf 5973385289)) (lf 14020088513050138345532)) (node (node (lf 8412490009117514285188) (lf 123158187999296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 14161510460) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876611) (lf 1098975073887158320) (lf 876611) (lf 876611)) (lf 3440955)) (node (node (lf 1053936882281627786) (lf 9371765731446508404766) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 765702099425329164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905372803241) (lf 3506545))) (node (node (node (lf 1122313) (lf 136352529055802) (lf 1122313) (lf 1122313)) (node (lf 3825623077) (lf 139646433460270) (lf 3825623077) (lf 3825623077)) (node (lf 1080978823360118984) (lf 6567833605142233874452) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 1117027414004498644)) (node (node (lf 10671546503) (lf 11543101484) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665770) (lf 8265096221399022469198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1007691) (lf 103365233573926) (lf 1007691) (lf 1007691)) (lf 3195139)) (node (node (lf 26940786663461) (lf 131955086458956) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 792708304429219848) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 134152364916786) (lf 7047258181) (lf 7047258181)) (lf 3490121)) (node (node (lf 59926672416805) (lf 8265060166213724373022) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 11408850956) (lf 44535388872717) (lf 44535388872717)) (lf 15772246187) (lf 3539325))) (node (node (node (lf 13624270987) (lf 112163273277516) (lf 13624270987) (lf 13624270987)) (node (lf 7852040213) (lf 1144019866924613690) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 114359142055956) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 1548437) (lf 13825065006) (lf 1548437) (lf 1548437)) (node (lf 1564735) (lf 122607894986764) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 97867943788586) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (node (lf 6912811079) (lf 90169080578056) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 130854501072956) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 103365704237220) (lf 918826688061063208) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929465358) (lf 103361341259788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735787) (lf 475171))))))
set_option maxRecDepth 524288 in
private def p22536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8b40488eb3068536ee6dd8ed91dc739e43a24ee1863e370e28d8dc29d0b146c7424edf878e13f276dc6a71db53b7617586ad1db719547374ec38a2e140c3538ec2855f1f5c3e342ad855a12dc1574ed98d5a195474d4ec19d821a1a6e1cdc302193b5e17583409dab19b41838e849da7102c0514ed19cc60d0a767c66d1ce539be28b84c50a0639ba703c46b1c0d0a36146873385c21ccc39ec7d70e793b36233836508ed1cc63f187308f8b3a2c3e24ecb8cfa19fc2ac4e0588d63812764c4e31d0d3a4e28f845b099e14d23a6c74f0e991e363c682eb1d253b1e3f4876b8f7a1daa762c6550d1536de33782bf1b6d3b0e3648e8d0a593a7e28d83271d3d14a626184410a513b0624b839a9d7f19ec34f4eab8a1a116429a46ff8e861d2c3f1878f0dfe1e34755810c8e131d3c38447358f961cd275ec5e11b553aee33c86750ab13ae628784849ccb39940864e939d260d02741c30d1d063a22731ce630fc13ade30184149d3b3a7437f4eb58d661ac42ac464d88de1ac432647078e0e3a4c1a1448588d61212240c36d09013ace3a58e67021d3ac623584809d5f1e3c3c6406f81860952036c06d000e01ba736c5b31cd93ab627283fd0efe1f5c3b34eab891e14b2754c59705721a82753c2511aa53a9611783449d471ab417586bc9d4317fc30085589ceb0bd473a4e9f8be61b2a738c51b1ce13a763f187849d370bbc35e4e718a5a1e143f186ff0fc239c2740c51b1d011ce63a787389d3336d474bc3411d2b1e34749c78f0e953a4617a8e609d1f134c2de86a09d1b1e14745c7e30fc13a2628d8673061a1b22743c51b0ce60c943644e858d923a0e3f087e30e860d02740c5031cc239cc3ea848d0fae1e1c2964e7f81d21ab428e80d904a20c5c170873d0fae1c040864e7d862a35521dec381077939ee6e886bc9cf31f5c3ea4e778a3a0c14074810c9ceb1af46e88db48eeb1f2c3ba447b88ce12f423d8dd51b6939ce28d86a71cc21b243ea87d70fc939c6086849b0d9139be35e852d1ba337443ea4e6d8cee148c2d485590d6617fc36a4e6b88d619742eb85589cd3193c35e4e678f1e1c1a3e6c78d0f1e1f32732c3410dfe398e3f187429cc31a9c35e4e5b899a1a7a09ac0370269377e26585130905372e288836d0905164e1e78dca8b23164c2c884b885a71a0436b42a1825e0b4c15084b90b26396a169c12f02ae0b4c33c8dde8aab15442aa80c704b537ee0998dfa9cbf175410c8079036906262c481891c551d7625184a50eb9397603c82130369396e02d81589cb301f40df436b86b60f8c1b54e578e3a1c2a3abc7830ead395638a870a9ca704cc2a382589ca306747234e4f8696093a726c3850041392e03b808c9c930d6c23a83689c8f1a5416c4e45899612e2721c56f0b9139061cf85c89c7f0a4c1684ddf8b2612e2351c0411bbd1a7634e84a50d451e863e187a09c7b0e3c1e98e128ddf1f443774e3b8e421b8c6f646df8dbe001271cc5dd09f938de1ad856908ea0daa6d7c12d1b5d050609681409c6b15043d387cf0f2505062b981409c6704b40a04e3180ae12e21bdc35d06f538be02d84b89c5b160c2e44df18ba604a403b83e31be138ae02a81589c5305540ab80110a96070a713c577027b04b409e4df19be206d2712c03100ee0f8c6fbce090bd91ebe0968df68dcf1b9c3d747158f9e1c5238cc12d008615e40a046e38dc61c623cdc5410dce1e6a711c35f00ae104c2c6838c9c43174c0d94105820a13f270fc7150f9e1c9a70ec0e30569386e32386609c331c5c38fc7d10e3d0fde0be812d1c3204fc2a1854507ed3866003800902b2152c0df4143825a00240a14e17825a050a70ac71d0dd9384e1ae80430af20dda708c35d008615e41bc4e0f825a15cc09e471d8f9e1c721fbc159002206fa1f8c3f709d20fc2706c01301a1382e6eb81069c1302343d686f38f061bca703c4cb1c0b144c2424e038de21d563e187549c0301dc0ec808c827704b409d4dff825a010c2bc813e9bfb1eac387c7c30e1d07062ef8083038137ee0618df98c8e096a6fbc5770c8e096c00581429beb1bb404647978dc61e5c2a04df38bb606fa6f8c5ed1bdf1c743e787a69bdb04a40248213029902963f186fe8147028c00880a49bd7191c3324d97886e16746cb4de9808e15fc0a64de7832607fa6f2c0f3010613f203dc4a1093e01ec03f84fc8ebb147c29986d509ee10522e7c7bd0eb917362e785430b99378e11e822d1209322e28f844b078e105a20dc52108350eb609381250252322a1cfc3ad073e12e26f0c5db0c150efe2ee81be81ef36fc08d80f700410ee61df84a30771377e1ae847f0aea0dea6eec12d0af2050a6edc0911bb1175e2ec85d709f937664558095116d375e07880f3004137563c387738fae1dca6e9c0f7010937463eb878687cb0f0c1f24dcf879e10723b6c52309721b4427e46e98dd21db26e6c4cf0a3e113c6e584e90a69125624d84950d91106e1c0841a9b970e0428f844f082d115628f84550a1a14d26e4c64b04b5183e2ed81c28c1b183c2a5860c9b8f1a0419a4dc58a3a03a4357810f1b871b246e0c7070f1e1faa6dfc0db01ea046a6dec56f0b8936ee16282e7068136e615d83011b6f0944146428184a20b9c1404db58a2e12f427f852c9b67250c15d891c9b6303640864daf807e050a6d6c1250269) (q (ReplayFast.packedGroup 6 0x18405c4f97864e3e5a7d3c4ff0a553e9630184149f47180c36d4fa18cb23a6a7cfc5831d693e761658f9b8dae1b6c39a86a10d661ac42c1856f0ab13ce618e8f389f330c847cbc09102213e5675a86d49e270c5c0748785014a3c4a7c7c6551f1d3e4e0748db18636043a3f3c7e71b6116ee074831f0d5e39c22d8c5b10b76156274dc6ad1d353e463be875706cd3e3e353866d0d721a1c30a86c69f1b170c3504f8b8bc236427c4c3291d6a1b5a7c3c7590e253e1669b847518cd3e0e2df869c8c0b181c30285589ef71b5436b85ef05fe3dec2004f81871a12e273ac0d91ce93dfe3e986b88ec7024c79243e58a0a0f943b184769efb1ab437e4f7b8ede1c240874f599eb2042a7bcc0a5021d3dde2b78dbd0a9a19827bac57506e53dce757852c9ee319143304f6f857e1a2a7b6c38108293dae26f83e69ed33abc2974f678126043a7b2c37d1b8911e627f84bd086a0d9423c4f638cee1a827b0ce9d0a553d7e33b86d49ebb16e42ac4f5b8af20dea7acc49907f93d5e18b80e91e253d5620083ff093213840854f53870211827a8ce8b0eca1a9c2f886c7092e10027a7c3171b6d3d362c1860a9e971b942cc877c9e4f11447934f4987ce137c35c4f4781c21a0419682b09e8b13dc1fa468382a61a0c2ca4f438cf61a827a0c03d00cd39d60748e749e7f012c0334f3d8dae1b5417f85ef02220ffc79dc76b0e093ce62f986ca9e6f126c3454f3589be1b1a764c0a51d1636c67648db08f8713243e14f338d4e3cc633686c69e5f00e40334f2180fa37ca743c3251e423a1a796c6af1e5719b43644f298bae10441e84f278702105a792c37d07f91dee2d1877b0f3d3c8e32986631b3d1f0607187c09e431fac73381109e3f134429a4dd59baa11da3b1c7630eed3c763988db688f311e43b987870a551ba637487be81b7036c0104f1b8cda3c6635386c89e2f17843124ef58aea0dda75bc3c7082919a62fa84008cc719a42a386629ceb1abc18b8dc29cd713841fe4e5d8ac236b2064c0db019138a62c7815a9c43175c3054e1d8dca1df26f8c6810dad37a60a88e1c872f0e5c3434ddd808637721cbc497072d379e05287850a6137161e183fa8fc71a9c74f47d78ae20dca002c0050de11f4601c803d09051f3e07187cb80a212e23e4c3711d611f0e28585348f83037401047bd8cb639aa2e6cde70b991bfe2818e748a2f145c37f40f78a4a03da3d8c0e91de911ee27f847a8f5307646f8428185760a023d2c31f1b891e662288eb6826b15b409a4795826238a23c9c1271cb90dae2b2836a8f1f05b46f4474f82523882087c51d021d052609381488a63145c298414d824e05320a5c127029506d609481b4836f04a40db41b3825206ca1b3c35b06cd0da61ad836887fb14641fe447788ce11da297c5170a5d1b2628d86c88217147408541118a3a0442365c51b0d951b1e28d86c68d9f146c36744038a32100a200c51908010fee28c83fa87ff14641ff472f8e9e1cba272c78f09c91d7e3c7875e800b1f0c002477b8fa21dea36fc7d10dbd1d4e3e887528e1b1f4438647838fa21ea23b1c7bd0ec51be63de86f8893b1f2c24e47818f961f22370c7d70dc11d863eb87608e5b1f5c39646fd8fc61bf239dc7e30e751d063a087a48eb31d043ac40ed8f0603b2375c7830dd515063e785408eff1f3c3d846418f8219022a0c7930a811df63cc85408ef71e542a044e58f02139237ec77d09c91b863bf84e4893b1dec24e40ed8dfa03b2002c6e100093b8635780e91dc13c562bf814f824e053a294c5170a513c4e06c810d8a3a0432295c5170a553c4600c825a9e1f191c062829504b11206265851109011b3628d86cc80df04cc0374ddf88d6377a71bc0351c6d397e0948e5e9cb304c472c4e2b825e38aa6f5c5771bd537e60998df89e1b163c6f043bf82620efa6e7c5211b9d37260998dc88c1f04c4307437386ba0dca1bcc35d06f1032623880c8827f04b409f415b825e056a0ddc131037514d628f853482b304bc0ac4157825e055a0aac12f02a9121e2358486890711ac24143d186c20f421bac35d06e90dde1ae8376882f148420b438d86be0e320e1c131038506f609881bc837f04c40df44198a42106220ac52108291076290841c8dbb148c36e46d58a461b5236cc5230db1096e099825a84b304cc12c42558266095212bc13304ad1b5e29186d68db7148c36d464d8cfa19320c4c12f0311070609881c087ef07bc1fb4455899e11526dfc5251b7d046e292811a9e170e0c25c4f09878e0fca3e2c7c50d153c1e290838109713c1639e87008ef31de43ee4eab8a3e3aaa781c5730b913c060a38cde8a5b145c2964eff8a1a112c1f64efd8882189a1d1c3a300d93bee73183449df31d0c1a1475b8f961d6a76ac51b0d5e3b523f0c7e30a361f843644ef78d5e146c18c86730d9139c6738848f091a370a77ac4c50d5e0c7c73842d38a4a0cb4169447988ce11e2779c061171d1cd633b869e851f1c0c39a828e8dcb00143c186e49be704c46f94db18a3a0c946d84ef182f62dfa777c51d064236c275bc3811d6d1de63c787788df71d3c37d47658fc61d92776c69b0c9a39b2240c46b0901372e2358dca9dd71e443a683468f771ef43dd4ee98cf216a434d4ee789721a6c2de838c9dcb1d0c1a24e658a3a39923eac68b055f0abc3ea4eb38a3a) (ReplayFast.packedGroup 6 0x3ace1878eb2834f0b3c0d3505d861a4172836c32720d9416e83a905aa053072c8144f9980720192320c0d91f3111a6234864085bf15d416f4e898d4e3a2280bc50d202d374e1e78dd298d300ec634479980fa06ea39ac4d10e6904d62918798824b049409a436b80620daa1bcc4c906f1424e35783071e551c1e22d860a8a531c1c08744418a5211043c587bb0c51424633f867d1d6a3a8436c4e4588d63912847c0a50a3a1ab473b80e909261bf2846c4fd1e5301fc79447d58cda1f54730508786ba155c2a48513210d40961e19024a1170bac7a7483d907220f443f85e51139406e32b8655111d20ee2668ffc907320e42f085e7107520e643d85e3107136862e2901b1b41422628a83f49dff0d741b08efe980b0d942f38c04a10f19847584c778d6a13f2628cc4918ee097c6285085832204fa80dd01b11251b2618f86c9021b126c08641a7848e16fc0d35083992207e27b3c31f1ecd2f5e5f18bf9039a2f5a7dec35d06be3ef283ec4cd1f37144c2414881899a120a43bc88110ee0d944484f17887e3c5a1bcc50b09050b7e23f837885bb0b7c27182dc9ebb16bc7ae46c389a219dc7cd46bb8d76135c3614b15837606f4004907c960702544f14b01962a2c0457e81e916051e3e093878ea10336dc2d1507f826206fc2a98020a0fb151409f507b9dd636d259dcb2703ca2cda58acb1503d6079c59d49c3860e270a58acb1503da2c6a514c5230a4a28a483d905d20b341644ea507b9452148c29289b514ce0c7c53047a98aca1ea283cc07720ef174c0da50758a4a413c83a8327063a270283ac5230a4a275418d8a7ea0e7163c0ab506b80aa0552827d04f20d541c61938a7e9473024c51c506f8ba217b2836c313064a288a835c5230a4a41ac51a8313134941ae2918525060a0c1c4d85069809e0562833c04f02a94196027858902b139d63398e74a0c7140c2dd4a298a4a28a4830c313061a0c1c4d94a298a46149482789b1061628a282fc4ff0b75282e18f8a0a93430c1c4d0505d864a0c644e0505b8a46149451589a7063e28f2820c0472081416618b8a7ea0af15140e15055830e414e027858f02b1414629185250669413e291852506220c3c18189caa09b011c0a7504b8a42148c30650498e161c540a550478baa06d2822c049043e4102821c6e3029941062c0814ca07f1484291903b8bb640ea81ec07d0c1d3e9e25e8fa6a077163c30850398b4a40de3a0871a9bcf163c715428b863603a46f342898516126c144406b89a601aa81ac0291b5940ce2b390311bfa17b27f6c57d0ac23fb4818c02f1b5940be7098377007a06a2816c3ab1c2540ae29b853b0bd940a603b82030369379e04984311bce043a813c5f70d9540961be842907f936f62a6865b1b79408e13a8261192d408663f8cc104ea359a6e9c0991ba5407e1d78571007a0de280ec4c3085214aa7fdc4c31ff53ce6261853099af1abc79c4cb98a2a041a648c20103792f1e01e8571075e0dda0edc1db1a5e32840f38bee83b7076c65d81dd1801076e0ed81e117992e46301845d0c752e065c8817502ca2e025c8ccd702c62e420e7c1cf192a2f7c0f38d06839f2f1c0ea81cf17992f1e65c8c9117b2074c5e34c9183b2324265ccbff19720744682501b912a167443850198df61e4280bc44b0a6932460f58c909f0f02a405a8f61021533166918d2904c6098412f8d4518ce3f546504bcb979633140f28c9e9a9b09ac6444cab99422f340f28cc698df176c0de4c69832204ea4ddcf87137531266348c6f195609e46244c6f84ee09d46374c699a9a31a413f8ca2a02b24c4809c6551265404621e844712bd403e1ff84d50a55403636c86db0cfe3ad2805c5010a554026280843b0a55401e31d840b0c69401601f8486a00700fc0218482a003153c2a9860a9fff15143054ffd8a263ac27fdc5030a553fe626f83fa9fef095c32586490dad3fd6330857509053fce23184611b97132c6e54ff19d961b6a7f7cd390162302a7f6c5a51b6f1d0438947399dee1ce46db4feb8ce63b0a73fc2ef1cfd11ee32c847a9f0f09444e440f59f0e0d9a064c0f501911cce07482ef0d5a1cca7f4ce6712593f9e0ee81eb18c53f9648f825112651bae37587a29fc7102c2304fe187860ffa733ce670e6e3d5a06dc0df01b51cce12883170e66399a7a7c5e10d5a1afa733c0d91e9d3546128831705de354239bce670e6d3f7e32a86ad05de39ba7eec5031f8d3f6e38786f09fb3179c35f4fd78cde19b45394fc78caa3f1a64dcc9b1fb63f6467881e717a5326e7eb8c9b178207546474fd79fae2efc0f08c909fb7071c0ef81db1a093f660e781d31a593f5e0e581c9178d030606080e49c1b001c7064fd5807e3f4e2bb8e169fa3002400c80d087633a3429543a187620e8425c45858b0e161425c47e18fc214aa7e7c5250a460ce27e6c52d0f121e0476247798ef239823e2c6550d4e1f143644fcb9d5e14aa7e4c68b0f9a14aa3ecc009037d1dd63ba87d90d811ce639c87ec9b6f0c646db4fc78faa3b627e2c4470a5d3eb67d683b49f871b9c2f64fc186ca301a7dfc2cb0cf63a3a3f0c7e10f093ef626985bd07690dbe1b783ec9f7739e43804ebf85963afa7dcc5f30d993ede11885f30c4d3ed603e80209f67170c2324fb189d214d27d7c6af063a1b227d6c03d06f53eae1b084fc9f53))) (q (ReplayFast.packedGroup 6 0xe0422783b69c9b0d7c7264f498ec239e47a450b5887e08c485a4fad81fe38121dec44f0702133c7d683bca21f1be405c50ab85ea42aa886d0b90f8d42ae85590a6a2171d9c3b78e790e1242dc271810aa213180c22991078eba14d2248c51d0921441675086d4a15b1a0436a44918786024c21390ad021612443708700947b0c6c51e4f4b889e14d211cc59b1e9508a61148a53047227d2114c229045e284287ec4eb21f9440e32986bca2031d942014fe1884a025c7f050ff8c1e020c87dc0f309f943de35190f70d4643ea87ec4fb020d43ee87d830f060a28ba87dd0fb14f143de4c0850921ed43ee18d8a3aa1ef43dc49f50f98aee07ea87bcdbb12592bb632a865715d9439e0ad83870b1e10722e3c5490a9e171a63bc5570aa60d8463b50d386ca2a021ebc51d01d21ab41eb50cd80960272805cb1f161e09a459946a382421a8a0d4c3ab075206a47adc0431eb53f2e1ba83731c2600f42b881a89eff0d944954e45807e38ca351c6a31301055e2a285470d69030e061825a82ab05540ab80590b210de62648eb91dea0de26dec5e5046a022c5f540838106070a1c2c3851c8907de096813103ed365e33690cc8f63099c6a746a38caa1a8c3d885e1201636aa351c1211f96033c3d885e10d46365c07f8dab21ca37ec6be8d5d04ca331a6cbc92d05921ccc48c46a38f6217846d58fcb07a61ec42f08d6d21a6057423985090d46364407f8d971afa0e3c8738cc71faa09047bf83589b2f1a141e9861308ca253c6de8d969d83131c2ce84371d81439e01b856d06d21d5c38882f9024936f62b78dbd0cc1129625284a70561426e25384a50566426c87350f58c8a1ad23d8c1090f6143ce2a285510cc143c604983fca1db191435a85451ee1438e02580649f9704847e5810907ce178487650d3858e235206ec2ad056a037412d50c78a9a05620d0c1a1218e06a27e5c6851f96198a805c6850cc53f2e0908fca854b0a9415184b89f9704241f385e120163f2c8698d7d06ae35042f08c8507a61a141338d5d21c643b632a8daaa1c7386c2ba856f1bbe368c23286231b3543861188902a1b71a0436d4f7f85fe436c194892d0d5a1ae43e980a51eae24627bec6ad1efa3dfa86dd0db0fa61ae435686a7153d436e7458f1b1305434e805810907ce178486950d9894213f2869cc851afa09c46b650c18c8e433a805c10907ce178417d83551a8208d44764fe985de24b27e5c1090c261ec609087b09efb14747be47b1a1960f9c45d88c10f62131428088af0cde0afc7e347b1915a22bc7e588c30cda140476c87d31d16434a1f3c3e721c61ec27e6ce6712652d1e211900a8f633fa41f3cb4707ce247c7ef890c87cf432c5a383e7098a4384860898e87cf0f9c15c82c90f6219b426285011f991ec626285010a5a1e1c73c90ed048a195476c90d911920ca434086db0c0623dc0518ddb045630a21f3c4c50a020f9c878866d1d861ec486d50f1898a140429687871cf243b412290c521df195486c50ed8caa3b6447185e705f21aea872c5771c65381e703831f064e28ba703d0e5153d1f1633687c48fcf0c544d644878a26381c24347038e061f9a875c51309f92d1e48c8b471301433604887a4968f142428e90cb219a260c19486810db61b5c49686030d4a240c0748ed912d20c6c3e983c3168e1bf2866c509219a24b2874c5131feb3fd470250e782a20082872c31b14b1438e26285010a5a1e1405286411eae23da870c3290d0224cc36d89090c060a2e145896ea12b13142809094a1bf374474d4fcb898a140419486810db6230445786030caa3a6c45b87dd08463f2a866c655219a3a6a860c66d098a140429685bb0f0a10f405290c0a1bb1e14052890aa1b70c9c47b50d99d3624d286bc31b12110f9e17282fb0caa1314280852d1cde1e1c26f86ad0ec2238c21e83e6a1ab09141ac50c586520d623f0c31d0fc12e465c88634921724d4862831b1215434e7d788aaa18b24d4862890aa183430447b43e78bce022c1f350d1823a250284ac6571ba93d4e1dd8f5307713dbe3c0866f1edd0f5e73c87730a121304329847707ae42526eac43506ca375429550cf8aee1982865c97d2196261a866c7d3063e3a2c78d50cb8a12131429687871cf23b6449750c98a123b621ebc3d70d71431e027815a890f384c24350c581d2024408750c3835a0b8a860c32701221f8485fc4e3021d0abe1578688a0c30b9c76a4a6586160c1453249bfa0c226fc4e550bd81d20bac75950bb85ea0d04732874509c642e673c90b785ea195435e4efb86223bec78d50b58bea3f843748624a16710fc2fa8fe10dd23c5a7f0c5f51fc142c67718342a15f001c004809c877b133c22783bca15b0f0c049810b1e760ff2855cee3068d3dae26b8f6aa15303340678020a14f19542f086baa14b0294745810f09c63caa2d5c5ab0b6a3ad255bc6550cae2ada851c1bf0a8a385a850c35f08da12e284fcd651ada0f8c5fe4cf599ea07940e58d0a99eb34d40ec8cf4a13b03cc1e78084975f2ee45d781df1765426e099812f05654266255846f04b60aca4dfc305137d425e3f2873d05c1425623385050dc11a26344848d0d1939ce33685090caa0bd47394f7d81d23df283ac6810cfa09624dfc301060e26fa819c1eb20653d3e2848f4e9e5313a47944e8781b23a1a37fc6590dfd) (q (ReplayFast.packedGroup 6 0x2402044c153011219b429381090c260f9c2628441063e1e947618768888319b4262868512661ffc40185031ed61a9c80a87850f0e1e247578e6f1d1639e43c082f90d8e1ae434586870ab6174412e857d0bda11a471a428b8b820ed20a9c5270212022430983e7098a054c4b18f6b0f0a02944938db111f9054e0a9828b131d0f062908ede86df10c40498765014a138c26f8f588517131486e8f6a82a7054c262828b0a063dac3c387891cf21e0476c91170d190a2e7e6891e82a7022444284c50d020ca436d86d70c021a9427b81530caa39bc17c82ef100220144718eb5048a0b94893415392660a2c19486810db617bc527836f0126220a044c4c50112054c4c4890501220c9c2638785078214b211cc3c708922b320a9c08902a6140c26284470a621e243c087871cf21e147458f8f21dd054e22384c50a621e140a984c71211054e044898e8217145427c83f481af1d4c3cf40d581263d5205cc4c51ed63bbc3c44089898a02e404490110a621e140528db1121213148088152811311041fc80b90d8a149c36e8933098a111c298878b0f761e243c087871cf21e1405289270a02200c3ff85270bc2404c7a486b9010e022427186ab0d5203540858f87012218a478b85990b361e5c3d985fc81ab126c06b80d504721a1a37dc09114651b7608486fa888302e429381090dba11041f3895e888303a4262844112de3e244b146dd8a4e042436e86fb87ce2a2236ec4c5088e14c43c2876511ee249c7f089288173131489284470a621e143c380a51cf202e46d890d712111106262844702a714c43c38e7921ad02e626284470a621e2c3dd87910df61e143b280a50a2a24cc400880511ee140c11880910c8202e44868681065244a449483c7225624942ce844100c2189c2f188c90bde238c16486dd05f6090489386b11d6a054c06e512b878e11241f95129812217d47aa51278a2a08042bc83f4a24b24bc2628905130e36c474e8f6aa1af140c76c4db181d236c2807c3c708923db2771c6571dc5010627b83f308ae13ec27b8041020d3e2621885010a561e1405287651f113e8e34083290db53e261e180931eb1293e3408fa3149d2b3628a836d07dd220e44180e921ae043a442cfa5096a4492441c705014a1dac3c2900e86df0ca434086db0c06180436b84f709d6107c21888851106110c7c4836f1599449622686030db60d3c31b4fa5878e11347d24db1812236c2220c59d0881424684886d6858f0b1c46542df85822462020c3f500820b7a891c51706853bf62ce8efc890b120c77a8484a2430cf45064f739ee61d2a88fc03f02753dfe7bf8926a23b103427e4a21826604bc15b430b86162882532c31314c9446e19e89489edf00fc8724eef8caa3dba1ccc37d08420e62147c0d906423bbc0a3828e8dd317d4374476f8ede1c2408551198ee211da7a4c503098a04241f385e1087614ac7a4878699df2f5c0ec81e519dd19a61be8668a22f0afc486468d8caa3b64346868a9e57194c795511581b2247a889c093149d442e28391098ca63a8a87bc22d017128861878a20a1771d341a150b5847a0d0a855c0e91ecd429e85e8904a14b08f404983050a51015602a809ca0c34424301845309d213ac20a84b50da93d962108f649fb312444b54fc9898a3daa797ce0d1e5d1af617586ad21621af27bec22f06853de611e80930a513dae281852c9e6f13147e44e659ef21d0a374c6270dd210023a3c2f50caa0b141a087470f023cdc85d84d91cc93cde2478f369e970c141878a329ce7179c0458f6b1ce50f5e24783d69e5710dc7954ee386ca3b8a795c50506ca16741cb4efb85ea429a771c4c10a0a11da525ca530c06292a760cbef171e029c6144ead847a294a1fec09307860ff24fac22d046e27d2263c091064e42921cbc4c7072d393672683ba9ce7142417b8fd89b77142475147c79aaa31f41348cbc8d47024435147bf89360442351c09311fd0cf6351833d21ed1ee616290608f6f133c7a54769812224221e0c4d909ae043c6e08f2a867b0f0419e876912650ff60888f3b07f91da607482e70d773acc484439788ee1ddc3b985cf0f8e0e5a346c66f1219119e7518ee306810cf61e0833d08ce1a3219ec50f1d260cf2346c68d125d147611688f6867b0f0419e86bb0927252c492849181260f0c284851d01d20c14356810f09221c0424986e08d77195423386bb12511d7e16a8d608d770b14263850901261d8c3b4910b07af1e0479b433d8782143c19e868d12a244241eb89568d1b08f416290aa867b0f046dd8655047a10e42f0859d0c521ee43c087bf0ebe1edc73c87610f6a029426385090d761ae4760868d09c63dac053833d021d36ee233892f0a1e442423383d712692c2e1168efa88cf14241828dba87af0c4c73943c1928a2c2c4a08ead216a24f4491865308ce178428483d71efa1edc1e085ef1b2e3c5a85ac945161625042f091131276024c85a88f8a2273ab422787c287830f041e1893b089e3db2756c9451616250449b859d098e178421f85090caa23e404882310c521ed43db87b9014a39e43c086b90d0e138c24d810a9b2f08c447c43fd884e0ff2585cb0b12891d8e21c83c30ec52c2e491850f1d26143c49b84390d5a03a4284851d021223e40488d97128e442449d80a307860df45858eac9d73132475c5111899e) (ReplayFast.packedGroup 6 0x416c3194e039afe341c10a8cde991f0bac827473f8a0e194c76746e984be356a294c0e90a5119be2e98077011a38540da43d7812a1ba2146c6ad0caa0bd416282510cde0a3426c90b71f8e1f4c2478f1c851b19bc170828d07ae1cfa4d1d01b21dd01fe03f80a086170c2c64789b30606268a647c30106122692560ce0301192ade0ec8c8e956b2adc5608659156943be44586591141437e51589a7062e288a86ec5d7080a0f42861cec718de1b52753cd611976058466f4d4785de3a9a657c62d20b53296657826304ee3292657ccaf04d6351a85fc1931c1d169e315905a81af045c0514027804e15741ca847506d2035c2d34e558052413472a8daca17707d463450b18072066c871429f853e0552851c56703d640c26e2c20f0bf51b1e3b28e8b1b8a125c3635097859619ec158508b84a2425c77b4b499692055467050638d5a0bc4861505f89863dce7b9834280b7016c0ac505b9cda1ac47af4a918cde2a42827c22f06060d0a086c313021a3be280cd0b102a5405628587d106f13e461ad8f909c7738ec3c945898cee1b6a150c5891c550a7e14f82a0836f01dc2e981b6a027107422f4fe1802200240324fdd8c3241ba30bc61720dd3f3638d87250007053400181b49f7313ec08d4fab81de046a7d4c31306de08b4772434986920b527a9c29104a909ee13d827504d2353a13dcc7904be31c2133cf5308c909967d4826518a6099c656426584f609946384fa9997631ec1348d529f3b2e6c1ca8d748d1f134c26884648cc315bc34786609f330f3420e4f9780260064050461b8c36187c6d4484f87c640ca418c85b109e225444c873310613e1e73c8f4e816f406405b4f818fba3abc7d34f678c8e095a7b0c55f0f1e0d9c3a987169eab01f40e146ab8a4a03bc3554f519ea23a348494f51898a14c279ac3290d0213347ce4f2989a2143c29a48818cce22043304f1783e63a2412d801921453bae01d8140841b05bc8184049809208340a64c4b989609b465a4ee78b223e0276bc33b058a36ca763c5dd0379055e32281570ccd3afe280843d0a5d32266448d7104ea3322752c46b08de199a3b7c3111f7119061848ea4880310f47b0864087ff10041ff84971e691b3e34081c30bba1b5206ac43101aa1e147cb876e8807044408784990936138427184031d8e1b3a043c35b0e2e1d4c36f808706cd3a26005800903e606fc2a8825a84730f8c11c4e69804a156c1f18df5872a0d9a6e5c30d1da23a22574c3011dad2b9e11e8eeb1f892a462628fdc94d70aec19f4a658b6e16b475a40d58eca029406a4a39846e3ea24dfcdb111fd1dbe297853109aa1dba4bdc5030a5d1ffe04980a50eca220c17f86db0bde3d5200ac015003602723f1cf5d0d411f2632e84cd0f911aa653289be8d1b13e47944469897a11a22efd04f20b5020e2ef8082892b3ba47734239806237d20a9c509211501460288153047212544c484470d1a25ec86e8db48d1b1204327898f0a06437c29744b58a06437c7b544958b760c7c364850309fe1e147c3868d12f108e60a98239076b255c86e8f38847316ec36485030f0a3ce44aa415380a2054c49a823912560ed46da44578c8e199a11cc23908ae24bc49489330126140c7a88f1688af111c2188a90876b1e1447b836f864e3eaa0a9c051126a28e43c28e8b125e24cc3f188f680a31ffc08485270246054c3c28db5076a0dbc0288fbf08ae123c2468ee112f5115e6da8f6b14d639d4354436f876a054c3c28f3906de16ec2818954876b054c3c28db50ffe04242938123147201444954153814a054c364890a86db028c61d415386da24cc49a86a7092a054a1b6c1090a4e048c3ff84cd00a22b9c364836f15260db21b7cf3912ad0db60528f570d921e1c73c89711242263c1b782ef1d7e140c7344051899a115c2de836d1b960ee41da84b500a21a841678f9895cf24cc49a86a7092a23da51ccf3912491b260748e8b014a1abc36447ff94721ffc549c3c7089a14541f947ff81122a4c21887ff0f0a029449880e91ece2632549ca9315d2418c5734a4d812602445264acd81b22b327d5c0a51f5612527c3c09308623e1c29884d909aa122c0878f3b21e11dbe247876e9f57024485f4f9789b214ba3b7c0930ede0ffa7c7d0bb0f210dc61b88f709d933b2478b4f3988863ce27c3c4310a5e220c3c24f6981223a1a7acc5bf0d4104360528e8b0d961b34271810c9e9315dc3334e838d4e0bd415d8e82892b3a2c0528327092a3e5a527c6790d4128e6044898b011226343538a390f0a3a2c5274f178f0a14ba777c6411d3a14ba76fc01f001e0342762c5731b5d3b0e2d686a09cd7029c6004e3586c20d741fa4dc38d4e1afa577c64f1cc12b363398dc28fd73da43f54a4f920e263474f898494731ffc2238984910b005c00e835f013a105a441c765014a024c401c111021e126473547ff8a5e140c4c547b3857e243a3d2c30f060a28b23cbc31b14c11e061938f1a8ed3024451c46dd861e1d1a042c3cb01091ae61f983f10792020c0ff81fd04861c62355c46d1f551aa67b58db515dd1a3611c896e8d1710c4554468787ea0fc41e384628bfb325466381d9179917061768a7c8b37111c29845998a4e048a263c3050e8d11a627f847686170c1418540898112149c084812288830b1476243e7812223f20a9c8f720be)))) (q (q (ReplayFast.packedGroup 6 0x41da063c0c71bf12dce134826d19912db67c28d4496d732cc0f28bc48dd715143754b479a9a314a574d01112fa10fc4ae4891976e2eec1318bb4908f32141348d5c9023159c81a47e1847e387c0a5472f812e0c3c087448989122262366c3130e8d16662fb83110d9914c60458c088a33130c7b287650a310a2e74e897a834f201414581a68913194c44343b78cda131435787e085170a2c090881701120eda236c8910ca6229222dc8890ca622721dbc7f1023a0a2e145880910220edc40d80e9060a3de41758822876f0edc08f87f0876f0edc40b434585820d121dbc823034e2024145848905d61ab41ae8fc91cde1e1c32786531cf20edc3978888851716644088809034e116c14580ef0a4a131421885311ea21e1c73c8cb508da229463b85032212144c44845998b320a2e145848888b7122422d828b8516205a22dc1a71012204422d8edd10a1116e21884c50a621e443a68ae910450ede2658ffc85170d74007835f002e133c145845b076d069e0d3881e902717c489947fda1721e1a3f5ccc71822074468b4489834e204400e80170912047c04f85570a920eec32f8823103e204c3f8865301263112244c809091221c40d388731dba21d2244c8170fd620440d384c3168e1e143b290250f0e39e43fe90d709111ff604a88468fd7205c0d3832b1e721e1c73c887f0a061faa3f9cd071a5e07346be47eb9db221f21dbc065076d10a6329886687771324843432b8a2a38d2145c35d06be133c22d828a85030cb416980e11f71069e140880910221ff4218842906ba003c2a9801d0a9e005c1dd80671016069c3f98061038602840ac87f9012a08ac5b98b6b16d22db423182150c622dda0d3c32b001e005c1dd806710221ff421887eb0852154c00e854f03861fe460e809502b6069a60ec2cf0cee155c00f83292251069e00e80170142154c2a781a708c6182c6108c1d042a30e2195c3bb0fd61ff433b84a70656312435088110862154c2a78c4b0b7e182a625c80b001e005c033854f0a9217243f9862b00c22e82624c017003e0b2c08e80e487771fac33b852309a642841dd832b803e005c7d186db065603921ddc7eb0cee148c26990a107764002424c4d3059e3e321ddc4d306ba003c1af8e8f0b7a0b3c85b83ba907712f46ea47eb9022209c2a9855710461ad43f587fd8852205a3f5c4310a0616ec3f88f810d56144c409476798a23124131826b189514663c28b4689130254424410581fa0412241c7eb1ded10be28083c30862146407480930ece3e2424486e088530a0409088088503208c14084290fe2204417580e9060a124440791591ef2206a140c281102d10a6140811f102d0a0614088110fe2208c2818429203a10bc297442981d20c143c280a5021e025c3fc42819022208c29282810ffa03848a9915509a6204c40584291f010a0628182811026120c8a187868e5f0d741b081532112203a241d01d1f4e10be405841f085e3ef440d428186ba133441d85130c9e120c0658ea305021cbc3ef515989a23aaa8abc35d06c214541f64cb5865a007400b80e119690a36180828ca2ab133433d90a0996b02847d54c5198923144130826919693bae0cc8eeaa2a719ec29280e12141454627984ef097137f62e885670bd637f481a514f94b20c0c54f4aa3860a2a8a801d003028115760fa8e26806b15741ca8034a29b134434d514b8aee115a8a4c1ef1f61451e0ca90e4a053174c8145145815230ba7c0c5031f023e828a1ce791f412316462806111f545067b5848d1e3144fe09385810f3544f61179132a2771fa43b58f649ff30b0447747cf8f9e1f440324f3186fa10ac2f88ff91e6144e61b28d369eb319ec1668f58a26f19ec2df82cd0d4144d619486810596299436b4f5989a23d62363c6c91df10ffe21983fe884b133470243ff86260ffa201c4250bc21a9c6e185f10d8e1f4a1ffc5f107fe024c20151339da21b2a1ccc0a7073144c63279118a25f0cb486d4ee79c5e3b9a0c6c18d20c944b633c85a90d4144ae2668f42a253096c15844018a0210023c9c02b0f253e7e00b801f01ca4282532c67709a6299435047378cee16247cf86d682ab148c839815509e63d7a144c73705113db62288f6c9ccb399419f51258afa16943ce8715042a1e3a88bc77f0bf539260b68e48a073004c12d4e498afe0e5401585651ec21e3c2f290388277071409d4035806a39226eec1c51bb9053e023857f02da053a878c1c5007604ea877c1c518d142de0268064a10b0eac0334c338afe30ca831c19b05b13ec601d90848dd7154433340638dd6018a3f6c577038a133470b851320051c260c7869c88fb36bc7e98667110211f480143ff8e121fb4382876b012617c41ff4803899e113c7d88f6c8ecf1d9c3808802a09f134c33d82cd1f194016021900481b7036c25c503786261b241758ef89ddb19dc776501b845a0d0a574c2c115d10ace33d82b29f8f19b43b74f1d81220c9c08745d98b0a172205bc0b70a5d0f462ec83d09cef3a6c3e987dd014a3abc73b8f05891e3daa767cf0520c537d62b8869a9bdb150c2c186670d3530f62698f06986f102c3064c35826604bc15647938abe37d2001c5810baa0854001453b8e2a1c746f6853b0f2530ce0a690370b452dde2168b770c5e30cc61b4b77987a30d41ca8b7698672dcc1ca8c329c2b) (q (ReplayFast.packedGroup 6 0x2c9457e427b84f633c46294b25964a077c597825f166d2c96593825f16492c6e59d8f6516272c6c0f28b129ecb097c0f58b2e9ec319ec15a4c9999323d8463082691a393d8613a825f18bd326664c9023188d3d466a08f3383d62fba78dc27515f93bfe5b58c98996707946594c89991231ae635827704f2314a635cc7904fe32da626c5450a8e3c440df4bc9989a2f246354c4d84be09846264ef7844232ac0ef81dd1821373e1aa8d408517111c14540a180963f8405040998132373a6f8c5471c6505660ac8df09dc719dc36b48d3919e0d944694edd89ee1b4c20e4ecf8f0a3afa64ec1c7193a33dc0e88bea9d9b0d0c3a1874b1d633a2c7579140996b3b4478d479784be098c664430b861632d43cb8315064227023cbc79713693ab6846811a993f3ab47588d2104be327a758c27704c6325a756cd27193209ac68e451781d20c1428b83409d43191c33044ab8956175c75d4e818096102c4ee4e7d8c2a41ba521c56500620d9a4eec07d014126a64ee8311062626a24eeca43061e27726d6c56102ea36b22eac5d5042a06d272bc07702c6074471a4e2b899a12e2288c5111e1137ae2b981930b91371e65e825f1aa90566358868101ba3e8c2c781590026038c8944daf9ae6341c1088cde9a4b35cc6928d529a5b1ac43598ea11fe1349616d8d0699e332dc1308cac95933dbc5644bff899a2ffc32e869a99df110c7c04ca78cb212d2649c2511cf9307671582b698173e5c6e44bff8ae215bc7584bd79a9e0d4c6a94bc984ea329a02cc59100b12efe33b84d10e6a15bc3504a0584c231ea4fcc9f904a2281258cc4c91fe92bb618188aa95931c642bb888093ef08dc4fb4885861228ca401c73b0e851db67fc88e08ebb18642e883e30bd901260b480488ddf07cc63746e99cae41da29fc53f0369082610490468283065c0a040498afe0122341c56102ca15fc2d245cd872a3072299c6310d4113e60c3906489eb11bc238825a89cf127c86c41c983922ffa256c1c5039a36bc5d84411882212b45e981d717c912b60f681d919e110465f58cf703aa34b2207ccef17ae072c68043cf99de34920e3c1c703ba07940e58c92838f0e4c5e481c717b50e4e0e681df177d0dd60ee81e516310aae13b86e880031e743cf87150dde3c54000808c85530bd474040278886111c564401b822e0d3c197801b004e045c1a78ed31c31035e23590ea81a3045c091401b81ae009c08b834f00360344127427399d6369c0b68ba8803709cc096801b022e009c76980d708121a0c14e834f066a3ad409c80d104990a7600b801d013909ce06b80270812006c139829d01ce069415482ab22a10a7608b8027069e14cc0914273804e045c857834f01ae012c091844f00cd043e25e840081f312fc76640e785360a748a840d188a6048a013c34f022e009c0918f291286045c1a781230a1e14d4267849f0f86009c06b852105fe023c25680d108221b4c27e80e707e622c408787010ee624dc49e8ee31271009e1a780d7022e12b4013812301a3143c8834027869e045c013812280f710fc2238ac680ab040c27e4027869e035c2568603049e05743698411022e221400d80f9215e14843e1850f1e52034429a807b093e133c866805509fa03ec1f9832f06ea139c0d2909b1bd6009c15283cf04e60b14207839312a5009e6b68d671ad2359466d8d7118f218742bf8aed004e2e5a273cf53031e0992256c117069e0cd2080c101180e36341f08d90881f2e8c0598d9887bf1484254840f09f90f3e6c68c0701662e7a139cbfd180209cc60a42a59ace35dc1398d9e820304046cd83df182104061ee83e31815006e08b80d7069e006c19a9061024503e600980190139006e1a78117065e0cd4091801b093e139c756401b822e035c1a7824f033a03e40808123066a0cbc0c9852101f603fc08184fd0da61acc358875d0b9a200c29a809d0812006c00e82a51eba3ddc3b34101822e0d3c19a80d709d213c427c83cf08221db404e40f9869e093c0c9819d049a062406b811709ea0cbc0ff80f90202148403e81c30106177425684fc8edb048c2e6c05300ae1d743b644f58b9a13d427381068b9b0d3c08b8123069e093408b90af01ae143c7678dc709a2133c19a875d0c1e17326e3c117215e143c767809d00a6015c1a780d70a42371c25c476d8eda101c29a4ecf8022006c00e8e0a9d5b13cc8568ed30a69386619790ad0669371e6e3832e8e9f052470c874e9c6b175410a8e349d3b19ec33b83369c6b410470c81b49c5f08b47564df58122444a1b9c3731eea37d21d8c503098a0ec47994e1f88a63ca26eac11f1109211608e88849087211443482311085211611e822d10890da61ca83689a9b18bc7f14cb58616437a60ec02b1ec103d61188c1c806f00dc07a4c7789924052628c68121852a4615f8a90841b0774106483b8a0220ea256c471095901e60e68078989719dc8a646618522095a321c6430cc122161b088848d1b13c43464c498076451a3e4c5110f9130e677f81a6844b08b411288e4892b069c24a4c218bb643fa60ec095216506a60d48fca895b12b484c4885910a069a604c5071f410b1e16282c680b33f3c0ad80591c5d2eee0748db106363b3a5dbc0e90a060bac8914bb58a2a144c1bd40f58ada03d40924b778662047419c42078ace36b203cc20700f2) (ReplayFast.packedGroup 6 0xcf448346bba0aa337a2f9c30b0e5d0f561ea86bb024227ac4f38d7c87ab1aec2f9812107aa2bcc44b889915b60cf421f8af51aee19dc232868f226a212452b8a6d142a055478043d5967a2d044e98ad91536432c28480e90d5a2bc433b8a531b620c6c3808d1d1cf21b8450886bf07aa2124506c4651aed274e4e9895c93df118456a84331aed27862328ac7088a35da3d2c8b511720d9445942af8ca60aba37dd0d3152d1aee4f086bb117a22d44e988c08d771aec37d8aa101d23acc52d46fba14e24ba35dc7a513a63d2c6b986bb047a34bc00d86fb185d1aee07486ba8f4b1e945448add217a29223d2c7a51ae627bc11e8d2f003630bc0488a2c93df03a475988fc93c324e44a0894513a717846be45f3941a17ca4e6c5091b8517ce2f98d7c9387270c4f045f38be63ecc4e3c9c714f62a8c55f45f3866a35cc4f785f314be274a2f9c5e1139a27842f989aa93df27442f08a5f14fa2b0a4e8ca7715620c1454649c793a227bc18389c694f70c4c18f8a7a9f670cd46b94a7d863e0c4c53e4a7786260c7c53b4a0d824241bc6be908b1a5e26044f390b312fa188430f823b0bc235dc6bc8fb3141938e60418e389d4f358465d8ea702e241545cd50b3a16625724f3c9e70bc2277a859c5e1067a2bc2845c221211542be4ae88bb21430cf44bf509b8c3e156c619506f866a41ba2eec5dd0d6942660e2824ca1230a1c5124cb383ba32ca846d08d130e179c4af508d8bc617944b1508b956e3472508c23104562842843cd61069a35ca566c325159941be55b8d7294470c745115065863a0c8c5315027812a40527beceeb17353cc62f089389d5b1ed41818a62946328c448d4e7d8a4a3ab20d0c1390341398e691826919413096048809314952e2e5c580a718491ed61808309145d1dbe488836512251cbe1978d728be316742f843ed8ede398c7be43d7886616741eb43978ca61674222839706c60fb21efc6ad07bd025e3978097204e1c122f8c5f10c4e1ed43b28e8b1e61237603088dc9b8b018446445f58bea22aa5dbc305176d100e28484028b0316046e24e5582c63952274c4f109d12f0e19d8bc28b53150c2d44dad8ab639f2374c1d30dd10e4e0f2839286d3157c1b44a43805236b2346c3e3148508362b0820c89db13b434646018c0217fc30181a70ab1021e012808696932d2c5a4504782da449270ac6651c290106275804089d313a486e4f7f9efe453a23ec57708f93e164c78ed512652a9649a83051185297e7c28a5f06062a92813c76b20293c960548b788b3322bc36e88f689bf025479244978bee0c441168ed10b3244cc3a1849709be4402812c409097140561e19014a04708f436342a586be0d84152501d878238822ecc2370d8d0a6e14d85d89efb0c447be4ec9887a3b2280ac4211e4927de11689f68f9f11ac3e74813847a204a75bc3111d6d40461168902a0031af4327869a9ffb18bc6bb4ff98c063d7a74bce971d7d3f1633d84cd08d63f141584f8586223e127f8c5f72276409a7e2c2b7059a0a7a7dec417034d10ee2f0843a87e714341f94fb986ca35d2363c3130d8d3e86188830713493e3e186830714c53b46188901a8b333b442cc4f8d859a3e0a7c4c31111ed3dfe1888f7e9d6f08b4766459188963ada02dc4b90b22016a7c2c30714653dfe1838a2e99f324bc67c89049c871a7c72186a08be717cc18886a7227919a62f98311227916d688787488343150c2da81a0885710ac3344f098a1a112c78442dd8e760b727b2c6db0db212dc7dc4e7b9cf63daa76cc54d1db13c7675a8f5e94630c045184f138c0a028a518c30914613bbe633806f1a453b662a8860a887710ec3124e8d85720d1a1f9c45907e5381e3b58f248c830b0432043d786fa0f5a6e0c7631e7642aa6b3c09306fa10b47bd4d4f9e3a37043c04d498b061a82696d0af1e7d349e69690909a3b34bc1a78d7290073b1c7af43d784620f5a26ccae70682136426b88028b373c4c2cd4d05888e3bba67cc3032035200e40182e099e3102c08d48d391a63f12241c447090532c61968d2d05a532a6746897a99470bd47664669812e19a264ec235016d0a9620e81a684e30c7c07486af193909be1528d771ace09bc1388cc11ede31fa64ec2ef2115234e11e8f8e821b17cc117810c89cb234c46643df89ca1f7476c407f80ae12a427e83df00fd325e5cd8cbb02ea35e2639c8cb0576231a631cc73196209a46a44c6198c2349c1368d1c97870b1c16188d885572f0c50281df05552f0e12f826317951e5e3cb8d4f195a09dc6af4a059786325c0f28ca884bb318c12e8a0498c7354c1388c708f2f1e5c65b826b1ae12ec65928bb08417082c6708205199d082e101820b1a1119961af8361082a069a2d4c54d0b5219925eec4151e42070420b47d98fb204fa2e5c6950b9503e628280f897b700248724bd99efe249255bcab71c0e26b418e89ec8823183c31a41c988222f645ed81cb03912f6e5ec8d0503c22f6a5ecc1e303ca07345ec4bc19a3a328c0ef8d4a956f381c4e241c7838e2ada5dcc1e519d92ec662d8c5903ca2ec259bccf917ba079468a4b2f84f22ff2593c1cd181d2c9659281cb03b2318a592cbb3039a2ee20a1c1bd037615140a1440f989a3a2470b43cf881e0f3a55bcc9d164a07ac55b4b259782074c5e946e980ee1ba48514b1b9636))) (q (ReplayFast.packedGroup 6 0xe44600805d01da017c04d8cbb040235f41f18d2f03ca287426186131aee1594293845d01523ce41fc8c2f0f12102c803875b1afe165c2e8875d073640cc3d3837f0456445a1dbc18120a508a62c182288723300402e8327816a34ba114c1991e0505ee0588d2e81db017403ac2291a5d017605f861300ea300404d85271afa03b46bb862f08ba35fc2e88327197607ac0bd8d75007a3bd40368f3f1e82090c123819b00ba23946b08f830ed90c9e0c8806c82f73004427815d00d903b6209841f013603b431980ab088610c46178ac50036180c51f8d7315960c9c18889d7023a2a9a076c19f00d902fe600809b0a4e11946bb8413004d01d660084171afa184c5cd809b0a4e02cc6bb86310c5e35fc03a83f908b901d62e88d790afa156c5cd809b167a2d040bd8d751c2632ec64b81eb102240cc6fe8fed0e161c44389850107b63fec26183910efe1d043c287890bf217ec2d18e8b0cda1a9c1db8781093a1bf405f807501d905ee2e8857d0ab600941f183951cd221bc3a887571f221dfc3d687a30bf217a42d285a10cda140c0bd86511e6d106e0598b9a882f2e6c600809b0a4e119416f441387c235f21eac3e107c635dc1e6c3ab1ae90e266bf8e81185d08a61148b9a85bf02cc6bb422981623002102cc01016a35da0a8cd0703b23002071c2c5117d017614282051ac20574003804501c605441c48cdf00ba067c0c88d7919763c5438b870d024a35d413b8ef51b01087e4e788b28437196473042058336063c0ce8185173632ec6bc8cdf0ac215fc72a415588163782057c229157208ec504409b815e047c10280af013634bc10f821b02aa087e61780a91801026e05782050136055410dcf7f01bd0556481811d157a29e418e80df822e35ca04dc0af0136081448180df023a03847d5893f185e055416f872f1aee18bc6bf821f19be061c10d42df80da086e7358b9a82ab30bc04a822105fe0d0c3a18e8b04362b9454790930d5e3ebc57191330cd63a3c10f8154843730bc228872f1aed081604d8613015e086c070811d065a0a0489782d30d0235cc301903d0d6228846838601040a0b7c6bb8d4d1a5e1fcc4fa822d11be04e40fc42df85be0c0c5438427151d0b7e52384271495081651d8aaf156608142138ffd1a5d086e04d80af023a24fc10d81171ae609363da8ead1449086e6178903012a25a461786031afe086410f8d0719be020c20e838921cd026e057811f08c202bc4be821b1aee0f542098381023a0b7c04d8e2f1efe34bc6b9824f209e0d0c08b8743185e106c20b8e8b079a020c12686091a0e163c44b43d587aa2782209c09b01bf047406f43d5886e01ea16fc43f155d09667c78a9f060229ba10dc4650136047459f80df01c2086c33d868f1e0d086e10d8e2f1efe0d0c3a18e8b049a24b466b8982849b2964517909314a9086e5578a7914762af466b87e51cf23d3c55d40df866235cc7bf83d520ca28ea04dc11d01362ae456c8a9b14a638bc1818d2f1ae6093c126832d038a246c15d8d6101be0e3c21c8a0c81bf05740ce819b031e06146bc8b9b1976337c2b090351b6e1a0a04dc0ef023a2cfc5a1809b0cee037c6bb821b01c20cb4897811b082612e421f84d313c1086e59f821b155e291c4f08ead09a635cc08a8f06843710fc6bb40df813619dc59f84650d1e3c1c07081150226037a04dc09b15d235da04dc0ef0436026c4ae421b81c244bc1968cf08137119408e82df1ae6037c04d8fe30db61b6433f86b302b63d547018a3b0f6a289206fcd731f563d946178dbf096e037c30386d702b61ac466f8259043642446a942df8702045c61782df127e38bc2ec8d7f01323e6410c81c31a0d176617f83430e921eec20f85ef0c4a17844c042df9476295416f875e88c311846bb85d915b2109c57045d988c235dc21f89ee87ab2a7c537831514b102be1ea80af0246143c74985f30ed21bec4e189d11e523d64229806d1736176446e80611b8a23446e088ce8bb3255c49285d91199274609185f30ed21bec4e183351ae62744189830f067a29724e7d11b12a5270e2878e9313a63d640368b9b135324dc03088ca8df7143c37d49a7916601844534849916a10e445946fb93ce0cd46b989c31092114c37d48499d2626a421c8d768ed317cc091850f1d2641840518c2f0df61da47ac806d1736024446247698122024c526833d14891bee0518dd9185d1b863b489cf012a269a233c64f0572119a31cc931067a249a0d4c22b1a5d05de8908a1282ab0a6466f40af815e0f540aa81a902422adc6b983391f7e0b2c6b08d1d069e05dc7c691370b7e193c2668d791f9635d437086390df51b865238ac701223e746968c2e8c7318e43648771129e03e44b9463995d60d9456841a98242277c55b8d7306723efc16589d91ac234741a78177087244dc6bb84cd035227920aac121015e1b8455b89c513be27b44f48f2d0fca39e486489ea815f04841ea8a111176184c0aa8849014611746178d77015e16fc1238c250c7102be03680af17352126301858905fe0d3c68e908702ee16fc5c8417780da2e6c0bb88d482ab19dc7478fbf0b7a134c424834d06ae35e40aa8ff71a5e337c6a9816913f127967dc89e49423048485749e793aa270419a89a7063a35ca4e9c939067a250a44bc21319bd1cbe0558c008dc342844ae46bf91fa) (q (ReplayFast.packedGroup 6 0x1146bc855b180201c40a8815d00ba2e6c0248d7707e218742bc8dff229239140e2817b1a0d0126024800300ba2e6c82a8cdf00e205440ae80371afa30041e9862f017e04646178d0700e6084c0ec90770e461bcc7008031079a01b20a8c071006e000c0248d7d008a35e4600855b07a601745cd9055032200ec66f857f02a235dc1f8861d0af237fc8a481c51a0e174c71d85ed185e1eac02587a100d20e3c2d24151a0aa337c0c8862f017e30bc08c8d07024b174c0ec8e3a823307bc12540bf8816028202ecc0105be02fc66f8c0100ba000c024862f006e35f40228d791802009403883d3167e2d0c7698c3706ce341c70086f10dc61d543c78793042235d46b983e907d6046436984fc817f000c0248c0100e205f46f3805c80e301146bc8049000632ec0388c9702ca1aea038c037009235f4600802f03d60f4c85187110de602fc0468d0700e2183a022cd7d0092000c01b862d0b0630040a881251bd60634001804902ba15cc0c38d070b0618b46f5838f006e0f4c0128e010de21d543468044824b054400180491d4e0574316812482a300dc00180491802160c3168d7d02a232ec2b981931bd6061c683815f031b2e6c0c683af07e1057e01b83d3004a057c3788e00830f07bc2ed87d882bf0e3c3aa868d016635d41d48d7682a300dc00180491802160c3168d7d07a607ac01790a30e221bcc05f808d1a0e01cc6f08c2f081614446bb83f10166407c5cd414d833a04961ab824e81db02fc7ed90308093000c02480ed038a31a46be8075197503b60248d7d01da05445cd8c0100ba0e4400140ed997635f4024807583d63002024cd7f1afa000c01b83d3009235e46d687a70f561c743aa8075024a2e6c0768cdf029a341c2ea8077180105360c8914903de15dc2bc8d811aea38dc88f8c7a81db00ec0c883f71a0e397c076412580ea35fc01b83d31b5a1eb437987a70e2a000c0928cdf02da1e3c8228e03072230ba092c003006e0f4c1fb8d07180201dc012808c80eb01d46bf40bf805e392a03ac03707a636b43d5870f1976290c5cd87ad0de61e843d387150c2a174403a8cdf02ca1a0c8228125071e30bc6ba804b1e8101d665d8a431736000c01b83d3030e419c600802f206602340b980731ac230bc14990b104c901266be80491efa000c6008d7f006e0f4c0128075032607bc70740499afa35fc001803707a632ec600802f009201d66838077011a1bb438e8e5f20ee30bc0c48e02809300dc0018d7d00922e6c600819f017e30bc0558074817f067c02589dd201e01b203acd77076601b2027cdef0c2d012665d85671afe3004027804919bd013e0018163206a1c2c38a9041208a0874617801b1ae5012605f80039a5e000c10240458e3235d2001cd7d040e35e42ad8d2f0c3e057c03a803707a630040f280031afe0edc66f81690afe05bc6838e812289000e6be803700ea057c1038c01041a34bc0f28d790c3e0f4c2e8857d1b5a1e9c38a871d0efe013c66f8169041e01240018581029a30bc68383f9008a2772027c03b009e0604034420d80ea34bc1b183cc840f057c7758074831b0ecc114415f9a5e057c102416f8ba6080c7e18fcc82bf35f46978cbb03be00dc1e98c01040200bc0af8cdf031a35e430f816f041a40cc38885d10ba61bcc6bf8d07011a01c46f9415f805e34bc0ef856700ea00dc1e9815f040e1c2c389871d0dce40a4193418d831a01d2193c0a91fba0e2468342298c5608a2076d0e3185d009e21e80268137080c2bf85a50e823f3202ec0a7185d00de01b8d7500ba0e3c6008d7d01360eac01e8bc707aa35dc076832703221c620bdc0770ba631ec2f6802d1c1103b66bc8d7d1aee18746008cbb03d603b466f817b040218ec50f417b815630bc0c390e281db05943418db72145026e6be8c01173605ec01b8d75180201740768b9b071e026c293837f1aee0ea46bc855b1cd630bc6a68d7f0c2a0e44683904719be05f438c439183de1e621bfc41b180103b65cd817b197607ac5cd838f0136149c20d8d77075235e464b80a7185e35346bf86151fd900de02e8c0101da00dc6978d7d06c70e3c1ea85650d1a07943ab80b5033202a43d68d7700ee30bc1b18d06806f35f401b80ed00ba0e3c60083d506fe35dc1d98d7921de1a343ab87ad0aca026c29381991b5a01cc6bf8d4d185d0dfe1bf81c503b23ec468385451cb202ac617437f8d1a1d5c3d685650332185c03b80731afe341c617836783de3c8201bc0ed1802017401b8d7c833300c45608366806f32ec2b68031071e0f5434681eb006e1d5c3ac87ad0dea0234038807700e6341c61783631aee02d4697819921990d8e1d98e811af236b46bf419982ba32ec0f583d50c2e35fc82a8ea7023a337c16c824f02ca16f46bc40ed98022e6c0bd80ed17363004018805d071e35f42b283e30d1a1d5c3ac87a30dea06640e281d91a0e0fdc66f836306fe35e40b6857f014e169461786151e4235fa1bfc6310326092a1b1c363217e0ee20ccc09b0a4e029c0468c2f016601dc6bb8d071a9a006c1fb81ef1afe35cc66f821d143503b6600805d071e35f465d8b9b07c607ac01b8c9702c6337c05fc0a7031230ba02ecc0100ba34bc07680bf1aea00f40548f3f185d02fe60080ed00ba0e446bb80bf06fe34bc04d852708ba451401d804b200e0664034437f817e) (ReplayFast.packedGroup 6 0xc4c049888306fa1bdc1fe8a39222a3d6446d43718a120dc2237c2371de5115632780f8885b3c945b140e59c2644dc2df82430346039481786911dcd10ae5cf8b6307c62e921fdc3e31a6d0f5e07183fb12b61f0c20f850b04360b94215811f1272259445a8e830626244c1eb8e9308a63d644a48959119e024c11b80610b690f5e07183d68857038c4b143fb88e6038c4b18497023e24e44b288b50cb23a443e986c9124d0f5e08f89390c4a257a1b8c365097e19643bc84768437048410d436d86fa1d8c1fe876b09361fa478c421b86e20db4498898d01c6262c08f84b7117e086c2ec87c308a626121b6c0e30a4e0db40718527023e1ee431c88ae86e3038c385436d92ca0cf408f88c2855f047c46040e38242038c1578f29089624ec22a893722b2047c45880931282248c47c842b1e763e4a157c0e3055e3c2449d8455126e19fc4a142af81c6250422c811f1e1224ec458845506da24da071c0e306e20abc794844b023e107c11e861305ca15b41eb862b07d319dc0d3892910021ffc3a1834706860ae417f86c287af19dc2688f290896047c20f823d08aa0b9445988b7115e0df457685f507f50e5e283865918121af43ef82ff0e9a3a3436142af823e3ca4225823d0c260b942c582af072e25c48118928872f08f41ff8093154a14a449a42af9186172c45740e3823e038c4c585fb117d038e22a8371072e047c78483e90c260b942ce856d01c60abc3158928855f0f5c29d88f681c7047c45780e30c4e22e2071c6ad05ca038c15743e985ca2554459862b12490e5e1b8823d08aa0b9408f83e908de0e5c784896d12de10b44b843978a1a22fc46088b708960f1c3e18397117111be4ab89551166254c216c31319690fa611e845505ca10cc1f4842d07fe11bc4c6442d918617c445f43e992ae0ffc459437186e2115417283e91e5213448ac8677083e112c08f881b103225444b588bd01261ffc3a186f71472235c49780e9060a359c1a086b10d660ae43f143e988aa047c78483e9085a13543798985098e24ba379c11f1e1211541f4842d09aa11641b689290d5342f447f44d587d225bc4c3845906d910b64aa83f9924a42f447d43e988aa230445f88b3117a22dc22c842d0f863c8c45c43718d520b9408f83711e5213448ac841f0896261c4c488bd12d61a9c18980931d0e220c48d87430fa619ec1a082b90d3e193c4978ea321561354703870486e33c241fc84c907d203fc7cd83711d710fe61fc82e50e2625b44b789710de6259a389c3f905ca047c354836d08b2261c4c48985138e1cfc4ba436d885a024c1b643f985ca047c45f88c1118622f422c87c31172038c1fc46a988aa0b944ab895122b211644a987c3023e253445983130e7e2552336c6e11889189e28683e901fe1ac458c43e98a3e1f0c26480fb01fe035c1f48f9a8b2f1aa433643fb86861d0c3a487650f760fec31384d50b2e4002387cbbb12091c2e293811f08c1125e28384968dfb08f416282e5068e1d1473c8efb0bf222d237dc579131516d62da83428deb0c4c7d046f386261cfa21bc923128e251421b88b08db31ecc6d944378d9224e43e985e8855f0abc21b46cd932a282c4fd46bb9e622512336c66d20b2299a336d06d0cd91a3e4918683863e22c233fc3d711f119b682e89b4872f141c1cb466b8f7e3c62328c65312b518ae07490bd060a3de447f45cb860e1a9c81b85ca8bcb17942ec84028c4b259445a85d9124d17ee49890bd120d17e631c83050e8e0d0c4b08f870e8917ce49a8aa5203117a62f089cc880722dc20188b48bcb24a420189268bb308f481b45a38b46249a2d0c5e10b420d0a2e5c813116d168e85a85e10b431d1473c89cc8b2b071417e458f85ca230420d89088b17263c4c382e51266047c81188c08b0722f419e895e8a6310fc2f285308b030c04442457992c60cf4460456d930e24cc460896f0a7703a48524511915e24bc1ff892889830f2c1f944b7917e25844b684911261086e17288bf12ee141c10d87d30d9224c2220c6a70cda443422044978a12256a237c46f092e230c5528746892f1b3445782c51da911be1628f8488c3274c458424b80ee092a21bc5072205106e1b787431da1105e6ec88ab092e22da209cb7516d205945b343f98a0e194c26087d487532abc1d4843508462aa21b4c02b06d10fde23786b10dae0fae29186d318410f6e062825487ab39fc49743cd807638ca1dbc4cd0cb61a6a1d9c35f06c23ef21d4caab08422aca02ececb00b901c601c80708737041c077812287230c7455e4389838a06fa0aac62b02a905f60e9838880a7014c0be41558b0605521c4c53b0e1620421bfc04d0f950d9e26684d31c210d8e2758f44864f134c03642df8ae638b203dc44500f50b1e2bc80431c66090c70b424b9c1236b2114c2c71786250a10ec57f0ac2168c6db9030841f035c333420d88d6133414f86a0840f37d44d742058ac205d48408a42837b058c66e419d88d638aa0c8ca450862291a0c6c5db1e99061e2bf85a282fb2e2c5f2417b8cb6396a0afcfd10c1d05462a6858b1bd904660e281bc81b7149406d40bf8c8a177204fc2cd1e8501ce33d82d08093027c0248e3080e33834032405d8b2a3e52029c05316c202a45b84053815a02c45d5404980a6027a022c38f06ed00de2b785ca8007000c01b83d31afa))))) (q (q (q (ReplayFast.packedGroup 6 0x147e46a82c9123108660ae82188a2308ec6974505869a34ca274c3190e72123c3e244179cfe22ea115c2ef082d086611581470431138e11584e319a9139642c885b1a4d0866668879520e641ac6798d310432309a271c79520e641ac67d8d43043230a222fc383070e117a26acd33173a02c460144c797522e7c23a8b7c896f0d5c46a8903117612dc48c417782ee266a25fc8c3011226321b7c36f1d9d12de0a3832104560244668906b184d12b63e68688882f08ec20b44779cce11da255c31b062e289a24dce7f1225126673f8920892f22bc45588c319ae22f2249c24521890a3e48388d9051e2472248c44719391216221868a88ef3f7c53944618cf23c2a22acdbf04b510de3278e5a882f0d5c697421d82ca0872209c03d21090e4e0f28392880700346be43fb9dae1b620bec16302f90ede33a83b682f719d40bd43e9a12e3f12155c221055501667e7805887cf12c42554393895a0e4a0acc32902b10f960068d7280ff12bc03f4231846224221ecceb711ed0f5e6558ef71e66373a1e1cef71ea232aa1cec7d31d621f721ccc3070d050e5e5ef81eb192903de0988fb501ed0de62818e7a86e711ac266805a860b31bc401421b899a1a6a106c515203903e675f8dd11d7e10f43c387611ce503961198f7281c7110c21e8aa681a7072c68b40979cfe24c2006c1210019012619e8930801b038c172804901a600340728939128224dc4a2893d0d76125c32c892301f21ab43ba400d812e038c794804901a6117c268821b0a1e03fc33b8bff1f363ae41bc835d1c26196c00682fd0c0a3d7c2c48f1d09ee1acc1c3841d1eaa006c0fd40e581c60c1424b80e50436025c33b80d309a20dcc024820d072e17846088d9107b22f640a9908f0fa50e5e071849712a225d425f83650cb211dc3b880a5125e36c4482420d860a025c071804904360b94407820c860b039404b80e30092034c10d82e512f225544c38963047a24241878091126603a46d88e650e020ae43b984550e69039610d80970cee034c26880e306e6012408f88c10f4a22f47c588b481a70c1417280e30436025c2688f29083e143c02487b701ca251407f86770a3e0e647cd8eb9073a193c0ce80d31272250449d85090d760e5a1ccc677092e24e44a0893b127a1aec04987ff0cb21f4c1cb86c10932138c3528f7a872f024c3ff83c30fa63cf435286c0860b047c07288b081eb305c615826918350396072850f0f6e038c04b821b00923ca420f867705ca03d46f1830507d21244354430592b223f43ff830f1df108364af895b101a083449340f581ca143c3db8049023e038c45e88b5116e03d4455420d847a0e5a072c50f0f6e012410d80971e52107c33b82e5055e261c4b7823d0ffe1d0c4998305067e29ac161891f209e236a024c50f0436025c07f8f29083e134408f867701c6147c8308e93034e08341cc846b17fe3e6c75c837918ee384c32d80070012003400591050092372417e80e50dc231dc4d48b6716ca09a45b74399a0c2251449c88b1092e19dc49b893b127a1ffc32c8365097e4462106c21b20c2069c2878e93012e03fc794841f09a2047c33b80e30a3e0b941cc846b17fe3e6c75c837918ee384c32d8007001200340058e6d0092349c35082fd05fe0ae4072820d07ae0f942878e930436418407183fb07ce100c46888ff00c2024420944038922024c6e2841311910fee4ac8949119e024c030841287cb269c4538dd908250f5e1eb8df513ee399419f80e90e861ffc54a43d793c626bc4d3899f012a104a1ccc50f1d26086c8308f29083e047c07183d707320f941fd8967092224aa1fdc3e70cb203e43b880a504364184794841f0cee1ffc4df892887cf143c749821b20c2124a1f2c0e309a2047c794841f043641842878e930732125c33b895b12b2252432c80930ffe12fc37b8771147211dc2729137122639fc5ec4399916622d43d288b7117212fc32c80f907ca1dc43bb87650b9e0e6480a43d7a0c2069c20f867712f22554460882112c625bc2828365097e169c3ff91311895025e04b850f0436038c28f846b0f86132407d80ff21d215342a8867d0d621b5427e840509d200243838484812f0f5c4a18097023e0f5c071852705ca262c4c288bf047a17e21ebc11f012e038c293846101c6149c2bc86fd0b05025e10d80e3023e025c8308943096e262a04bc11f0436418433180e30146025c55a866c812f4184051850f1d26198c29383d7012e195419e8dd91889025e4aa8933118225bc04b890887af256c32b8c4507ce22d21b8cbef07f6350204bc0e9012d086e090821a86db3dd43eb869c84370f5c1b6811f05ca0dc410d898f131208f42f9421b86da0dc410d841686e3047c07182e5086e250210dc21b09a2143c07f8f29083e047c07182e508061edc24d831306e217642d143718a12254449783710d9225d43e98aef1d71126e45e823d0bd217846e587db0fbe22b43dd874d0cf618a475483468807047c07182e5080614442f28fd88807100c45e4417823e163c4a2436d84363ca4229811f06da251c4c789711186124449a436d9e52114c2878e93083e047c24d8417126e22c449d868f06d9105e79484530a1e3a4c26882e5082e131c49486c7046e3a0c46891371229131e189849106da249220bcf2908a6047c1728416893723044a2895512de) (q (ReplayFast.packedGroup 6 0x435417f8fbf0cf6431446188b3115e0e7426184b5086e0b3a0a3c10f023a22ec0878147023a22f4223897b0f0a3a2c24b409d821e027408e88be821f05dc087898080f701ec567843915b105de087815985f63fa4001410f82b2043c362805102f616ec0bb417b8a02258a0bbca8b06de28ca087c159012e0bec087898e82b305640a38503012e05dc2dd805111ee0dbc493417782ee3efc1da417792160a2c4c44159828e027408e8051097e241c1b78960828f025c17d810f81720ca41ac824102b1027604e8981013a04742c7409d813a047445d810f013a260c48181471259043e04e811d1176025c17d810f013a25f449682fb1fd243840bb8902821f02e4249409d9fbe022408e88ae812f048408e8097021e027453689bd00a229a41658a72821f025c48c8097013a043c0bd82fb01720ce486a417b923622b447a84470d4e32a474f410f812e02744904097812e260408e817b0d4e025c4818f691175025e08e8097021e230204bc10f012e0bec05c817b03ee435417f811d1fd622bc25d828883ef04740bd8503021e22bc24183d482f70274087811d1185043e084809d04760c7c147409d85f60274087859f14d9043e04e811d125a105c4c0409d8172025c08e8677013a396c327810f115a247c48688f50a063a6c7dd8db0821f02e404b8677013a133435082fb023a148c7cf817b04ae144c5ff810f1182208448483210e6e39b47f2825d130e032c118834f1ddd043e6a38503115e200447b8e6d1a0a0f5204ec09d122e247c48680d5897a329a04ec1f701720bec04b811d0cee043c06a82d7048a3a3c7068fd11e5e0274056cec1085a02b40588bac821f25e44b188c1021e242216bc0b901aa435417f825d1ece095412b8f831912002c6f840d581aa2ba41ea852f0f0e39e41678d051cfe23da167c8b9181222ba144c2891a8d07de17d8097023a19dc28a82d701963f4476f81f7059e0c5c23d890083ef09140fb4317862e0b3a0fbc1f70d7207f42d38410862f140c1ea847b1a0a22e216bc0b905f632e487e80f10dae095417f825c812f047416b898b05ae247404b88be85af04742bc82d7011222b216bc0890b150b3e460891f130e25e448484ff1a090b2e1b78a26859338e40e1428984ae3d9c324869e84e316bc527425d84ba421c3d88c788477263c4998e75118108ae2698460835319e42698ec282ef0c6c68e414781d2353a085ccc31ad205c45d140d58a0213fc4ad40b9823a02e416782cb01aa0c9446d40b981aa02e408588db0592048446081771266262c88a8fd71dc211da085c0b90456091417d810b028e20dc41a8219069a349a0a3c1210592051c0bbcaf503522a720a3c22b048a0bec1a680891142227c10c8d26821702e406a899f142e02240908a148173035405c82c9114e048406a80b9059208ac0a3823b021605da11dc503119216ec7ef8a18828f0b24090840102ee051c4ce8fdf1325051e04488d881730bec15c8147047602e409089e913da271427489b88173144405c423b857204841a68ff704e227144dc856d047509c605c8fdf05de26ec5eb423b847627146a389b88477166c05cc9b3017227220a3c147024209c428180890a0a08ea0a3c2d70456091417d8121069a3fdc0a388310432349c2728d51109908662a281392105051e256823a81ab0ae406a82cb0432230449984ab123e24247ab81471fca0a2210cc0d50456086418b82fb095a22ba18bc12105960c5c18fc2710932014418f8356862f0484165828f84e201441474219869a0b2c12282fb08023b8c2c486a50c06138c15c82cb02420d3428f815d096e126c10c88f5122a0c6c2174219862e08642c190868a3f23dc4868321043109c6496898304e224621abc503051e1ab40748e7109310a3e2818935121a3b2449340d581aa262c06a88c1024202244c041a99cce29b206ac12106ae08ac06a81a9051e22fc85785030b7612fa147c1210b463f7c45d41a982ba042e17d824503fa080428a82d70e320fd408583cb0a3e32e206ac357045606a445f822b06ae06a42008121057203a4857828f1f4617bc30180d512d906a62008121048a0bec2d18fdf135a0bbc0d445a3811242ba200c34d048a0bec19581f703fa349c0419126851f05744b08907123a0a3c246840089c7057445588ad028e138a29dc9a7173514462818fdf117e16ec4c645058b7639fc538423b847624c21abc121126224b411dc089115d08ae08e823b04560b3c46d82cb059e0c96463853b119108ee08e822b05960d5c11d891f126623044c383170a0908ee1ab834d02420bec165823b12362434177851084770b2c1ea85a30a0a08ec69782ef115e0c9449a45a39fee351c457892d0a06341447b459f895a298a1eac3d51179141611d85048b070bbc47b44ad85de000a115c11d095a262c25685830592236425682fb126208ac4c2451f8592415c72244ad8242168c2c1828505f612b428f892d045625f2256c2b90b060b247ef84c5119224bc7b5859f0caa12b22d1c9810b1f022446045838b06163c48e459b85de421a2c7c1210b06262c49888bf130a25fc1458f568b0704842c1890d123e3f7c48c4583824215e42c1858b915e2a4446045798af224b22c1c0b9098a261c2cd89328af3260445d89190e6625fa2b6c3170fcd14ee73f88a68a5307f40e18bdb1921) (ReplayFast.packedGroup 6 0x4c40998d24803f07047638231037500762a18ffe802b1d0c3a580a51d5e3c14088400f9046003c11283bb102e007400785130d561a9400a8503003e1ff47e4401f848a202200ec00f044a0eec1228122802f0d541444015844a207a007c235034e007c00780170a1e1edc03385490a9e007411285c5002a00342ab865f06ba369c5d48d951b020e5443a82eb10a5005600a886d012e014400f800d034e003c1b0835f0a92023c2298bdd0392073c123813e811f00544368097003e30e441e809c802b0054047801d003e025c61c80b70596014411281a7026a0a3c298844f10e504d600f85270ca60cf408f882e811f0054112842910d5007600f81a708a6375200ac01f034e0d741b0808f002a114c00e850d07dd007600f800d0aae08942a4865f0aa60074432809700a206fc6c08d1b03ae36aa00ac08f002a04d400f81a70aa60d7c2a786090b21005600a808f026b155c11285490cbe219404b88391b55005600f811f0029023e2a483d3011e007c2ab82250cbe069c1ae815310d204d42f09111077a210c2e3819f1a7d054e2a48553003e00342ab82250cbe007404b8051107206fc6bd8d1503aa303a09ac22510d6219c4318f2b10d1023e0d3801f08a6155c11285490cbe0d746ca8d9f07ba36aa00fc225034e0d8400f823b0656023c436886b10ce2194329883b10c6054c09a8f6d0bde0a920a9c01f011e21b4112886b10ce194c19588650aae152432f8ebd10d1023e04787f8816f0894328887c811f0cac0d3835d06c20d7c14e8153111e21fc116808f083a0ecc793862f227221d2047c2250476054c4478db50f0e1dcc195887f087a08b4167808f016e268c11d846907c609720a9c153065608ec16b895b098a3dac3c38e792216215216bc29d02a608940d3836105ae3db44d1823b059e1314332841f0a561e1c73c8dbb10a620ec42b42d7853a054c11d81a70bde180c152846d087a0ec2152c32b047608942ab85490cbe069c1ae8d95054a367c1d8845110ed0a9621e823a853b208c14e85ef044a1524195823b02a6131416785570cbe0d741528889059621ec6ca8dab07ba14ac3c38e7922162172152c22f098a3dac3c8878b0e9a1eec647843b10a90a7611d8153098a0b3c33282a5083e14ac3c287911d161d3416b889d1f8e229414e912f0c82214216bc225003e08ec1678153098a199420f852b0f0e39e42a4832b0aae197c42182d711123bec4ad42d7898a199420f852b0f0e39e41ae8653221636546d58855054a023c332841f07c602da0a9c32b0476089444588a110fa12f416b889b20121e1c73c815310bd0b5e11d8225111612f4195887d1142069c1b08f6b0f0a3a2c16b8f6d10e6268c41d42d7844a069c2f7860311461a9c18886ca859f13fc281888e84770cac1128887112a12242ab85490cbe21e411d825d034e0d746ca83dd06ca367c228887084bb08942ab85490cbe36aa11dc879044a225424488990aae152432f8ebd1125007e00f823b044a225424485570a92197c0d3854f059e09748ab84491b410b3e00f823b044a2254244809700a2155c2a4865f10f2022c607423b9132025c02885e30bce224c12e8878846b08944d1401f812e007c11a832b04750b2e112845b113508ee41c809d8aae08942a4865f134636aa00fc09700a2155c11285490cbe003c00f801d002e41fc11d8247027e268c04e428f844a0d74445828f10f908d611a888f044a22840d3825d10fe0b2c228909510e90b2e1ae810084bb069c2268844846b08d4452888f044a228404b8051034e227412e84471f4e1e2c3dd82cb22ae112443a859d1f6e1fe211ac09700a208d412ec08b065621fa11ac88f04ba227404b84ff044a228402881a7046a111c7d3878b0f760b2c8ab844910ea3bf42f782a5011e1242165c097107a304212ec6c5012e01440d3835d06c2097409a887f10ea022c7e0428f8116301200ac1a70aae0d7c2a48591002a322a145c37116da256a144c09707ae014212ec1a706be3e944524225848a20240d3825d1c3e205c1b087f9045a208c2818225104e201409a830305d6417c4054225848a20243fc82251045097614482451012206c411811f102e111c4bd87910e9a09744024289848a202440d823d0fe2208c144880f0bc2048c17a8402851330e440b8bb71009097664787f8848b025c028800f003e00742a48017048a41fc1aa8e17039d091604b8553003a06fc11dc09700a2003c2a48e17038d089617a8eb6839307240fec1fd00a107fe0ff81cf00a105660ac89a5146a0c4c515415982b20c3c838415993960c444e0405180a20564478823b11dd014611288e511e2238c02888e11cfe047445440518fea1fdc02888f302b23cd489a88eb19de239a112c22506760bf2120c5031ced08ee7ef88e28463035c7e84225800623c417788e283ef1e347b541878a261ef47024051830e22a40ac86c500a223a41b788de830f0474472815911be0c441128ca311e105ae17a8d6082b323b40b588e3030e23940ac88f0830f0484476417b85ea0d0c3a180a51d1619aa0bbc50305d6145a06fc0df185d05ae08f88a882b342f446f414782d6061a087c485075102e60ec8cfa813b33246d581eb182901ee33c8d48804f009c03d4015802a0a7478940978242043c08e88c102b202e404b82fb028e0914087811d013a))) (q (ReplayFast.packedGroup 6 0xe6418183dd13610d5e0778fab097201fc87a82b30b1a0d5a224c5df169511066618c8104fe369a21fcc9518ba09fc68d443b89ea2cc458e826b16b110e62928523086f177c19a8b4a8867365c0294431801a24f44a289231f0224fa1b0c09706c110be0188ac11c6d10b67318c66885303fc05244038d020ada052c0a5195a100c6af44179b1632f413f8c7c8823330463f82691aad103e6608d9f04fe31fa201c27f18e11006006893e87df10f421f897c87cf33fc1348c5c86530a4419443dd82120cec1b0c00d02450d762668fac8687180c897430f84760e22170c1c107e908d6897828105a63d1c3018c0a8467156c2bf816d0b4906a659b8d3f03b22fb208ecced046a07645f040f986860672072cbf7177a09b460a405f98ce348c1368d4480a7014c02f897c80a7014c08f88bc80bf03e449780e5012e2504482830301ca025c4a089870a06017c6f1836103521af207cc0e5012e25044af8ebf0f221d3402f8cf881cb04744c3892f00a622f408f897d12820394181890481cb03e44af82330a06017c35e80e50353193c25e84c312ea12044a8411d80a6047445e405f80a622f402f898705ee434202fc987012e0bd44a0405387ba25f40908905012225041878de306ba26241ee897d001a261c084881905ea1b744c2867709a23ca420f892f01d21ab46d88e650e021c1415c82c30e7a1be45df81a90d42235c17090f7069e097c02f8ed31832064c02943dd930e0f744a082f5120a00561878091002a406a1eec987012e1c3c49741a9835209c44a8806d11ae01841618b9481b711c47cb840901b50d866f18f7286bb0d744be8361130e250417a811f117a106c482435d930e140c1ae811d117a16ec497435d930e250417a8eb7120907160e2835c87af0714207401f838a007a028c52900a1086610c8050834306840284097812e0142182c1c506090f560e28c4c877f07147624143838a050a1dec1c5223d0eee0e28e0e876b071423e43b3838a389a1d8c1c518a10ea60e283be873b07147e943978d7201421c9d0f900a10dd60e28cc486df07147ea41c1838a070209bc13700a10d960e28e1683eb07d402841f383e601420f7c1ef00a107c60f88050837306e4028413d838a04f2124c1c50491090e12180508403080402841fb83f6014209cc13900a106ee0e281ba86c304844be42ed85da000a1a2c30906890d7e464806112490d7658a81c886b3025c02881f718a5061e33d83010569003e007818681ef003c07b405d801e01721abc00f2019036e00780da869f003c78e434b801e32c21a1c00f1d750d0600783e6867b003c6934339801e2992195c00f0e6d0ca60078eec864b003c6574321801e416a18fc00f0b4d0c6e00785aa862f003c8544301801e1f0217ec00f1eb90bee00786c285af003c2d842cf801e1812165c00f0f790af60078e6c8567003c75a42ab801e382a154c00f1bad074e00785588043003c01041738fd617f40e983968217042c154817302ea2e5a154cef1196d054e0a98bca854b31cc15e82c3121d0a761cc8a3d13a9097612e8b38851f3284694825f1a450a2659c8b1f04be2cca12ecb1f04ee2d6a123c0ff191107b668d8c5d08ea34320f4cf1b15f1079e25084b10d3d01d603a8cbb179a07b4663407583ce01d46be41e783d2079c6084245848a091c130839318b1091e5dc8bd4848b2c940e681d904c22f82120c3cf046a0984118423b8aa243cc83e8666844b089411d8d4b04da35aa11dc22504f209846ad42359a3e2fcc0e58cfc802f005c11a83531ada025c07f8c8504f209846d587af1ab908d604b908d00a108c65928c5a844b320c636826318e907e65028d1f03ba2fca0fbcfe7175d07ae59d8afe82a7054c0f58d3f03ba054a0ebc10516262bf20e7c09700a20d540e341bf940a314c1308b6a82ef2c441ba8afa82a7303c0ef8bec827f327c1558bc119662fec1358bc4826304fc098842708622b6209fc433087e111c56a413195c210f456b40b78cee19ec198408f811e073c05b412f843a3362096c503098a110205bc82102620b9405b8177025e04b417f88251d063b6c3fd87ef103a03840a9412d816e208409882e5025a04cc09f848d037e1a9c15481d71d0906fe0978824827f140c172812d026614b43c8874d06820ae413d412f82ee02dc410850302620b9409f88010d5a3f7c37f81bf026a3f7c0fb82b9057604ba0fbc34103ee1d0c247848d0e6236e43fd41bf825a04cc419882d099a3814233827a827f1b140df882b027e0c2442041bf86020c0c0df882882ef04cc09680b702ee20820ebc64f05721d9a0e7c0ff0263208405b81f90fde2004098812d0266073c0eb8825026a351c3fd41f9825a04cc0bbc1771001075e17a8ecd044202720eacce9042a36a20e7c30106060c1c41281bf826a20fa0bbc17705720bac120864f194a06b607f8766825f04bc099881d0ff6038415941a7835a0ba468341538cf6288209fc861026a212a05bc0b7102904d6340812f02660cb407082b682230b3412740b7801a04c409681fe811f023c40340a596e62d1a04ec1f9016d023e047809700a204c409681c6811f0d5404b8051013a02940478841026204bc6d740b79936014204ec09700a20274052c2f91041027604b8051026204b40998cbb1aa6326c12f834b1ac1023e04b805105da) (q (ReplayFast.packedGroup 6 0x23c051824f0c160b345df834e82bf07fc0af90fc837b027404786770a162ffc32d82ce831b063c11d41438a1e050a0aaceeb18921a820a1c00d0286076a0a6cf5f09ee023c051867709a22efc3508339069e161c809414389a214d404e808f014619dc006857702861a840a68f5f069e13dc27d86b10d66199c564817f00ba117c1fa847f1971053604e84d10cee050c3508c49001a072481e80ac828702742bb8143011e0034195814d0b5e0d3c1f581c8829b02742bb808f0d2a134429a80a30cee003456483b303fa15341a78e43031a05546e64143965204840518de3014610ca074c2f501d1041e0798aad05de29d2079c2f505ce2a12074c2e71265039e07981ce813b1cd4625808f001a03a407381970b5e16e4166834f01e60bf432682550032183c04e40f38bb60272073c0e901ce312c0a680e901ce312c051800d0d6603cc26886b309e603a407387351896023c051800d0a461b4c1a6810702850536051800d1ebe38b416f8545039d050e0e7832f0ae60a6a083c523022a073c2c28573069d03ce2c482df039d03a639a8c4b01460532073c7351896023c05185b70b860cac72780a3189616dc2d6808f069e039c00681c881cf3784307807d0b25028e006850f011e050c2688f29063e312c08f8121020e0cbc89b829905e203cc0f781ab1d2601b417f90610146193c15c841f04a6184c3428309044218bc7af86cf0d4a039c87e801101960e342bd80e9037a08144d482f505ce3714542420596ba2d9c5b4821d16e906f610382f50dc103a603680e905c60cfc3a2872d050606f45c18165173106f610281bc85c701b405186e113522dc2074c0e90e860cfc46540e98e761d9407489fd13fe280481389f081d30b8c27080e91322265c26f899886130034287808f09a23ca418f8c4b023e0484083832f226e0bc407981db03df07bc564855100a10bc600681c90a1e3ca4047831f189600343178f5f0d622b240ff42e996a60f8c5a642af812e093a11dc1930d4104a609381290256332a11bcb1d163e13f2118c69909720a541ed4085875213f2010c085004104f609d813d0016394a0ddc32f0db5050e33b850f09a23c7c18f86a0820f0cf42c485450aee18bc0e740f3837603cc0a18b010a1e007c083421f8c06385210ccfc91d2a0d12106c11f13b505a60b4909a83a31acc22d40ed83a203b20c3cc35030d080612182188343090c0d041cf992202720e6c309062906c60e781fe826b04d41a5417b8c9617720b7c3d703e504ce0e381fa821304cc32381d281b3412c106409b839a05ba049c1690135024633e83f680c301840bd82ae80c305ec08f82530a4e1bec048806102f63d6448f4091862605ec287825301b2024425d848b0a6a114c4b183fd12dd02460bd811f04a6149c37d80d9012205ec2878e931c3e25541be896e8123024426e84db1599024628d8673093a1c0a030c17b11b608dc0d883130a1e3a4c08f82530a4e0244030821f1c3e3c7c4a5841f11060b0c7724091846e06c4189850f1d2601b45ce8b8f00362de40488093021223fa0d8c50f1d2601b408f8253114e212445989a708de2e843178453174e22dc2fb88aa82f7143c0d88f1f09a2387c08f8253014605ec47e88b5045a0c4419d80911f5230c461482b91d3a14ca0bdc11f0dea143c0d88e9302f6134470f86a7023e0cec05186c505d230c419b913700da2de403088c51fe223420d8c11f04a6149c0d8811f117e08c448341b1847606c20edc1db040108c617a841a8213387c0848253046105ee08f8253001a0bc470f84d102f60bd474189b7226e01b429d417b86261a9c4a580931d0e244489b88cd046e05ea17bd0bd14810bc6293821e840f081c6fa8b0285d3376c35188aa84a73aac26784c908b200341f984c107920fc470881c303fd0916122894505d224ca122c2f705e2248a120cb9b17521adc5d2423b858a2c2a118c52703631afc455408786de06c411d914b1e92154404382b9073a0024118423b8fda021c1b790c1061e0ae41ba81af039631741308cfe84630e2412041b1861e021c1b78577048a0dbc3238ddd023906be5fb82611779021e1ce80091bba0dbc2bb823b07120dbc6ee811d0c8e021a08ecf4920fa433a069c78f0e361d042bf855f072a17346de85a4810f034c0d7811d017237740d78cf506b604ac1d98475032e05fc1ce803b00460dbc1188cf7171a334c69d80bd00ee0e54023857f0abe0ed4372808704a61e3c0d8877c81a711f40f280d288fb2f7c0e68c10861f0e74004830e88eb0e7400483cf061f37741b78577061d0ed61d9815d073a00ec6ee81af171a34d46698d3b008e3c542af8395010d06be1ce803b16be0dbc5d9802300120ecc6ee8be706b62fac2b283b50aa218f43238be10256098405e8be3032e05fc5f48bcf08ea011c2bf838917a6174c0d78e1c876b0ed42898f4888ef06548784475989237745af8e4917cd0f4620283d088e305145a4446d962e2cb412f8b3488d3371c6b144679792318a230c2110dd1116e29185d71ebd113e081807e884f32f42138d84884325a44ae8421129d11360068918886b0b442df82d4884f338410e8c028847256c21e842715bd04be0978bbd1902087462b412f84d22fdc0978d588647044c0564315862a0c8c53f4399886a108c4a5429d9dba11720acc159053a) (ReplayFast.packedGroup 6 0x1494254822500a9016e0ab85950c26038407785250c6607f425c805b074602bc22781f683fb3a945a98b4f163a2c1c5918b570aea00bc174824a80ff165402b8017017e07c40fa86130d2a038433d80ef0a4a023c342846b0a2606743e78373029a18cc05781f70506089c03f41f781c23eac07f8291025e2f340f2c0a7183502fe34a80e10cf603bc292808f0c6a02fc2898155833a05362c682ca817f1a5431a863b0cf61bac0a880bf015a1844228806c817f038408b8de7207a0adc1c98456802f015c34a867b0d0a005c2ca80bf0aba055416f85771d4a19ec29280e1097203bc081807f0159046e30d8d410c2a187c6a140bf81c203bc07f810301c604c415b8e4f0266046c05f8083046d046e07082b71c9e10b4097811b04d2357430f8d5882630384292805a8237320464280e1056e04bc727861f0859038e5988b1d04d22c3200bc2b901c20a14323829109ea11541498df90016439400590e305ca005c0718f071f2d038e29280c1015e26a40a6835f0d5e0c1c7428cbd19c2361433885611ca902be5b18ba7170a2dfc5d18ba50c2a087202bc0e10cf603bc292800d0d360d7407f859500ae02bc08d80e309ea08c42c281e503ee0fc409885c9004e15cc207413187e204044ad800d074a3c1c2638131081e07d47f740e381de038408d867b05420ada057c00d0572038429282ff052202940fa871900be02bc28a83f507e213c41d08686815f00340fe80ae80af165407f8057052219ec34d85bd022e01b405681f50149015e33d8ee901c203bc08d8c1d01c219ec34d85bd01de046c774859501fe0d7415c8525001a0b9427a82310182079402b8637092a08840fa8a93082e103c071820685c70a4405242e1990a321c30a8c80855b0cd415680dd8c8e03747b3419383261c2211dc2d11ece08ea007c4af001d0b7e2758645159105962388426824304845c082df04d2059464042df970209a462a817516f50a9607f827a84e71104090827304fe05d45be42a3991a09fc675429b9822187c606421b9b22187c6c7416f8b02247a09dcee309d619dc5ff832b0435030606084b8810b07040424035810e04ec0b78087079e00d45d842998cb61092141c521204909c60ee81c284cf0094337417b89ea05ea003c7191ede439408e8007218d098e78881c281ab24f44a280d5124508ee18584668467084c37441fd85ca07f4218843d1271038e21e80e320f6256a113c0e11f2e07ec00d8dc9056d003e266858d001d00d613c8034844b103430842079efe28ec1c88a78840b1b341ee89a11325078e291852514520ccc23641a981fe322413d856f1c3505de8798f54820b13d40a9818f0186192c082817704ee07aa0c7c1e31dfe09e40c78c46806b2cdc0d48035164d07f674b8e9912b507e6496893f0606240a0fbc5711c81079602b83a108120e320f1c27f03ed07862a880190385077e2aa81c282570cb409541dd9bca07ea0ebc33502b22c5c59a82771689018e03b8062837b0a8c1ed413b844a04ec0f281d718c104f609e8c98827706f4448412b81c2100a060ce231f55018e1f1842e8057187c023802b072a018c119403f9dee00fc23e8c110256078c60986ef180100fe11081e503c2072c6be8d17010e36ac09d803f1d12030209dc1e503c235f411080871b56072c68b83650a8e3c5c6ae82631ada11dc0588ba482573bdc110847d182218642e881e31802021c6ee8c15180e158c1ad813b02ba07741b285470ae63c5c6068bf70afa04ac131863f17fa1dec2a081950cae1d441b48b6283bb00fc0ee413b82760ef40eece8901c9073e1488332837f144c610413d837e07740ef8bf904be07e200bc017027a0f0a0c7cbaf03ca313a00bc13d0b2a005c0c781ce83af075c13c82611a41075e632826318bd063e1a98ddd010e03fc0c783cf006a06a413c8b2518b1073e09e81cf08fa2fba0e7c595002e37740c741bd837a2fd41308bfa837b09e41368bf0831f040c17040358396079401a416d89fa08dc13f8b0c827b0d5484c40d386aa1652045c8f912460c744a340359a2a00d407f8c5a806b3774685856904f209b46808cfd08ee2e1c04583bb027a34441428293006a33343a8857f02da1c54826408b82ba065c0bf818f1a22333467b83950afe034c04582270b4905de0bb81d68377099c1fa8687079639320c6c08f0cb6197407c838b03a505ee0bd84fc82bf180431a414d91ba255a0a1cc0d179a05945e84121998632340b68b7e82231334039c69b00e61a72060cd5d04da3212051ccff18ba09b468d409d85720a9411480e11ec1022e3cf875301161e4a00ec1210286027404780a30cee1344006850f1e52007480b87b701822efc35082fb1d4a006c0a6860707d637ac0ff40c1803a03040de81fc8183134433b814301460444168818d023e00340dd824f059a057c11d401d813a028c06081cf040a073c051801c840b3b6433341cf8182047c04e86770db63d7c35886b30cce150c0e7832e83df0be42e040c18a1e13440a1808f014619dc5ff80c1069e07f40f740c189a2148c00680a3011e143c33b8143049e0634102807b17fe152c2c680f9059a047c10380c104770cbc77140c1a1fa183c00880c0840f134400680a30cee050c127818d03fd08166f081fe83fb028c0a1824f059a047c33b81ba83df09c412741cf8286)))) (q (q (ReplayFast.packedGroup 6 0x7c0f981f1012e0b541fd828f185a02a45fe405b81fe016a037c11b1b4a368c30c8d3c80b7015c00f809708d6144c82883eb1c3213ec05f805903e607c403d805280b3007c04b90510a2611ac0f981f100b202dc02d83eb0daa13ec05f80ff0131016e00f809720a2020c19a80ef01fe035c14c85dc80b3007c04b8439003e07cc0d48083012e0b6416a829100b2021c19a4059803e07cc0d4809700ae0b54148851308d6023c1f586cf215a06e435882d71eee10a202bc01f03e607c404b808f00ae01bc235851300b2016c29180cf03ba034c369863506360b62069c05b003e01bc23585230a26015c02c809701ba024600f836080b70164037851308d6015c00f809700b6024406e80f701e203f406940f7803e07cc0488057012e01bc235851300b2016c06e8159197a020c06b80bf21da35541358d8a81bb03bc16482d50022002400c80e101ed024600f809700ae016c02c806f010607cc19883350522021e07780ff01ae020687680a480b301bc2358057003e07cc0f88097035218d42ed8059037e149429184b103ae021c81f82ad066d016600f81f100ae07cc0d486350c1e0204037851308d613bc05f805921da1e5a02cc01f03e2015c0f981a90c6a40f4037851308d6025c04883eb00b2037407f8ff5094e12947d581a10475037600f81f30359033e00f80970c1e1b3c16a40c3a0ea3d4c36b406f80ae198c06781030186007c0f9843b00de097405f40c38102077a037c01f03e610ec041809700de02fc2778034817f020c0bd82c909fa1ac4788406f80de030c148864b017d033e00f81f300ae198c214405781fe015a05fc44909f9015e00f81f303e2025c02b846b0a26109414c865d017e09ec34a805900a902fe00f8097018e3c4421c82c880af007c0f981f1012e02fc31a80cf0b7e16cc0268695086a1a640528057039e056420b40bf8d0a007c0f981f1207a183c008801901ba0954714827b014a10b40388695015202fa06ec60f0012004481e801f03e202b4033904f1fc1034e00f81f3012e0cd40ac84171bf21f1a067c01f03e2023c1908634810f12c425984a1003e07cc04b808703ce1a84896856f02120ac40f140878a4212c4291801f03e607c40d4825d051218d481d80dc806b2d6c11b827f161d007e0698595006a070400f83530d3a033c082813e803f0d4c00f8087038237ec7b383d50c8e031c1ac83b10bba083c0f58275162607a200fc087027a2c6c07e801e806b00d48798118806b03fc1a98035031e054a067c3bf006902be3cb806f1911005e03881f104f6029434886950d2e038c8058097002e0b44121819b030a02bc04b827b05a2090c11082b90f8e032447c89231926243a064c00d05ca0d1c3a58eaf14620934223897b02dd02be07d8103012e0034198811501a212e4057858d1c421b4c88e40af8d0a02bc0538c23183e310c72b8c1a802f0b3404b8016813309ec05286910d2e038c04b800d024602641668017826204ac00b409983f6040c05280e3201602642a8864504e102662168071016a104404b800d024607ec07d810304f6029434a80e3011e032402a865d03a201640e98ff303860e1c1678098819310b403880a903f609ec05286950d0a1bac333854303863d54008815b017f306c61f8c410c3e04ba038cbf7179a09a45de404d84f6115c64440398072025c032806d00e201341c2867700a9008604b802105a90166047815e8043144c05f867717fe133434d83b704ae148c04b808f08d601640f980cf065e03bc0e881d301fe045408b907d01920634115802106ed0166289867717fe0edc04781330346016430082cf1e1901660d18677099a025c23586db065e045402c40cf83ea065c0ca8139017e023c2918513012e11ac26a80ad061603bc16a81d1099a19dc09d811306ad02fe04b805505a901ee170811b1ab209a4661405580aa0cc402a84cd0cf6027c35080170669015628984cd076e1a1423580550cf6027c350869b1592005c2248159053e109c30984cd00aa19ec34d86a1013e005c03d81f10a260edc564808f1b0e36145a5861d0c2a360c6c48ed3017e1f1c063829502a902fe0478dfb019e0fa4306909d0601015628984cd076e023c0068257017e361c6c28d5500aa184c30e861f1b0634cc0fa8cbd08d21f1c13582d1019a033c6c5819b08fe06ea02ac053017e13343428055048607d40b240bf876e095c05f805300aa090c0fa82d1054902fe05f80f912420c1c48640f9817e299c5118a60817f073405f8947063228aa05fc00d05ca096415d830d131e01fe2818ae680f70154266833500f6027c2cb8d871b0a34cc30f805280f7144c1db8ac900f603ec09985dd0106035a03dc0550a2613341db852509622d445aa8b2b0d421a6c5ff861f138e2d2c07f83330522220416687192015015602a805b8a4a10da02ac3b7017e18d4289846b00b60154564813280ab03ec31a80bf011e0edc32e846b0a26133403f82cb0bae0d0403d80f900aa00341918122817f18d431d8513099a0edc235808f0d36044421284b101fa175c1a086b502721f2406b81dd07a101fe257814c80b7177461040558486144c266846b011e06543e8837f0552175c35a81bf0265005e00b80570d2a038433d85250d0a165405f81f503e201fc375815700b6054402a84b909ea03fc071405581de) (q (ReplayFast.packedGroup 6 0x7d40128077007a0f4c01d808d1b463504378857f0406410a01ec1f50c9e3d6c058828a80770f4c1e0866f0406084c7cb8c28807307d40008cd5170a00d60588bd08027193c07f80a50062004c013c1851c7d004e3278595006203fc052801f087e004c21d8001001a00e401d8027082e00d41428295052e00f41398163163e2f3466380250cde0f4c1f183e1197e103c1cf863108c900f602381490e2e1c3438f803d0ad640d201ecbcd20f2331a01ac22105720b4412180c911f1009e01880ff014a03ec081843b001a01ec33081bd05a21534324864b048600d45bb86d51db203641a48405187a009c207403b8062007c32780ff087e084410984170036305c13f8c1a80730a8c62b403780022e5c1308b92806b00d427e816d16b100ce5fe8b97002f02c4694401380022dfc5be827f1751000600b80130002007c5828b0917be2ff401990bb00763bac5f7804d181a304414d803717a20604872869d045100de2ad85d302f2080c2bf80b71f9a026c83b81b30dce1d041e280eb0bd6051c28483de806700040098bfd179a09dc13a825f182a2ef46fd8bf6802f007c0d8809721760132009c0ff0002004c00b803300763bac02b8c490a8e039416c8073207201aa019c01f02e6000407f8071177a2f3413f8c150066005c00980310c8e19846018bcd003e2f7c1688e51050a0a4c6068bd1028615fc72e8211209100c600f8132802f007c04b835108ee071a009c01f033606540994001800200dc1b04001803e00dc00081fb0096066c01e80970062149401c8013002e0b6201cc19b012e00e4831404b80020a9401e80138c8e03fc6fc8f670026002c0328067209e198c26590e8807b007c01b800103f6025c018803d0336017416c403d8002091a01bc001003e05ca018c001003e05cc000801f012e07ec0cf80310c5a093a018c01f000207ec0cf804f009600c401e83af00d100c600f800103f601643188613009e012c0c4819f044204040188d17192a34646678d0f1a1a15942e88617109e1eac0b087551a061a341b590b1071e11cc21f85a9006d00c608083f1012e007c047800d05ca01bc01889f3146e291c0c882c307ba41ec22189ab12b628fc6e983171bbd00c603c81d500ee174c01840799b26085467140318aca00c46fb406f9b3636746c68ce5042a1ea202cc01f000207ec0cf82ae809f007c00081fb033e025c127863100b213e4037801f1846306c61d8c43183e01dc2b383e1009e1752037c01f000207ec04b819f049e18c405580ff081e39448104059988202ac6cd4001800200ec87290bb009a025c775805900bb0c9c0394059800242ec026809700b208a402e4001a176007c0ca805d000233ec0548c23009603fc62e827904c2346c67f806f082602d4687406f8c8e03fc08e4001a176065402e818102ba0134775800100de34f466a8d410afe174c03e855b024a020461485ed0dce3f3410880871a6501be30981812176000466a8eeb1a7a15fc03b815d001a3504037855b024a18746148d3908163f8c23183d3071e0eac0cc8d36800342ec77580790002184c03780910c3e188c6cd90bb032a017400680a9188203fc2058c851fe609e41308dab22963572048c613039601dc0068da32052188438e8d99015230fc205846304720eac10d400180f2080c0e580772176065402e815d1dd600340488da3015215fc62080b7036a082429c8da900020f4c04c8101081611741c785a50f3a1d0438a872b015d02de390871d0dc61c9c057c14b057608fa000c57f000208fc3f08729057e1e840a34001858a0aec000814681333bac85d800d07a640b431d83ef1b35024603c8203039642ec0ca805d03020574775807d20521c84392871d0dc61b9c393823f0576052c29b8081205501e60e580772176065402e81811dd6007c6738ce90c3e156c2e9807d010217b43d3871d20ee01e41058c1f010f025c00680d08103174c0ec83d307c2384c816838f1b3233940498d3880fb3bac0ec815d030201f469b8d8f19c6156c81482030e421c743d08727028e0b1411f407d83b2174c2b28e2480bb007c6948d03039607ec6b6803b1dd635a430f805d1c661c642a18d650f52080c8348cda80bb35b42ad861f0ba605740c08cdb0afe024c04d838f07a6384c84f405b965e2ef202cc19505b1015e0ca83cc809b007c01fc03f1a8202e45f7401f80b601347b38057003e07cc04b82d5054901360488059009a02440708fab02ee016e00f81f308760244077852501fe029408180be80b3007c0f981f10a4a03bc07f8103013213d405f405781fe016a026c01f012e016402680d50801013602b82ff009a014c172805d089a247c28188d280bb06ac17f805900ba00341728981125a25cc604825105ba1f4a02ec2bb05fe0b9474c82ff00b20aec02b805305ca24ac12884d8809b016400f81f301fe01ec375805d009a09ec2a3826280bb007c0f980ff00ba07c4148809880bb007c0f980590cc6017407f807b85c6322202ec0590cc6007c0f980af01fe029412a81e10cc1016e00f81f303e2026202cc51308d6007c0f980970106414402c805b00aa0cd407780ff01ae02fc040405b80b2007c04b90510106144c23581f1011e0fac02d80ef225e0b2406b80bf002200240dc807d0da201ec2668bff0d420acc168802100ce062c1c1805c80f7) (ReplayFast.packedGroup 6 0xc2698243135201b401e8944804f000c00e80d10b11008e269801d00462e442df86990059008e00184d3048626a40368ba0802303bc24f85230a2a00ec00482c90026008c31782c706c63d7a004c08f002200247e88026808720ec13e8478800300040b540418002039a01ec001048100ee0008396807300040e240378002069a01ac001073500ce00080de80630004028402f80020802016c00104dd00ae000804080530004132402780020aaa012c0011ae9008e00081fe80430004695401f800235da00cc0011ae5000e000809700320be400140198002025c1768932802f0f2c87d401380020722007c0010005003600081da801700046be4007800201d2002c4210732258a000c00506aa0002002c001009a025a000c0ff0002165400681f5001e00145d280b11a81001600780070026002c2ca800d007207d400b871921ca047401080230c8e02c400f812919f6319c1b88d3719aa348c03b8e0106b6011c05e8004802f00e40fa801f02ba065c00c8021004a02c467d837119aa005c70040218002007c5c48b7d171e2e142158203005a19ba00cc197026e00e42bb81f50002007c00c8b8916fa2e3c5c28ba30ba6080c016855b0c3e19bc04983d30089006609b80390aee2ed40cb815d1d4a07d4000801f004a02c45958cfb1a7a335403b857f1c6a04946a18c29002e023405983d31a720ddc1bd84ed01f60e9c01084fd013e3dc200bc01f19f61bc437686e30e3a00f402781b704a23a84691400f800e165400681f50016000400f8b6317be30445f78bd10ba6059c0078197053630342ad857f0056024c04d8e3d180d003e2ca800d03ea2fbc0008b63000e2f440b38c110026002c01c87191c8e301c0158c0c800f004c0058595001a00e40bf8006801b002c0098001003e00c40068d1b1752332460a80a51b56009c675817d02c61184622801b082d0036018800b001a038c805800f002e00646464017801e00c4006900b01c6002c00b8019830a0a7c34b82d8802f33641348c56801f1654018800d00e2051400b80190f8e006c07a8029001e08cc42340298002029c5bf40198002007c00c8c9516fe331c6568211008e0b6c143874e8033003c2308846802f0034005800102ba391c090400f803e0f9a006c0fb0b2a002c000801f1d423d9c1498297001a32545e68b7f163e331c65e8c8d004a003c10885750cde0f8c65f400d80163d9c14b82931d4203ec2ca8001003e00345c48af716c62e945ce8b85001e00bc1088575085619ba006c01f00163d9c14983ad1bf202ec14b82851d4203ec2ca8031001a333c5908ce917a2159c007856f0aea339c671817507c603b2007c6471e1e3a840478e1b0cce1a5402a819d001e1622006c0290b2a007c0238163001a345c6088d8700ee08440a487170e3e14fc36f400d82c6011c01485950016159c4088e550e2214f42bf86e51ca2007c68980771819002e2ca80330002007c00680350062002c62e8b7d18a632145de81710ace1ba407680b3014e0f4c8108c171a9a006c643821718f9002e01a8033000209d45e68b7f03ca00cc01a800104ea2dfc5e6827b191237e40058019018e3d9c0188013011e00341728017003632f408183610166408401b82a71f2e07e406d840b080e12ec86d84e701161a941bc8a5e806f069404e40178036005a01ac03303ea00d40098033006e00e4321857303ea386c22b8f671bf21a4c2899003018a060c15a8001001a0344056403983ea000401c403783ea000401b8039975235140588c14806f00dc8a590c122563d9a01bc1f5006b06bc01a80b1000200dc5be403598ce09846914033802600046b88595006a07d4019403597fa35b40008b97003e340c006827b196e3d9c6fc85670032002c01880b3014e4084616801b1ac6005c08580ed0dd20f4c10b8d4d1add005e0d48189030d004e2ca80130002005c5cb827901fe2df200bc01301fe016c63581f5006a09e400b40358162319a009c595002607d432780ff007200d4149803a806b00e407f8595002607d43278001003e00d45c48b7d16c62e145d28057005a19bc1e9842b090e3d6a01ac03901fe165400981f50c9e007c01a815d0e32012c0b38cfb17de35041b8805704cd00d601c810301fe1654009864f003e00d40a0819700164014021804b00b2028c0f682911b92030c5018a07141e0c1c6844059808e00e414280fb020603fc2ca801303ea193c02b81490e2e1c6c38f875300b22c1c0728bbd1822301c14a82911b92030c12d85630ba60d6c71b8c03040a18f489f83d31cfa304a02cc077016241dc6a040578422080c02f82911a65012e00f8ccf19d2315c5e8806319c500d60fa804b006a3352025c2850c9e012c02b829101ca02c402f404b803e012a02bc047007a1c5c3c1871f009e080c0588c11181a0a6c2b185d302d219542f5404f97de35046998077042241da01ec0470292053c1018d3c807303fc2ca801303ea193c00082d102ba04dc0cb817f004200e401dc0e500be02c40008b7d04da2e4a01cc0ff007203ec08181f50002007c27a825504ae18f4325803d17122e3c5be8b63174a080c016803b0cde3d6c215403d83ea007c01e804b99f602c45ef403d8072011c09381f5007a30446068bef0536158c2e9857f040630cc7e6879b0caa195c446403d81fe00e402380fb0206))) (q (q (ReplayFast.packedGroup 5 0x46222802080030e0400040038006248a000c925004e00440008955000a004c00a8953051a2442009c001002200144aa8013023e253c7ef8a40802b009c181895505d60044009832d0031004e45980130003000402940138026253c00880050112009c00a82f715a50056009894f002202240028a828027004400e82530a4e273a000c001002300444ab4001804e25541fc8955004e000400a8013003a083200ac015003a254a00ac955129e009c47d82f50029004e4aa88fb129e111c013897b0f221d346478924802323ec0138013003e0042009c0270026047c459810d01e6009a009c027129e03cc009401f80c2014a009c31107da19a4117848d09ae3dca008c94f12aa0bd475b88fa801b08b410c400180060034091800d129e0004096895680030034000891100220bac007401185ea195416986a51cde2a02000c00305820a1434282d50001003608f88b28013000c4a240078006145401a4005800e004c0028677001216fc34d808f0022003401786010cb6027c7b385ff0d42001c7aa81c31fa200a40ca80ac801b001c0064011801216fc0038634801b0c1401f40098006001c0478005001a0b4400886350006001433b808f001a0b44008869b000e17fc004804080231a542d9832906550036003800d011e00147b182bd0aa219dc34f8007001300e40184007800e00140478325007644dc33b869b0a46038419682d3225e0d0c09a828109e60304317857501420ee2003c003000a19dc04783250d420b441218245001d0016002801d1302000c00e8023000a133400386590a0e24b40fc90110d79001e00e8972800b000c251801d000a3fe430184f70b12034420e4005800a3b8c17f8f5f0bde00ec169802309a61334003800905e60042004c4cd09a6008c01d800505a63d7c2f78ee305fe001c25d8033001213fc74c8f73057623d411180108013259c04a8900800f00ac012803d12b5001601d802309a6133400e86a5000e00ac22e801f08461bfc0024007800613ec35284eb0046133425d849f0a4600441798009007e0924021803706f2193c0c98006806f2a6401b8a508087008c266801105e6148c24f84eb09f6002401f82210d4a1bfc83d82b9057608d448f400980120212015c2f505ce00ac54c403d929a14644b3403b803a00b600181228057000c08382f505ce010c54540259d320ae415d836d0ede0092011c003004607bc0074027800624da011c0270046145401d40238006023c013821f09a600740878022804f023c18f84d309460074016803d0c5e16247af802b004e0a72016c08f063e00b401ec4d3003a18d45c8804106ce42240418012805b) (ReplayFast.packedGroup 3 0x4a000c01500060bd400b8927047a003449a800b0d4e0ffc4949133078e112c2f78419082a006c0088000802f000c11e893500161682006c93507ca002e00183130029001e00182f5125a0034281890d11a6001c7c48934800f000c17a8013000e002a00ac11f115d004e0018931058a0054009892c802b0bd403f40139262000c08f8598800f1784493800305ea1a0400e892d0a06234c57382ff05720b0c4648de9000e007449685231002032c23d892b08d6033418b802d002637247a3400d801a0bd4499400d925a003402982bb15ce140c499400d9266003449880051d0624d2006c92d001a23da009c515002d)) (q (ReplayFast.packedGroup 1 0xf6449a400b800e24b44998fc90f221d3400182f5058a14741a340078002014c0018527023e007c12988af126a249c00e8048800324cc0038001003a) (ReplayFast.packedGroup 0 0x400780e905de0022000c003000e24b40008053001624c4002893301d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22536 : (runProg 6 (evenMask 217) (s22536,get4 s22536 0) p22536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h26 h64 h70 h76 h78 h80 h87 h90 h93 h118 h126 h128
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
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s22536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4078 u12 12) u76 76) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1147 u70 70) u118 118),(R Z5366 u93 93),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z2021,(R (R (R Z7008 u64 64) u70 70) u128 128),Z2021,Z2021⟩,Z2818⟩,⟨⟨(R u65 Z237 65),Z4648,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1330 26),(R Z5720 u93 93),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2202,(R (R Z7286 u64 64) u128 128),Z2202,Z2202⟩,(R u107 Z3044 107)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R (R Z4973 u12 12) u76 76) u87 87),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1573,(R Z6068 u70 70),Z1573,Z1573⟩,⟨(R u45 Z2331 45),(R Z7593 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3462⟩,⟨⟨Z1018,(R (R (R Z5049 u12 12) u76 76) u126 126),Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z6795,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1201,(R (R Z5521 u87 87) u93 93),Z1201,Z1201⟩,⟨Z2050,Z7101,Z2050,Z2050⟩,Z2856⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4724 u126 126),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1395,(R (R Z5748 u93 93) u126 126),Z1395,Z1395⟩,⟨(R u107 Z2227 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5001 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1589,(R (R Z6400 u64 64) u128 128),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7641,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3521⟩,⟨⟨Z1037,Z5207,Z1037,Z1037⟩,⟨Z1869,(R (R Z6873 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2649,(R Z7844 u118 118),Z2649,Z2649⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4378 u87 87) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1238,(R Z5556 u87 87),Z1238,Z1238⟩,⟨Z2066,(R (R (R Z7169 u64 64) u118 118) u128 128),Z2066,Z2066⟩,Z2916⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4935 u12 12) u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1420,(R Z5786 u126 126),Z1420,Z1420⟩,⟨(R u43 Z2245 43),(R (R Z7478 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3183⟩,⟨⟨(R Z933 u90 90),(R (R Z5017 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6599 u64 64) u128 128),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R (R Z7684 u64 64) u118 118) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩,⟨⟨(R Z1093 u93 93),(R Z5258 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1890,(R Z6934 u70 70),Z1890,Z1890⟩,Z2673,Z3840⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4550 u93 93),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1310 26),(R Z5653 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2099 u72 72),Z7228,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R (R Z2994 u90 90) u126 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z4954 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,Z5843,Z1489,Z1489⟩,⟨(R u45 Z2310 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3321⟩,⟨⟨Z991,(R (R Z5033 u12 12) u76 76),Z991,Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6722 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z7740 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨Z1109,Z5291,Z1109,Z1109⟩,⟨Z1959,(R Z6971 u70 70),Z1959,Z1959⟩,Z2748,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4084 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1152,Z5377,Z1152,Z1152⟩,⟨Z2029,(R (R Z7023 u70 70) u118 118),Z2029,Z2029⟩,(R Z2835 u87 87)⟩,⟨⟨(R u8 Z260 8),Z4680,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1381,(R Z5728 u93 93),Z1381,Z1381⟩,⟨(R u43 Z2210 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z724,(R (R (R (R Z4977 u12 12) u76 76) u87 87) u126 126),Z724,Z724⟩,⟨Z1577,(R (R (R Z6099 u64 64) u70 70) u128 128),Z1577,Z1577⟩,⟨(R u45 Z2337 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨Z1022,(R (R Z5053 u12 12) u76 76),Z1022,Z1022⟩,⟨(R u107 Z1828 107),(R (R Z6817 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1206,(R Z5531 u87 87),Z1206,Z1206⟩,⟨Z2054,(R (R Z7117 u64 64) u128 128),Z2054,Z2054⟩,(R Z2866 u64 64)⟩,⟨⟨(R u8 Z356 8),(R (R Z4922 u12 12) u76 76),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1403,Z5754,Z1403,Z1403⟩,⟨(R u107 Z2232 107),(R Z7440 u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5005 u12 12) u76 76) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1605,(R (R Z6490 u64 64) u128 128),Z1605,Z1605⟩,⟨(R Z2456 u64 64),(R (R Z7651 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3547⟩,⟨⟨Z1041,(R Z5226 u87 87),Z1041,Z1041⟩,⟨Z1875,(R (R Z6883 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2659,(R (R (R Z7850 u64 64) u118 118) u128 128),Z2659,Z2659⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4416 u87 87) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5562 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2076,Z7191,Z2076,Z2076⟩,(R u113 Z2934 113)⟩,⟨⟨Z455,(R (R (R Z4941 u12 12) u76 76) u93 93),Z455,Z455⟩,⟨Z1444,Z5792,Z1444,Z1444⟩,⟨(R u107 Z2269 107),(R (R Z7488 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z957,(R (R Z5021 u12 12) u76 76),Z957,Z957⟩,⟨Z1652,(R (R Z6626 u64 64) u128 128),Z1652,Z1652⟩,⟨(R u113 Z2509 113),Z7689,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3617⟩,⟨⟨Z1097,(R Z5265 u93 93),Z1097,Z1097⟩,⟨(R u109 Z1924 109),(R (R Z6942 u70 70) u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2677,Z3860⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4576,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1315 26),(R Z5685 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7238,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R (R Z2998 u90 90) u126 126)⟩,⟨⟨(R u45 Z634 45),(R (R Z4958 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1521,Z5851,Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R (R (R Z7563 u64 64) u118 118) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨Z996,(R (R Z5037 u12 12) u76 76),Z996,Z996⟩,⟨Z1755,Z6734,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3683⟩,⟨⟨Z1113,Z5304,Z1113,Z1113⟩,⟨Z1970,(R Z6977 u70 70),Z1970,Z1970⟩,Z2755,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4096 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1159,Z5408,Z1159,Z1159⟩,⟨Z2038,(R (R (R (R Z7033 u64 64) u70 70) u118 118) u128 128),Z2038,Z2038⟩,(R Z2839 u87 87)⟩,⟨⟨(R u8 Z308 8),Z4692,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1387,(R Z5734 u93 93),Z1387,Z1387⟩,⟨(R u43 Z2216 43),Z7414,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3082⟩,⟨⟨(R Z749 u16 16),(R (R Z4993 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1581,Z6302,Z1581,Z1581⟩,⟨(R u109 Z2360 109),(R Z7623 u118 118),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨Z1027,(R Z5194 u87 87),Z1027,Z1027⟩,⟨Z1847,Z6834,Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R (R (R Z7829 u64 64) u118 118) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1211 8),(R (R Z5538 u87 87) u93 93),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2058 8),(R (R Z7151 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2885⟩,⟨⟨(R u8 Z365 8),(R (R Z4927 u12 12) u76 76),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1409,Z5767,Z1409,Z1409⟩,⟨(R u107 Z2236 107),Z7445,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5009 u12 12) u76 76) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z6530 u64 64) u128 128),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7664,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3572⟩,⟨⟨Z1046,(R Z5234 u87 87),Z1046,Z1046⟩,⟨Z1880,(R Z6904 u70 70),Z1880,Z1880⟩,Z2664,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4508 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),(R (R Z5575 u87 87) u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2081,Z7200,Z2081,Z2081⟩,Z2947⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4945 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5810,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u107 Z2274 107),Z7504,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3250⟩,⟨⟨Z970,(R (R Z5025 u12 12) u76 76),Z970,Z970⟩,⟨Z1662,(R (R Z6688 u64 64) u128 128),Z1662,Z1662⟩,⟨(R u113 Z2515 113),Z7697,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3632⟩,⟨⟨Z1101,Z5273,Z1101,Z1101⟩,⟨Z1939,(R (R (R Z6958 u64 64) u70 70) u128 128),Z1939,Z1939⟩,(R u49 Z2682 49),Z3868⟩⟩,⟨⟨⟨Z194,Z4604,Z194,Z194⟩,⟨(R u26 Z1319 26),Z5706,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7247 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4964 u12 12) u76 76) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1528,Z5863,Z1528,Z1528⟩,⟨(R u109 Z2322 109),Z7569,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3375⟩,⟨⟨Z1003,(R (R Z5041 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1774,Z6739,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R Z7768 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3707⟩,⟨⟨Z1123,(R (R Z5329 u87 87) u93 93),Z1123,Z1123⟩,⟨(R (R Z1992 u70 70) u118 118),(R Z6982 u70 70),(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,Z2795,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4106 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,Z5416,Z1164,Z1164⟩,⟨Z2046,Z7073,Z2046,Z2046⟩,Z2844⟩,⟨⟨Z341,(R Z4704 u126 126),Z341,Z341⟩,⟨Z1391,(R (R Z5741 u93 93) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z7424,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3098⟩,⟨⟨Z764,(R (R Z4997 u12 12) u76 76),Z764,Z764⟩,⟨Z1585,(R Z6334 u118 118),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7631 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3501⟩,⟨⟨Z1031,Z5201,Z1031,Z1031⟩,⟨Z1859,Z6851,Z1859,Z1859⟩,⟨Z2633,(R (R Z7836 u64 64) u128 128),Z2633,Z2633⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1219,(R Z5544 u87 87),Z1219,Z1219⟩,⟨(R u8 Z2062 8),Z7160,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R Z2891 u128 128)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4931 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1413,Z5779,Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R Z7457 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z922,(R (R Z5013 u12 12) u76 76),Z922,Z922⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z6568 u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2491 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3579⟩,⟨⟨Z1078,Z5253,Z1078,Z1078⟩,⟨Z1886,(R (R Z6913 u70 70) u118 118),Z1886,Z1886⟩,Z2669,Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4534 u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1304 u90 90),(R Z5580 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2089,Z7215,Z2089,Z2089⟩,(R u26 Z2965 26)⟩,⟨⟨(R u43 Z531 43),(R (R Z4949 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5828,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u45 Z2301 45),(R (R Z7521 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z985 u87 87),(R (R Z5029 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1673 u128 128),(R (R Z6710 u64 64) u128 128),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2521 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3641⟩,⟨⟨Z1105,Z5280,Z1105,Z1105⟩,⟨Z1950,(R Z6962 u70 70),Z1950,Z1950⟩,(R u113 Z2719 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1323 26),(R Z5712 u93 93),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2177,(R (R Z7256 u64 64) u128 128),Z2177,Z2177⟩,(R u107 Z3033 107)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z4969 u12 12) u76 76) u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u26 Z1537 26),(R Z6036 u70 70),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2326 109),Z7576,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3395⟩,⟨⟨Z1007,(R (R (R Z5045 u12 12) u76 76) u126 126),Z1007,Z1007⟩,⟨Z1781,(R (R Z6747 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3713⟩,⟨⟨(R Z1143 u118 118),Z5358,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1996,(R (R Z6997 u70 70) u118 118),Z1996,Z1996⟩,Z2808,(R (R (R Z4068 u12 12) u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4079 u12 12) u76 76) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,(R Z5367 u93 93),Z1149,Z1149⟩,⟨Z2022,(R (R (R Z7015 u64 64) u70 70) u128 128),Z2022,Z2022⟩,Z2821⟩,⟨⟨(R u65 Z239 65),(R Z4666 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1333 26),(R Z5722 u93 93),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2203,(R Z7288 u118 118),Z2203,Z2203⟩,(R u107 Z3045 107)⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z4974 u12 12) u76 76) u87 87),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1574,(R (R Z6088 u70 70) u118 118),Z1574,Z1574⟩,⟨(R u45 Z2332 45),(R (R Z7596 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3463⟩,⟨⟨Z1019,(R (R Z5050 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u107 Z1818 107),Z6797,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R (R Z4116 u12 12) u76 76) u126 126),Z35,Z35⟩,⟨Z1203,(R Z5522 u87 87),Z1203,Z1203⟩,⟨Z2051,(R (R Z7106 u64 64) u128 128),Z2051,Z2051⟩,Z2859⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4728,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1398,(R Z5749 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2228 107),Z7434,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z5002 u12 12) u76 76) u93 93),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1590,(R (R Z6446 u64 64) u128 128),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7642 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3524⟩,⟨⟨Z1038,(R Z5223 u87 87),Z1038,Z1038⟩,⟨Z1870,(R (R Z6877 u64 64) u128 128),Z1870,Z1870⟩,⟨Z2650,(R (R (R Z7845 u64 64) u118 118) u128 128),Z2650,Z2650⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4384 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1240,(R Z5558 u87 87),Z1240,Z1240⟩,⟨(R u8 Z2067 8),(R (R Z7171 u64 64) u128 128),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z4936 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1424 26),(R Z5788 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2247 43),(R (R Z7482 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z934 u90 90),(R (R Z5018 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5260 u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),(R Z6935 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2674,Z3854⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4556,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u26 Z1311 26),(R Z5658 u93 93),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2100 u72 72),(R Z7234 u118 118),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R (R Z2995 u90 90) u126 126)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4955 u12 12) u76 76) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,Z5844,Z1490,Z1490⟩,⟨(R u45 Z2311 45),(R (R Z7551 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3322⟩,⟨⟨Z992,(R (R (R Z5034 u12 12) u76 76) u126 126),Z992,Z992⟩,⟨Z1731,(R (R (R Z6730 u64 64) u70 70) u128 128),Z1731,Z1731⟩,⟨(R u49 Z2527 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3675⟩,⟨⟨Z1110,(R Z5296 u126 126),Z1110,Z1110⟩,⟨Z1962,(R Z6972 u70 70),Z1962,Z1962⟩,Z2749,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4088 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1153,Z5381,Z1153,Z1153⟩,⟨Z2032,(R (R (R Z7026 u64 64) u70 70) u128 128),Z2032,Z2032⟩,(R Z2836 u87 87)⟩,⟨⟨(R u8 Z263 8),Z4684,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1382,(R (R Z5730 u93 93) u126 126),Z1382,Z1382⟩,⟨(R u43 Z2212 43),Z7398,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4978 u12 12) u76 76) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,(R (R Z6165 u64 64) u128 128),Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R Z7614 u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨Z1023,(R (R (R Z5054 u12 12) u76 76) u126 126),Z1023,Z1023⟩,⟨(R u107 Z1830 107),Z6820,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2612 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4210 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1207 8),(R (R Z5532 u87 87) u93 93),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2055,(R (R Z7127 u64 64) u128 128),Z2055,Z2055⟩,Z2872⟩,⟨⟨(R u8 Z357 8),(R (R (R Z4923 u12 12) u76 76) u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1404,Z5756,Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z7442,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5006 u12 12) u76 76) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1608,(R (R Z6492 u64 64) u128 128),Z1608,Z1608⟩,⟨(R Z2457 u16 16),Z7654,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3551⟩,⟨⟨Z1042,(R Z5227 u87 87),Z1042,Z1042⟩,⟨Z1876,(R Z6892 u70 70),Z1876,Z1876⟩,⟨Z2661,(R (R (R Z7851 u64 64) u118 118) u128 128),Z2661,Z2661⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4470 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5567 u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2077,Z7192,Z2077,Z2077⟩,(R u113 Z2937 113)⟩,⟨⟨Z459,(R (R Z4942 u12 12) u76 76),Z459,Z459⟩,⟨Z1446,Z5795,Z1446,Z1446⟩,⟨(R u107 Z2270 107),Z7490,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z958,(R (R Z5022 u12 12) u76 76),Z958,Z958⟩,⟨Z1656,(R (R Z6628 u64 64) u128 128),Z1656,Z1656⟩,⟨(R u113 Z2511 113),(R Z7693 u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3618⟩,⟨⟨Z1098,(R Z5267 u93 93),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R Z6944 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2678,Z3861⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4580,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u26 Z1316 26),(R Z5696 u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7240,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u45 Z638 45),(R (R Z4960 u12 12) u76 76),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1523,Z5856,Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨Z998,(R (R Z5038 u12 12) u76 76),Z998,Z998⟩,⟨Z1756,Z6735,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z7764 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3684⟩,⟨⟨Z1114,(R Z5305 u126 126),Z1114,Z1114⟩,⟨Z1980,(R (R Z6978 u70 70) u118 118),Z1980,Z1980⟩,Z2756,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4100 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1160,Z5409,Z1160,Z1160⟩,⟨Z2041,(R (R (R Z7035 u64 64) u70 70) u128 128),Z2041,Z2041⟩,Z2840⟩,⟨⟨(R u8 Z309 8),Z4696,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1388,(R Z5735 u93 93),Z1388,Z1388⟩,⟨(R u43 Z2218 43),(R Z7419 u118 118),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3092⟩,⟨⟨(R u80 Z755 80),(R (R Z4994 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1582,Z6304,Z1582,Z1582⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7626 u64 64) u128 128),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3496⟩,⟨⟨Z1028,(R Z5197 u93 93),Z1028,Z1028⟩,⟨Z1849,(R (R Z6838 u64 64) u128 128),Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4242,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1215 8),(R (R (R Z5540 u87 87) u93 93) u126 126),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2059 8),Z7152,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R u8 Z366 8),(R (R Z4928 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,Z5769,Z1410,Z1410⟩,⟨(R u107 Z2237 107),(R Z7449 u118 118),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5010 u12 12) u76 76) u93 93) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1621 u93 93),(R (R Z6532 u64 64) u128 128),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u80 Z2479 80),(R (R Z7666 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3574⟩,⟨⟨Z1064,(R Z5247 u93 93),Z1064,Z1064⟩,⟨Z1882,(R Z6905 u70 70),Z1882,Z1882⟩,Z2665,Z3821⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4520 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1258 26),(R Z5577 u87 87),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2083,(R (R Z7201 u64 64) u128 128),Z2083,Z2083⟩,Z2958⟩,⟨⟨Z512,(R (R Z4946 u12 12) u76 76),Z512,Z512⟩,⟨(R Z1461 u90 90),(R Z5814 u126 126),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2276 107),(R Z7508 u118 118),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3252⟩,⟨⟨Z971,(R (R Z5026 u12 12) u76 76),Z971,Z971⟩,⟨(R u80 Z1663 80),(R (R (R Z6698 u64 64) u118 118) u128 128),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2516 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3633⟩,⟨⟨Z1102,(R Z5275 u126 126),Z1102,Z1102⟩,⟨Z1943,(R Z6959 u70 70),Z1943,Z1943⟩,(R u49 Z2688 49),Z3873⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4612,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1320 26),(R Z5707 u126 126),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2155,Z7249,Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4965 u12 12) u76 76),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1530 26),(R Z5864 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2323 109),Z7570,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3378⟩,⟨⟨Z1004,(R (R Z5042 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1778,Z6742,Z1778,Z1778⟩,⟨(R u113 Z2552 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3708⟩,⟨⟨Z1126,(R Z5332 u87 87),Z1126,Z1126⟩,⟨(R (R Z1993 u70 70) u118 118),(R (R Z6988 u70 70) u118 118),(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,Z2796,(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4108 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1165,(R Z5423 u87 87),Z1165,Z1165⟩,⟨Z2047,(R (R Z7081 u64 64) u128 128),Z2047,Z2047⟩,Z2847⟩,⟨⟨Z344,Z4712,Z344,Z344⟩,⟨Z1392,(R Z5743 u93 93),Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z7425,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z776,(R (R Z4998 u12 12) u76 76),Z776,Z776⟩,⟨Z1586,(R Z6336 u118 118),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7632 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3506⟩,⟨⟨Z1032,Z5203,Z1032,Z1032⟩,⟨Z1862,(R (R Z6855 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2639,(R (R (R Z7839 u64 64) u118 118) u128 128),Z2639,Z2639⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4356,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1220 8),(R Z5546 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2063,(R (R Z7162 u64 64) u128 128),Z2063,Z2063⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨Z406,(R (R Z4932 u12 12) u76 76),Z406,Z406⟩,⟨(R u26 Z1414 26),(R Z5781 u126 126),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2242,(R (R Z7460 u64 64) u128 128),Z2242,Z2242⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z930 u90 90),(R (R Z5014 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,(R Z6588 u118 118),Z1625,Z1625⟩,⟨(R u49 Z2495 49),(R Z7678 u118 118),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3589⟩,⟨⟨(R (R Z1089 u87 87) u93 93),Z5255,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1887,(R Z6915 u70 70),Z1887,Z1887⟩,Z2670,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4536 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z5582 u87 87) u126 126),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2092,(R Z7223 u118 118),Z2092,Z2092⟩,Z2975⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4950 u12 12) u76 76) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5830 u126 126),Z1477,Z1477⟩,⟨(R u45 Z2307 45),(R (R Z7530 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z988 u87 87),(R (R Z5030 u12 12) u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6712 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7728 u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3654⟩,⟨⟨Z1106,Z5282,Z1106,Z1106⟩,⟨Z1953,(R (R Z6967 u70 70) u118 118),Z1953,Z1953⟩,(R u113 Z2720 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4636,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1324 26),(R Z5713 u93 93),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2178,(R (R Z7264 u64 64) u128 128),Z2178,Z2178⟩,(R u107 Z3035 107)⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z4970 u12 12) u76 76) u87 87),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u78 Z1559 78),(R Z6042 u70 70),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2327 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3399⟩,⟨⟨Z1009,(R (R Z5046 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1782,Z6750,Z1782,Z1782⟩,⟨Z2575,(R Z7792 u118 118),Z2575,Z2575⟩,Z3719⟩,⟨⟨(R (R Z1144 u70 70) u118 118),(R Z5363 u93 93),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z2017,(R Z6999 u70 70),Z2017,Z2017⟩,Z2810,(R (R Z4074 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4080 u12 12) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1150,(R Z5368 u93 93),Z1150,Z1150⟩,⟨Z2025,(R (R Z7018 u70 70) u118 118),Z2025,Z2025⟩,Z2827⟩,⟨⟨(R Z244 u70 70),(R Z4668 u126 126),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1360,(R (R Z5723 u93 93) u126 126),Z1360,Z1360⟩,⟨Z2204,(R (R (R Z7289 u64 64) u118 118) u128 128),Z2204,Z2204⟩,Z3052⟩,⟨⟨(R u78 Z716 78),(R (R (R Z4975 u12 12) u76 76) u87 87),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1575,(R (R (R Z6097 u64 64) u70 70) u128 128),Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z7601 u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3464⟩,⟨⟨Z1020,(R (R Z5051 u12 12) u76 76),Z1020,Z1020⟩,⟨(R u107 Z1819 107),(R (R Z6805 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4118 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u8 Z1204 8),(R Z5527 u87 87),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2052,Z7109,Z2052,Z2052⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4732 u126 126),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1399,(R (R Z5752 u93 93) u126 126),Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z7435,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5003 u12 12) u76 76) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z6452,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7648 u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3525⟩,⟨⟨Z1039,(R (R Z5224 u87 87) u93 93),Z1039,Z1039⟩,⟨Z1873,(R (R (R Z6880 u64 64) u118 118) u128 128),Z1873,Z1873⟩,⟨Z2651,(R (R Z7847 u64 64) u128 128),Z2651,Z2651⟩,Z3800⟩⟩,⟨⟨⟨Z88,(R Z4408 u87 87),Z88,Z88⟩,⟨Z1242,(R Z5559 u87 87),Z1242,Z1242⟩,⟨(R u8 Z2068 8),(R (R Z7172 u64 64) u128 128),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4938 u12 12) u76 76) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1426 26),Z5789,(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2248 43),(R Z7484 u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3211⟩,⟨⟨Z936,(R (R (R Z5019 u12 12) u76 76) u126 126),Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z6624,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩,⟨⟨Z1095,(R Z5263 u93 93),Z1095,Z1095⟩,⟨(R u45 Z1899 45),(R Z6936 u70 70),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2675,Z3858⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4560,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u26 Z1312 26),(R Z5662 u93 93),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2101 u72 72),Z7236,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2996 u90 90)⟩,⟨⟨(R Z559 u76 76),(R (R Z4956 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1519,Z5846,Z1519,Z1519⟩,⟨(R u45 Z2312 45),(R (R Z7556 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3325⟩,⟨⟨Z993,(R (R Z5035 u12 12) u76 76),Z993,Z993⟩,⟨Z1742,Z6731,Z1742,Z1742⟩,⟨(R u49 Z2528 49),(R (R Z7753 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3680⟩,⟨⟨Z1111,Z5298,Z1111,Z1111⟩,⟨Z1965,(R Z6973 u70 70),Z1965,Z1965⟩,Z2750,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4090 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,Z5392,Z1154,Z1154⟩,⟨Z2034,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2034,Z2034⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z272 u14 14),(R Z4687 u126 126),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1383,(R Z5731 u93 93),Z1383,Z1383⟩,⟨(R u43 Z2213 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4991 u12 12) u76 76) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,(R (R Z6230 u64 64) u128 128),Z1579,Z1579⟩,⟨(R u109 Z2357 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨Z1025,(R (R Z5055 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1833,(R Z6825 u118 118),Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4230,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u8 Z1209 8),(R (R Z5534 u87 87) u93 93),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2056 8),(R (R Z7136 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2873⟩,⟨⟨(R u8 Z359 8),(R (R Z4925 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1407,(R Z5759 u126 126),Z1407,Z1407⟩,⟨(R u107 Z2234 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5007 u12 12) u76 76) u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1617,Z6504,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7656 u118 118),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3564⟩,⟨⟨Z1044,(R Z5230 u87 87),Z1044,Z1044⟩,⟨Z1877,(R (R (R Z6900 u64 64) u70 70) u128 128),Z1877,Z1877⟩,Z2662,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4494,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5569 u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2078,Z7194,Z2078,Z2078⟩,Z2942⟩,⟨⟨(R u78 Z492 78),(R (R Z4943 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1448,(R Z5800 u126 126),Z1448,Z1448⟩,⟨(R u107 Z2271 107),(R Z7497 u118 118),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z959,(R (R Z5023 u12 12) u76 76),Z959,Z959⟩,⟨(R u80 Z1657 80),(R (R Z6650 u64 64) u128 128),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2512 113),Z7695,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨Z1099,Z5269,Z1099,Z1099⟩,⟨(R u109 Z1930 109),(R (R (R Z6945 u64 64) u70 70) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2679,Z3863⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z4584 u126 126),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u26 Z1317 26),(R Z5700 u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7244 u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z639 u14 14),(R (R Z4961 u12 12) u76 76),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u26 Z1524 26),(R Z5858 u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2319 109),Z7567,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3372⟩,⟨⟨Z999,(R (R Z5039 u12 12) u76 76),Z999,Z999⟩,⟨Z1768,Z6736,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R (R Z7765 u64 64) u118 118) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3686⟩,⟨⟨Z1115,Z5306,Z1115,Z1115⟩,⟨(R Z1990 u118 118),(R Z6980 u70 70),(R Z1990 u118 118),(R Z1990 u118 118)⟩,Z2757,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4102 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1161,(R Z5410 u126 126),Z1161,Z1161⟩,⟨Z2043,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2043,Z2043⟩,Z2841⟩,⟨⟨(R u8 Z310 8),Z4700,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1389,(R (R Z5736 u93 93) u126 126),Z1389,Z1389⟩,⟨(R u43 Z2221 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3093⟩,⟨⟨(R u80 Z756 80),(R (R Z4995 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1583,Z6316,Z1583,Z1583⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7628 u118 118),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3498⟩,⟨⟨Z1029,Z5198,Z1029,Z1029⟩,⟨Z1853,Z6839,Z1853,Z1853⟩,⟨Z2626,(R (R Z7832 u64 64) u128 128),Z2626,Z2626⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4246 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1217 8),(R (R Z5541 u87 87) u93 93),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2060,Z7155,Z2060,Z2060⟩,(R (R Z2888 u118 118) u128 128)⟩,⟨⟨(R u8 Z369 8),(R (R Z4929 u12 12) u76 76),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1411,Z5776,Z1411,Z1411⟩,⟨(R u107 Z2238 107),Z7451,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨Z906,(R (R (R Z5011 u12 12) u76 76) u93 93),Z906,Z906⟩,⟨(R (R Z1622 u87 87) u93 93),Z6540,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2482 u128 128),(R Z7669 u118 118),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3575⟩,⟨⟨Z1065,Z5248,Z1065,Z1065⟩,⟨Z1884,(R Z6906 u70 70),Z1884,Z1884⟩,Z2667,Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4524 u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5578 u87 87),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2086,Z7210,Z2086,Z2086⟩,(R u26 Z2959 26)⟩,⟨⟨(R u43 Z525 43),(R (R Z4947 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5818,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2299 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5027 u12 12) u76 76) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u80 Z1665 80),(R (R (R Z6700 u64 64) u118 118) u128 128),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2517 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩,⟨⟨Z1103,Z5276,Z1103,Z1103⟩,⟨Z1946,(R Z6960 u70 70),Z1946,Z1946⟩,(R u49 Z2694 49),Z3874⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4616 u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1321 26),(R Z5708 u93 93),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2175,(R Z7253 u118 118),Z2175,Z2175⟩,(R u107 Z3028 107)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4967 u12 12) u76 76) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1532 26),(R Z5866 u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2324 109),Z7571,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3380⟩,⟨⟨Z1005,(R (R Z5043 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1779,Z6743,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3710⟩,⟨⟨Z1132,(R Z5335 u87 87),Z1132,Z1132⟩,⟨(R (R Z1994 u70 70) u118 118),(R Z6990 u70 70),(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,Z2797,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4110 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1166,Z5473,Z1166,Z1166⟩,⟨Z2048,Z7089,Z2048,Z2048⟩,Z2852⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4716 u126 126),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1393,(R (R Z5745 u93 93) u126 126),Z1393,Z1393⟩,⟨(R u43 Z2225 43),(R Z7430 u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4999 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1587,(R (R Z6346 u64 64) u128 128),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7633,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3517⟩,⟨⟨Z1033,Z5205,Z1033,Z1033⟩,⟨Z1864,(R (R Z6862 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2645,(R (R Z7841 u64 64) u128 128),Z2645,Z2645⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4364 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u8 Z1221 8),(R Z5550 u87 87),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2064 8),Z7164,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2893⟩,⟨⟨(R u1 Z414 1),(R (R Z4933 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1415 26),Z5782,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2243 43),(R (R Z7467 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z931 u90 90),(R (R Z5015 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1626,(R (R Z6597 u64 64) u128 128),Z1626,Z1626⟩,⟨(R u49 Z2497 49),(R (R Z7681 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3591⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5256 u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1888,(R (R (R Z6916 u64 64) u70 70) u128 128),Z1888,Z1888⟩,Z2671,Z3830⟩⟩,⟨⟨⟨Z139,(R Z4540 u93 93),Z139,Z139⟩,⟨(R u26 Z1308 26),(R Z5585 u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2097 u72 72),(R (R Z7226 u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z2986⟩,⟨⟨(R u107 Z554 107),(R (R Z4951 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1487,(R Z5833 u126 126),Z1487,Z1487⟩,⟨(R u45 Z2308 45),Z7534,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3263⟩,⟨⟨Z989,(R (R Z5031 u12 12) u76 76),Z989,Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6713 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z7729 u64 64) u118 118) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩,⟨⟨Z1107,Z5284,Z1107,Z1107⟩,⟨Z1955,(R Z6969 u70 70),Z1955,Z1955⟩,(R u113 Z2725 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4640,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1326 26),(R (R Z5715 u93 93) u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2195,(R (R Z7271 u64 64) u128 128),Z2195,Z2195⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4971 u12 12) u76 76) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R Z6044 u70 70),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u109 Z2328 109),(R Z7584 u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3447⟩,⟨⟨Z1016,(R (R Z5047 u12 12) u76 76),Z1016,Z1016⟩,⟨(R u43 Z1789 43),(R (R Z6763 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z7793 u64 64) u118 118) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩,⟨⟨(R (R Z1145 u70 70) u118 118),(R Z5364 u93 93),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z2018,(R (R (R Z7000 u64 64) u70 70) u128 128),Z2018,Z2018⟩,Z2813,(R (R Z4076 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4082 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1151,Z5376,Z1151,Z1151⟩,⟨Z2026,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2026,Z2026⟩,Z2830⟩,⟨⟨(R u8 Z251 8),Z4676,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1371,(R Z5727 u93 93),Z1371,Z1371⟩,⟨Z2206,(R (R Z7291 u64 64) u128 128),Z2206,Z2206⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R (R Z4976 u12 12) u76 76) u87 87),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1576,(R (R (R Z6098 u64 64) u70 70) u128 128),Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩,⟨⟨Z1021,(R (R (R Z5052 u12 12) u76 76) u126 126),Z1021,Z1021⟩,⟨(R u107 Z1827 107),(R Z6814 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z7814 u64 64) u118 118) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4120 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1205,(R (R Z5530 u87 87) u126 126),Z1205,Z1205⟩,⟨(R u8 Z2053 8),Z7110,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u8 Z354 8),(R (R Z4921 u12 12) u76 76),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1401,Z5753,Z1401,Z1401⟩,⟨(R u107 Z2230 107),Z7436,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5004 u12 12) u76 76) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1592,Z6456,Z1592,Z1592⟩,⟨Z2435,Z7650,Z2435,Z2435⟩,Z3545⟩,⟨⟨Z1040,(R Z5225 u87 87),Z1040,Z1040⟩,⟨Z1874,(R (R Z6882 u64 64) u128 128),Z1874,Z1874⟩,⟨Z2652,(R (R Z7848 u64 64) u128 128),Z2652,Z2652⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4412 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1245,(R Z5561 u87 87),Z1245,Z1245⟩,⟨(R u8 Z2069 8),Z7190,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z449 65),(R (R Z4940 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1428 26),Z5791,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2250 43),(R (R (R Z7485 u64 64) u118 118) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z941,(R (R Z5020 u12 12) u76 76),Z941,Z941⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z6625 u64 64) u128 128),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),Z7688,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩,⟨⟨Z1096,(R Z5264 u93 93),Z1096,Z1096⟩,⟨(R u109 Z1918 109),(R Z6937 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2676,Z3859⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4568,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u26 Z1313 26),Z5671,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7237 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z618,(R (R Z4957 u12 12) u76 76),Z618,Z618⟩,⟨(R u26 Z1520 26),(R Z5850 u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2314 109),(R (R Z7560 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩,⟨⟨Z995,(R (R Z5036 u12 12) u76 76),Z995,Z995⟩,⟨Z1754,Z6733,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3682⟩,⟨⟨Z1112,Z5303,Z1112,Z1112⟩,⟨Z1967,(R Z6975 u70 70),Z1967,Z1967⟩,Z2754,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4092 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,Z5407,Z1155,Z1155⟩,⟨Z2035,(R (R Z7032 u70 70) u118 118),Z2035,Z2035⟩,(R Z2838 u87 87)⟩,⟨⟨Z300,(R Z4688 u126 126),Z300,Z300⟩,⟨Z1385,(R Z5733 u93 93),Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z7411,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3080⟩,⟨⟨(R Z748 u16 16),(R (R Z4992 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1580,(R (R Z6232 u64 64) u128 128),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7622 u64 64) u128 128),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3491⟩,⟨⟨Z1026,(R (R (R Z5056 u12 12) u76 76) u126 126),Z1026,Z1026⟩,⟨Z1837,(R (R Z6828 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4232,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1210,(R (R Z5537 u87 87) u93 93),Z1210,Z1210⟩,⟨Z2057,(R (R Z7144 u64 64) u128 128),Z2057,Z2057⟩,Z2876⟩,⟨⟨(R u8 Z360 8),(R (R (R Z4926 u12 12) u76 76) u93 93),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1408,Z5763,Z1408,Z1408⟩,⟨(R u107 Z2235 107),Z7444,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5008 u12 12) u76 76) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6520 u118 118),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7659 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3570⟩,⟨⟨Z1045,(R (R Z5233 u87 87) u126 126),Z1045,Z1045⟩,⟨Z1879,(R Z6902 u70 70),Z1879,Z1879⟩,Z2663,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4496,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5570 u87 87) u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2080,(R Z7198 u118 118),Z2080,Z2080⟩,Z2946⟩,⟨⟨(R u78 Z503 78),(R (R Z4944 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1457,Z5807,Z1457,Z1457⟩,⟨(R u107 Z2273 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩,⟨⟨Z960,(R (R Z5024 u12 12) u76 76),Z960,Z960⟩,⟨(R u80 Z1659 80),(R (R Z6686 u64 64) u128 128),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2513 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨Z1100,Z5270,Z1100,Z1100⟩,⟨(R u109 Z1931 109),(R Z6947 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2680,Z3866⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4589,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u26 Z1318 26),Z5701,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7246,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4963 u12 12) u76 76),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u26 Z1526 26),(R Z5862 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u109 Z2320 109),Z7568,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨Z1002,(R (R (R Z5040 u12 12) u76 76) u126 126),Z1002,Z1002⟩,⟨Z1769,Z6737,Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R (R Z7767 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3688⟩,⟨⟨Z1122,Z5309,Z1122,Z1122⟩,⟨(R Z1991 u70 70),(R (R (R Z6981 u64 64) u70 70) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,Z2787,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4104 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1163,(R Z5415 u126 126),Z1163,Z1163⟩,⟨Z2044,(R (R Z7052 u64 64) u128 128),Z2044,Z2044⟩,Z2843⟩,⟨⟨Z320,(R Z4702 u126 126),Z320,Z320⟩,⟨Z1390,(R Z5738 u93 93),Z1390,Z1390⟩,⟨(R u43 Z2222 43),Z7423,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3094⟩,⟨⟨(R u80 Z758 80),(R (R Z4996 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1584,Z6320,Z1584,Z1584⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7629 u64 64) u118 118) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3500⟩,⟨⟨Z1030,Z5199,Z1030,Z1030⟩,⟨Z1858,(R (R Z6847 u64 64) u128 128),Z1858,Z1858⟩,⟨Z2628,(R Z7833 u118 118),Z2628,Z2628⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1218 8),(R Z5543 u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2061,Z7158,Z2061,Z2061⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4930 u12 12) u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1412,(R Z5777 u126 126),Z1412,Z1412⟩,⟨(R u107 Z2240 107),(R (R Z7452 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3176⟩,⟨⟨Z921,(R (R Z5012 u12 12) u76 76),Z921,Z921⟩,⟨(R Z1623 u87 87),(R Z6556 u118 118),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3578⟩,⟨⟨Z1067,Z5249,Z1067,Z1067⟩,⟨Z1885,(R Z6907 u70 70),Z1885,Z1885⟩,Z2668,Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4532 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5579 u87 87) u126 126),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2087,(R (R Z7214 u64 64) u128 128),Z2087,Z2087⟩,(R u26 Z2962 26)⟩,⟨⟨(R u43 Z530 43),(R (R Z4948 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5819,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2300 45),Z7517,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z984 u87 87),(R (R Z5028 u12 12) u76 76),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u80 Z1668 80),(R (R Z6706 u64 64) u128 128),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2518 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3639⟩,⟨⟨Z1104,Z5277,Z1104,Z1104⟩,⟨Z1949,(R Z6961 u70 70),Z1949,Z1949⟩,(R u113 Z2718 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1322 26),(R Z5709 u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2176,Z7255,Z2176,Z2176⟩,(R u107 Z3031 107)⟩,⟨⟨(R u109 Z659 109),(R (R (R (R Z4968 u12 12) u76 76) u87 87) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1534,(R (R Z6028 u64 64) u128 128),Z1534,Z1534⟩,⟨(R u109 Z2325 109),(R Z7574 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3392⟩,⟨⟨Z1006,(R (R Z5044 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1780,Z6745,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3712⟩,⟨⟨(R Z1142 u70 70),(R (R Z5338 u87 87) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R (R Z1995 u70 70) u118 118),(R (R (R Z6991 u64 64) u70 70) u128 128),(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,Z2807,(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4112 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z5484,Z1167,Z1167⟩,⟨Z2049,(R (R Z7094 u64 64) u128 128),Z2049,Z2049⟩,Z2853⟩,⟨⟨(R Z348 u72 72),(R Z4722 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1394,(R Z5746 u93 93),Z1394,Z1394⟩,⟨(R u107 Z2226 107),Z7432,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R (R Z5000 u12 12) u76 76) u126 126),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1588,(R (R Z6348 u64 64) u128 128),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7639 u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3519⟩,⟨⟨Z1034,(R Z5206 u126 126),Z1034,Z1034⟩,⟨Z1866,(R (R Z6868 u64 64) u128 128),Z1866,Z1866⟩,⟨Z2646,(R (R Z7842 u64 64) u128 128),Z2646,Z2646⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4374 u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1223,(R Z5551 u87 87),Z1223,Z1223⟩,⟨(R u8 Z2065 8),(R (R Z7166 u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u1 Z417 1),(R (R Z4934 u12 12) u76 76),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u26 Z1417 26),Z5785,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u43 Z2244 43),(R (R Z7473 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3182 u64 64)⟩,⟨⟨Z932,(R (R Z5016 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1646 u16 16),(R (R Z6598 u64 64) u128 128),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2500 49),(R Z7683 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3593⟩,⟨⟨(R Z1091 u87 87),Z5257,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1889,(R Z6933 u70 70),Z1889,Z1889⟩,Z2672,Z3831⟩⟩,⟨⟨⟨Z141,(R Z4544 u93 93),Z141,Z141⟩,⟨(R u26 Z1309 26),(R (R Z5586 u87 87) u126 126),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2098 u72 72),Z7227,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4952 u12 12) u76 76) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1488,Z5838,Z1488,Z1488⟩,⟨(R u45 Z2309 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3319⟩,⟨⟨Z990,(R (R Z5032 u12 12) u76 76),Z990,Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6719 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z7732 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3658⟩,⟨⟨Z1108,Z5287,Z1108,Z1108⟩,⟨Z1956,(R (R (R Z6970 u64 64) u70 70) u128 128),Z1956,Z1956⟩,(R u113 Z2726 113),Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4644 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1327 26),(R Z5716 u93 93),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,(R (R Z7282 u64 64) u128 128),Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R (R Z4972 u12 12) u76 76) u87 87),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1572,(R Z6064 u70 70),Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R (R Z7587 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨Z1017,(R (R Z5048 u12 12) u76 76),Z1017,Z1017⟩,⟨(R u43 Z1792 43),(R (R Z6792 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z7795 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩,⟨⟨(R (R Z1146 u70 70) u118 118),(R Z5365 u93 93),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z2020,(R (R Z7005 u70 70) u118 118),Z2020,Z2020⟩,Z2815,(R (R (R Z4077 u12 12) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22536 ok22536)
