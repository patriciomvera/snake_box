import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s33883 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 999903581552459926) (lf 7379562399781945344016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 950363984375562252) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 127556100358206) (lf 2056395) (lf 2056395))) (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416811) (lf 138548666662936) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874311) (lf 1071972722542493758) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 882802288551755824) (lf 7852564549) (lf 7852564549))) (node (node (lf 927820697673220230) (lf 3391869) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477585) (lf 123155906297886) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929432590) (lf 8707800028486463782924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1067481769849749676)) (node (node (lf 2080579607) (lf 1008918479804039244) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 9371873831031705026614) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470204565) (lf 9002866873271107174420) (lf 134704470204565) (lf 134704470204565)) (lf 8523800691))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 123154966773776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738222010417) (lf 14966620196) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980386013) (lf 765702100633337892) (lf 16980386013) (lf 16980386013))) (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 12214255644) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262138234951729288) (lf 129751499767816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 8781505964177399201848) (lf 7047274535) (lf 7047274535))) (node (node (lf 97316511015053) (lf 10939990040) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 7527172396562072010796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412365) (lf 6272631653468280750094) (lf 53331750412365) (lf 53331750412365)) (lf 139654017630414)) (node (node (lf 1253401) (lf 16912449571) (lf 1253401) (lf 1253401)) (node (lf 1405154423445291032) (lf 123158187999296) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1827033) (lf 96768163708966) (lf 1827033) (lf 1827033)) (lf 17114816755))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 6641602569237720039448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 15973638254) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 882795691481989156) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 3440987) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288686631) (lf 1144030862041055260) (lf 3288686631) (lf 3288686631)) (node (lf 59928551661581) (lf 101164465455116) (lf 59928551661581) (lf 59928551661581)) (lf 15638257865)) (node (node (lf 3422724115) (lf 10603487262) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 139649520484396) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 8781695092272004923406) (lf 53331750363153) (lf 53331750363153)) (lf 1990771)) (node (node (lf 7969822186296669536392) (lf 900799095143366672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16845889707) (lf 123158993305676) (lf 16845889707) (lf 16845889707)) (node (lf 5973385289) (lf 130853293113386) (lf 5973385289) (lf 5973385289)) (lf 16980549853))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (node (lf 828759099600830600) (lf 8265006119719660945432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 1004399485335765034) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8560081977201117233194) (lf 1892547) (lf 1892547))) (node (node (lf 1140973575) (lf 3342701) (lf 1140973575) (lf 1140973575)) (node (lf 7449403407) (lf 7822239229252087496734) (lf 7449403407) (lf 7449403407)) (node (lf 130306960662733) (lf 7231889365801174908940) (lf 130306960662733) (lf 130306960662733)) (lf 1941613)) (node (node (lf 46732801187861) (lf 864791188308672547) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319124) (lf 116560312827956) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008921229322158224) (lf 738671706776043540) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13724936101522781798452)) (node (node (lf 10478020865789331144716) (lf 7600833256674315042832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570810925) (lf 139652204838996) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007699) (lf 12348522552) (lf 1007699) (lf 1007699)) (lf 17114833089)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 105562780467216) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 1062972117002059788) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 114362363281476) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778629) (lf 3260741) (lf 10268778629) (lf 10268778629)) (node (lf 33538124898317) (lf 927828389891653660) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729796874249) (lf 76974940848136) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 1071953475719888944) (lf 16443580645) (lf 16443580645))) (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 7379508371979579588652) (lf 12953460881) (lf 12953460881)) (node (lf 131405666967695) (lf 91268994875406) (lf 131405666967695) (lf 131405666967695)) (lf 1957999)) (node (node (lf 2080563207) (lf 1135019269370642508) (lf 2080563207) (lf 2080563207)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 96768029491236) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577880247))) (node (node (node (lf 2483101701) (lf 3473693) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 810731499300290584) (lf 15369347237) (lf 15369347237)) (node (lf 1441187619047702576) (lf 14161412144) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1135030266232471756) (lf 8781415881189735350308) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 10403045515) (lf 3539279) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577771) (lf 954873077803057180) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 7674701293364533772296) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 9003074058645175894072) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 112163272884252) (lf 114910844559503) (lf 114910844559503)) (node (lf 64325255864371) (lf 8265060173910305767468) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436465225) (lf 747675607495917582) (lf 5436465225) (lf 5436465225)) (lf 7449976881)) (node (node (lf 10330573028832560988180) (lf 17047249022) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526455) (lf 8265060189303468556360) (lf 12953526455) (lf 12953526455)) (node (lf 1728711) (lf 114360350015526) (lf 1728711) (lf 1728711)) (lf 2056427))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 7084360455804573614104) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 950356289404665892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101272273) (lf 1098968476816998436) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835723) (lf 3440993) (lf 112711552835723) (lf 112711552835723)) (node (lf 3288653839) (lf 6641602572536254922782) (lf 3288653839) (lf 3288653839)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742763)) (node (node (lf 10403094675) (lf 1144003926154002462) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 93468420816916) (lf 123709085573325) (lf 123709085573325)) (lf 16846332147)) (node (node (lf 2080612379) (lf 1143993478645252112) (lf 2080612379) (lf 2080612379)) (node (lf 137451705614506) (lf 139651667968076) (lf 137451705614506) (lf 137451705614506)) (node (lf 5973286937) (lf 11811651632) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3178809) (lf 1122313) (lf 1122313)) (node (lf 1044936280432230536) (lf 112160387203096) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302198343) (lf 116010288382000) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 882798990016872490) (lf 1925283) (lf 1925283))) (node (node (lf 2080497675) (lf 3457393) (lf 2080497675) (lf 2080497675)) (node (lf 11142328850567661961230) (lf 105563719991326) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886822541) (lf 6789194529629104635916) (lf 130305886822541) (lf 130305886822541)) (lf 7315497005)) (node (node (lf 117110136283283) (lf 12214362166) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 139650057355316) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 765693304540315668) (lf 1745107) (lf 1745107)) (lf 134706483601589)) (node (node (lf 85837127663780156267462668) (lf 9371720687753653223440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11658900736126696718380) (lf 139654889193596) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1007643) (lf 129754720993336) (lf 1007643) (lf 1007643)) (lf 17047716032)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 7600977371862391160848) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 1004396184921784334) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 129756331606096) (lf 6241820749) (lf 6241820749))) (node (node (lf 110511187435657) (lf 3375433) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 954857684640038940) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 78074452492296) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 8781587024572645507120) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898505) (lf 3408255) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 9529950222) (lf 131405532684431) (lf 131405532684431)) (lf 909391)) (node (node (lf 10268893319) (lf 14227767331) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651826838) (lf 8265042170506912530496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729111) (lf 104464611000356) (lf 729111) (lf 729111)) (lf 1144050111280365750))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 10200776728) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 14161526846) (lf 12953575601) (lf 12953575601)) (node (lf 778271) (lf 8560081973902582349860) (lf 778271) (lf 778271))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 13690830876) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772278987) (lf 81373255860236) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1071971067906097212) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559497) (lf 123156241842204) (lf 114910844559497) (lf 114910844559497)) (node (lf 29140480991253) (lf 8265069181109560524844) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465169) (lf 855761998687207438) (lf 5436465169) (lf 5436465169)) (lf 7315726417)) (node (node (lf 84122774184073) (lf 8264825971336519286800) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288703129) (lf 116561655005256) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023647) (lf 97867943788586) (lf 2023647) (lf 2023647)) (lf 14020088513050675347548))) (node (node (node (lf 4764803079) (lf 3244331) (lf 4764803079) (lf 4764803079)) (node (lf 12416589989) (lf 9371756720948718764056) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 1004407181514620964) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 792724797909237798) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552835717) (lf 3539297) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210727) (lf 94568603549726) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323595) (lf 134149814779916) (lf 130306155323595) (lf 130306155323595)) (lf 15906726091)) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085573265) (lf 9932603412) (lf 123709085573265) (lf 123709085573265)) (lf 9224480056519836713138)) (node (node (lf 10671579275) (lf 7084261372214724771856) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372394033306) (lf 123159127523406) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101272265) (lf 129754184122416) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718))) (node (node (node (lf 9740205143286557491204) (lf 3277117) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611234443) (lf 113259898847256) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 1062972119417978928) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1071950177185005610) (lf 1876069) (lf 1876069))) (node (node (lf 113809185431691) (lf 3178869) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288702993) (lf 8265060166213724373022) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 8707655913298387664908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127639725)) (node (node (lf 117110136283269) (lf 12886237248) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8707655917696434176020) (lf 1744981) (lf 1744981)) (lf 134705544077493)) (node (node (lf 10551960982613777399830) (lf 8264952072126085890064) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 950349690724188172) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 13153894460) (lf 1810635) (lf 1810635)) (lf 3162371)))) (node (node (node (node (lf 1335435) (lf 3375385) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 8265069165716397735952) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 1071972719321268238) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 130857722298476) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 864790088797028380) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 9127297032) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1098976173398392882) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750796) (lf 3539327) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12148170899) (lf 100067101294636) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125265038) (lf 127552879132686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1144045712696983758)) (node (node (lf 10671546503) (lf 1135023667417153620) (lf 10671546503) (lf 10671546503)) (node (lf 31339772813337) (lf 8265069192104676802624) (lf 31339772813337) (lf 31339772813337)) (node (lf 581655) (lf 129753378816036) (lf 581655) (lf 581655)) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3522847) (lf 11074084997) (lf 11074084997)) (node (lf 12282290311) (lf 7600770210677578252312) (lf 12282290311) (lf 12282290311)) (node (lf 581699) (lf 14966980688) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 801730897652367396) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062946280693907620) (lf 13825064988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 42336231399437) (lf 90169349013516) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 8781713133058793504830) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 936845489248256140) (lf 810737553727979550) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 33538930286613) (lf 116559775957036) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510223437) (lf 7674701296663068655630) (lf 6510223437) (lf 6510223437)) (lf 1657385143260479536)) (node (node (lf 119309428007061) (lf 774698303697944592) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819259563) (lf 139651399532616) (lf 12819259563) (lf 12819259563)) (node (lf 2023575) (lf 107763548586026) (lf 2023575) (lf 2023575)) (lf 14020088509751603462204))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 15637717129) (lf 8264961083723387158552) (lf 15637717129) (lf 15637717129)) (node (lf 117111747289221) (lf 116009617293350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 8781713119864653971494) (lf 1876163) (lf 1876163))) (node (node (lf 918828891648401546) (lf 3211625) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449600043) (lf 7822230222052832739358) (lf 7449600043) (lf 7449600043)) (node (lf 130305886871693) (lf 7674584201973245181964) (lf 130305886871693) (lf 130305886871693)) (lf 16040943787)) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025301) (lf 7822347327737772490804) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085524113) (lf 129752305074196) (lf 123709085524113) (lf 123709085524113)) (lf 64329148440629)) (node (node (lf 15944730714125) (lf 6641602564839673528336) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221912093) (lf 9372081009808703979598) (lf 35738221912093) (lf 35738221912093)) (node (lf 761931) (lf 104465550524466) (lf 761931) (lf 761931)) (lf 17114783935))) (node (node (node (lf 9731907719) (lf 3440961) (lf 9731907719) (lf 9731907719)) (node (lf 1417261) (lf 9371900836136794882072) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 122608297689148) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 7010591507102250238000) (lf 7047258149) (lf 7047258149))) (node (node (lf 113810124955787) (lf 3449251) (lf 113810124955787) (lf 113810124955787)) (node (lf 401425) (lf 9298086841542593069086) (lf 401425) (lf 401425)) (node (lf 1695823) (lf 1062926485121630220) (lf 1695823) (lf 1695823)) (lf 130307497500845)) (node (node (lf 954862087049461892) (lf 927851487487967304) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 9371864823832450269238) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 855765297222090772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 87421577519247) (lf 7084369458605781860368) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956063) (lf 950356287794053132) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 15972810812) (lf 1826971) (lf 1826971)) (lf 3326211))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 7527136352371890192400) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 1004407179904008204) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 129755123646526) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3178821) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538124898341) (lf 139648178307096) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874309) (lf 1071979319612260414) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 936845484885508144) (lf 7852564517) (lf 7852564517))) (node (node (lf 927828394321764490) (lf 3416479) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12953460909) (lf 9298167906335885885470) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644899552838074382) (lf 8781587004781436207116) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1135037413930401964)) (node (node (lf 1677910023) (lf 13690830883) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322675) (lf 116560447045686) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406084) (lf 9003074038853966594068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800679))) (node (node (node (lf 1089541) (lf 3375389) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 9298167898639304491024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 14161330214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 7674611236765148987428) (lf 14832804045) (lf 14832804045))) (node (node (lf 10403029131) (lf 3440975) (lf 10403029131) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 918839882200645660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262142083443769480) (lf 130851011411976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 8707908139066776682552) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697059469) (lf 13087473688) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 7600959372857044434988) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 738668408241160206) (lf 5436465229) (lf 5436465229)) (lf 1144045712696983758)) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719541) (lf 138551351017536) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777863) (lf 101166210285606) (lf 1777863) (lf 1777863)) (lf 17114816747))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 6715389545532692463640) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 15973736558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 936838887815741476) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288686607) (lf 15033171996) (lf 3288686607) (lf 3288686607)) (node (lf 100344827939109294114947140) (lf 9395732492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638241481)) (node (node (lf 3422773267) (lf 10940039198) (lf 3422773267) (lf 3422773267)) (node (lf 33538661720085) (lf 9372080991117006307372) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436416017) (lf 8781713106670514438158) (lf 5436416017) (lf 5436416017)) (lf 8255348851)) (node (node (lf 972878684850667656) (lf 927820693310242832) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12013887643) (lf 9298167931624653324364) (lf 12013887643) (lf 12013887643)) (node (lf 5973385241) (lf 134151828045866) (lf 5973385241) (lf 5973385241)) (lf 16980484317))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 1044936280432230564) (lf 105563317338136) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 122606955495466) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 8781442906086034505770) (lf 1892515) (lf 1892515))) (node (node (lf 2080514063) (lf 3285391) (lf 2080514063) (lf 2080514063)) (node (lf 7449600015) (lf 100066161770526) (lf 7449600015) (lf 7449600015)) (node (lf 121510062301325) (lf 7674611223571009454092) (lf 121510062301325) (lf 121510062301325)) (lf 7315742797)) (node (node (lf 83418980840614172431630340) (lf 864791188510081078) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 9298113875234985246772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 9002749779680795328532) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 13724936101521842143284)) (node (node (lf 10478164980977407000588) (lf 8264916043329066860560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 68723570810909) (lf 9372081013107238862932) (lf 68723570810909) (lf 68723570810909)) (node (lf 679963) (lf 104465953177656) (lf 679963) (lf 679963)) (lf 17114603713)))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 1071979316256817164) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 129755526299716) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3293509) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723179) (lf 10603446300) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 6493884492663606050824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 1098975073886765104) (lf 15638241477) (lf 15638241477))) (node (node (lf 9346855575561) (lf 3539325) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 7527082324569524437036) (lf 105564995944592) (lf 105564995944592)) (node (lf 131405532717255) (lf 93468018163726) (lf 131405532717255) (lf 131405532717255)) (lf 8523735147)) (node (node (lf 3691241495) (lf 1008919579315667022) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 138550679928886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 97867541135396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975))) (node (node (node (lf 4630585349) (lf 3490077) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 819738698689249304) (lf 12148056197) (lf 12148056197)) (node (lf 1441187619047669808) (lf 14966718512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 792723698397610020) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 1008916274136809500) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 78074720927756) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 936853181466918972) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 113262784528412) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834789) (lf 112161729380396) (lf 33538661834789) (lf 33538661834789)) (node (lf 44535523123217) (lf 765690006005432334) (lf 44535523123217) (lf 44535523123217)) (lf 7449944145)) (node (node (lf 84628054252196339615170568) (lf 684626310076760080) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288719513) (lf 112163608428616) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 129753513033766) (lf 2023635) (lf 2023635)) (lf 2072701))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 11879637129) (lf 7822230218754297856024) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943859833552900) (lf 1004399484933111844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 7674701308757696561188) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 3473761) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485351) (lf 6715389548831227346974) (lf 7449485351) (lf 7449485351)) (node (lf 100344827939107644646129676) (lf 127552744914956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449960523)) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7600923348458071916596) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858316945) (lf 96766955749396) (lf 114912858316945) (lf 114912858316945)) (lf 16443662515)) (node (node (lf 1946378259) (lf 6346391609265000529936) (lf 1946378259) (lf 1946378259)) (node (lf 137451705614490) (lf 9372081008709192351820) (lf 137451705614490) (lf 137451705614490)) (node (lf 15101272277) (lf 104465416306736) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014))) (node (node (node (lf 40133852274697) (lf 3227961) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432214152) (lf 9298077831044803428376) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 4899528711) (lf 122607358148656) (lf 4899528711) (lf 4899528711)) (node (lf 1990851) (lf 936842186350624810) (lf 1990851) (lf 1990851))) (node (node (lf 2080497671) (lf 3482023) (lf 2080497671) (lf 2080497671)) (node (lf 11142328850567661928462) (lf 9298023791147809767454) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 130306960629901) (lf 792710504258076684) (lf 130306960629901) (lf 130306960629901)) (lf 68726792233005)) (node (node (lf 99516071190661) (lf 13087719478) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930803) (lf 9372080995515052818484) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 792714902304587796) (lf 1728707) (lf 1728707)) (lf 139104664461525)) (node (node (lf 10478164998020038557708) (lf 7084360451406527102992) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11658900734476825231388) (lf 1004380791624548364) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 104576584825608356753915930) (lf 130854232637496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139654889996480)))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 8265060158517142978576) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 116008006680590) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 130855843250256) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490069641) (lf 3408201) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 11543085084) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 8781289765007005958152) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 8781713125362212110384) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3441023) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920812058490978322) (lf 9297969755648862617644) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8781650092566125297862) (lf 104463134605326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523735119)) (node (node (lf 12282175639) (lf 14228414548) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 109964048269376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974931) (lf 107763145932836) (lf 974931) (lf 974931)) (lf 2056315))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 6346391613663047041048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 14966833214) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 8707655926492527198244) (lf 1843423) (lf 1843423))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 1135019264605519900) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893197963) (lf 6272559594774731063308) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 1098992666072973372) (lf 16040911015) (lf 16040911015))) (node (node (lf 792713258540826760) (lf 123158389325852) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412517) (lf 113261241024556) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 936826793187835918) (lf 53331750395977) (lf 53331750395977)) (lf 7315726385)) (node (node (lf 101715094462613) (lf 83572547584016) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 123158724870216) (lf 12416622745) (lf 12416622745)) (node (lf 1826967) (lf 101166478721066) (lf 1826967) (lf 1826967)) (lf 14020088513050675347516))) (node (node (node (lf 2617368583) (lf 3309867) (lf 2617368583) (lf 2617368583)) (node (lf 11879620745) (lf 7527091320773662916632) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 1062972118612672548) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 855775192826740774) (lf 1892581) (lf 1892581))) (node (node (lf 774698310208405636) (lf 3162467) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2886000655) (lf 9297933719155262193694) (lf 2886000655) (lf 2886000655)) (node (lf 114912724082829) (lf 6272631652368769122316) (lf 114912724082829) (lf 114912724082829)) (lf 15906726059)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 112162266251316) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 104463537258516) (lf 123709085556937) (lf 123709085556937)) (lf 2007157)) (node (node (lf 1302683) (lf 86871082516496) (lf 1302683) (lf 1302683)) (node (lf 35738221977645) (lf 9371954909019137376334) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101272217) (lf 130853695766576) (lf 15101272217) (lf 15101272217)) (lf 17114816751))) (node (node (node (lf 9740205143287027277830) (lf 3350935) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15772000427) (lf 8265096191712208519192) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 116010825252920) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1098971775351881770) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365063) (lf 3195253) (lf 87420906365063) (lf 87420906365063)) (node (lf 401453) (lf 112160789856286) (lf 401453) (lf 401453)) (node (lf 8707854109071898132620) (lf 9002803818478277361676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307900154029)) (node (node (lf 810731505810817156) (lf 13087801408) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104703966975552176150) (lf 9371810780636921724982) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135043605) (lf 9002803822876323872788) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980628)) (node (node (lf 10551960982613777399822) (lf 98965710602256) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 1004392886252634124) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 13959299132) (lf 2056413) (lf 2056413)) (lf 3227907)))) (node (node (node (node (lf 1597579) (lf 3408153) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 113259361976336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356260921) (lf 14161182740) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369885) (lf 134156257230956) (lf 8389369885) (lf 8389369885))) (node (node (lf 2885787659) (lf 3457357) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 12080021532) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 104462731952136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 8781505960878864318514) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605750792) (lf 10939924496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308936883) (lf 9297978762848117375020) (lf 16308936883) (lf 16308936883)) (node (lf 8781650092016033906830) (lf 129751902421006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139654017663206)) (node (node (lf 12282224791) (lf 1144030866671910996) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 113262583201856) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 130852890460196) (lf 974871) (lf 974871)) (lf 16980599027))) (node (node (node (lf 13221568645) (lf 3178789) (lf 13221568645) (lf 13221568645)) (node (lf 15503646887) (lf 7822131139562495524888) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 15570985064) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 9002812838871671652388) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062946280693907596) (lf 1144027563506122780) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 59928820162629) (lf 91268860657676) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 8781713142954398154832) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256136) (lf 878300893987373086) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325524332597) (lf 123156845821996) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750395921) (lf 8781505941087655018510) (lf 53331750395921) (lf 53331750395921)) (lf 1657385143260282928)) (node (node (lf 828746454143238280) (lf 810727101253779472) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819259547) (lf 8265069198701746569292) (lf 12819259547) (lf 12819259547)) (node (lf 9076798002143725928598) (lf 114360618450986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16980599029))) (node (node (node (lf 13355786375) (lf 3522863) (lf 13355786375) (lf 13355786375)) (node (lf 12416589961) (lf 100065759117336) (lf 12416589961) (lf 12416589961)) (node (lf 125907840311429) (lf 1004407181648838694) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876131) (lf 792726996932493354) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436175) (lf 98966650126366) (lf 7449436175) (lf 7449436175)) (node (lf 121510062301381) (lf 8707601870102859120652) (lf 121510062301381) (lf 121510062301381)) (lf 16846250155)) (node (node (lf 46731190542357) (lf 12080930868) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322458773) (lf 8265069185507607035956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008921229322191048) (lf 130851816718356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 68727329300533)) (node (node (lf 33537051025429) (lf 6715389541134645952528) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311917) (lf 123159530176596) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007709) (lf 114361155321906) (lf 1007709) (lf 1007709)) (lf 17114718399))) (node (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131685) (lf 123155503644696) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 129757338239036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 8707691961886615994416) (lf 7852630117) (lf 7852630117))) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737416605713) (lf 116558836432926) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 1071933684510588940) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127393965)) (node (node (lf 954862087250813060) (lf 13423370312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957927) (lf 7822347328837284118582) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 1062930883168141332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9298262528114529304756)) (node (node (lf 105014032031887) (lf 7527091316375616405520) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 1004399483322499084) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 16375513148) (lf 1728715) (lf 1728715)) (lf 3350935))))) (node (node (node (node (node (lf 1106053) (lf 3293449) (lf 1106053) (lf 1106053)) (node (lf 999903581552427150) (lf 7600923328666862616592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575583) (lf 1004417075508805644) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 130854635290686) (lf 2056347) (lf 2056347))) (node (node (lf 9731907717) (lf 3195205) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 9372080980121890029592) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 1062972121565462608) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1044931877553012784) (lf 6778560549) (lf 6778560549))) (node (node (lf 927828394321764486) (lf 3441021) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879686289) (lf 138549069316126) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 9003074034455920082956) (lf 114912858300559) (lf 114912858300559)) (lf 9298226494919463764140)) (node (node (lf 3691192343) (lf 13690830915) (lf 3691192343) (lf 3691192343)) (node (lf 105015642742935) (lf 9298113876334496874550) (lf 105015642742935) (lf 105015642742935)) (node (lf 8117540287063797563540) (lf 91270471270436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523800631))) (node (node (node (lf 872488965) (lf 3391773) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 138548129792016) (lf 12148121765) (lf 12148121765)) (node (lf 11806208975238779568176) (lf 14161362986) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16980353237) (lf 8560054952304818077732) (lf 16980353237) (lf 16980353237))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 954868679756480540) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443753096) (lf 134149546344456) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 9003056044246666379320) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015049) (lf 89620801110044) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538930286643) (lf 8265042159511796252716) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523155985) (lf 8707601871202370748430) (lf 44535523155985) (lf 44535523155985)) (lf 7449976937)) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12416639157) (lf 139650862661696) (lf 12416639157) (lf 12416639157)) (node (lf 2023641) (lf 11140562982) (lf 2023641) (lf 2023641)) (lf 2089211))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 94568200896536) (lf 11208532105) (lf 11208532105)) (node (lf 46734412128261) (lf 16376291444) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457315920) (lf 1044925280483246116) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 95117487743115) (lf 3375457) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449485355) (lf 16912449564) (lf 7449485355) (lf 7449485355)) (node (lf 100344237589254090412032012) (lf 104463000387596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 128108541542600)) (node (node (lf 82814444134824463330082835) (lf 10603749406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325524299813) (lf 7084369478396991160372) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223377) (lf 90169885884436) (lf 6510223377) (lf 6510223377)) (lf 7852679219)) (node (node (lf 972878684850651272) (lf 1008885487810871312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16845791403) (lf 9371954907919625748556) (lf 16845791403) (lf 16845791403)) (node (lf 6510288969) (lf 97868346441776) (lf 6510288969) (lf 6510288969)) (lf 1139548161054703836))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881714614408) (lf 109961363914776) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 1004407181917274154) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9002803834970951778346) (lf 1990891) (lf 1990891))) (node (node (lf 43432789811215) (lf 3375473) (lf 43432789811215) (lf 43432789811215)) (node (lf 11142328850567661961254) (lf 9371765731446508404766) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 130306155323533) (lf 8707628891700623392780) (lf 130306155323533) (lf 130306155323533)) (lf 8389501005)) (node (node (lf 99516071190675) (lf 12214255651) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 123157382692916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 9002758786880050085908) (lf 696403) (lf 696403)) (lf 139104664576213)) (node (node (lf 10478164998020038606868) (lf 94567664025616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570745373) (lf 138553498501216) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007691) (lf 107764488110136) (lf 1007691) (lf 1007691)) (lf 16980385985)))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 8265042144118633463824) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 14161133582) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 130855037943876) (lf 8389402717) (lf 8389402717))) (node (node (lf 13490004101) (lf 3342661) (lf 13490004101) (lf 13490004101)) (node (lf 59926403964941) (lf 1134993975837704220) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135164195684672269221896) (lf 630578718649188360) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 7674701315354766327856) (lf 15638241445) (lf 15638241445))) (node (node (lf 26939175854093) (lf 3359103) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 7600869300864496861228) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 96766553096206) (lf 113813078204559) (lf 113813078204559)) (lf 8523735119)) (node (node (lf 10268893331) (lf 13825761358) (lf 10268893331) (lf 10268893331)) (node (lf 9076653869361651925142) (lf 139650191573046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729159) (lf 101166076067876) (lf 729159) (lf 729159)) (lf 17114783927))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 918817891967795224) (lf 15369412773) (lf 15369412773)) (node (lf 1441187618913452080) (lf 1728572) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 778319) (lf 7010555471708161441828) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 13422362652) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 639588116927201292) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1098986069003108412) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 116559171977244) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 9298077842039919706156) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510223439) (lf 8707628892800135020558) (lf 6510223439) (lf 6510223439)) (lf 7449944113)) (node (node (lf 10330573028832560988168) (lf 6715299469142098378768) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639129) (lf 8265069196502723313736) (lf 12416639129) (lf 12416639129)) (node (lf 1728663) (lf 130853024677926) (lf 1728663) (lf 1728663)) (lf 68727732084797))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 15637815463) (lf 98966247473176) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 116009483075620) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 8781713118765142343716) (lf 843877) (lf 843877))) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228259855) (lf 7527046288075924013086) (lf 4228259855) (lf 4228259855)) (node (lf 100344827939109294114897932) (lf 129751768203276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040960235)) (node (node (lf 12013723795) (lf 918841537910636588) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 8265006135112823734324) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573321) (lf 97866467393556) (lf 123709085573321) (lf 123709085573321)) (lf 16577880243)) (node (node (lf 1946378251) (lf 6641539514444890226704) (lf 1946378251) (lf 1946378251)) (node (lf 137451705548954) (lf 116562057658446) (lf 137451705548954) (lf 137451705548954)) (node (lf 14564368585) (lf 114361021104176) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102))) (node (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 9371864807339775852568) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 950373882396278832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1044928579018129450) (lf 1990819) (lf 1990819))) (node (node (lf 5301854223) (lf 3506545) (lf 5301854223) (lf 5301854223)) (node (lf 1450033) (lf 9371810767442782191646) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 7010555458514021908492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824868412175078228012)) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 7527136373262611120182) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 7010555462912068419604) (lf 1990867) (lf 1990867)) (lf 139104664461493)) (node (node (lf 1302559) (lf 7527082309176361648144) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 14161117196) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 134152767569976) (lf 1827037) (lf 1827037)) (lf 17047486656)))) (node (node (node (node (lf 1597575) (lf 3391763) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 112159850332176) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 1004407180038225934) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 129757942218856) (lf 6241820701) (lf 6241820701))) (node (node (lf 13490135177) (lf 3424585) (lf 13490135177) (lf 13490135177)) (node (lf 33538393350157) (lf 1144008871808172060) (lf 33538393350157) (lf 33538393350157)) (node (lf 119311039013061) (lf 93467615510536) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443547845) (lf 828760191998033970) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3473791) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282405043) (lf 9371756731943835041836) (lf 12282405043) (lf 12282405043)) (node (lf 8191291231262545068174) (lf 107761669537806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773485263)) (node (node (lf 10671546515) (lf 14227767363) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 112163071557696) (lf 1515577) (lf 1515577)) (node (lf 778263) (lf 114360215797796) (lf 778263) (lf 778263)) (lf 8523849851))) (node (node (node (lf 9463472261) (lf 3473695) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 6641539518842936737816) (lf 1368103) (lf 1368103)) (node (lf 106115624272048) (lf 14161576004) (lf 106115624272048) (lf 106115624272048)) (node (lf 1827023) (lf 8781442902787499622436) (lf 1827023) (lf 1827023))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 954876376337989660) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 1071986461069115452) (lf 16577781927) (lf 16577781927))) (node (node (lf 936828446616682632) (lf 1335324) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 9298086849239174463532) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436448841) (lf 1062927584633257998) (lf 5436448841) (lf 5436448841)) (lf 7047094321)) (node (node (lf 101715094446217) (lf 9371630615761105649680) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 9298167929425630068808) (lf 12953526425) (lf 12953526425)) (node (lf 2023623) (lf 11408998442) (lf 2023623) (lf 2023623)) (lf 14020088513050675216444))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 15637815461) (lf 7600878297068635340824) (lf 15637815461) (lf 15637815461)) (node (lf 125907571875973) (lf 1071979317867429924) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 7674701309857208188966) (lf 1925349) (lf 1925349))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436199) (lf 9371720695450234617886) (lf 7449436199) (lf 7449436199)) (node (lf 130305886871749) (lf 6493992581253686394892) (lf 130305886871749) (lf 130305886871749)) (lf 16846282987)) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 9298077846437966217268) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724066449) (lf 114359142055956) (lf 114912724066449) (lf 114912724066449)) (lf 68727329415253)) (node (node (lf 1269907) (lf 9297870661063897497616) (lf 1269907) (lf 1269907)) (node (lf 35738221977629) (lf 138552290541646) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564270233) (lf 134152230699056) (lf 14564270233) (lf 14564270233)) (lf 17114816703))) (node (node (node (lf 9740205143287027277828) (lf 3375425) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 116558433779736) (lf 15771984011) (lf 15771984011)) (node (lf 15503843527) (lf 1071972722139840568) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8781713122063677227050) (lf 7852597349) (lf 7852597349))) (node (node (lf 113809185431687) (lf 3277173) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362477585) (lf 9298077834343338311710) (lf 4362477585) (lf 4362477585)) (node (lf 8707854107422429315212) (lf 882782497342455820) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127590605)) (node (node (lf 954846693886673028) (lf 1135014321366990912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 109963377180726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 828743699323617300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513980596)) (node (node (lf 10551960982613777367054) (lf 9297969740255699828752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592287) (lf 1004393985764278284) (lf 4362592287) (lf 4362592287)) (node (lf 1810587) (lf 15570108476) (lf 1810587) (lf 1810587)) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 10773348927599370608674) (lf 9298086833846011674640) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356260913) (lf 950363984912433172) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101305045) (lf 134156391448686) (lf 15101305045) (lf 15101305045))) (node (node (lf 5033271307) (lf 3490125) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 1144013269854748700) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 107761266884616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 855785088431390776) (lf 1892455) (lf 1892455))) (node (node (lf 10035389090457605734408) (lf 13087408144) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282388627) (lf 9371765739143089799212) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 130851414065166) (lf 1712209) (lf 1712209)) (lf 131407344877774)) (node (node (lf 12282159239) (lf 15033720928) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542169) (lf 116561118134336) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 134151425392676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599019))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 86871619387416) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 15839420524) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 828752495416639524) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 14227767324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 93467883945996) (lf 44535388872717) (lf 44535388872717)) (lf 7047258185)) (node (node (lf 936845489248239752) (lf 927848736225869854) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 31339638464533) (lf 9371954890327439704108) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 8781532962685419290638) (lf 5436448785) (lf 5436448785)) (lf 1657385142991847472)) (node (node (lf 972861642219094152) (lf 819734300642738192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16845889715) (lf 113263388508236) (lf 16845889715) (lf 16845889715)) (node (lf 1777753) (lf 127554758180906) (lf 1777753) (lf 1777753)) (lf 16980599021))) (node (node (node (lf 10134610055) (lf 3162419) (lf 10134610055) (lf 10134610055)) (node (lf 15637881009) (lf 9297978751853001097240) (lf 15637881009) (lf 15637881009)) (node (lf 125908377182341) (lf 1004417077253636134) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925351) (lf 7231916403891613597738) (lf 1925351) (lf 1925351))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228177935) (lf 9297969747952281223198) (lf 4228177935) (lf 4228177935)) (node (lf 130306155323589) (lf 6494019602851450667020) (lf 130306155323589) (lf 130306155323589)) (lf 15772246187)) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (node (lf 828761849185206420) (lf 113261777895476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 941365585509941392) (lf 134150351650836) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727329169461)) (node (node (lf 33537051025421) (lf 7379472327789397770256) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 9298167936022699835476) (lf 68723839311901) (lf 68723839311901)) (node (lf 761883) (lf 129754318340146) (lf 761883) (lf 761883)) (lf 9408965512754617893054))) (node (node (node (lf 10268778631) (lf 3506497) (lf 10268778631) (lf 10268778631)) (node (lf 33538393350187) (lf 9298167903037351002136) (lf 33538393350187) (lf 33538393350187)) (node (lf 1646665) (lf 130856044576828) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9002839867066505691184) (lf 7315693637) (lf 7315693637))) (node (node (lf 711647915559436422) (lf 3219847) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362477613) (lf 9298113863140357341214) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 1098955282677465100) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135037413930598604)) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 113261912113206) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 1098959680723976212) (lf 134704738771093) (lf 134704738771093)) (lf 1135041811574325428)) (node (node (lf 105014031999119) (lf 100065222246416) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 116007872462860) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 107764890763326) (lf 2056403) (lf 2056403)) (lf 3514795))))) (node (node (node (node (node (lf 1138821) (lf 3326217) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 8265006115321614434320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1044957718492545036) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 134153170223166) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403964965) (lf 810734797835190300) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 1071979320820219984) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 1062946276330930224) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394254614662) (lf 3473789) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751766673) (lf 139648580960286) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405666967751) (lf 90169483231246) (lf 131405666967751) (lf 131405666967751)) (lf 1135037413527748780)) (node (node (lf 2080563219) (lf 13691805772) (lf 2080563219) (lf 2080563219)) (node (lf 135802505322663) (lf 9371900852629469298742) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 93469494558756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783987))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 139647641436176) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702584) (lf 14966669354) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 8707628904894762926116) (lf 16980353229) (lf 16980353229))) (node (node (lf 13624254603) (lf 3490127) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 12885426204) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 792708305234821128) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8781713129760258621496) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 107212987154460) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 109962706092076) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412361) (lf 8781388847497343172622) (lf 53331750412361) (lf 53331750412361)) (lf 7449976913)) (node (node (lf 10330573011789929414664) (lf 17046986878) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107974297) (lf 7600977402648716738632) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777815) (lf 104464745218086) (lf 1777815) (lf 1777815)) (lf 2056435))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 9371720692151699734552) (lf 15637733541) (lf 15637733541)) (node (lf 97926681079912863791333380) (lf 1004396186398179364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 1062939679261163556) (lf 15101305041) (lf 15101305041))) (node (node (lf 112709673787531) (lf 3408225) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228259879) (lf 17046683676) (lf 4228259879) (lf 4228259879)) (node (lf 100344827885064449117683724) (lf 107761535320076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1925227)) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 8264961099116549947444) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912858317001) (lf 91269397528596) (lf 114912858317001) (lf 114912858317001)) (lf 16577896691)) (node (node (lf 1269787) (lf 9663905808) (lf 1269787) (lf 1269787)) (node (lf 104465551409306) (lf 138552156323916) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510288921) (lf 101166881374256) (lf 6510288921) (lf 6510288921)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3506487) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 8265060162915189489688) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 1004417077522071594) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 855777391849996330) (lf 1925315) (lf 1925315))) (node (node (lf 5301739535) (lf 3408241) (lf 5301739535) (lf 5301739535)) (node (lf 11142328842870677880846) (lf 7600923336363444011038) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130306960629957) (lf 9002776796880513089548) (lf 130306960629957) (lf 130306960629957)) (lf 8389500973)) (node (node (lf 117108257235091) (lf 12215148598) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 138550545711156) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 679955) (lf 6494019607249497178132) (lf 679955) (lf 679955)) (lf 139104664576181)) (node (node (lf 10478164998020038606860) (lf 9297933711458680799248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11658630518499183001628) (lf 139653010145376) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 614427) (lf 114361557975096) (lf 614427) (lf 614427)) (lf 17047716064)))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 9298059812248247402512) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 14966439950) (lf 12819292319) (lf 12819292319)) (node (lf 6510321693) (lf 127557308317776) (lf 6510321693) (lf 6510321693))) (node (node (lf 10268844169) (lf 3162439) (lf 10268844169) (lf 10268844169)) (node (lf 33538393350181) (lf 918828887084204060) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 7674476113383164837896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 8560226095687728234544) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289920813158069854242) (lf 8264952087519248678956) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 131405532717199) (lf 101164599672846) (lf 131405532717199) (lf 131405532717199)) (lf 1040495)) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 9076626847213796245654) (lf 7600959383852160712768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974937) (lf 11006345252) (lf 974937) (lf 974937)) (lf 16577781943))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 954846689523630104) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 1826876) (lf 12953575609) (lf 12953575609)) (node (lf 1040479) (lf 7674638258362913259556) (lf 1040479) (lf 1040479))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 1008918473160097820) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 8781289767206029213708) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 1062963868517138492) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559501) (lf 116561319460892) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325524299827) (lf 9371864818334892130348) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412305) (lf 792711603769704462) (lf 53331750412305) (lf 53331750412305)) (lf 7449747505)) (node (node (lf 10330573028832560971784) (lf 7526956208386795044880) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526453) (lf 113263120072776) (lf 12953526453) (lf 12953526453)) (node (lf 1827015) (lf 96768432144426) (lf 1827015) (lf 1827015)) (lf 68727329366077))) (node (node (node (lf 2617319431) (lf 3162411) (lf 2617319431) (lf 2617319431)) (node (lf 15637733513) (lf 9297969744653746339864) (lf 15637733513) (lf 15637733513)) (node (lf 125907840344261) (lf 122606552842276) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 765703200144965670) (lf 942183) (lf 942183))) (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485327) (lf 7600833264370896437278) (lf 7449485327) (lf 7449485327)) (node (lf 114912724082885) (lf 130851279847436) (lf 114912724082885) (lf 114912724082885)) (lf 16846266603)) (node (node (lf 12013756563) (lf 11543085091) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 105565196386356) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912858284177) (lf 101165002326036) (lf 114912858284177) (lf 114912858284177)) (lf 16846315699)) (node (node (lf 10671579283) (lf 6715326490739862650896) (lf 10671579283) (lf 10671579283)) (node (lf 137450900242586) (lf 9371900865823608832078) (lf 137450900242586) (lf 137450900242586)) (node (lf 14564368537) (lf 127555160834096) (lf 14564368537) (lf 14564368537)) (lf 14093884494345342271550))) (node (node (node (lf 9740205138888510980100) (lf 3244349) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10994736873683535806474) (lf 7822347312344609701912) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893181639) (lf 1004417077924724784) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1062942977796046890) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3539313) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 109961766567966) (lf 4362477613) (lf 4362477613)) (node (lf 8117504253868195217548) (lf 7231916387398939181068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127639757)) (node (node (lf 117110136316053) (lf 1008913531800387648) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 7822284278442500816950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 7674638249566820237332) (lf 1728659) (lf 1728659)) (lf 139104664330421)) (node (node (lf 10551960965571011592206) (lf 7600869285471334072336) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 14966423564) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 12751192124) (lf 1810643) (lf 1810643)) (lf 16913268928)))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 9298077826646756917264) (lf 1466531) (lf 1466531)) (node (lf 1144019871287656606) (lf 1062972117136277518) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389369933) (lf 130857453863016) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 819754091852234780) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035269) (lf 101164197019656) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 9002839868166017318962) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035244958226898321416) (lf 3506559) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133602945179827) (lf 7527091331768779194412) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 114358739402766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452495)) (node (node (lf 12282159251) (lf 14228676692) (lf 12282159251) (lf 12282159251)) (node (lf 35737953558581) (lf 9298077853035035983936) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 127554355527716) (lf 974919) (lf 974919)) (lf 8523833451))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 6715326495137909162008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 14161674320) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 6789203550022498926628) (lf 2089183) (lf 2089183))) (node (node (lf 15944059559947) (lf 3359063) (lf 15944059559947) (lf 15944059559947)) (node (lf 792728653582860428) (lf 1008919572671741980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 666609714691473420) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1099008059235991612) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 1597468) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 33538930286629) (lf 9371873825534146887724) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535388905489) (lf 1071934784022216718) (lf 44535388905489) (lf 44535388905489)) (lf 1657385143260479568)) (node (node (lf 119307280490633) (lf 711647907975233552) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 138551887888456) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1630359) (lf 104465013653546) (lf 1630359) (lf 1630359)) (lf 14020088513050138345532))) (node (node (node (lf 10134560903) (lf 3359023) (lf 10134560903) (lf 10134560903)) (node (lf 12416491657) (lf 7822239225953552613400) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 1004396186532397094) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 8781505954281794551846) (lf 1990885) (lf 1990885))) (node (node (lf 7527046280383705464964) (lf 3342691) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210703) (lf 7084360459103108497438) (lf 4228210703) (lf 4228210703)) (node (lf 112713566560397) (lf 738667308729532428) (lf 112713566560397) (lf 112713566560397)) (lf 16040943819)) (node (node (lf 15944596496389) (lf 1135014320024813612) (lf 15944596496389) (lf 15944596496389)) (node (lf 101716973625493) (lf 9371864822732938641460) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 127553281785876) (lf 123709085556881) (lf 123709085556881)) (lf 68727329415221)) (node (node (lf 1269899) (lf 9371657637358869921808) (lf 1269899) (lf 1269899)) (node (lf 68723839311925) (lf 139651802185806) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008925627771322520) (lf 11945869362) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 17114783983))) (node (node (node (lf 84122371432583) (lf 3408193) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053936882281627786) (lf 9298113859841822457880) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 116011227922492) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 828759092486406192) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124972175) (lf 3252619) (lf 113810124972175) (lf 113810124972175)) (node (lf 532529) (lf 113260301500446) (lf 532529) (lf 532529)) (node (lf 8707854109071898083468) (lf 936825693676208140) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590573)) (node (node (lf 954862087250813074) (lf 918844288233209928) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730988573316399126) (lf 112162400469046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 9002839851673342902292) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513849524)) (node (node (lf 86441664369572064459407374) (lf 9371756716550672252944) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523358271) (lf 1004396184787566604) (lf 8523358271) (lf 8523358271)) (node (lf 2056415) (lf 15838576700) (lf 2056415) (lf 2056415)) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3473689) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 116557896908816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356228145) (lf 14161313828) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305037) (lf 6494019616045590200356) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885804043) (lf 3359055) (lf 2885804043) (lf 2885804043)) (node (lf 59926403915789) (lf 918834384642424860) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 114358336749576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1098979471933276216) (lf 7449944167) (lf 7449944167))) (node (node (lf 79724190736521) (lf 1135014318145765392) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 44535523156041) (lf 134149948997646) (lf 44535523156041) (lf 44535523156041)) (lf 139654017663182)) (node (node (lf 6715326495144419672198) (lf 15033983072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 9298113881832055013440) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1777875) (lf 93469628776486) (lf 1777875) (lf 1777875)) (lf 2072827))) (node (node (node (lf 11074117765) (lf 3260709) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 9371657641756916432920) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 15839518828) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 9002839860469435924516) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217707533) (lf 3391835) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062946280693858444) (lf 1135023662652096540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 59928820162573) (lf 96766418878476) (lf 59928820162573) (lf 59928820162573)) (lf 1621353597059760200)) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 138550008840236) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 8781587005880947834894) (lf 6510223433) (lf 6510223433)) (lf 1657384043480219696)) (node (node (lf 972878684850667668) (lf 864770297587531792) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819194011) (lf 116561923440716) (lf 12819194011) (lf 12819194011)) (node (lf 6510288981) (lf 129753781469226) (lf 6510288981) (lf 6510288981)) (lf 16980549869))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 15637815433) (lf 9371765728147973521432) (lf 15637815433) (lf 15637815433)) (node (lf 7822338331541218279556) (lf 1071972720931880998) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 7674638261661448142890) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3244397) (lf 1171471) (lf 1171471)) (node (lf 7449600039) (lf 7084369466302363254814) (lf 7449600039) (lf 7449600039)) (node (lf 114912724033677) (lf 765688906493804556) (lf 114912724033677) (lf 114912724033677)) (lf 9224444023324234301610)) (node (node (lf 46731190509573) (lf 13087703092) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098979476296319140) (lf 9371873829932193398836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229322190992) (lf 6789140490831622602772) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 64328208916533)) (node (node (lf 33537050976269) (lf 7527046280379342618640) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 138552693194836) (lf 33538661785629) (lf 33538661785629)) (node (lf 680011) (lf 130853829984306) (lf 680011) (lf 680011)) (lf 17114833121))) (node (node (node (lf 110511187370119) (lf 3522881) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131661) (lf 9371954879332323426328) (lf 26941055131661) (lf 26941055131661)) (node (lf 40136939708425) (lf 130856849883196) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 855780690384879664) (lf 7315693605) (lf 7315693605))) (node (node (lf 7600770206283894702214) (lf 3375485) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 9371900839435329765406) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 8707745985290935238668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135037413930598572)) (node (node (lf 1677910035) (lf 927853686511222860) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669491) (lf 9298086854736732602422) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 8781505944386189901844) (lf 134705007206549) (lf 134705007206549)) (lf 2023543)) (node (node (lf 999886538786652302) (lf 9371765723749927010320) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 122604942229516) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 114361960628286) (lf 1728667) (lf 1728667)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p33883 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3481dc71f188540e63ca8fcea06f05641f181e4a06b01ac0d34ff78c723fda7c3c63908123e1c02a82049f0f18e42048feb1f0e073c010501f8f2a407c76250338b8a150431f50318b6216e47fbc4051da13f2e3078fca919b21d443e890f119e20bc4668ff703e140be1fc862f0e1e0bdc2148875121e20bc48681f10b361f3a816c70f0e793dd62b48f74a0573f2c0c088d103e220e64408838a05337846fd833f1b1d409e30f85570c95219647c8864a04b183c2e38fcb0352408e464902191f2207280fc3c91f9d240648189010f6d40763ca83dd1f8d406e43a887d121e233c41788cd03e217743204fc787e63f1c7e94f959f2a24327f6cfed105d1e863d187a10cdd406601e8173002e036a7efc56d0f421d4241bc8371fbe10a280bc6370f4a104c3ee50158ad2188c2c350138ad2161a2c1c44d0b05404625584eea01f374c6d782d51b41403643e8f9f03e5402e34386fea013378c2108dcaa00f0bdc21650058ad2160a801c8cf11994006412881a9f1b07240c08f8d03e13b8677081a89fff11cc2dd4ffd85ea10a27fdc39b08553fe631880e303e93fde2c886409feb0bdc2154ff382b63e9e2b28fa69fe30c541e34fef862a0f2a7d5c62f1f553fb648788c49fd718e42048fe9833608027d5c641118a243c417890d1f553eb630d8fac9fcf074407781fe9f63170c2b28fb09fcb3b2c7f1c4271fc323347efc8cf10f93f760a9835c9fb723147ecc90f12193f5e18a838c9fab042c0f14fd38c5e1e141f987ca9fa3074c31c8ed1079606540cd83209f7305847dc4fcf8c5e1e141ff87ca9f9b103c0cd8ed09f5b0fe47d64fcb8b8e19027e4c7cb1f8f24344878875084d3f161fa82f71b953f0e38787cc9f830bdc2144fbf88de128a7dec90312013eee48288af0af122b645988cf12121ed2449c8ad1206224a779cef31d9522be47c88ae9f7318547dbc5650b7e15e477e8eca9f6b18bc3ca8f910f963ece480890312213ec62bc81a91f5f22b4481881a9f5b18bc3ca8f911202240c41889111f5707c42cd87ca9f5322b448188309f4f15e47d2c8af11f2209c0f24ef39de624027d1c193037d3e863a987b49f3f233c41b4f9d87da07c2412c90310493e6e034811a9f330fc476a84271f2f20bc7cac90f10e93e4e0c9878d07193e463ca87b49f1f072476a8f8d83ca3e2e417890f10453e260c78ed08e0f18cc3834f8783a2080210fc033043d3e16311844d0b093e0e0528f289f031adc35a85ba9eff1b6438d4f55807a036a437c6af1ea90376359871a81b3036400380dc907b21bc41e43838d561d341c187d90f213df634a87749ef703f47bcc05d0b753dde41f83e910e3238c4384f758c3a161a7b9c0ab04ed3dc621b84c108953dbe10b834f0e960c82445c8c311153db6422883a9ed7136427586069ed3052c7b3c03d02e53d9635086be9ec71b243764f6188e600827afc2090d060d1410e4f5d8b9a16ea7adc0450b0205e27acc6cd0dfd3d5e0eb81d500413d5602f82409ea7052c0b94f518cca1c6a3f8c7f100053d3e0ea83ca9e9b082c1b6830e91bf1a4c37f486f91ee21ba36dc6db0c0d217647b88de88cb10ec274846489ab139c26a8606904323ec42e47ff8ffe20827a5c60109e5237632888dd11f6234a7a4c0610b753d1e21d846491eb01942dd48e191c623d23fdc7fb11c1211647d884491af19443fd88d69e8b10f403085110d6211ea7a1c6fd1e831b3c36886069e7f1b3438d4f3d833a0e4279dc2110d2e1d2c119800906413ce642e88fb11e13cde36982769e6b10ec023869908c13cce3ed87ec9e6310ec023869908c5213e47d884e90bf1b4c3804847908e23f442f44f78b4e0e42278c4f70be213c2797c8df11ee20f2796c67f0062088a795c0ab1e531b6413b47078c3a172c32547038e0619543834f2790163c96487882e820b1aa476c41038206003c0824f238e960d4c3bc4f21869e0de41db4f1f93e6287c3ae8a249e3b27cc526806b16a13c6e13482610d1a1b1278cc0b10c0d3c5e3a586890ee53c5605686069e2718cc2e885590c953c4631985690b9616ea787c6330a9212ac28a4ee78c6a3b9a786c0a5054e034a785c6d90e3930066008c030b753c2636d82769e0f0f3c782c7a90f4e19ba252c1d10041127e25285a3093d3c0e3ec87ec9473038c51c46d58dae1b543034f018baa070251cc0e714713bfe2ea81c29dfb231c77dc90311593be630a857703c622bc47c88269def183c0f1863f1deb2094779c903118d3bc625484c4914f084410982668ffb1ff44534ee98ba215342378ee51dd2128c2588eef8d521c6a776c3b302de07022cac59b0b2a1f2a775c63508de12ac2a385149dd318cc2a68ee788de1462772c46f0c66153428a4ee38f3e1f12390c65f0cca1d3c38e87dc8e3f1c8432e871e9dc320bc48788189dbf1f2c1e4c837119e245a0e2c6dd0c0d06ee0e285a703750f1e1e48605078d3b760ca81cf040d3b6e11486c304c53b6634486c48ddf1bbc37a866e9daf0c0429e80bd02313b5631881c91d9d3b4e37886f70cdd3b460e982009d9f0fc47624ecd811e06f2765c62b0b7e18243204ec99d923b1e7638b7107322d3a764ca6314b60e5c5264ec7873a0e6c5a44ec5831607c2761c60b0a761312760c62b0a8a171c32240a78146029c3034ebf82960c8275ec209043d) (ReplayFast.packedGroup 6 0x43ae39284faa1cb3ebc0d34f3d84723cf286cc0470d3208ca84bc4a909f540de41288cea067183c8725025862a0e2280dc04508c13fce25585149f6f1c3c1fe87ce90d302643f888689f5b1c3427d4fa7806e00ec2c24f8d833a3e1e02d85ba9ee31c4439d4f2d8086162277cc19700413bde29186e51ddb130c27d890f913e225a481c5cf21b123f61ce909691f718547d348f983363e1a47bc62b204923ce315901a8c6318c47c648eb8c2a3fca466c62b1199238e2b28ef891b718ac77b47218e9a1c8246ac6091f6d234e1ee8fac919f186c81b4349868e0d22461c62b2065087e342821e918319f47b848bf84123cb245ec5cf1dd907ce31881f28c8b18ac3224311841e0c42187c20f061d0c4e107831284df08341374447886e111a224c4370891112e21b844a843b082410e42238412088a27ec62d09f915e62b285788aeb15942ba457b8aca15ea321c62b0c851f2e31787ca83ef18c40fb41ef8c6207ba0fac63103e91f3631787cc8f9318bc3e447d18c5e1f42281c62d0a051406316850089f718b427d44ff8c5a13fa110c2090441086e104821a8ff3233c3fc482b919e20aa3f9c8f70fe521ae47b886a917723f4479488591fa221244dc8eb113521564758854902323ac408481591f22052447c903111d051648181449133240c44c4857921e215a439c87311b52236439888c900b230c402486d91c621b2328c8fb0ca111b647d846c8fe323ec3f8465191a6194245cc8d50ca117ae46085ea911f22fc2f5459d917a167240ac8b90b391fe645d859c88db223c2364145902a0512001c7f900051fd63fa80028fe71fcc00150e98d4208de10582368c7b18ac31e50e7831607c631881f0a1cb171c31fc62b0c7d0df61a7874b029a0df419045838b9a188c2c147cf8c5e1f3a767c6311d9d409e31990269f1318e47c4486f842621ba7b9c2151ee53e0e10a8f829e471a5c7914f3b86a63cea871c6b31e153c2610a8f088467084411944638876118a3a8c56d0ea105462b781508483084c120464b8c66192a2c5c5690b1516162b485848b1315a42c444b5887e12d222fc43b08bd118621d84608a2b18d428a447b887a11ea13bc21504ed145e31a85168a2718d428945198c6a146228dc6350a351f7631b87dc8643085c1904ebf842e3afa102c639040907fe31c81fe9da318e476842018c720802101c6390405221e2e88886a0ff103c83f4fdf8f0e3f7a76ec6391db943860c681bc840f18e4103447188e216ea86fc46f0a9e128a86ec4ab09e53fa620a8fe8a1b718d423785ba86930d041a48e3ca1b306fc0e1816720c13f9e31c8fe6a1af129c05a84f29f771d747dd48878c66187c2a9864a90bb217444350d18eba434286ac1c9203d434e484889d919e22727ddc5650c360f8c7dd48b3916624227ddc7b502c23eea449c89309153f2e3158fca81df03bc0798020905f243c417904ea1a3186c1f18fa68c8318ac32050cf8392413a866c4ab2197187c2a484eca19318cc7c450c78c6206040f850c59f2a10aa861c1532025430643a84288f3b1e743cd866e912b152c276488191f2225240ec81d11f221e4213482d910220b2486c90f0c5e24343e5486191ee21827e1c62f1f853eae7d58591217f163c76f50bd817a3322823c5cf208d42ee06680208aef15942bb50b9817a079a84bc3d502b2425c2164fb182b63ec2836c63120d942de4128876a16b227c40550798c3241e2859c7bf09e13e9e0b08fa6a163010c0ba50af82c2079219ac335065e07923fbc00311861fda844c411211142b630781c9205718c481550478ede411a855c3c72153075c794c2151e51429e0c081a88b0f15a431285869f3b18c43bf859b1f3a0e32852c15303c9428e18a835e9d8b18c41ff8ec4a14315940a98578a09f18c4827509f8baa024409e813b0142036c020803d093a16dc0de509d904a2032459c8cf1165204e4408812913f243c44f509b8f3e3fba79bc03501a506be10a8f36834b06bc2c881a4a13317a42ed81e4a12f06a484ad02110f1160e2b48582a12702f429281189f0b15a47c2509191a221fc216508f87de108a474c8eb11d1422618a9088a11b104c31b8f889e571e347959016a0a3170c82850478ad21894823485b9102216a42cc8eb10b1422e0ad81e4a1130e9c7c950878ad2411a806c63105ea038c8068428a10b3ef443b50838c36056481b900103513cae3d2841103a63cac83f4edf8c5e3b7a7e4c62f1f9142060b483610ed21dc4337416982e205a4010507f8c72066c0e98206a0fb16dc2da838ca0f718943e25079817a078a83bc4ab0c0d41d61ea8426a09718ac306879520950e2e41181e687130e242dc838aa0e720ac46789089dbf3b7c0f850718326173c0df506f8be617d41e54fcd8c723f32836c1f120d73e5c21550698a12040a833cf9508513fa62fa85ed1fd141962088fd6a0c7024477f5061810601dc010505f8aca110c2ba4863921e218a82ec469116f243c45b859ca0b71e1c3c5866ea0b30c341b850578bd23f3a2c3c5cf0b0d21fe440887ea0ab2454452c8eb1149414e03581aca0a3056c0d4501f8c620ffc80f504f87f63b12826c0bd1999412e3e58fdb0c813cae79583cca09318e42098ed0a08f05bc2c350458e063742821c62f08023f0a31ec5c50a7e18f2820c56d0c0d40fe0538020a07b)) (q (ReplayFast.packedGroup 6 0xfec94c52ab8e26347294fc71f253d4aa61fe8d7ea54f1c445e7505d8c5a4172952c559012617442514fb18c2a06147d852a38392431a950c3fd1aa54a7e1fe87111afd4a763328700a53712d4303529981da49240fb52978eba360294acd5106563512949c3b5075e05da770c18b1dc2439a456c8ad0af14a46083855101f91e8e3d187dc9c3f1bac3db4cdd9c3e4a4c9488e5b05363372949c27b05220a3c66f529185060a146754e1fa52238ac66a82891c3d4a469488cd3052a3882948c27f04fa335a0cfc147033d39967458cf305123992947c043251b1a5c119528b83023b8486352898f0a296a7edc7cf1fb618fa943c18b030a28f2942c6ad0d5616ea941ca750b8e2f6a940c693056a08ca0d4c185035149fe5f483ff1609408e0d490230c8149f62178deea4f7110c2bb48b391663e4293cc3cb1e120f1a93bc18115c549d615781aea4e70c0c15f48d791ae210a938c5450c8549be04a83ad03263bfa91ed23d093549b61cc9082a4d7056447b524582b24912934c403062a41ba914c18b245105ee810905082ef05ec004817691b714ec05e88daa4cf056c47b5265a36e1402931c6af048143ce20090f2a4c3001c04b525f91ca40b27eac1810392170c0ad861521ca15e445588b51e4a20b47ea81eea4bb3b147cf891707fe1e14877525b8b82446a92cc7e31681495e0ac839911ed1c2e3fb870a800702f405b8447111a000a92ac03f01a540b617c902ca4a702ac010525181020082927c7e11681493605e8cb4a2c310248b048b98f2a3eea385c70b117120be41788c4a1530c543d2921b0f1a0f1c85487dc91bf1b4c46f524b8392413c79288c51f9549268bc8500a48f40840d35245873206a2921c0a504ed4906765923fa2c62312590c53b0a822c8291ec03b1e8d48ee21f8606a47303b40f7523791a2204c08d4ff988023fe291ac6090c7d48ce79288c5118548c67f68ecaa45f0f243e7522d85f2038c08d522b8d761cf2914c3fb1ff1415e36e80b104ed3f5e2d385a508063f5a433c86710ca3e7c4899056a44f074c84d522587fa0dc2911c31521360d841af814921614886349921f807e08ca90ec6c10d8619ba227c6c3089e126a90dc31524331e941e551ad81ca46b427f521781ca07ba90ac6e5151d484e4468842a4231c5c38a866ea41f1a44230520d804207460e880f903fd3b160e48ec4a3531c343ca8fd923521f3406f83ed0409482e0e481f0a41311ec2dd490f921e1322903c89d122d48163bb92038eba0584900c3e31af946ce8d981eea3ff029c06951fda1261ca426451fb81c607ca8fcc615039215dc47188ab02163c940f951f78d123b648fac65f0ee947ce8ee91f19dea19028f7d0030c8147b605080d2a3d71e943ee51e98b6a128a8f3c193038547962378512a3c701f40c881bca3c3231c885c8251f7a442a8efc5e5099147760e481e4a3b7400c32151d98082117a8ebc5b9037d475630184f2a3a71a5423151d188d2425a8e7c6090b7e14cc2219114a39b03d4010511fa23e15e28e5c4630d2213ca8e4c05f0481471e7f6863ea38b023c0dd48dd91ba1bb28e1c08f0385470618f8750a37f168c2db81c0a37b12ac28d477d88d21df28ddc6991e8d3c5e1ae8f1706cd46e62dc81c2a36f229446551b5831e070a8d9c59909f946c62909096a35f1bbc3e251ad8bce07ba8d5c46f0abd46a67ec889f0f2a1c343e485970a01469e3668700a34b016413151a388821d4c80251a1904a078a8cfd0232065467630087c4a337229448a87cea3331aa438e5197808211828cac8b30f61464e31781850f0a1fe448b87c8a2bf457c48a519189f641543e4518f9f4e09aa8c6c0a101ad462e4888efb0af143968728578a313184c0ae875d0af11fd643887f4a30f11040a98584a30b16640d651838c0213d28c0c03b012d45fe264889b105145f604b917b802205ca8bcc8a510693ffe02e8ffea2ef1e7430350a18ea642828bac7950f9145ce276804108c545c630c88251132078c8b7c5e7098945b601e80d2a2d71e2418b8750a2d317943e45167814e035a8b2c4530939458e7928fd920af415c762516183a60c5483f87a987960f1c3d48f72a2bf229427f515d81c610040fa83c90f95456e01b8096a2b3005c0b95157806a13ba8aac6891db2454e32f8772a2a3227c280514f81563ca28a6c7f11075452e44c88e70e754526370873aa28f1c4c3e750c38ea6430a8a2c6d50a1e12d28a1c46f0a2945063cc87eca27f130439d513d830a0e640d651338ea644ca89dc4af09dd44e623484fca26f0be408d51358d1e1bfa899c4410ae944c62568606a25f028406d4ef9833a3be2896cf9f03e942ce2c1844d216544ae20090aca25306040e481eea24f3bf42ba51258c1e19040e49123918a3c940f751219f1607ba88fcefb118e190288ed05509f5446e22185770986226c458511981be13fa88bc50120aa1f3288ac5771df6231c31f48938c22110c4498576a22713ec39b87fd8ffa23b2888c1950041443e3ca87caa21b074c0ff510ba1321ed2884c6e50e75441e2e38644a20b24143da51038d2a1182880c4ab0a2543fe38480df08d214023bec7110a011dde3be86570eed43f625484fca1f718fc77e8578a1f31acc12050f78b163cd41b350f58fee22e2879d0c721e33e7c48b90ef8e1e1f3a876c68b08c1) (ReplayFast.packedGroup 6 0x38ae6758e2b053e3a1a737c7451e9939b63698693055a1c0270bce191ba61ccc70b4e61855600fc06d4e4587322e22718c96b1246265c4c38937233e267a713c8e911953896005801901a538867108e6d1c8a09ec7424e219c4209f41478e249c4338c41418e6099ef005c1904cd999b2390c1428cf699b30a241418cd899c739ac671829b1c45337e7138e2119be0a1c66b4e21851a3882713ccf91c8e0a147374ce599ca0a2414d8e2699cb33941418cdaa33f14e40c2919ea627001c00b8174a62300140088174a61f08b43b6835ea61b004c00a905aa1f716fc87d530b90262342984c0bd02394c1e65e8283197127ee06080bb13f5388614f8e20a60b02ec4e95303814e45b2980cde3064e364297fc01702f14bf6053923101a54bee01e8178a393186406081e883d71acc8e441e183c217740f552f98d561e4297ac5450a7226ba3d4c1d30f510dce1da83af06e62932966c04500414ad627f85d90c7d0dce1b983af153548fe305863ea3471eec3034f85881a03ba47bc60b0a7218fa1b9c3af06e627cc8d192cd1f96232481088c711320dcc30785c7256a0cd41da83af07520e5491f818511ee06b40a9895f12b62b6c2a28f1d0b9a3e145a980bd25ea11042298ef1085e2d7496184a525ef03ec07c8020a5eb16242c285f30bea10149498f6f07954bce02092f181420352977c7530b054bb605280d48e43010c2c5437386e618dc95a83af15b610344ad87a503a60f2c7e8820301ee1c82975c043008e1612974c6610cce1c72973c65b001619b40b9877520254b9632a871ca5c709043c586b30fb948fe1d783a916910dce1d783a916920c2495a91a3259a0ebc1ca818515b62a6c5b48fcb0f0a23144318fd9080a0ff41ba87cf0596372a107d23f0c81082e105820f06e52d56474873a96272c4c37386e516152c4e5aa86e916254b7e1f281e6a56b0ebc1da8a4d256a4b7c8638f25118a2a6c1d783b5149a468c7e592cca5c30f1c1e581d704ed4b7e1d783a907f62d2295ac3af03922a6a8d0c831017a18648d051a3875e468c54d52078bca13ea8d1c3af07522d243f283af16ce468c1d783350b96187438387e316d227cc3c28795256a3c4c81385510f922d445a98b5d122a22947d651a3866a1f8c383851d0fca0ed41d78395149a2d9c5b481850c361e143ca91a30b922d44443854d16a62d7405e86e5240d468e3ca861b02121c1c96f8b53017a468a96fca4d110e152478e8b5d035a1c3440c8fd90f91468e3ca8a4d0b961874383851d0dca481c5ae854d1e3a06b440d88991f7a13348d187b0a40f12a438684c9240e1f2296cc5cb0c3a4b5c3a58ebf25b11ea63d48202a5bb1a3c3ba52db8b96187496ad00525aa404a96cc7750d2a161296bd013200a052c96ac04502e548be2f985f507993b161ff922f1d894b4e7c08240a5a315842af92cf8b9a3e12676cced03be39fa966c3af16c94b2e16182cf1b814b261648daca50319743625231807a01042c2511d8e2611a4254911d0fa103be96180ef094b4b0c10282030332129203cc08500f200826b9c03f25010cd619a8d73075e48c45b252c5814204028cfd19f20a148c619a83af24624b12963c5c70c814b161d78335076a293295ec1d304054a562d385b7094148c61d48b49030a2d841ca92671535446e91890e6a047060493340f588ee03d428a4d8b8d2a12826a6c6650ef10cc66a6929506620cb46c74d4d9a9a375c1a18d8a866b0cd48118abca0971e148255023a57a0cd41da911b20454b0e0e781950401408e1da8a3107522a8430485bf072a408a960c75d11a9447e304911ea047061481152bf865e0dc295ec3351ae62b0a957d213088d4aa62028202a52706547fb5225830249aa19ad225076a0ea41ca911b25520cd452d818111ed0cd691292a9076a446c0f69293075e0e54943833511ee4aba19ac3b52552446c95f83b5244a07b494392a90c1e446c1ca8a750b7e0cd43f08a82866b07243c283ff1d8a20c441988251df621942bc833506e14aa61da92251ae60ea41ca8b8914f62f6c1fd8ee0a44b48941da911b1ae60ea41ca92a91602462447b52a9a57a4a4c6b983b52236489420283af257e26746a883e317ca1f843cf8fd117ce197c332870f0e364aa295fc185072a23da95ec3a91ae60ed488d9225072a2e247fb817d11ed48961da8a3d080a0ed46b98a7b0752296c94983af2449000e05c8002a44b29d42df8615072a4abc3f08a830f0a190446288631fee074c3cf817d07960c3491252af94ea446c95752bb8a12157a95cc18511ed4ac6290929f895213fa93fc1611af949de3cf83caa403038c17c8118a313061493b511ba2362af40ae8a30a23705640b08a749ae74a4c1da83af07520e54958842f08661f8c3f28d7322362d845ef815907c6354288dc77702b6446c5a492b724022e2a88dc15b0eee446c8c4875d25723c7c94f927f1dc22c1294fcbe903a6080c07b929f17a94ae617c8d4aa5431d3c190518982b64a845b4511b82b63572888c199222135ce3bb8abd15362a845638ac50b8605743c2875d23121e543098d73115622bc7ec89050f921ca43d84fad8a6a12a42348faca1d714d425490eb22354ade5c5875d16914ad62a892b38e1a2d72770c15b0b86072477052b19462293453a81610fca4abe3bb8a810eba4802956c18b08d2))) (q (q (ReplayFast.packedGroup 6 0x25344ab86e9131122b63ae88ac929b1b94373894ca0770ec421a4f77887610fc8654ce38b9618748024c65887e199c21e86610aa2319266cc43b087e187c2ab84ec990b10ec21e85d10ab2024c24e4c8388861bac67f4c7b887619ac32c85cf0b0a40140b7877498e306c42dd473791d21cda632c71b0a25316e38d851a98ab10ec21f856b0c4a468c8024c1599b2338a604c59b03e1300e10c8cdf053a33925f7c3bf0c0d2cc631b856b087a25fe3c68b3092f31e7c303497792ee1484299897892ef25fc2938976967b10ec21e80910baa1272598c1930b752bb61ea8aec964b0894181826a95db058430a8f8e95cb0e2411c823b1eae3c141e54adf844a0d7a259c0f109661452449c4690c321724221815b0aee224c455889f21d52b5629e9108959f18742c24a47817602f456649e38b02118a4f0c00502e523ae2e188ea8f730bfc4ed47b38f66176c3dc49db8dce1cea4e5c6350c72276c56780e71395276e07680e313c11fae2d985a10126070a086c9db15ca17b408486350c722fbc615810d0fd5276e4ed8c03182a2bb42f68adf0c6e18e421a83ed13c62c9456a49e393c62b7c31b8b25148e42b454a4b258c6a18dc387903a93c72b7c31a86370c662cf481e8b3093b72b7c601863313b630244f149db982a16cc2d081c315be300c60a8aed0bda025404789dd0b8a18e44e5863713d210d44dc860f041e100c4ed4b238c6a18cc62a8b23166214ac5924b238a5e15045914c558c6a18cc4f189e10a4e2772608c1c91821314e3218fed03e5313e41c8919228d312e2ed85e920552b9660a85ed0c6a18e46258ae501424cec1304c4b8bda2b7c6258f83267d312e2f69368988f0d9c3478c3f86ba1d2c3b94c33986630fc631828f188d30fe13e8c4e986731ac625828318c130561d78aec980717b49b34beb98f62fac147829d18e12fae625829718a51196020869108c92dce333827695db2b7c9aa8b1f0bda30ac6178acb04fa0a5c6139275187d2b2e6158c2f052a2fba2fbc069023917b62fc85f70bda2b2c1f683cc95972b2c2f68c3315da18d431c8c0f0612040a565c5ed159631949a4934295972dcc2f6d35515be0c8c2fb93710bda4ccc369934925c209dc5f5831b001e006c0528c851596314463c8c151906300c14d82e118b6090432986ff26821eac7bb4c0b98160a6c62a4acb8bda4dc45658adf26921b4c2fb92e1063609dc00d8c85014a4d82642c255190917b62f69371185e30cc61f8acb18420a845f7803f06123c32565cadf269a2fac565534d95be18dc20083fb17d62c72621c35107952b2e31b863915aa0ff456545eda6e22b7c2f68f83269a30cc9a98c42a6df2e949abc7131735321636982150b5e16c412186930d7219ba2f6d3710bee17e41e585ed26922b7c369827700360c6c10a85af0b624dbc34982550cde090c35c4c098b66168464245ed95be4d5458f8bf306a617b257cc0e301ce2be25f9d35717fe2fcc14e8c08a69b18d431c934ca6e310c45fa536f95be4d549b08b1e984330bc61f829d18414db610b8215079d49d6052927486ef1e141bb536b8dbe19ba9b4cc2b181e0b0c6135367985630bc1478c2091e723cc2154c4f84f6313a9b2c00b01b531ee63d8c6b0526313a9b1c24b07214d865f78c21053630ba9afd35f17f62ffc1478bf2a6bf4d7c6258295189d4d7e148829b18d54d5e9ab829f053631ea9aec315082d4d6e4028840a6b319743805357989e0a84629535588322fd298ac4a90f2a4c529a9c2e3181d3fbe1a583ca97d717e42fb8fee95bf2fd456f80b5044a0c0c1d782b726922fac99fcc0f18560b3c6214beba67e02ac5f58260a6a30ebc21a534385b6320a642c3b32385315e3418c178e8a1d823f5c103181d17b62fb85ed0f8a1faa608c7951f5508fe11f838e9803013c11b4bf58c6e18cc3f64ae58c6a18e45724adf95be4d246214beb8c6a18e402a810695bf2b7c5f58bf5055e18d431c82cf1822040c0918c0098231ca460b4c018e5e1ca46424bf595be2fac31a8639058a0b2c1678c571822017c050810697d72b7c1768225056e0b2c1678bf5267e2faa56fc5af0b6218dc31985b30b422b7c6159343054e300421887eca68730ac56f86350c722dcc6018c652692320c16d934d18292dce2188aed8c6e18e49a1841695cb047c0814adf844a17e42fb83ed079a0f2c18a8c2b0c6e0aa41538aed15be10041fa927316e52b7e57686370c722b9493983f715bd2bb631b863907fa0fec1f7927315d94d3e3d587e6a69b0484081534b874e070a9a4c6350c6e1c7a9a3c6f30cdd1fae31b86330fd54d160e4860f03c54d0e2fc85f7268548d62df9234a6870c541e7484d90e621329a0c02d04354cfe31a8639267b02ac99dc05f020d0dde0c583ff10ce0dda99cc339067a392294bc161252d4cde0d8819ea66b0d7c2c0835ca6671b4c1548f72a663126479a532f911a201a996c5d3204d4cae38987cca6531c44993c52d09fd4c962e981bea6471d2c19052f1806a047c9784ba78a722e9a990c5230a522ea25d3c52d0a7e2e9a98fc6cd0df945de3139176a63b05240548020a6371714322531980be4b8a98bc58d0b3218fc7f681f0a62b14b4386919b0f92163c2cb863f233f46dc27d519b922a245c452900309f6163431f4e878e1a3eb43c2919a9d0b173c041816d0379) (ReplayFast.packedGroup 6 0x8547ab54678b52181a03dc44d0b9a3d8403d849ca8cb113424f5463819e04f2a30c8cd1f814ce630f854926724402a2fc5490c9551762ac8706a8b7174c3255459894e13eaa2bc45719c55156050813ca8a7177432054518c1a19028cfc5e508d2149c8cf544f87ea0bdc83645078c6e1e340c991eb0a0e16ea7bec5851efa404aa26c3f503e5512e20c87eea893185c3db85e50985511e47489069e8b3d142dd544583924032a21c1c907ea07c28bfc0bd22fe42e287ec52121f9510640988b4a87f50c430353ef915622c47ec889b27de1f2a238c78f08e1473615591cca2cf09e48b34d8b8baa02541d98225237e30fc1b38f171b154e662539398a87b1e3420891eaa877064c1d681c0a8733d842dd543788de153c50c54358eda1d9c337449b88de15342e8923d09361a54a0f87c4a6f70bf49bd54338dd23332a12cf35284a1182a18c7a51e320f3436ec6dd096950be180842ca85b0bd408c542b862a2b7a265d41109953dd62e58f74a8531744237854d09393d8621e8f60a84f14dc08e54258d220ae2a11c80b023550862e592311d4948f62a6846f0ba248f49c0541f8d221a1c24d541d8d7601a49c0541b90f210aaa0cc6bb04cd505e7938118a82b12a429184c2a827154407a541188821d4c671540f8aa21c1a456c15d1159503634386c4920321dc2f48900a6bb0f3c9ae83cca8171dac809506b85ea41aaa04c54f1dcd501e29180ed2709501629180ed03ee45e49c254038cb619b43ba51f58ca647d2a00ce9f068638fa9ffc6590cd61dd29fec66b0ee54fee12084750d66146a9ddc65327754df6330866b0f224df29fcc65b0cc61b129fbc6590cc21b129fad2850d8921be130886f04d5316e330843d0cce10fc62d53f38cb6198c10982110d8a098a9f8c0a127d14fbe2f284c4a7db064c1c853eb85521c0a9f4c05501f946ee02391baa7cf1ba439f486790ce0ffc1b853e5834632929f1c043274d4f860a9822506cd4f7e05080fca7bb196c334870081034694040826aa7b73cd467153d9830245729ebc7470eea194c3c84ea9a1da47dc6714ea58b963dd48818ace893312647d384609cfb3aa473e87331d494f567ec8fb6a53b195c94e53d38422085415b44cd84d648749e844c7898e176426650f78ede43da9e8c26b04c21abc76c53cf8862378a9e6c435080e1f9a9e5c22524e54f2621a840b0fcd43b624b90eca78f052c1a68320a78b052c1e553c38a0a181a9e0c6cf0fb94efe36986fca77b1a1c36293bb8cba1bf29dcc5a50b4e0e32239c473010212829dbc6550cca1dd29dad3a925b93a9e7538de8a767195433287729d4f35640d18ca09d470ac43814e7b9cf63a8c3968ea6a71f098c9c7826aa7630acc38153af8b42181a9d6c74b27294eae34786910b154ea632b86650df9466e25485210e26466c3e7523f8a4248fa9d3c6930465473605280d681e303c48e653a584e20f329d1c6eb07c21eca9d0c4770a353d7631a846f1eb941664329058a34b4694135539f8eee35da27bc5a509ed4e765928225234b469404b42f181c60bc408c539b8ca609028d5c4a12356127a9ccc0df0a354e5e23784b2a24f14cc22191270c7d4e5634b8774a727145c28d846f0ac51e8e347931f0f461bf278cc6370f4a3c641e650f7a1ee404a9c8c5630a2543de2e690f6a71f01641204d4d8caa35329c6c21106b94e2e2f481f2a7133e9c0de47fd8e224e143fe873aa70f14f438893850ffa2b529c2c711253d42168428428a707001400380fca70317442a68fbea0d7038c1fa906b03e949468bc84fca3bf054c3a983669a6b34d43db48e791ca239c7ec88990f9634d62ed91de807748742e8854d08de126c251803b24a134b637287b29a4b34d469282831a594dfe1d2822504c14df621e856b0b754dee374873aa6f303140658020a1c3173c0b390e0a3af0c640a84cf399e615cc65a4151831a05427a3c5a523ad3a2e10b8213071d3a067408e8b0ae635aa50cc4a3093a1a2c7a3492f8baa02540de492d8a7a14e42918a1880eb1594308888e80e724b44978020800301cc0008074a697064c9a553778e1a4dd63e79055253d4dce0c9808f26e30eb40e15369832201fc0de51438a9e450a9b3c78d0f0e0c829b0c5d10a9a192a9aac2050406169c2fa864aa673168c32553378aa2192c2d185a70a2a180c0ff527b8c2249ea85cc619217149160c29244a28b17c48a2500d87ea4032592c3af16491fae1da87eaa64314b49904e6f865239ba7dbc7851f6d43ee30490faa43706540ff51dd86824ce22b3c411243511b630791dc828b159c0a24439887211b2469c1c911a5278e34a89e29fa71e547e9522780ae4cda730c0a51cc13f5e1d18fd6843f103c91342098412087a460c02f11811d3e3a686650cbe1c743a787dca22b16fc3049114a6a7063c7fb4acf8b962b3a947c35b251d3f7e18d8fdea69b0eac0c99324a40f1c3490387cca07b058481e5343906e07ca9a0c63d0a7e232c474873e95cb0c54116822b15c93d762b48f5ca67f149c23484faa677181c8a2c0ad228941963c69064a5c3064c04a88bc8923016c248847a9ddb12a47764ef78952185c77b4c3f987e0d9a8f9d0d10bd23eea884c1d30c721e7c3138606a1d701ac89b50cb831e070c7f39060a07b18242df91f2a013153c59e4957a012106c20e8dc6929b)) (q (ReplayFast.packedGroup 6 0x56760a48172ab370fdc8775599831e4432875c54321d5544604a93808a831504a884ff587de3fd2acbc373076d56563c687dca2d3140427f859722d1564e07b93370be217d428a85b703fd55963e790550a05558629791ad118a5584ab254b983ea07cc2cc859b0bce17a428190550fa147f6254852501ca186405e81c903de52e44188835113220448fe5591831e0812ac7c0250ce61304ac6c487088d562e15693a6a3b7476c7db4b91821254ac2a18b909abf35d46bb83451abd56261f990671fa5561e1f8818b039220daac2c301212249c2ac1c6e51bed3ed62c78fb4ab031b4c7b9557f82b64a2aabec1c3049610d2abdc60f0c8155e606c904caaef056c318550b83ea07cc2c8950aa35b227c79291aca56b20d495a88a50b1a1402ab2c6430c8a1764ab255758c1a190aab9c013003203f2ab8c335076d4e162919384a28b180c8a2552583aa54922bac5bf0ae947063c491c0a4f7170493d53698baa4da290dc1cf24352b961088ae4a5fb15a497e52e7803a4b9a88ec51f223949b60c2926ca1cb170c8724fd1a9963f42449c523112552dea5b84eeaadf12b436f477b86a61d2c3bd556d918a16562008594aab310043879558aad70fe43868c08aa2718dca8955418d663dfa9c5c18b2a811656792938b0b2955a65eb916316f9559e0559472aacb1644a5c55638802410c9c5c0e3271555862ee8642a9730394a5c84feaabf0fd47e0555d87ea0bd407182eaaab7458caa9531b8a824c6a486c90d10e955664628c099e4a3f643e687cf0bd23022aabc6970ef53fe61f0953e8b2b3f6479284010b2a3fe266bc29919ad55563ae94a2aaa723143214c7fa4523fb43214c0b981631fa346c68d2aa3010c119553d8b0254f2aa7d28f27c61f12aa6c5e72651552e3d8833b0f6d55262d48514a9e30f6ca7846518ca21d82903c7cf0b2e481aaa3c0ed16b954d60769534a25b4cac48b80ed225955168db84fca74312ac9d04c4b88021c3c62587cd122e400c7cf92c70bba431aaa1c5c703020ffc3c2820f1896177476f55418f0a3b7aa9fc6e70f6d476e8ed8916aa7b44d427a553b8d2a13b2a9cc401265554de0c081f49e030ecc780542d81c650b29cbc54f272d473601f91ccaa6b0fd40fa5533812609aaa98c4af016548ee2b5923aaa3f547c48b552f8a8a1912a96c0b50bed54ae29f8545140154a6358871caa4f13d427884ab0ac1549618e8150a71b085c9c655238956145aa90c6fb0f89467627884f30b0246722bac6090ae9519e25594670a353c0604a8f00aa3f400c32250778c6a41daa8ec4590b0928760768a1caa37221446c5519895a09da8d6c0e523594f9e17f93e6a29312ac2a3951509e61c248a451ada35a1664280551781c643aaa8ac4ab0a8e4792a89c4ab0e2e4102a88c06b0235543e034943aaa1b07cc1748859106941063378f052081542e2ee863eaa1312a48d9c0e523654ad641a8f25114a231495a482f905e18fa8f8c60f23e24d12a48c3b3292140fe2d68191207d541e23a85baaa0b0f7c8e44a198b6e2864022849ca337182c8cd51b98b4a46e2a81c15b0af1540629484faa9ff416c3ee53f98df6033ca5a48a3814e036a2f0c5351f5a1c342548469114646442f08814914f4fe445354fd850e36d27e4cfc929be109aa7dc70f1ba553e633f821ca9ef4de409949e3808a278aa7ac23900cd53ce28e8706a9e30bf421454ef90fa400c98d50ab8f1a42aaa76c8cd085153ae29f8644a9d318ec3f651038b0a440c80951b188d24c6c462889f236147be8f7887ca907189c06786fb2905539e8b591aea3af05948eb54c187665302a72c18b07e207d2024c5d502da0122285c1930f1a1044a7091eb0c6e1e7c2b486250b9e2cc42dd8f570d6211ec2858606a9c70c740bc54e1842e084c1c954df90ee209484c54dd9c4e1cf2a6dc76f1ee953663a98f74a9af1d948e0441f8836107c6e454d5860a04eaa69c7db1bfd534606f8eeaa99f255c6f754cda4221f72a65c217042a0f1aa31c55528c541ee3b7907aa1ef189487b54c98392513aa63c3f51fe9510e0c09442a98b03d47ab54c3880207caa60c225292952fe3c6841123d60e4c87183d0a97b1a443479004a97700f40ba54b9915220e40f75469882251a2855c4110ace0c5485591eaa96f1a4437f54b5844a0c1415f54b38dce37da375c61b07ca1baca4494b1a0e61edaa57c63b0fdd3fce2a58ff2a95b1d4c2c454ab8cba1bfaa54c6690dfd529e38882e8a94b116427754a387c251d2456c613115952862aa844d09dd40ae306902aa7930e8c9e4534185e64d02a4fc429216e079aa4ec18103162972a4dc0bd0886238aa4cc0290441525e3a98adea3af07548eb51cba39613baa4ac08f060a070ca49c26b04c206449315491811205ac0dd506d87e2062c836548fa50a3b62a46c03702e9522e2ab87068ca3194447854898c3203040f354879e4e046aa0bd41703e552161fa90aca90712ac2a584f2844719e41114fa3874e3e8aa40c271079d51fe0e483dd201951f63428222a8f70e9483254798176079aa3bc4190fd151d637387b2a8e7017c07e5471a4620352a08c4c328221ec2024c4531f4e48c49758048a8df0bdc41bc83703e151b6372861b017a14f40f38d35905220b444d890b1a69474628f91d0a8d70fd407682f7268551a618a8567078e) (q (ReplayFast.packedGroup 6 0x1fc4441844aabfb00d404b95fb801e0352afcc61f0a9213baafbc61502b6078a89cc52b227157d63128606abe7189ca3355f188321fb28ecc6210fd1382623e84430a6e33248ec8e08abdf0f9468855ed8ba60ec40b78f3d037557ae04481c0abd3038ca6155e5a616190aa16d1fb1e4e50b296fc0bb25bd022e112808aa9430e540df51fb87ea47eaa0dc3f7233505a6810941a80f7579430185f50aaa4b3ca508f6102925674063807b02d1579e1ea903cabcb180c2fa855508a2033427752f389be4bcaaf1c5090e3d5436071950ca757063c9d5558d842e084c1c450938cee56326a0c1d30f4a104c1e64d3d8952424c27e4c939a8234f42438c92a99f1c3ca6794c68d0f1a1c37e55e18c46113427655df8802410c1e4920aabbb0eccaedc0951dfd576618a8403204a0d7caebc24308693f8e7f18fcaabab042c0d355d3839241b2ae8c0a301a9573e00980190201573610b821507a1572e0de825b037d572626187250915571e17c8a08ab8b1c445ae4425868e1092ae1d4cd15b557060568100a99b2c143ae8afa8f431e84a66406d911a201c036497f8c6e25faa55c653295556fe9d99134ab7b2e8c5ce875d169d52663419498aa5316ec36a9528a07f063481f53c383f64f0aaddc2f50392038c9a154018b9206a274ac5d326e538f67c590ae9abf036431380a68693357c1a494009c6f0d1471b4e39865e38ca194ce3d06520cfc71c4e3d9c7a0ccc74a55b988063afa045c303164a098c02c92e280ff01fc04593a580423d5c9d255b787aa0e5c7cc50af8c2a42ba288c5110205546e31386fb1dc519d60138675090e15cc2248f6daa361afa75ec02918023db475e515f8e26039c8af87c8ab6b227c7ec90970b2e1f22a2fc61f28bd54fe30d83e52a7d56ce29c8642ab5f0f94a44529988d24a62ad2c7951f8541d61cb9074ab274f5446251efa3de10a2ab4c3f52a1307241ee8836a99f302443a54c1862a525a429c3dd0f2a214a898d1310cdd518e99d87dca757174c9d59590a79f1e141f98fc8a75756bc100537990fe3fd29bbc70f18113f1e0c8807f1dfd214e1cd8fc68fef1fdc42950c187f23024860536b9f4e440a79ec61d1f4e3a926d1c0c901a200824abd4cb0f4a1e341e68f3d1ead107ea678957083e3782687cde11a1e371c13e8297052a368a687cd0f1b1a0a74141829b1b4737a46d992751981343e6d18cc105120a846d98de92666343c9b593ce9b4700fc12183091b4647b47868d0f05a636ca9b5c2dd0486368a9a2d3ab0b16404c27485cd232d4b263ed871e8bfb15ac2b685fb0bfa4daa672cce51aa237ec1a08de099cb33946a7833b1ab9339619c83471bd912ee25d8485088d337e13c8700917f0a7445f46c98d9209ba669d10d082d1d363a68dd3259234723a6c74d059e0b846d0474d9a1a0b2c68441ff81a6028c0ff467999be3394150828b19a50d963a3874d06c9058e0a08162844319e4110431186da0c42978d2f325e212720d4c39b03514c5e0c581f4a0a7172482952cb87fe3a1a865c6e505ee1ff20e7c18f0386432c09381cf03fd164e37284a90c361c343ca862f08d23eb48c888a10b2622647de888f099207743db527f913e3c940e49508a4a31544ac9513b81da0fd40f9931724a144860c880f303fd3d8604885d50c4611349678555009212740b38f61018e44ea433c78510cd438629193769ec70a1c7b150098036003406b4c5586aa3afa4c5c011002e04024c0c7a50fcd1fae1da809103763bfc0c9818d0fd61754a609495044e05e24bcc7e1158d24fe3ae927e927b072489186429257072488d47eb8fd602441838929876a249e108821304c11faea2e8091060e518c2ea897920121fac1da93731dfe06ecad2817d02a64f3421d8625086a40141f687e118aa1efc0e383bf057602d449389291302262ca02893e92531984333871921c224a4388893c92534d14890882301da55a2493c9271252501449550e1928e44849658dd292f30244870897926f206441da9062a24307248909344ab63183c9a2931d904a231c3214979876a25e40488307027a15649e64c538392314a4bcc091060e04f42a781330ad2189402483b51dfe06ecad285b30322041c98e80ad12f154360e484012a194cbead1930ba61604627d0cfa11ee90c4642288211802193c18840018cee121c000932f088d56be0e181bf00aa00dc98e54d98ade15a40bc543f8fba1f9a9c4c5cf02da4e22843c7db1ba5335e003810099ab335c66a4e9f8826074c3d28637287d123e2c88599091d3a6697193190332081a74bc5cf210d391e48587b49c7f100c71d8315078e0e241ae835f047608e40b487710ed209d43374e3b88062b92719ce331c763a6419b8e969c6738cc72483271d3d38ce192832b1c7d30e661b8c390c0d24363ca83f903920f7441b84290b362432715c89f1fb245a2678c61307ba55da66dc15329b1030e289851708ee03f204cc0990185335e66b8cdb051e0a4467c4cdb99ae33c414d8e2a99af0a7414f829319d5335666d8cd719aa0a847154cd7852e335a66dce3319b60a5472355ad9b3a35142b98d92ab573e0490455a988323b221bac78506e9569e0ac8630ab4b063c77f51b3913e3c948d955a38c1614ec32155a191ca23b444f90030c8619142ec858d09f5567e254852501ce13fc849d0b52125) (ReplayFast.packedGroup 6 0xfe48b4509fa11a1fa250cd45d110e174c2ac909f012210cc0e18a19037545a6386916901ca52e275dcb271d762912946c3012519510629180df0ff94a3638f830b0e22374a843d0670f993aee4438ebb210e3c4c06c8b2b1526279458f80bd06024a2e1858cbea10f3aec3109087167d492629e90bca10f2a4c44386210e06421c06c8b2b0dca4a2a843c8871656191c5498b1f110e1884381861d0dca38442918b3324a22b448438b38a42f0fe43b14ebb964e1f9459f92491526485c3f18b410dca1f9444387031d764a34966d25116653aee37287e5110e1c0c3f184f90a461c3494685590e3e3aea946c0d9251741344f25249910e2caa90bca93148a49643f28ad1167e45f63ca8b178302577a566c1c9203e2c5c38186e51641291e08480d915a6291c56687030dca333288ec3a32bb142d63c283fd2239429e234870d01ca492490b5093873a05748534b358a9a2cd281ac5c92069421e1fa8cf0a1070fd43b14fb1a5d64a327b6c2130422098a7b2c615211523d647a95aa9d2f0e6c7d84e5b82b601ac93d944126112c86084957891b3072407188d893bb2c844ef853313b934be77a90b8838b07141e8484d8c26213262ac74b18a9327680081a6991300dc8be4c178122418c7e381bb031a4b32417c60f039220ba600c02b2125236617c80bd282d223620583908a5701ac23480e70a56046c85a850090e70904134484d8b8215e240bc1ef118a201e2c8863e83730fec0dc47f19ca234bc1698e5a88bf011422f47638392170cabf46bf8b8e49120dcc61b07c6569a0d9c1b9036616ea350c4410c2a584233dc6152aed12ee0e4818121050c460e4928a85030bd4389959e83f707ec05482518186040a011c6e129fa008cb1c411189be43b2013c1a31939008e013802305020a2c37082792c5e37c46e482551bea04443988df2822304bc26f80d880db0134015867d090a12ec088806c82c7173c80241419b520b4c68b40d79a1a374c6e58dcd210e578a013c67d00460a0414594fd0dc209e4b1c962f1b9200fc1298255048632646fa8da50056121c35082d31a22028409080d7096e3db48494023a9fa361c6da82971b5e09546de82431b3e1a840138db904a6325401580230cfa11f435f88d9110a1ba48494027a9fa361c0138c9504a62232013c2511b6653f46c3804704f21a641198323004611f40b18dc3251e0d4c6a48db51b62009c0d18297028236bc1218d9f009e3222128d4fd1b0e09444464163a9fa361c0b18d9f048622320b1c67b29fa361c011847d009e058c6a48027034601c440388731b6a0a5c6d782551eca36f20b1c67b29fa361c13c80470d3208cc011847d06a236d46d8829706da36bc12a8dbd0d4221348744023a9fa361c37082790fe232544468255048609446de8d9f1b6619cc35080231b721a640238463046615c419181631b860c441a88db51b621ebc1b68763180221144784311808e09e434c823302c6118c79a86231d2e35240d18a65091236ec26f962e82c70c8c023869908c615c44f183531a9236c401381a30282058c188881680472234a7e8d8704aa36f41218d9f0d421fc464a804f04a236cc13c802b090e36d40118323182e370c94783531a9236c40d18141191301c41888800982f0c8c24386730f5e19d435f8d4911b20d4445d8c171b61008e37094fd1b0e1fc4446825104aa36f46da8c95090e36cc0118dc306762d42516c6230e411fc63f8888d9b5e0a5c6da47f1a9fa094c6c3428d812e026e00780d2804709e49478697251a487c011804700723224b128a2d04aa090c128828d1b7e356470596351c2a3a9c6d5820d013610dc350804f00e2200442287f1180205041b48f3b1bb90a361468d491b7236f46d98d9f090e563c0d1804f111a201c0384c899962588c6668cc71912095412182510cfa332c65d8cc1090e013c0d18071100622143748446ac5f58bc6618cbd05163332b1ccd871b320a2c6c75637ac6e53f614e94fcac6f36fc1418df6945b32841468c94850b0a146c3829b1b690a1614482851b1d213642686be935f26bc05f80c1135526be4d780bb145958c6b1880bb017e2ac2b1ace15090e382ab19cdbd051237d2b17d62f1b7e0a246fb562f85420a346da5629ac4e58bcb145631942a03044e3562fac560a54b16c27f1b6958ae661827d197958a6b138daf197e0a246e4562784f20362b12d62505320a346d756259b7e09fc6e85623997e33341408cbcac4347ec7cb94c6891f21e44409021091e414a906c18f29220eccaee81c3037e157403e8165241953b60e483dd0c1e53b2b0fc3f9181145a641c8919106a2294072870d22d1410eaf483c92085558e48888312ac5112634284492427484c104561d88d2445ab0dc9150f995836b06927a8e43011c3904ee187e20e6c7705619a22216eab0bc3ab0f1a0e42b0ac595101648b2b09c309011e04caa77c4690a56140288bc713222d45aea77842a8f97072441b84290b3621d443b8fd9104a42643e5479b8f3645aa70fc61b07ca387ab08c15b0aed583e0268183034d5836455960b913e4742b04c18103920fe476f5607a092104c3d285b928c6080a869d0d30f6d132e414882d1136242c3db87b30bca132ab02c3070869540e30a9502a7b31e549ec5105915e17a4882560387ba10b2b00c7650f3e3afc1e555ff816e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f344b5839b1982096c12e84a09923263c3918d1f1a2a25cc48e8923126e003400d80150c3e221c4bd809700d6429c4a380ff1921429e21f856b1f9a4424ad3896b134a1e9442989a8991f24dc48e8987017a003400d80d5131e1c8c2988923002a25ec04b855d191d345600a801b0202263c48e8d1f2246422c4a38d150fc626a268ac7c7126e072439189230302247468f898f0cce198438c853123fa1c348538d3f1a2a261a891c0df01ca251c845c1d32551347e48e898f01ce006c00a81012116251c4c792e91a3d34ee38983fd1a75347e95e8d1d0826347a845c91d0e46248c4cf898f0a5e03940c089370392448c8194723931e422c3918947133e24dc307891d0a5e039449e891d126e205c384818b12d650f468fc7131351205e30781c90a5e039495a91ad102d1c8e48e908b128e005400d80ff0e4534562a9897a8e47263c07286670cc234544d48723255534562e9843b0cd615ac21e86590fbe25fc49b89a52b1e25ac0e4861b132e1dcc1fd904f1a2a347c68988310ae6101c41281e507ba25ca845c01b002a0404acc4c9181ca3242738c60f2115398e06786fe991f01ac6474e5f8c4a10ec006801f2c6a1612685c2411a13342468582d51a3938a67388e63051e38a2711ce6b1cbe0a3c711563d8e223472b1dc5d526e558e60c79062ac6f17544bf5635ac4a4012ae4c8f7236e47428d8c52d246a232444088c7113218242e284690952110cae491b0ac6710ec006801f159e338cb12c76f02e5588e2b5843d0b9e25fa893cacf251e338a750c5bf224d300e2e28527105d19e660186789caf395c1b68ea09c6f38ccb0e8e3706515876719833b0651471e8e3920aabb31e7cad355bb8b860f5c45655ab8b9e1612ad3c63903a648eaac7c61d18f53046b1b963891f717043ae88fa967b100460849778a3a2cf44bb51a183924684905530ba61618faa6ac6252009526619f94989def11a42218ef6a3c3024ca6a477b87c63f2c0ac91e08d2f1a5c3bd5583ac66332a66bc179000a335aaaec89b098953f60a988daa9f70e640ac8d4ea097171c82554e79aa2068c64c5351a4f209dc966c66506414a663a78320a4c70984931826a9e37090478d528d86124d4292bc62720ed466e0c29256a10f035c59d4ebb87363fd24f4c2f7210d1a863c283fd2335035e59f89e90d4242544dc92510fbe1f9458f83ef01ae409c75d528b922a22948e84ebb96822ccc7438b2a81af1f7c4dc85a7221a2d0475d80d6a12b1a844f48b3f0fca2c7c3ef89e5251642544dc528b93ca2c7c31087df0ba656645a0864b0616578c17a94faa49321e47fa4ef5830a3bd284ad249148a2d040c2830107e64252924c39b1489481e3c28b408d431a8458c51d982fa08128b4c53d11b14256215909520a53bd603585c9073606b60b481ac93d31a8459f89e915a2476477a8a4516320fc41cd87df299e2d0277acb19137218843f287df0ba64cb458f8b410c962cac77a85511d0e2cca896cfd92b3527a659f86a113d2279458c8ad10c42174c325851d0fca2c7c3ef89b91dea062c5498b41039256dc3c2916322d23b7c58888971666176c2f290470a922ce45958443017a13124f4cb3f0d421f944dc8b1f0fbe2b445a089e5148a2c640c09163073627a277ac3f107f22c72350cb3f0d421f7c5a0479b8ece1e6a4a8c3c92bd11a8659f86a112a229143f28193163e0fdc4f28a93075a1c3c7e68ad1039256ecaf483d5106a20e4588885912320c54aae87cf046a1dfc1c749518d423a5452246a1967e1a849244651aa06584434086508d433bd44dc86a113ca0bd42a192068d433bd4568818113720fdc3e3870f05ee533c6048395073a22ac58889510d422ccc89685290bd24a62350c9b90aa21c1c59c86a1165649ec0ad8a928d4318842a8864b0b461c1c59c89b90b923c3c255812115261a84277495192a225544dc85c90c42374c38f85510f3e0c54383864b1b9a2a4c59c85a50b4e14d4a81838f16561d4c11d94e6a493476459f520795a22794071859500d6508a8ecc7e5163d42a6073961c9deb41fc06b89b91d77150c29492cd13c9035e38787c70fca2c7c1fb82f701be035c1859251025234be38f8e129687180c2764b378f120c7c1c64b359a5e568a597c0bd2b463bd40f04b2d866e365258dc3ab23cd2b4e3c2941a959b55f48124a95880e42a2523c0e3224927a640c905293cf14c48b449df9fb2227c3868531240d26e675d8b2713722a4c4438a1901b21f9438189df13ce27a43f18b2e93d302f466687e30dca2d0a4f3c7e313d1277e50c89e5110e1f944ef9353148d277e4438a1901b21f949378887159a2c6c59689e7031647f459a49b9964e26e454989df13ca277c4438b1f0602036459580bd2515279e4f3924916592a3e2f490b893bf1f1c8ec8f1293732c9c75d89b929fa3c4c310909f15a126e65938b1f137218843ef936113d24a3459b49b9964e3aec44389df163e2a3c4f389b907ba1c0cac14a8f910e53f44ef80d9163e2b4c54a8b43017a2a3a569ca93163e02f4547908d15a52a3e1ee8cc293bf2c7c54789df165a0f74180957986163722a7ec88716562c7ca7e86212af155fe1f8818b2a1155e658f88870e062a4c59f957787ba560aa7ec5d326c23c4c325851d166627945498d3d81ca0c048fe85991a794c069808dd8a2d3) (ReplayFast.packedGroup 6 0x434c264565b8ee2404a941d2830b7e170c53d4495892a175ab2cc2d11b49595e3928df4acab172c96a5653a3da0014962517b800a45eab28c0cf09e543462df90d0ac9f08ec1c85159800e45629edd39527b5593647a8392ac973e041c94d358c3642e437280bd1a6959260738d36ac8f057496048ad8b8622b2b22c68b0d124012b21c399171559063bb95bd1af95136a268ffca10b42143db563f8f321fbab1ec5cb1ef958ee3ae8b82ac6b017c96950c38c361e4c2f988251f7a079486187b4a96f52dc38151738a9212ac8b990dcac670cec19c88d4ac2f0e9c0e056118f5651da436c3670f7e311a3b9c56d0ad21dca424c86d109155de0ef83e6aaa71b3434787bf0dfd54f62d6859f038554763ae8b38a75f1b3438e535b88621f6c6695343806e33ca8eec59f275d1f2e1ea87ca846308c41af505f83921e5482141fb8a2607ec286471b8ca6195438d4e398a1a144a71bc0a128e538ce793922c802b005400d80fc9c2f170482f4ba9975214f429c8a0c9753282c2a28ba897df0f740e493428a1b18d42d4850d0c0d0d2605580fc80e30d2403891dd1ac20cfc6be432997de0ca471948d99536385c5a989f311b22b6a6b1c011002e03f25f7ce391c6d01c61a491dd066e0cec6b140298052086c9ad807087830f045f75513804a044c0374cf3829605d2677ccf319dd48660e99218943b038c50e550387f2533aa11c2f50b2a038ca114ffb85fe3fea000c02b000124f6307893ca70f0be49c34209806608227e9c5bf1fa511260198448a9d7064cb0b4f3d8b86584262bc5cb1e790cce1998c569ec719fc7b14ea18c163a82225c6850895237e15688dea5e71b34805412382464bca9f8c11f27e150862e19502917f0d0c45f53378f4e508262dcc5b0941319663284a0a28b03dc99b46dd8bf64512058c0b10db93dde7bb84a0a9af1c54a89539d86064e722f0c62f0bc152569b99494a86317c4a18449b8c42126a001c43700054676312919ca97f1e94a5f45078822141a040c00501011ff629187fca70f039c9c34ae5874a2b92a33c63528cd4f9e29e93e690cf062c4334f1983ae3c6292dc61124b552c62e294eaa8431e24a6b532f8c3a5082225c033089541563e4905529dd389e39e8e272469471e30791c6a2ff14ec99749078c32241c2f385e5296242e2483c619017a13248bf889b0bd2241c3db54c39016204479288cb2a1551e60e492dea0db0c04836842b0bba513643e900324e14ffe1ec94789d0b063c74280eea7ef00d48f651c18f4e4702104c685255e082297ac7db2bc5385e5a9853d13e5299e311951c936318e430385ad04011cb697a89b10a7a299a252c215000e006c05584a48e53385c9fb87290e5a38529fbcdd10e4a373a98ac4f30ac2114427a52e9a5d236b41628d9ea5d30b2c1608dc098a7183c62952aba09216e480b52a9880a491e07b92bca4730fdcad251fd85f6470e1ec8428920705e40108191120546b630a80b902be078a89dc22507660982891c0ed2899447e18a8adf04ed429e307877aa12f089478b504b8c4654f2569c6670cb22b4a81bc4a90a4244ea7fdc0bb02310d6e802835b0b093f8e1a883530b153f8621d800d003e05cc9ff85889fa7056c88f4e638c4a576266cc71307ee1f3a316c8c50c7d07661da91c280eb474445088990c3212a431684432c1a01d40ec84c495a733647318ad29d2707240f94e7187e60f747e9891910fe3ff272cc0231ba1340605f8d0082f705ec43c48f78b8e3aec7f088f69aab38acaa94d3d8a42182c2c785970c7e46dc84b4d1f81da1c446a14d1787de3fea649c60b2629263e7f6957492ab03b4a614135816a037c034813491c70f7c81e4723918e2094933841b1ce115ae0ad81a8894310fc2b5872311c6251c88489a5094224dc30d898f1f9a25ac4aa80cf25d22b4c4cf852d23b626a43f78413206247aa569c43b087e155c30f84ee92ab238c4a384a10e462b4c00d866704ee255400a86611f9a090421f856b2212196401186ff1b7e36ac16982c11a3604846e84c9187fa412a569c4a111c6251c00d866704ee255400a86611f9a090421f856b0e4644244d2898f0876196437f92e90e221b9c17984f11cb239d4749855502520b4c098897b27ee324a471c93715a6248c0c08723094210ec006843f003e0724648899f0aae409c30f948b110e16f4277899702ea25ec05a815b11c657dc6aa8827090a491a68ac60f1a2a323a648cad31246183c6488d159e4a23149634c9195a6248c647898e92ef40dc46347238e4625dc4cf86330ba62b4c4a3818f1f9a42349be4ad3931e3244333801b0cc200540f681070e3a58f24bbc937131e261c3918ad3128e072400d8015131e12844c3872315a6041c4a389770c7632442548d171a2a58ec2ad4d1592d6413c8bc932895a74d4c846897313523f34569896a9923037c0769599128d1c8e4c78987095212844918723133e148449b9033118a3c9444f8c8f128e3f344b5932901be4af4202841312e62b4c4d44c8f8302072491c4c8587ba0e6c1f78fe28e4724dc49189870e4625cc642852312f6224c4cb96330fc626942c989a88e47248c4c386670cb232144bd8893132e58cc4d286fd2aed12864c7843b001a10f400d891d0e46248c68f89371a2a25cc29883011922261c06a8c8f1a7a02f42e88947197e)) (q (ReplayFast.packedGroup 6 0x381c5e448939c4649443838ff70b4e409c5eb8be1158e224c5e44e238646494425081a117721744789945d0ab2221c3f285f30bea05dc3bb8feb2ae210147fb95cd01de16dc043849d237601c2703c55911262ee2700c5d3031e06f26ecc61f20ed143603085a90c0e1434ae0444ba426112a6d3c4a10c6a48ea67ec67125f533a654d8b5116ca2b6c2e291c697ff173c0da936a97f7388c5ff828317f52ffe5ff8e4299cf1d1c3c84cb5876a4712645c3af1ae531c6002800f01b531ae2d185a50d71068e65a8c8b034633a2631cf57079d31863cf83ce97ff388c13e8e2e97f739ac13d8e829487290c587cb0f17ef0a0c1478dae961f362413e8d869487363c460cdb504f63722445c43d087e144c250475186323d3a263c0a5098d0d963cf831b0ece0d943a846118c22385a427d01926890076005801d02ea4e32420c01926c920eea108fa925451dd6732877519fa09fc7394775852a09f467347418e8231ac5fd828918c11d063a08c63052a2fda3a0c27f04fa2ffa338c0170012036a263c03501b50b261648e4e87cf15a4afa41b7836e5364638437b802200140bc4347894203ba1a2c5cf05b50cfe29a8443098d0cb6011832f065a3742197c0231b7d0cb613d8d9883ff00d49fb81fe85b7189486c8fb129a90b16312858a85633ec480242ad8d9a3bba111c0170012034a10ec00725fd08662d685ab071908263299152813f4564ace929a805b101c6f78407013e36440168e0323fe1f841048e070f5e2cfc1818225044e10d41b983b5068e0cbc6a98f531bb10826203809f1b2247fc10483731bc610d4181824304a64a3c6d38c9b1aa606ec0d18a41152a0d4c521836d1bb10826203809f1b2230c43f087a50c6e0c8c9d693b7078e41bc1e58dd92cfa59bc0ea832d076a089c0b98d52813f101c111809f060610d41b983450412381a04fc223080e027c700802d1c0619fc8ff87e1167e1ebc703868904120dcc10e8de3086a20ec420825f06120934410888b1b4e0ab43ba82b106aa0862158cc9b1bc6354c0dd81a314890ab63a0874b1e9a3762111c4071bdd027e2038def080e00b470191ff0fc2027c70383450f5e0dcc02c8b3e813f101c0168e030cfe47fc20c820906e6087421a883b107e21041818309109e21c444583e7013e331411195771aa5027e61887251c0a3e0c6db8d41245e1b2478c809f01a64e0c6894223880e1f8c1b9843506120c0c0168e0323fe1e9410c874b06aa3f4458789d915921cc4b4a4219880e00b47018c310fc21e9431b83c720de59bc98193b3198a15c42c088c11bf9082610c967b06560d0c1d48dd91aa6052c7b7402d8fc2101c3d2802d1bde08246c882ad05620f1c1e6843506964eb4703822706e60ed41a3959d1aa50826203802d1bde1f8402c820906e60c8c19592dd0e963762104c407005a01646f78e07068a0dca02cc303086900b68ff840718621f843d28637167e1c0c25b82c51b22016436992752cde1bfc8059135198a188c27084e70ce23804703802d2a3a37fc6fe822309064aba02cc407058a36443f091ff0e0612dc6db82db0d9a4bccaa986ff1c02194c348871d1bfa01646d38209090637fc16985091a2501662038e0123fe1e9402c911d067e0dec1e3433f9c0e378c19f8b1080b34b8c02c8209090e326a16dc4070f4a50f470282d505b6369c98c8d12858b101c3f0869311be1bfc6db86cd1c0a0b541628da70486372a8ffc7e1080e487c701969911be5a64203921f1c0609e46188db723fe33141448deea3ff101c3d28637007e35cc946922f23fd5a662038d912d3236dc1418deead33101c6c8921f1c0649d4662829b1bdd487e203921f1b220a746f7521f880e008c13c8def0542331405282770caa487c9469254ad2f151462954eb881653aab4ac0e318a55a4e0c085c7238d5a466a482d11a8d48de2a292371d815a3e3928cca9faf333c16f8cba9aaf35646ad87251aad2b367eb819315995a3634e8f7ead17037cb44c26d05d15a1e0e38566ad0b151439f568382de06ea684d68305c23422b41cdc11b5a0b4c68e568185aa36daacfc1d307994a86388959ea053062ca02493d81c6062c49e4f518cbe3d426cec8e50e7535161e392a107990cf66a28de11b1e0cf46a84d459a8a36341a18d4e9a8b0cdc19c8d44867740a46ce8345067636326cecded066e3672a90c6272a4159fe30181d51eb613d26edcd951bce0c9c6ed567d9bde378c1928dd8acf737bc6f183371b21020e04181baacf31bec3139526acef039c88b567582c215e286fc5d521bd335e4c58cd69dbf062c76f50d38a7a1b948695673800a0dcc184822b24c559a61849262912b12ac44a48079016204479288cb100e07ba8b7c7a507a1217605e882b113a45bc85c46ed8c3614f405e86e521a642e233ec67d2cd22174376510d831e443488484af020201548da567197123b2c5c14cf382ee33cc1af566f84ee59b682b81d70c0d37166e28dd9083a375a7aac0a71ea959ae78c8276a8171894a0555eb876657aa885c61b2215406e671901b1ee949261cd81a9204249228c2c5c9110240848c2848ca433104c90c56698cfa00bc223566781560402798c25309ba3cc412a84a2a6b3194c9ac56658c4e13cab31c121258959863119076acbf18849b0565d890a082298ec60f263a0782869c5e70bd2) (q (ReplayFast.packedGroup 6 0x83c76285c50e121c345d8951517993d460e4860f08023eac3ca925d1709266e1fd8b848c5b2af43168fcd133629d47e588c51e4a2e747a6d44315f53bbe1ea9006979f5534467499b8c5a3f344cd4afd85f20b9a4cdc62d133629d431d8bbf1f9623147928afd18ae2f3c57f8a9506064f225e7d12901be0e8c201831504320e241e392690fce50f454a8f1920ca1b64871911f044a0c0c0cb8eeb06ba05d401b93d095fb29d44cd8b610ef73f2c307877b118e20940e488cf17bd1dee57e94cd0ef5266e53a862d177e3f347e588c51e4a100ca65879f0fc2189c62b8aff133644a464780df01c62f3c50f84ab0a961454a9180f50b5211d47a890770dde39ee7ab80cd09e5315e8958afa973f10043184b3d87ea0bdca764abf8c1e2cf2552cf2324e528ee3878a3b08023024462957b0b22163c878920a8c5b18b462b8a751cf62e0c5cf8abf154a171c7779450990b031c85d4b9f973e32145ce4f2784d23fbc1324b9f973e3c5e7e58eef91a221fc75d4e7b97062af473d840503a618ec3f387a51a82486474c8e2f25563ae62528f289d534b7c742c5e92a7d39ee53a8fcb118a3c94732d0cf15f5390e8678afc9c5f0cd4181822501163c5c711d34304c1315e55e8a7518ae2e0a316c62d157a29d45c18fcb11a221fc75d8b9c9a3f0bf48e14c579f96232481086bf16c128be3c283f320ea44b443a462d9a3e23e43cf8bbf0c4e18b420281d3040626c425384ab157a037c7e588c5113e315c5bd870d264d18b6202879f03a6189c31d9283145e183c3164e078a8a476a316c2031362037c2558a6f0e1a14b4715862c9a3f1f8468f8893170e2b049258afe9a3f29d455e8c5722562b8262bd5931f952c3694a8204961702ec0f048f98fc22f82449c7e114f121ce2a2956d0c851af605d83df03cd123e200937683070fec016417f88261e940e985b70b6a16a4a31820482af0f74a17887b102221e4810830100d6123c82981a5023a461435e817f0306055caff486587ca37da3e4c70f05ee430238cc09121bd178646683d51f81123e035848f2c0512ee2a180e32a2e0e1e7939128870b0afc15b94bd277d073e38f874c835702c41e040f3880610d204fc0f30c3a1c1ca4585cb28ba0c241b9809f0356073c1c2901b0ca6591488e8309271d0e160d5877109324f420e7d45d0b961874a45809f03560c2407983730fc61c1c2a885690c662b3c671876927a210d409381cf070a422c91343858bc2523c13141cf8fc6172c2b486330e3e1d341c2838711e906ae79a835a813f517430e830901e60dcc0e787070aa2522c3f285cb0ad218cc43281ab1d4a12eca2e948b01e60c240e787070aa204b404f8e430c3a1f9444987070a3a1f8c66a8b0b162a2cfc7328b0c8bc323d47c08790813f1c1ca2e948b0b961874079837306121f9443281ab1d4a073c2a885690c66027a25dc26b013f3cd404f93da839f5174a4580f32bda2d4ca2e87e529161f8c383855101e657b45b4851d16ce39945ae41aba5d6463a079c1cf0fca522c19180f303560ed471741ab8e0e15443f1861d28ba1f94a45832301e64f6c32f86650e32172c44985e110ca2f2437287c9171a0c2473d839915060764047819110e503cea2e861d29161f8c38387e50646224c2f088650aa22f5c5e486e50f922e341848bb901e609ac0348c57011e054c54185c9073206140d58e7b10321c24b0540f38fc651745dc85e1072a0ed454185c901e62c1c25d8ac68f9351743f2948b0c3a219470388930fc6319438385510b9615a431993731c460ea418487c904d62c1c7d388f890cb18742e591f72c8a406a3e4c30917ae09ac38f81271a3d073e2f0945d0fca522c1918e070fc6319438385510b961f240e78e85177a2bdc30b86e50f624dcc5be47b18f2a1e140c583ff1f9e24444898fbd10ca1ec43db954b257d3a162e587070fc63194a2e87e529160c8c70387c9039e17843ca851d1cca2eac57984691d511f26742948b28ba1c1c28e85e11cca2eac23487c90f2a3f345798ea9880203b488b4e858f921784a45861d28ba1f9419188930e0e15443f18bbd0dca1c3c2018fcd15ee1c7c2008eb88f931c3c383855128ba522c28e85e11d0a2df45de86170f0a1e5419187c912223ef47fc8e4316653a163ca870d1cca2ddc5d58a690f0a11a42e485dfa322177c8c94e658e1a1e5430b86e5095256d444b88ff2821178619187070aa21f8ca4587e528ba2edc5f48bc717aa3a1454085c91cca2e2c3c285e09ccb1f94a2e861d29160ea418488931d521aec7178e4304d6035c7328c569d531f943f18be90e0e15445ea945d176e522c5e3851d09521c3423491130dd2390c59f4e858fca1f8c5f4948b178e1c1c2a88bd528ba2edc1918e0718ca172c0e78b0525964dcc5c54e838e1e1c445ec4e6b8162181a2f0c1850bc1399680c8cd49c870c243f2948b1c5e1874a2e88930e0e15442e585690c6649cc15c80cb265e04b405883c11d5205cc21a82650022051c1d492d29c5f1c1c2a8861d0b9651742b486331c473cd497593db159e027e67186650e92027a703c65b2806406a0e7ce85085e073a449c5cb276a52f480d40f39c46224c23e832324a212840d08fcd2526422c2028ff70fca03cc09481270b4e381c30e92e72caa03bc8fa91f725d609041324e07a4a2155c5eb8be1158e) (ReplayFast.packedGroup 6 0x2efc30f8ff505ee21d443d889f102223a45708a1f02ae2ec42e885531c5e113c5e64ae195c24122732c3dd285e42dc376444faa2a11bc22794d69c87186c74293fe9c5f1c4429880e70e7613fc08c86e121ad383ea8a846f089e48420abc54302ad34d653c8fcd15f62f7c53a818119270bdcab44affa8f62b862d3902694f300745ce4a19a80e45e464748f9a1c61c748b784ad0d9a39ea3fec0df05ee1ff236fc7ef003b007455e44b189621b7a178c2f101c6201a3bdc7890719007600e935315f6414c50c877b14f22efa3bdca1920a62efc3bd86190a72190c4628f25219e2e0a3bdc01d14320724829877b11f22efc30c83ab080610d429c83070c86231c4128b3929120f7c5b048f98fc24d4c5df861911f22bfc29c8acd23b62b8253cca1f017a14ecad188d11026480247ccbbf159a072430c88f90a722efa4cdc5d5131f0244a1b48f98c862314792904f17051dee00e935315f61dec50c8a7914ed1dee8298bbf003a286447c935315f62b349a98f511336324c3bd8539131d324e5668a7983062e0a50cca1914f1315e97682b894f329e485d801d26a62f7c8a98afa97bb06440e14b87a8aa04ea5c2c6e9167d29e600e83ab0326100c85d8acd0fce174c9a68b1b006e464253bc63b0fcd295e0b5808294331f945ed48e7aada568a449c22529291e8e3f58a18803b007455e41239e4a100495140ef800a57ea00ed053177e03bc50f80bd003a224c7e687e50fc614f40918a7714f2295c37287850b270be438783fd11ce1cea091d053177e03bc50f853d017a224c00e84051da206642db908b0fca1f8c2c987a3024617c4323922f217a144c1538f7f24ea1aa46e68e110e66383a091c01d1126422c3f184051da206640779053177e287c05e87e50b261e8c07c85a704f2192c9b095e317c21c3c66795fd0246035401f8ca31c1a366c03584488f472d6438f92c5199d164e50f8bbf017a1c0c06c87a30dca4132077c01d20a6224c3f181d324a231942028ed10b6e169c3f28bbf170a17cc32395cd01de2f842c98087093a0104184813c8b27164c5e64b85803a224c2028ed10b4e422c3258129066a10d22c9c5931761224e00e87e511252dee200916896c7452c2644b598e1e4a9a449c89314e929ce05e838781c60e1c9004a3b87f645a2449c01d0fc62f8457d917d17bd164e5ef85230b251e8e38180d92866035a00ecabd003a1e8c4498a7320a62efc30c853914763f348ed8a5695b302f48bf4a3b8f4629cc00e8a3b11251e8e00e87a30fc2414c5df8bdb1f9a2b648298bbf143e14ec30c8be123b62e0a56ccfcd1f9623147ec889f080a1f8495e92a901be2dec537cfb717c1292e9c9855e8f472f6c00e87e118ae2f82100c78521e500768298629003a2e1c3d18a7314ee292c1f18bbf0c3214e41008a1f017a434c69a4201880a074c31c8bbf257a080495485ad14de324c53c87a526764aaa3d1cb8715b21e8c5ee8b8523362d8a3d1cb8715b200748298bbf17b63f2c46288c9113e40845ac87a3143d2d6620292bd2552037c5bd86bf270a2d625bdd38516f5387e1f189078dca14f44834b8794ea2f7c00e8ad917b61f9c8298bbf1f96231c10c8b39080a074c3d292191d3238ba56ccfcd00391e8e5b0815907c62cba00ec01d14e91dee57f90cf170d180630086030795007600e87e684333ef441295af0bd2387a00ed0530c522f6c00e82191f9623147928e4317090866829862917b600747e588c51e4a2efc7328fcb119623a42e3821915c100763bd8fcb119623a42e39053177e00745b18ad9043342b40c091852249007620383a31fe22a5400e827104e6086488f865927f908661d18403062a08647f8878d287a2a548328f190db23be488f8e3b0f460d7401e9272a30b14e43729117859a0b8c39d5053a0a61f948c29053110e187c3f18bdf17c22bec5d887951f9a3fdc8458b830b4e037c3c290270c96287c2a491171799461682987e520a61f8c8c28abd2326454c5ef51938ba64d341d5819308062c6c01b8acd232305e418e918faafa0e228c2cabd20a61f8c5ef8be122fa29d28a9cbe121aa2e0a896c1c921e52b361d88403159925464a890ee9c8f20b43a98e468f7354fca2387b8a13b4d3458d815300d2078484e811ca227444c6f751178e1a4152889c4311b9143c630d953f20e64b7a86fc4bb176142ee3f18bdaa0a712dc803c62d17b53fe60788eea98ff151463f4fef8c1e49c217dc0bb05f6527a7e7c66900413ec605a82bc8c5b18b455e48dda4523fb4a97467385ee0fdc38790ef2472347c3e6873d0e761e043c187970ce6237249ec0ed0ef921ce91995e88c5b18b4439893d15f64234a744fab8ea6442a49ec8730c5a2efc49e8b9d0c76362c84487ec9b1707243078b610bc30fd42f0493d9f562e7449e8b830c1e0fd476a8f25118a55ec5ef85c507ba53b45d88f8f05de054c6c58b38927b2e747d583f51706072430788cd127a347c50f93f916713eae5ce8b612b6e2e0a5f1c51b094121ce5df862d26a62bec5f183ab08062b345f1887311f13e4e071854505f202ecaf248f996c218ec3bb83ab08061f9c19d8ce51f26010ca71487391f2183c7d48873143d3ea61d584031edf0c2421a4be39ede2f8c9a98afa97c72e0c0c18be0927b151449e499b97c6266c0164f6fa6a62bec5c1860f0f0a)))) (q (q (ReplayFast.packedGroup 6 0x2df4a208b768547056c2e182a30e4749245c542a38826074c3d28e9902b603e430a857107ba1c8c17b872d072a0a8c11292191c4635aa151c2f707ba2c6437387fd13fa02ec0f0882910aa0a8c1368d408ffb2b84822472d87ba10b443b88251f7a078484c953f016a1edc58c86e1057e48641a58e768e470f745c1441d9f16448a1abc15b1a9d0cce5828ee1171504960cd947a81f315c4941861501f204941998177083a10441ab82ed0d361c8c0c088fd16c91a6e5808adb0c820e741ea9090883b29ec51e95e714990d5e0ad8d4b1aa610746a84333824a03e42b892830c2a0ccc176869b08220d5a34dca7b147a19040e483f5118a2334792842b24160e540be906486af10643c6908f0fde426c2fa81d71fe23ca41548ee30ea650847e988ab1cca2c02199c12508220ccc1ca841e866703e40928369082210643f787ab06663f1451e433382b60bdc6e38d4b06460d5c1ac834d1b1237546e2874506663ce4187412581f2049412bc3f507de2b8a092c5712506095c0ad9189024a0c449338b0084af29ec51e892b14b504961cd8b890e462b8a07ccfcd083203e495581d308261e9464b82572b520edc74c8d410db2049418582a51bfd095e20c841303a603e43f78d4124320c6c17687a52b9a325c2b886d919360e541a5834f04b6095c1858a751da21294154951b02fa066408087fd1c62484434d84411e4e29ec52d8a650e5a3ebe1f7916a9e4f18548288faf1e79095e18282569937104c0e987a5083203e43f78d411d32486418c8c970ae2326c1858a751da2129411281990202099c28789b10f8252341b34c9b81f2350436c841303a61e9474c8c97024b049415282579ee64af2092c267024a4af207ccfcd01f210641db8c9a81f3074c20987a5192e3a6407c8c9b04ae3c9a64dc413083d03e69558c970826074c3d28e991e4e3504ae680f9010a0d1e923834681f329d407c80552ccd325e7e684191936325cad483b704aa37fe2b881771a9e0cf46fec15b1499326e7e68419192e56a41db90d6992f4aac826857103a6104c3d295cd0d52095420c825d04be4b0c6a092bd1da21b6478593330a1e14248a785ad0fde03dc88489b104f20a9c3e08fdf06ce05d40068045243a325c86f841b1bfa37fc64d84851751437e6c78cc31be632646fb90df1be1325e64b8cc11bce36346f48de521bf1304b2e50d785ee371a826d04d044a42169558a75229e3502826d2ab210a03e482650bb9aa237c42b98dfa81f31c5420c86370c2a1e9420981d320923f3453a8d410b5a1fbc06f80f90a1e09dc88486072432107c3e1831b278e0afc05a90bb14f626cc17a872d2bc942ee0ad82f71a95414e8299016a11f58fc3ee5085a55641343ed9246a0a7104c2dc820487a3104c0e983d0a09b1aa47858d40a00f134c27186069fe700440c692089f073e0c66a4bb18cbe2ec22fbc15303be17dc0dd4e7fa422040a728ce771cfe0dbc7284f2f9e5e3d8a379c7a50c6e16b42db819100423d5c13884af0192181c1e782bd01660c6c37986f909c2040c33787170a253efe073853105d6046c39e823500d250627cec3f512551ece83987b29ea30fc40c588369deb058496041a9873606a48108879211d362e7f691fa97c30fd433d4bdf81ce4ca25edc3ef1de92f362098ed103324af4b338d409763199438e4b8382b6170c0d4902110f22d625b0c0f71fe518a6314933a96b30bdc1f7842896730bdcabf47238302072485687231f952bee29c873a903b0e6c40e81a894df0bdc3729084943f1b9439c49959f7a22643728d2d0ae651223e7c1d101f703ec010462d8b3e3762227c44f003a2e7431685d305ee1f3c8468be107ee265450f8fcd2b322e0c5ac80df1f6e517c48a8bbf10223b5a4cad32d24a22efc5e68fcd2b322e0c06f89938f0a43824c8c71101ce53ba3e7cb9d05ee174c31989931322265457d81c907ea29bc5f0870f0f922434a67961f07b20f545ef887511ca2ce45b086210f3e475c5ed8a1f2bd2279c8b4950d10722f345df826d1232152437d935d0f9e3edc33990dd0bfe075c3bf8b830a8603440c9943917612f6e1ca85d3112529be1fa82f70fbe2f7c1ee957f170610446f7462d803a2e742278bdb0c5a183c29c8643118a3c947ec8d8b17063b5457d908d14dd362e5ed860f003a2e7431685390c8623147ec8f25089e064c7e68afb0392362c1fa83a721120c545f08f9d21dd2d662e98633031e4df400e95990e3e2d64ae78dd318821fa4ae5862119ae192c742c3b3221a48324a8c40112a129d620992bc91ef02f4900444f94ea3a1447b8a79089e0e6c7fa88751fb23edc3ef8be09e9b21d47fa4e8594ea2e0c7e68a79089e23dc3ef8be1132e264c3d58afb039206041fc920b106220cc7928825204221d468f80d729920e541ce8b610f360c541128adf06ba44b4aef81530b1e176c0d381e300d202d42668305143e45a486f8887177d133615b827309993996792944291ef29d47328a79200e23dc5ed4e7b860a3c9a732ca7514f22e0c5ed8fcb118a3c947e68f4c9a6b0be495047fd882635049559049257a169c0cc92bb1f7e599a36fc5291c25113e69a8a7917be29d45c183dd0736214c7cc8be115f61b7c209844f0dca399450f9251257a1ff45e6444f94ea2e0c4298be107360f747cc8afb132a26440e989971326) (ReplayFast.packedGroup 6 0xfd417b8bef01be3b9428b8b510a6a534a0edc03b02be01343ef8b67265a2d4c8468adb07ba148c0ed8b49287a1c2477b8b510ab237ca0edc1c907ba18547678f8f132a20c20afcbd107420f540b08c9703b6512c01d8615207a3b2c4e988c70a8a56145978825263a44541cb8af302be02d42208ae315a249bcb3c43a1992e013456d81c916ca076c4f986151b1649c20edc1db07aa05845e885bf192e512c01d8615207a3b2c46a8943128e231c46888cb0ea60bdc4128efb10fe23a4214842d03c215dc5ac83ed072a02d42208ae303261e34a1e91c107221c2435983a10dda2bca1d0c6270dde13d444a84ad0e39076e64b804d15b60fd40e48bd1289600ec0d0861503b63b2c466911b118a232c5a48f2510ae23a40c9878d082250f4749870901d20bdc68f94c716220e54a41839116a608d429c82e50e761b24428886b07412f460268b6507aa325c580899d839242bc41288772abd116e31386ef08b613b2376c539227d10765b3947f15b5076e20e83d5039240f40ed90ae883b07240268b6516ba3b2c7f69122809b00ec844804c85df448c5e841db883a2f42026c04d0fbe076c026803b05de0f745c5908d160a3b544188835104a3bec452881111d2089437c8a2505ea0ecc8468b050392174c2b88a3b178e187c4348e2f17aa12ac3768153188e0d9ca9d8c3e8ddb18540f180b50dd921a62a4855317aa24f45db46ed876626944d185711c5e2f5425590dd09de311c220816b0af6472c3a98fdf1c1d0bbe0ed803b009a1bb437c89fd288a0bba376cc97009a076c43482f72b0e2c144e98b5910ee20943768af30076174ca2f810311272bdc0738d1090d300ec37cc5d3083d17de2e0949a883f0ecc44942a38df24d1a0edc04d007618540aa81db16320a8c177d08d15c50a8e17781c907ea5114a4f89fd01824cb45bb41db83b6013210cc6e90dce2f1a0edc03b0c2a42340aa81db179a561c5688b0513a62d64151887683b7055499681db03bb3e3c7cc8153072a47120edcad1160a2bcc5ac821910ed05561ec83dd01ad01360aa83dd10d2325c01d86150ae201344b3896b2ce22b8c5c588c5118e072464f8f25104a47ec6e289fc809b05541ee8869192e00ec30a899d0b7e190446288c711a23c94412887f10263b541f78b05193e0ecc1128dc713a60bd4215841f0a8a01342fb85bf11aa236c3a9951b15e501364e98545128a25042df86150c82234440988c5113e1e9431b81c70bce07740ed804d17be046446a8cb91b222bdc06f875305661f6caf993930be23b8a20fc3dd160a25144a085bf0c2a190446388250ae2107c6c48545009a375437d886d29fa2bca6eac2bf057202d41dc8fdd03c501362df86150c82234440988c71df6072c0e681dd03b6046408e88d50aee0134015914d2931371e4a389430c2a0ecc1128dc5060a023c9fc81db24c62bcc8e7819120c62bba4cec03b23ae05541ee8869192e18542b8899d133e2c045f281c91daa20c44128c9f076608946e28a21292228ec5e0951b0de61db4aed8bb308c6150cb3c80b5285937161d98225060a023c89d9263047a3b4c15f82b9016a09cc0f1943527c1327e3b38fde82ab0c8c64b8c9f0ae22e24b388ae3118a231c1fa8f25104a05547f24c9f992e185464f85bf0c82234443f8b58993f2c0464dc1c905ee3d42434cc9710d20f6458c8ad11f3a2cea434c61510d216fc32088c51e4a326c177825723dd21a65c48b01167607241778f5082bf11b498281e082ab00ec0d08615039211b476a920b1d26079c0aa815f12d225941d0818910d1326e58c8ed515a1325e846803a979b0bd417789e486c705acaf540f98eee24fa01dc363007603e42b884110fbe2a045e68a3d192e05dc526877707ea4a5a64bc363179a28f401d80f90fbe2a041fa82f7193e54221b1c3630b8603e43ef8bcd192e0f748f98be115b5325e2e18b67160a0f540e49093200242ba5e6cfcd00750d8e1b18bcd007603e4208943d0fbe1c2458282f72106510c1fa8395106a40947f88859046a09b4172436380762f341b18c9b00760e54832817d07ba056c07c861505ee2f84a1e870913a6325c4138829204223a481a8ad515de2bfe4438af286c700ec18a8c9b072a104430a815b07ba325c41388af28421d4c81282f715fe0d8c1218d4a95ff2f3401d8c9b05ee0e54832819702fa0c54208907d277250f438483dd02b6170c07c86150ae205d4022803715fe159c0e388eb03ca1d4c411882710522b7c7929021115e23a40d38f3d1b8a1474242849d28862bba6e2c9db0e761b945954c9b9936327e0be947a99370f740ad861520a2206c4128c97ad0e07925e6c12500752e0e0ad8d5086af01ac2a18c9e807700ec1ab8a4d02c210641db95a90ae205dc07c8b830e5b15c43d5875d273d0d5e2b8803b02ee10641db95a906ad00ee01d8a5b01f21cb451e928707e20bdca848b838fbe2a0249ec52912791cb620987df15020fbc1ee8dee8e47037c199c70920a50a8e4128fbd1c8500ee01d80f905462b8c1fa8cf10fbe0cca151c15b0b86492201dc0f90fbe056c2e1872301f21f7c15182ed08261e940e995cd02b6170c20c83dd03521cb46a08305055209cc1538271243227f418d8319179a25ac01d8b750a86396c5bb88558c3e1ff62a490dc8e5b0bb4209830b1632494457086e7257a)) (q (ReplayFast.packedGroup 6 0xf540aa8a4d03522b6c90b8421060a352a0bdc11707ee05ea3e8c1771aa106a67e68ec903511e0e0b08dfc82f72b6c0bd8a3c8d072b6c5828a3d0f2a56ea098c1171bfe18543fe83dd02aa04c448d891d144a1a0c4d983f70e1e1e0c4e981c9132a533c6e2961f072a27f44558797862a1f423c1c5d30f3e18843198f892b32192c97a8c4127863a12341c7fd026237fc0aa83dd144a0c8c08b814313fa087c1fb89d30ec620ec1ca94c0826337fc08b803b116607b41fc86830ba6106417b87e90c42192c2a8871f0e1e174c7028dd3082e04c49a5468391662bb408b81c91bfe055430a8305044a1a0c18a83a5132a1c3c3e8961f11551a0e08b83f903da0f6401d841914b625a44b28417225a060441d82f71c5a1e0c3c095df1ebe1a0c3cb88d695db497408b48b39bfe055437c8dff02aa0f746ff803b18ca0c8c08b8615060a0894576815b0b86050c5f0886b1f9a0e9418a879b28560fdc4a187d10ea61c3c45588b51fb220b43e688b32b3521ae4358ae297c32c147e68b8a95db28f4435d25105ee1c3c38f8dd28ffb045c3fe816910d6274c08b8fcd17de27f2435cdff022e00ec43585d32c222c1438786210c9637e42a8871e90d737fc2e988278766023c8da416982d2045c3fec1c9205d09be52d92891dbd082e5e683a5285505a608b816903e226ca0b4c1171bfe07c451e83f705ee49447e68a712512082a0a1c8530285045e01d89a7135237fc31986150ae2106408b8b07039205a41ea83dd02aa2da45f486210f3e09bc54186f9144e0c041fa91fb2c4245a44188835072a2f2441288a5102223a437d951b0eda1d9c3fe85531c5e2f5c77590dd270640fc23791d70ba618cc1128e3d082e01fca88886f25f20a9c2dd85ff26b91ff65dc88eb127a2f5a137c03b1dc22e3418a83f5210620ec1ca949682d300ec08b8b071c1e00ec08b8b0702d22da45768b8d17c22a0c74a8dfe82d300ec08b8b0702d2383a0eec6fb0ff905a66ff803b022e2c1c5f08a830ba6072430a932d179205a45c6934b1f4602440a9886b177105a630a81dc822f37fc01d811707aa0f740aa8b6917d2087c3108b8d05ee0fbc0b48a83031e174c8eb95990c96037c28e86f9144e09bc43d88111dae046c5e480692a3638041ac81c284df063c4d389a91fea0e540b5c363044a48348da87cf0df601f496296670579045e01d8827144e37fc13785d3022e058430a90c92b323f341f680df171a41d443a8877113e20940b54827807609bc6ff932d179249445eb81171f9a3e24acc8b8d07da037c83a8875113e4e12137c11700762a0c1ce83230ae205dc0b0841903533f341db8d4e82bf388c5e4411780762da46ff861502be289c17a81171506063c2e990c92b320fb406f842910ea21dc44f882502d6054c1d981be82d707940f085e7017a2f24a2f888717ae44e45dc41178076057c51382f50c2a056c2e181a9171a0c5410f840f20fe2fa406f826f0ea60e94a15907d27722d0405d81e1104e20a445788111e7a046408b84410a3a1214034849d1771057e0e9803b134e26a46ff8fcd171a0fbc0af8a8323ae063c8908fe720c200840b58e009ccb3f345c44e4387ee103c83f8ff101be0bdc38796889c7b475c0c9831506ba054c0b581e3047e3ec23a2c74506bd08fe13982710cde00843c7823e84631db411847f78fee3a82718c7531c2d388e2218bb89c1f51145134dff807657c266cc153011e50ea2b5c29f19850dd61fb8ffc8417419c66c41438c5e170c2b28e97030a15ac1cd878507e63c9c40c881b204222dc21b868110c63f6477d83750416050c1b84dd587ee05ea167d0af10463c940f987cb059e587a6e3c0f72b3105ee1ce83d502b63f24213859b02f537163c28ec49b3b40b447288ed1fb220ac3e685e920f1362e2388ed2992f02149314bef9f6e3e545ac46a7aa36415c88441438d4e050a5e8c10903920fe417d49e9832201dc0e1465182b622541ea870f07ee170c30a959b0f9a166c3c187810bd21e5c32888b1116a23a443f87ff105a19cc0d381132bed23c671e95e88f970fe40b087ca91d7187c8b942fb82aa0bec84a48218a621c344ef8d9c8bd705842f547d1844a2b7c3a2d0a106b91b2e2a491008bd70f5444a431387ee03aa137c61504dd050e3a285c30c5e18542b286510ec21e5c47887d110421b2c18981430bd51fde8ef927a82d315ac1cd816885d7069c06f91d885cb0554585909484df23ac882942083e3056c44a40eb87ba18543ae8fb5117103a638781c903e2577c41a87930f2e21644ce838f046a0bac17280eb01d21fdc137499d833a3be47ab9480932b0fe42c8858f03e20f24acd48b38b3617a487281e300d202d4266489585ee0fdc02694df085121ae7d2927a903b22cc2bc46ed82c210761ea841c8ad7170c2b5441d872e4f3a1d0c7851f91076e38783f70f2a27a20afc15b0b862072026c70f07ee27a201dc03b0fbe057a01dc3a107aa26742b8804d07420f540b081db00764234ae18b0513a6442c8f9830110ee17042168aef072e49bc57143a182be1f7c0ed804d13e600ec846841c83b7076c1ea803b02be1f7c996908d009a0e840e48aed215e20b44858e9517164adc6968b7687430f542b8804d02be1f7c3bb95c31bf5076e01d815f0fbe4cb484685d3009a2d9c56d8b5303b62d742a8864b0be2) (q (ReplayFast.packedGroup 6 0x3f023c0c10301c634423a1c3f120d91cce1cd95d28ddb05b453346dd87ea5182341c39b1f3119468628fb68bd71e141f9839b1f9115ee4c58edc8a6f11ec788452185aa37e225ac61b07422d5a24dd5a3165e2cd424d88c702a617a42208fbd295a1ed224dc0bd2b462cd446385e711323b0a245cf05226105ee290817b2561108601e8588874302f4869946c86270fcc74342e59f6e3e547fa42818e264a2c995423f8e2634f4a0d423182b21072105c569297a3d0a0f8c18f1fce18e40e9879f1b8e44843038fcf096905460a8802082f746dc321415182ce05420a1c523219504c686c8f2c82531b9457d41279bf236941708d10822f3d0437f40fb95e60a0457b40eb8f3e18844d98a3d24a23f3478981d314e2296c1fb8a650e1e3a1c7db852908d229a448a9027114a51648ee403b822e00ec09380eb05ea1f2a075c11700760fe40e481ed01f6049c0848dff0c2a082c5b38bd10c42279c5ae88d90b2a265437d951b0a9212ac455913309d900ee07580fb024e045c6ff803b0ae204a42f585d30f3e1884084863315b64324acc818f05ea192caf1870f1ba63104ae593c319ad04a608b85eb01f605ec0e987830ae205dc075879f1bfe18843d58127022e18cc4ac895d149a050c1fb8b490262103c83f8c1d0c0e1c3c1d086dd1afd03ae07d8117084204a407d8127022e37fc7e690c907da07c437680eb17c107c65b38e71169104a607d81170d0604a40f88dd5150107c61898116825303ec3c1857102ee045c5b383dd02520fdc2078d7883532d742a48b5282d72b6c1ce8a3c825303ec3c1857102ee045c20c8ec9076e40743968b4881f705ac093811716f6106401d8117024e03ec6ff85d302d6185411f8bd105ea07c4094879f0f360e9c18a823113ce0b942b881a9032607240f68983130a47ec2ca870f2a1a20e443a88e504da2464339935d2b36150c2ff877f21b62eaa172c4a105c906a61d3831504621e6c3cf81ed0ba6042437d8f7705ca23ac0d495731dd50b960f6898d035107c630a816b1bfe049c08b823f17a20fe40f680fb0076106420b94cb05ca122c4b5859513ce45a44558b7d03e22dda245caed02d50b960b58117047e09be92e8b8a847f045c0b5812704170c04486416b9bfe03ec2e9803b0832082c137816b06d20e9c18a8fcd17c208c44a389430f3e1e6c0d4c193062a0e9c8eb8363047e4d747ab807d269505ae6ff8127041609bc17a81a901f6045c01d861502d6251c4a18b0515c618843878fb71222245448c8efb10222164474887f1fea0e541128fbf15ee07c457980bd0a7a3b5c39d811d01be1b840348ee91dc638c457741f18f3e188431985712a361bec255854903e21db4b32815311d6034481f8f0082d737fc09380fb23ae174c08486330076063cacc81d326fa0b94310879f0c964db40c783b302d50b966ff80fb2b32037c01d85d30c66063c9be91d7024e045c5c589a30f0a57741b18bb70f9e2f54389905508d21794ab2426f8f5604a2105c127021237fc20c8155179a55e20d4c3f7022d03ee19180fb0352049c084811707f207246ff820b1502279c1808a712cbe29942e08543201a1654a16870f2c2a23940ef873d090e47e2105c3f903921e54469890d04de1d4c10541a9822e0fe40e481270c2a056c7ea8181254633c48d088311066209477d9021235a3cf481a8681088e222447087610e861e04b0441318212035c17290b723f903ee0d480fb026228f410f8a5a826303ec093813107ba37fc0aa81a905ee1e7c08b848b043e25044a283a115e60a0429e8af71cb6597c577448b82b6049c17b81171bfe15c44b4896507ee1c3c1d08b77050214f45be8e5b16ea126c35d8d9c8743170c0ad8615096e54843288753231503ee09381311bfe05540d482f70f3e0c8c08b803b0c2a0fcc0a18921124628f411281d30e1e3edc488891512323bec408885911d221fc7fa83951f7e29c4245815306ba0d9c18c875301f629a429e8ed71c2e0e8498440fb8956376437d85492cca16a406880c901f61452245cdff007618540f88a69017a14f476b927b023a0e8606f8a6500d23ba20f8c6210956548437d85490ea613b4220857a835304c41ee8323022e2c140d481d3062a103c1e5879307ee390c38788592c3506a65408143171504c608b8129035204c410f81f114790b3e29b8e5a83532fbc08b4169874a447a098c1f114b5049e08b8131024e27cc1ea86ed13fa3f344e981c907f20b3a093c131022e37fc30a81690ba64cb409381a907aa0f745a98b670c423c4c3258b510a3a15442218b5d2ad61c3444b960d03be3bc20d4c117024e37fc99685d30c2a06a43108f130c9614742a883a105ee1f2a1d0cb5316a22d742e084432ad61c342348eed11224304399848a8353045c09383f91bfe06a45b390d51d2a2d220d4c1171bfe1bb40758e951715049e6ff932d022e049c1ea8b5315b649447e695991f122d745a480df07da264a094c03b28ed049e6ff932d0ba6045c01d81a90c423c4c32585510ffa063c7e695991f123b34093812907da054c0e1886b072a0e823fecadb15e62bbc57b81610e1a58320d4c1170352108656d8313160906a66ff932d022e49447e68f8907da06a437680eb171506a65a98b6716ba2d243ca90b5203a2d441ca963882d304c408b8dff0ae210640bb878302d2) (ReplayFast.packedGroup 6 0x580a17dc6e50c3605a430e85cb104a132c43b80b50182580c56887cb02d5078e3728943128e186c0b4815302b22b3c7ba8adb08821a543a987691a5a48444848af7113a50520eec2f70c3629bc21485e910ee20947de81e519b634b209fc7c701d351dc012c03b089e12340b480251f9a03a409f815503c622ca09fc16910b21f7c5418b0703921ed2074c02502d2172c2468e5f0ad21884319813f02aa22cc3b794db0f3605c43ef8ce3134e0c540748ee2827f3f34012848d02d20774a6d81530fbe2c1c5e48619027e2a0a0eec48d1f9a00940b481dd10b20bdc44b839d02d2108c43a8f25254620ea0eec7df150506961ce8159285e21dc43c8825204207840d280b500d62ee42a990b2804b12340128fcd07ee05a424c83d502aa07740f1c76f2a3507760b484b715b629344ac895d0392431c41a8f25107223a443a891929e619ca07dc3f702d218843d5889511021e0c02688750bd2176c4ef949f05f61f3c05a81dc81d303a4907402582d212347e683f70b96397c2b486210c6612640aa80250ede536c3cd817119c60c54771920f01d208444a19335072a533a074c79f133a362a012c1690b96123472f8fcd09320f540aa870f05ee0f6407d83f70c422b6c4ad8a4d12b225745a9933703922654a678c09225a186450c839510461dfc5ae83050aa213340128f7501d235bc3df81e3097e35c2266c5cb00121334b2a449982d222543e48153147a536c0ac8ada81f712347e680fb02d20fdc4e987c9299e0f540aa83950a1e236207dc1690b961884084864b07ee0bdc44883d511b21dbc67194db02e243b428e81551dc61b8437b920f104212649c08a71177a29cc07d459b8e3e37e22c7c783009a21d443b8fd9104a17a4acd90b90b36163c53488fd16a522064d9815913e51f3e538815916b9123624681691d2a2334823848d11662222246c1690f9e3f3482381930b960fdc24683d515b65284a67448d82d21f3c7e68acf0882172c46b932d259e234c17b83f7085221d443c8fd911025114577959b0a86163c2cb950f0919235e0b48fcd05ee224474a88d38f92274a448c3f7085221dc41287c9009a2a3c57947cfa08e1f3c4598890919b1f7c51348b382d20f5444bc7df16d122463e78fcd02d222443ef8b07144e0724a35940f17ad22463e788899f9a05a43ef9445160d21661fa883b8fbe2c1a3e7cfcd02d2054c82385690c421f3c996889507aa055456d89f30f3e546c37d81c92ac6279c821882516ba176c0f18dd9016a59fa3e7c3f702d222541ea8e9511b11b7631a878f2a0d1b5e29787131aa917865a995b716ed13161608da4858f0b1c6d2449195020e6c5c543f197160fc4582443d95ee11a45774169883205a43f6442d93fa274cadb89f285df2c1c5c695b716d1079eac495871609070621e843f17c505a601d844f2896189436e85e10c6e05a42e78569098a064c3c68411287a2cc44bf933729c21ac43e7940b20261614908866f0f7e124436a86d70382071c1ca82f710760f54216887510ee21f4792882520060bbc307864303ce14742968539016a13cc5de42ef85de2c0241dcb6515b6551c5ae83f50a5a314a3e7c03b089e05a42f086dd28961314a1e85690b9e25fc358841103261e34a708b310c4a18dc0b681670f9e0f5441d871d1e161b547ab80651bde59646da483b8ad2173c4bf878d0326436c23b850a8f9f10443c694e116ca2b6c30781c907ea0bdc466842b072a3c641c88239004113163e7860f10b20f5441d8889098a2b8a444c3d50c1e56dc1cb95851fea0bdc1f789d310fa47bc80185c50c862bbc29c8f6115e521663078adb12b62d2476a8c7f1e4a27cc4628643296214e45a88f6116a520ee4a195b712cd1f3e5b28b012b6e2e2236ed08d02d11a6e1ea83dd16cd178601d844f02d2106482387ee898b072436e416988321fb426287cf0c1e05a434d8a3d149a07242f0469b8c1e171ca4282f70d3505a63e7860f0f4a131401d844f02d228f4490892303922cf41fa8a81119a347c3b78c9f148a41eca8d86f714d214e481b864314e223149088f25287a3b5452d41698f9e1e9420c84c50076113c2b4883b082250f43f786250ede41ec78c8ff10d9a05a241dcfcb11a221fc4628f2528863aec57147cf898a00ec2278a7b160206040e483f505ee324ca27883717ca0e541cd839d07b22e245b28b3b0a1f1dbca1544c588321fb420c803b089e131431c856903a629d43d292ab20921fbc0cc86250c0e02b42878100898b1314af846a78a5a29c2262c4190d4e3f341db8ec90826131452d8a4d07de1f3a262c6a7098a3f2c468887f1e2e10647648eef16911a9e20c87ed00761a9c22747fd9da641ea353c6390ad2074c20987a52b9a512c3128e630ede327c3038ee31a821a9c82b8e9f0dee03dc9089052898b399453d803b089e10641b4839b2be2104c17b83ef289613145b283b70f9f0f5474e44c58f4a104c0e986390ad218943b78ee30c0e48646a0905705520abc73c8ced069a35b21fcc30529ed04fe1fa863081d32b3c22083f9254620e448c8f2510ea20d4474883111320604aef85e50bb6077ca7984c50ce500969518833204220c441281812bbe176c0e4815302e6069c0f1813f0296009407444cda4623e9c97584cc838b3c140e2866e8f970c1411283848f6b0604a37478387ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4240b481570b9607743cf861d0ad20094319817103ce074c88490770e3e069407d9599031e14343838f1109a2133c802876525f208c66fb96571bf106963cf85690c661dbc83d84d519c503ee075810902ae0bdc07d81a483cf0bdcac38bef160d05c60b4815703ba1e7c075861d0ad200945c6817107ee0dd40e9887520ee277c5be41dd8502055a0b8c025288a2b8a0abc17102ae05a420c87e90c3a18cc2b4825682e3055c20c909f02d20094075810902ae51dc0e9861d0ad21e9420990770af605c496c921882e318cc30e856903a61e9430384ad095e104cae695a70b96076c8888021040a0184788930d02d71dc4a2b415781d600940ab816b07ba2c141f89169178d05ae075817102ae0c04ac382311609055e0b485cb02ae1bb40b8958f01d604240b583dd02aa1a6c58289a302de475c76a92cf106a20e45db88111232150c1128fb7245a2fa403486f3117905ae0b880eb0602561c0f38b07128605a42e581570dda563c30e85690c661e945ac887510f6227c40888e902d615242468dd922023c3c7ab87d71ef105ae57b80e70e2238bc2a9816a82af03ac0b88157004a0c040ee8301097e561c118c61b07422bca0abc0250602055c0eec3dd160a1244ae94157860205a444384b7007612fc21195871282251451e839b02ad05c6075802515c651fc5c540eb82d21874012817103ba03ac4fe82ef144e08c417289b3031e411c9c489f3083a054c4978ea485cb03ac1778a27004a27f41cd82e4846303ac1778a27004a27f40ee82311366411c51789f2846303ac1778a27004a27f40ee8169046227cc3b794db02a617aca8d815485df0774140c7df02d103ae0ee817102d218742e585692916451425080eb031e4e2476681f182ce07c2075c1dd02d205c43ef948b0c3a451478981ed05020fbc31985690f3e074c30380b1079e0c3417780eb0f0a0e6c0c2837110c63d32177ca8305de0e6c9bc88a885df2f245eb82ef17710a06012816916ee2df45ba8b8d1f5a0fdc43588a105020c1441285e902aa522458c41dd88321fa40b8908d02e20f6451281690c6618742b4802513fa26cc4298a2707ba0fbc1cd842710ee1e940b881d30c0e104c43a8857123a246c2e582f703ba28542579077143615ec388842d03b644446a0968b040d10b630e88811f5659521ecc1690c3a15a431984192916095c3f442ef8e22474212bc1d32c0d05c60b480250832095c0b89047085a4cb4a0784cb0fbe0bbc38f841707ea10f470283d52b8905c612b802502d20f640b889fd13660bdc399417182d2009412b83d902e21f7c76a883912324a1c0e4944f1f6e0e6c5414171804a0fd40e4841902d2172c72f861d12ce296c17b9189289e20dc1ca8ec902aa1dbca6d830527f2089456f8ce31dc605c418d86f1241e4874a9943d995c628f41cd8ff510ea3f647db883a84af0f640128257093227f459c8a24893300941fa81c902d24cb4a07843d07ba2e2c5e3902917a910f60b4940f0392009464d946b16f9095e1ec802502d2274c5828257265a0f740ee8af287b310f458284cd07b2274a21ec025039210f41ee8491293a513a21ec4bf087a4a1c649443d804a296c8c48c9287b300940b4894712862b8c5828a3d04ae186c1ee839b084e077443a887710f21e94579889f1f7a40840f184990e2214040a992cf1f420f6421e85e52a0114061ee940122164bbc21144cd804a2b8c51e8853160d10b6012842c85df411c0b4861d004a274c571940f1e262bdc3ef8aef06260bba265c0250bc22bca25fc02517162c143418a80893300945be8af70d0629c2211ca6507b300945ba868315dd0beeb2286c483b705c453341a582d22a0c0d28b6882ff321409b416b95ee2bbc21e85290a0104fe05e853d0c3250bc43b887d104a21748c381e081d3059ca9240258076113c0b4813f004a522c0cd861d0c6603a43c68f1103a641fc3d2850c804b00940b58b05039204fc0b4817f144a47ec41a88a510d21c1a0bfc1c9004a26944d1813f02d2106417d87e907b21a6a0b5c3dd0c3604fc0b4861d0b9615a4012816b03920fd4a2294770f1a076c17b891b123a5424a4f842928d605f405a887714363c4486184ab0a9211dc0bf8dd883b700940b4813f02d60f74a3b878d03924cb456984110f4a324ca35817d030229c4a7081e282d70f7409f81690c3a172c17b81db160e05ac211943c891b376423b8f568847274c1ee81690c96517c834889282d7250c4a3813f02d24cb421188772c060f640b54423827e05a49968a3d1286251c1ee861d0b9620943d281e307b22b6c0ac88cf2216071c3a9965525ae065ca5f43d98f4a078c2ab861d28f6067418a943d08220e94812823b11f1078e2ab861d0ad212ac6ec941303aa32140bfd4a51ead04fe09f81690c3a15a4012817f07ba055434d89a3134a2f1c5f48411287a049484483150ace3c647f88b05150218040e3827307ea28640c0916917aa513c512871728260e54840417f83c6066c0b4861d004a18cc20c87e90f1a05fc78841e382d200940f18b05178e07241fa9169144a0beea35940f17a9078e0b481e315e60724a22946b142a503c5de41e38c36078c1d0816905f6274a0f1c16903c60bee1fa81dc83c704fc0b48025160e0bdc74a943d0dca186c51e81e305f6079484c81c70f6e242c2b3887f02d6) (ReplayFast.packedGroup 6 0x186c0e4875b03c905a6383809f20be1e5430d81c913fa062c1ff90391222245c7de8f9f0f6e07dc37280ed142a152450d4155949a1fa4522815502d20c7e00e877702ee24fc5404169813e26ca0aaca810392178c00e845f08060554a368a6882ab186c30e85cb25ce3f842b4863302d21d4c3cd8909105607940a9963d259e299c3a48747063e05544ce848c8bc711ac540445f9502435452d415f96d21fa4541870b0bc61ddc00e882117d2289c99687a3003a24fc22f815f1d591c2e05c878117d2186c38547818ba6517c08481ed0f011ffe0b68f568eb71654411448d891a16ea1ecc3d9093911ae3ae90af06eb41cc3cd40b9817211ac3f28b65017211ac3f28b0106ea02e423587e51f9a05640d08e450eb605dcab88d748eb7391431281a10f3e10140e983cb1bc21d5e7fb92930b4e0df496a446b86ea00942358fcd15d11a8e0ac8d508bbf12acaf0446b83420edc7638de0874300945b840f9800a089c64b40b986ea1fa43f380b915b602e458281590172186c07c861b0172027c4e9846b07422bfa235c09f13a605640d085df15dd03e600e95c30b86207458340b981722d9c05c80f908d600740ad81a10fa111ae443809f0c3627cc1d08b5281f33f3405c8b69034203e40d4c01d02ee2e0a07cc7950c36027c383851d16a22d244f9846b074206a205cc0b901f22cfa080c4052c0903e67e686a3034205dcab894fb171502e605c888702b2068407c8795115a007430e809f26c2101484581011aa103e630d80f90e170e845e440f98342178c00e817701f1178e04f8a268173178c3ca88ad003a027c3ab870b13722c644a78953017227923abc8ad003a187430d81a108123fac96181c72caa391c467470b8f2a22b400e86a382b2068496c85cb0c3a10140e9929307963544b2a87a702e6010c96e923124e5178e0ac81a1177217248f9801d013e289c2efc06b0bbd1676294846b8b921e1423540b98f0a061431781590b9240d4936881910361ffc2f181cb039a3f64412910b0b3a45d405c81e08bbf32646448d5088d71c3423485de81731a8c23587570eb602e438547c98b8647ca399c02514110dd63998375104e1f2439983750f6520ee389852501ce4dd2413c73314f60dd641387e5004a0dd457444ff817a2e521bac5d30c42192c28e87e50c6600943cf90c903a656647e680df25ea20ec5b8870f1f6e31f448a860706ea229425384ff173520ee3f28782904f1f943b947338e66009458f8a4526a62b42410c75d17d11f3e3ae879b8c363e42399c7330f361f9a3dac025169d1e6e3da8fcd0f9e100c1d58435060e2c14583843505da186c3ca89d30f362bcc38786e515aa511c3db47cf9f9a1f2e0128ae88f6b3f3451e47338f6a1ccc53d87c9a6a62c023dac7330f6700945d045938f0a164a3cdc5d328be274c0818af70e3e1c3cb2445938dca14f405e85928f131b945ca47338fd21ccc51e85d3160a2c1c571870f1f6e186c3ca8df912221c7c7de945f0f6e1b945794733880a4d4c3999605013e55c23c1c02517491dce0128a628e6710140e9935321163fdc9618def0b4e06646a2966728be1ccc1fe89ad14ba241c5294733950a26d44838a6c8def1e3cb27417f9df23d7207ac4ab0a9603d40bf46f384f209ec13f8d8f2442330a378c0d90c464bf2376d20f057d12be00384ae8d37405479a46838f2a54fa339c6150c322efa2f5c71b11d517861f991468b1f1b9c3d98256895f12bc8e5453785ee571a28fc3a51c750c36301830c8a031e3444644cd872a5872265c52524fd0f463d283d0897f0ec452b411f823e4fda24cc6890ee512461a993ac88af185479e41118082044221ec8272419022e1d7808a80ff532c03f442d896e2c82213c76f2c01108e2b88e08883b10444ab43f1874a38fa1eec3af27390f6621d8c1687ab16cc81f43758c6a4f0a1b8c2791a1d0c362fd943080eb147c03a42ef8b8a5722172c3e311f50a0631a95f284af186ca3c41e78c66221ca2f88f483bb18742e582bf05720294a3841c581ca505a0d2c0a728e105a630e85cb0c6615a496b96552382515c0ea819702d105c68fa93d70a6d04068ac857b13c204020aac61d0c662b3c7ba815508ae47d49db815682d307143c7964a82af075c257904082ab18742e586330ad23dd4b1e8a670f121d2c77c964c827f064cb0b40fba1b2449a01dc1d30f4a41fc99d943c804b00ec012844e81d7038c0738af6809b1374671402581f607740ab80eb02d20bdc02683ef027e0f5401290470ede536c6718153088205540b880bd0a7a45c44888fb682e31e14534839b218a566a0aacbc9150602f429e839b22e221dc215402587de0424012841911b22d4c5b48fb7122a2464408887f1dae3fd406f95991d9104fe0ee804d07de03ac17b80fb02ae05a430e85cb0852079c43b882502aa054ca6d813f031e38040df892f17fd055644a81e1017a2f2209fc0eb05ee03ec01284191d92163c07d81dd01d605a430e85cb027e2f22026c0eb05ee03ec0ee81570f3e05a430e8569004a18cc5bb8b8d0c3202f45bd870f0a7a2b8c0e98607094e01341ea8b4920f61b845b1404d87ee01342f4949e81f707740ab879f01d604240b4861d0b9615a4012841901f60f540aa86fb20f62d245b48fb70e1e24646e2887f15b63fd40e983951d9241dc88640fb81d6)) (q (ReplayFast.packedGroup 6 0x36466a867908660ca49db819f22b209da0cfcd611af60a7c65b417183e24b6404f827901f6172ca2f88870e0e05a48ac917b22da067c0b88ce306eb0ca426e843319a907c613c84b482d3172c56784dd1ac235ec5338293053e0a1c6b58cb71e1a35a2072c375119d0136072804d16c905562048434809b05a40f880e5009a02e435e81550806178c27fc3ab1edd05563cf8a7b26a605545808b89039209e41a2801d02c23edc4888825196a5414aa786271781055627f801d0c2a05841da935316022e240c587850aca18bc0aa85bd0baa0bcc7db8bb31222244c77d8815011e0c242bb847f194d13fe2e783b502a90e2e9db827682d305a433981f1009a100c27f41698ce60724072804d0172166c4f88b47017605a48b185db0715166e33980e5009a02e4510859b17111bae05d8a208d7b03943f3467381ca178c580935303e1178e0728a7a88d7152c25594c520ed0c7e2008c4f12a907c63d980e5809a02e40f887e5063e178c0e480e508d62d9c3ca86eb16a511ae072932d16ce1e54a9f89091056095c4f940e58392039435e801d0ce6058438081090f461c2c5e3846b176e03045c58535088649ec1ff878527dd1c2e0b09555117224242e0882b23922eaa380c01d0eee09e406c87030e0228943c086e9178d1c0613c80d90dce1d74b188d048d7b039413c809f01b21c0c35e8701142e03043748cf88e03072430d86e70f621e54a9f8909105627f49a681532a0a285235ec0bb1985039699686bd144a174c30f864b0a3a517c05d859b05fe039484e8b7e8d7b4cb40e4861b0f2a1b9ca9f87b1121220ac12b89fd214a4d322f1ca4d0bc61af400e81770eee1c0235ec5e304f2027c06c87030d7a1e044d945e383921c2c2f1801c8e17172c04f861f0c96517c28e89b301ca29c2265d2d706510c7e3f2831f09964d4c56d44cb89961c2c3ad82790e0600740b0877726a6570c57a80c10dd2360c67e8d048eb709e4381801d0eba1b9c3bb8eb689971c2c2e9861f265a517c325851d0eb62d9c9a984ca8eb7174c30f864b0a3a517c443801d0eb622e43e785c111fe2bbc5d7818f23511c2e13c809f0e16036438193530f36275457a86e90f011e6e37389d30f0302ec67c44cb89962732385c70b0eb74d4c582470b813e1c1c28e85d328be4d4c4e984cb8f2a1ee43868af6863f132c18f470184f21c0c0b086311b061af637386e914d50c7e18f8a4c8c631d7454044cb947a09e47e684b5a5b210143d441f1809a02e40f887e90c42009431884b50ce6113c3b985d309963c4c5a78b93172a192c0b086e90a6a496c2a884a91735132e0128b4f03fe0724012816103d2208c4148811113623a45048b9505fe1ba419f84cb27ce14f49848b93283a2e6a25ac621004a12d4a078f13172a2e4c5cd86e90c32030429a84a9121e3eb2318c7e9004a18c40128773169e18842e9802528be192c28e8a0901ca2e6a318d32d14c5166e0e4916302d2208c2ed86bc8b1f1b9c3748b9683e302e4026877303e2174c2c786210c96009425a855126ae166a25ac279004a03640ff8631141107fe01284b483e307c413c8025265a2ba40c78701044607fc97d8e008e034cb42e9945f004a282405d8b9b0e1a1c7c67d463185fe0c2c675458f83e20094ade87771bf512d605d80c1140507c62e980250ad218743f484b5265a3194a2e8ae9031e4e240f89102896b12d413c80d90ba603ec30e830b19aa3374a5e885e896b174c13c802528be282417f830b26ae1c7c744442d9e821c02091c5cb0c4218cc11186f10f765952026c0b9024601345f3415583b2023c1849492809b1e0c5418b690fca01343bb801d039205844108155085a47245f4882d12164e8a216ca27265a2f220aac279021202ec6ae8cd104464bea026c7e50ba6072404f87070a3a01345b589f704ae12d4878882328be17948d98b5e809b027c3f28155144e1c1c28e8279009a03945ec854917961c0c374842c81cb07240728ffb101620348d988250bb21af2026c09f04f2013406c87030dce3332026c7070dce163c43287530099055604f80bb144d048e3c18a8326a62c1a05cc6310e1602e40aa875b16ca048c3f28b668247186c5cf815302b600747ba87530f36048c47f470b81720554385875b96d202e40aa863117ce1d6c3f28be88eb707243e488cf003a208c7929129013e038c513474787f6057a318c0b902aa1d1c3c14311880206040e486310622176c85f4747804a2d3c385c159080218c495185db107224647e1448d804a2e8a1e0c3c10575057e93e8de082ab057c05c8155091a100c5f384ff880237ba246cbe724ba2e2222fc3ab060e03ca0afc7b302ab02e40aa87e502bd05a61ff938a82bf057c3c18773004a2d3c0b4802503cb3a545044169839205a4478844e82d304243cf81930ba61884319802502d2069427f8cc2834b15a40d241698ad21eac06b86330df6546c443945f1bee1dac9fa8df50e4a166a0afc783004a49745b8415581721fa40af8155017205a42e981e5269a2c6c01b81790296117a235ce951449117e1d581930ba6100c8c741e5803a07943bb801d1bf62d9c0e490af256e458c41141e5839211ac86a8b4882d302e404f8169144a174c1378b1b00d21c1c28e961482d3027c05c816921aa2c649a681e513c905a60b483ab03ef0c0c07941e582a6) (q (ReplayFast.packedGroup 6 0x13a43514157920605ca00cc01902ad116e329845a92a717d4b3f41fb83f6145a396c56f1fe516be191872c836f00dc0db4423896e108a01dc639007505ee305817a8a1b16bc286494f9e6246ea33ec4c10cf924863a9876f1241243e17c968485031f9c4a9894f1f96232c47488d11026171c4b28a2705f2151410f83af121e0c0c1128933127e1c243888bd703a61e7c498828100d24c245e4490f85f22d0448780df211525967e588cb11d2234440988c71df623147ec870f1f6e087c4fe82f90a8a40b4202879f0e761aec370907b003a3f4c22b875308821f143138b77017a2b64469930901be2dd40348b0c92a7254c541894f12af183c4d98e0714b5254e10f87e6929f10149464931880a0894181926310de24c249fc0df1f3621ba499c73d0e761aec370826b2a5a0afa498c199040924867e9801c8d073ecc341490f8c1e02ec2a2930a921b37846f7836f1b49242607394a6920f008c701447f8aca056c22b88b708fe069a480c933004a25ba47fc323010a59ca47ed5591d9523ee7e68a8a91f32afc574445988b2549a47ad5a3156123c629687111c4d235e7c1832c8e731b9c17987388c37186c46b48e181ee2d842db820491af3fbc46388251f7a3aa2458c8b10bce557219fc0bd0dca0cfa469c06b284d12362468ac4919b2bac0128a8c8a570be4388852a912f07240c08896917b46048ab48b980b63c3a459c5cb1f4e22b602b80969143064c1d681be80af015c02d8f10913b170c0ad81a69137038c68648978b863d940ad8c9c912b1f7c5624893940200944e042ff85fe02ec65f48918ba6479a446c5d32369222632a928091032a6c5628a3102ba1cb20bfd39702fd21ee82b860690f347d438e486b8aa6519241bd43d20fe1c2488c45dda98e3e5ca9a42fd8dce0bf4a7888370bba2402434c18105ee185c1fa8a6f0bd220da34fc7111ded19d634f867490cb14f43748d0090c7064c9b8485f8e1e2b1a42ec025155921260c085c722490e7e424839e825f139409740ad820651cc056851281bb1b3406e482b905624c2224cdf10892363a42ccba110a70094561484f9cd235a42b98e728b7b2e9c2de482b804a25b2413c6d3104d20a6007926085233134634829117f9209e3cf966e81b3389437780d890470a14661480d901a326204dc0050135207613c8276902b029415592548ccb1aa4332480d9986042c68847f180ae3e1a160c2c10fe11f4613c80d28f9f17d45a147c99932330c0898df28f7317cc7a547b78be6460a3d9c5f523a91ec62b093a10ac51ea61618f7a8f47150c5d442d78f460b5c69482d11a550b5e16e82d71c9d1e8e6988e5305a6399a143cd23050e34aa352c67f0d4a1e6e1b68ebc8f071b648cc42c98d523dfa161c6392c3107f68888206820f02ac0fe810685830b0c69582c11a510b0e16182c88f03098c359938e835306a41354749807e011c27a40ff81fe1d247a4475b8ac213b23a4c05d01fd1c2e6c782931bed1b6e7b9947303a61b6a380c6d905670a9c921412f825e0acc06c46eb892e3cd235ec5450a7214fc50546a38d22465a339c36f21d119962848f0a8bc70be417b89be896b1c3c25a45bda6422eb429a8bba8b3714d4509456b8e1e1c445e944d989b2038c0768a0489b327440738ae6899b038c07689c2896b1c4455d442d885a035c3748ab2885b1b9c90a437586ea2e145e143758dce1b9459441718176030450b41699962331c2b98cd08247338c26e870681f7195c33286fe817300945ce404d809a03945b280250fca2d3a026c0b9009a039407d837502e210b40d081770c4a09e409187bd0f7e05a4427803d09d21364ace91dd29a905a60b880b904f203ec02680e506ea10b409193e3034245640b4419f82e656749e2412381ca01340d081770c4a456405c8279033e406401e959d024612d2265c0231bed12d613c8beb065a54643cf83e6885b00941848ba086eb068413c86210fca1a8c0bb8375085a067ca459018885b06840bb842d025e1c1a216c1a102ee009421684b519f21ba45ca44b5834205dc216802501822e52216c55723390c461488d8e833f09e466a81238f3e553a07dc0b904f2013407280fb0d4606848ac916d0dd6330a07dc159034200943f280fb02ee0c446b582ff141103ee0ac81a104f203ec091819f06ea0c4466a438b9bee15ac6c743758b9615a431086330f7a1efca5e8ce32caa052426a842c86231f94146c2790615067e7ba87bf033d07c601a828c835300d48d240e5809a02e407287e682e31a8c0264169835e3372072c1a101ca05a404f81a882d303940d081a904f206840b4915922da03ec2e5861d04f2363c661829f050a37dc36994bd0dfd05a613c80fb0b9618742b486331eea3df49db8749226a4bf4b37867881cb00945a781a102b21f440d082790c3a172c07d80e5013e05a438180d919aa10cc26581a102b209e407d8703013e03640cf9159071619e20b4c1a102b2039404f827901f61c1c0b4915922da05c413c80fb0b96187467192d706e905c60d0827922b245b49db91352096415c33c40e584f203ec2e5861d02e205640d087831f9a1f2c072875325ae133418840e5839200940728ba282e305640d0817102ee07c400e87772ae224fcb218d7483e306840b8817702b20094b20417182b2068413c80fb0fd2027c96c81710e06) (ReplayFast.packedGroup 6 0x4e5c23780910baa0f620dac01d0ee6058402886d70ec216fc0ac860f0c761ddcae18579116a3bec457882d118e241431f851d160a3eec2f4879707c607a41838d7d016a4f340da813c8f2f528c568477380a21b523b0c5bf02b2183c36a86411192408451e8745a48a2b8a36bcfa9066a014436a801d02c205dc46a875319c91b560ac8ada8d03413c52d447fa09e2e32028c01d08fe3b2c4628f250392014434086a1a09e27f223fc45300a30144350801d08fe072494683ed080e446c5c646a1803a1a0676588c71df616fc307866587460c543a284031fe21e5c28f801b16e511fe0ac8b07080e4a32028c30f08fe00742df81590c1e014425f91d715c61e144a389430e1e0ff47ed852d0a7214fc57b8af31ff22bba21cceeb1335014600e85bf0c1e10e423f8641118a3f6419181590c9e01440ac8ae28c9f3edc51b462982b22c1223fc01d159a23f43e3863b0fce0e8c20181592446248451e44398f8e069e31d934e828b21840a287f280a33f2c4638efb08ae2324810815b0b7e06140d3802b1fa61a0446285650c561e1423f88b700a201bc4008803110a22ec22387610c9e1a8421c430f91fa00720a2c30f0289114e0ac89d2854b0f8c2294159854a42340ac457b82c218a224dc161239d114e307849a881b039c36b4333831e5772177c2f901ce046a175cc57057d0a960d194e8843f4ba480741fd800a00440ab41a3a6a6056610f81a31f9a3b240fe82a502b2009422942a5804a068c531428181760f9466141fd8346009410f8b4e83470bbc0d182a50fc2171c7e588c9204249147e68b8b03460bbc7e5815905020a9410f840d0b8e232481092451f9a27f43d281d3214e0f8cb1d8b2f16ee18c40fe41a3843e0a943f081a316cd07f62bd92188347087c1778fcb11924084152840d0cca3f34acb88cb11d2234440987a503a657341408b4912be151430d8b11060648646a08e990af609c413982f9066639441558229044e0bac82d819f03fa01a480b81a30a12077c6b742a585de3f2c46490210b8e1b5492288cb11d2231444f840503a629dc3cf83cd1f9a0a0410f8773054a27f42a281d30c721e7c1f384a70c4a0f2c5c6870f05f22f7c39d8b7d0dc218c47718b7726462b6406f8edc854b3f2c46490210b8e49140ac801d02ee55c47e9875313fa546c03882f916ee0a94155924c8ee73f341778fcb119240842e386d5248a0564463882505022c6431489fc8dab0bbc7e588c51fb2087c36a8fcd043e2d2236acfb716d10656a6581d3032a44441388d448ccb087c14089f28c530f7c58542ef83a63f3410f86290f4a10143f0828105de15143fa8963243215ec3188a811c3e29a2318c5692cc115ee2bd92988c532a0c314828112ad18a654182ef080a074c53b907f01be18e43cf83cb0c1e1b5c5388fef0a8a1c3c17c88cb15b257944748a69016a02ec39d84ab148a1b841f38aa52a410f463078e0685df26cc140c2ef0502087c0128fcd1d920f440ac8453a5722dc21e8c2810ee50bbe10f87b505030a041778fcd07a2171c3f0840d1f96231446388c925524af444f88252042037c9228b8b179e2df21e8c21f1f9a0a0420682ef25861f843d2863903a64aac82492a9257a00b474c87090b4e05f42d680df07a21b545ae817b16a50f4600e817702b6499c6a3836f16910bbe7e6821f0502103496187e10f4a18e431d863103a64aac82492a9257a573438485a70b5a16dc2508f850c520bbc2298087252a127435486650e3a4b341e842ef94e229941778a688c633f343fa821f0502103496187e10f4a18e447081d32556412474c85a70b5a1b5400e81770eee55c44b181610c6235dc4b28d8106de359236ac6230daa21e496a49658a5a29524b1c01d12663bf491a4961804a2e6a499c60f0c76007494186312ce91fd610f8a4c850353a410f8a771f9a02c631c81d3080a1e7c95492931a8a3f441e584a50e960a04a8d960501620f9cab8477b950a0f8c52843a18e1e0ff472b8e9a85034d446a2421f92de09e414083230c76074c499877b0f561e7c10f896508263a644b4951b12c2113c0ad896d0a720e8453a87f525564ae495d898287431dec4b2896f1266074c3cf841312d2546c4b0844f1a8209cc10f8e99193e0a044b183a092c3327c20981d30f3e4db431c8e6312c1258e0c2936d1f96232481085c7004a056c4b691cf034e25cc5c98069243a39ea1d0c77b043e0a041d0496187ce1ff4186878b0e2e405a3facfcb118e3bec412802512c2258c4fc8b6f16da0be40ad8457165e41e456c844507d207340e580e10fe9260ea69836f1b51243e35d890e8ddb3cd4376496fa10a25924b6c025172925a63a9876f1fa6113a4b2c28129d124ce14087728ef70a04a574317862e1dea0f0c0bb07ca078248dc40508690a06140891b0a8a25a44b28125060608947f788d11196204c474893292cb0c8c1b9493fa2b6498a499c2f906650bae2e38545023a48dc0ef82ea866724cc49f8332926310cc6e4491b92d225b47e588c92042171c1408965024a103411283af123a246c4fe81851a821e9490c893104e6022c18d8069243a069c0a983670d120414a7f496d8502103494689b292d30a042068967a5563ae46a04965881a4a32140c63b0501242617c89088f4704243d1410780ba041a481c19d29e90d1682383448d47)))) (q (q (ReplayFast.packedGroup 6 0x74c74c83e303d1080619f87e5067e1f840e4807f075211145f382011711111619f87e100fe0ed41d48a5924ba29fa1ecc3e317c90cfe0e4807f076a0dcc1d783a9067e03941f183d917d208045c543d98ef6497452e433f80fe0ed41b983a9072a1f8c19f8be503722e2219fca5914fa0f8c3a341cb8c1e072c321407f876a0dcc1d4839507b201fc53b83b506e60ea41ca802d244a0cfa1ecc159147a4624935407f876a0dcc1d487e107b2056403f8fcb147901fe0ac88c511923f64810807f0b8e1d1221bd2d71e9e4b521ecc7e1076a0ea41ec85c714b60ec692e8a82861f51c41c242c7858e117402081b4858f03541758691036904fe00a8c5a8253574410540e1827e0ec4017860f058e29dc20380e1061e10dc222824b025224341f2845398fe2792222c3b12d0510de203903a86d30f94a3a430f82de32d2094c12913f90b1e181813f0c760ec49e641e18b8e02da09fc13f03c20b1c187802d067f0fec52d431786d24b1a187c60f157e26d463f8a5e858f078409f81c90c1e4b1c42488c51e4a038c35042a3993232943d78ca0841b532c9d241e982be0b1c49841e183924a341f6840720562afc54141cda0ae3ca428d41cb8a7229a20dac2b7057e09cc37e418986a21a6c2c4418789da49d4277413f8c76046e9e487e706062a52070c16f0b9e04fc0c983b10ad2588c20594eb062e091497083670ee218dc1d8938d08161e344bf94eb027e3e3435b87a108f502762e38181148d022e4bb8fca805f000c3f08003003a00bc045879f0b7e183c32088c7104a231407081c9013a05842bd88d511b61d4c2ca8b412a422f22070c003003a00bc045879f0a8a16fc3078641119623a44638efb104a04240ac863b15b606d44a08945160e05842bd84030e1e103417c902d11aa15dc568873b15ee19dc3a987592a421b845798ee311b62b6422286e30be248bc0e681cb01be038487a968d272502de58c820f1681022e00e85bf005e183c32080b700061f844638efb0cca022c63f802f0a8a00742df860f0c822344409830f11ee2de2045c60f005e02dc63f80030c4e00742df863b0c1e00bc08487e10c82231c77d8665016e231408d8545039223444098f250116546c37d87530aea110490080b52cf213c427a8547094e46ccaf48b80823700bc05b80bb0c1e15140e482f0816f007430785bf005e000c3f08641118e3bec332860f02b206d203fc64f147d0146a6e86408007007402881610b7e01fc8f8802f0c1e190477a88c71df615dc46588e911a2204c46a875f118a2684071859518fe0be42a29125023620845c58189030e50f40018709090e1cf203fc01d00a2058446a81592999014603f8b6703c229dc017801d0b7e183c32088c7104a07248d68257119623a44688813118a215c03f80510a8a038c63f9201224a02dc0c4818716920be42a2943d29d61c2411a8afd0e760834364885112ba1fca0f0c6d500ff00742df802f03d2183c32088c51e4a48a402881e1211201fc5c541e980fe18a2045c595163901fe03f802f0c1e31fc03f805103c2422404541298c362c62045c01d005e151491a88cb11d22344409861b16321514900922d016a01a49e58b250dc2243a03fc01d0b7e183c017815903c2190446588e9118e226402890890f4a101c2a2808b03d20be4151846f025211bc2ea91d7128e2bcc03f95150a8e1c2491584a285471e9420391d7094201fc17c8af711e21aec592408b805e186c2a2801d0b7e183c0ac8641119623a44638899118a227c3d28407086e2b44577833f05f2022c579873d0e120a8a045c6bb01150a8e25589470a8a101ca6591eb0b6a1e2c3c3851b0546037caf280b5279510de57b899115dd07860f0860f003a16fc32088c71df6199400e85bf07b3183c320836987b223120f4c1590c362b420f0c60f02b200742df802f0c82231c77d8665036b2c1c7038ae28253151430780bd0dca04a456c84c90e124e62028c01d0b7e00bc0288ecb036a2934307801d0b7e00bc0e48ecb118a06d44638efb0cca3c9434041b5919240844638825118a3c940e4815b030244a4aea95f680a3056400e8051146a570c7e94051803a183c2df802f0c82231c3148051075e18ec18193cc80a320940ac805102b60784568405182b2186c519402f803a00bc02884530fc23b2c462848f144d051631391ae80a300bc028801d1e3e3ee402889f3005f06d400e85bf0c1e00bc0a28161207a23541ef96330ea6408c0f487e10f3e0da421b820f168254843f58bc909362ee221bcb192a421fac5bb849b16e90f6679281c9091e11fa1b4ca5b041e2a0a0f4c01d1dea3b2c4628f250392413c5c5414580a200bc00e81b51d96231479281c9209e2d22017c01d036a3b2c4628403005e1f840a2903d07be58cc81181e908be0eac6f18401168107a62478a82828b00bc3f0801d036a3b2c4628051013b123c5b4402f805e0eac31d809986124f32017c01d036a3b2c4638efb005e40f44999633204500be1b4801d036a3b2c4649021118e231479280510b7e07a48f888d516ce183c77d85bf0aee00bc21b882508da07242b2862b0eaa1eb41f28959149a223c0c0912909720274b078099028a20220f4c0511bfa00720dac051003a1b5c3b081b502b2183c57185bf0fc22c1c1da878512861c3c1fe8fdb0a3a14b429f8af715de) (ReplayFast.packedGroup 6 0xfb404b81cf04d243e435b81b7021f1ddc0818b692566328c68e8e1d1ba6043c78f40578ad2172c0da91f527ae073c8bd80571d4a09a403181e6839f025c78d41b58b9615a431992db1eea00440a38c8925a609a2088c77702ee0442077c475006e01240598227045201fc1818f6d0fc610d4202813f07da221c07781b503aa0efcae892db276a0aea077c88701de108446c41b5910e174431985690e0e187496c820b0a9a06ac78382bb23ea035400b92da81df48f423f40b3860601fc21a84050fc618ec131938f0f0209ac040865323ea1ad435b82c1003a05dc03880b3234a06a48c08a9b270606d40728f0f02d22da40ef92b31ab502ce443808d27760baa024c30300fe11d421a840507da00dc024801122f602cc114824701de47dc36292db0d521ab408884210e9a040c0dbc6cb11b104466728a9a81df0c0c03f8475086a10141f687e30c76221c077811101ca0f8c46c411188ea221c2e88259060601fc21a81110bea0efc32582bb092e4ed467182b4816700dc024917b000a0c0c03f84750fc602cc8fb8071036e073c13086af281a3c7415141cf849e016e02a805b1e1e073a0dbd3bd05d502ce44386c306f90126181807f08ea1f8c21a840507da00dc31d80b301ca0f8c0248259048e06dc19c4049827e498c12780491052025c9f48035057e0ab43a640b3860601fc23a87e3086a101409f8037016608441138259048e3d5c08883399e361aa4356874d02064f7c07e80ab0d964ef415d42c1a5b63dd40a38f10822308a4108807f08ea0c0c3f18435080a04fc44386c11e0a04443bb8499092218741b983ce822311d4443825906060ad42b4861d06e6044215ad1bb285211fa059d2630092456c8fb864e8093093c443808d1db61b0417581b50d0e1b4c9d480d5014619a467b8f06806f01fc23a83030fc618ec2e99353086a0fb409f8123009200dc07283e3016606de44388d882a327344f7940713d902ce03f830308ea174c09187e326a604fc02480370c7603941f1807f0fc64d4c21a83ed0ba6236430f945f0c962da428e879516ba27cc8548b50809308948eb949124c602549f9802104e20ae415b8da3277a4eec9c7403780fe11d42e9812306061f8c9a9813f006e01247b691f50eee4e3c1148227092202ca091c07d17b902ce7ab8f0704e20542024c07f060611d401b8f6d0fc64d4c09f80490452089c2678ac7024606440c6802104e202cc0dd81792036368c31540b388ea01fc18187e326a604fc01b8f6d086a0fb40248229044e133c56381230322063401082711eae16dc1e085d30c6609140db8f75003a19941608271056a02cc9d493bb06423c1a059c61f28be12bc268810301650b0615d93f115361d7473e83390581048e181807f086a0fb42e987e30c664c940e1815329b201f409186658cca1e1455044cf910e544423f43c1860601fc21a83ed0fc618cc2dc85ab0efe3d1c8dc95db02a601f43328123803a1c1c30e8ce32036059c6d18123099e0f02332cac7221e244454d8aad1df61d7442640498c66098c9c7826b0d6a1adc0db864e806f01fc18187e326a604fc21a8633006e500c8fa8777276e47dc24c86891e0a1874337888726c23f1c024874b0356318a01bc07f06061f8c9a9813f0ba600dc108822704b206ec0e18191031a00840bc827102231c1c67181110dd618ae09182ba806f01fc31985d30c560c0c01b819124c6489c327c071153500de03f85d30c660c0c99295db038600dc03e81b70d5a11eca06945f05d518ae2dc85ab25f2576c32b93f487fb038cb4b433f87fa0cfa314c9ff07f6275a30dc5692c46173c010897f011205b48df4475860611d22bdc30300fe03ca2bcc545226d145e5c583e3169113b62a29574899306044199021113912e63d28f57079911fe4e38ab9158a4e1c558447580fe4f32187cb03005e2a32117c7351be9076e11780070b9618740ed830e88db145428b84751efd0d361a683c688bb1e7ca90862502c6161c77186a3088b01143764421803a05dc90243d9936e26f44e489c3099a34ea1bec0ef03690dce31993611cd50cfe20089ce858f0f8c072420d806e067a0f4c01d0eee05dc0f4802f158a2a6cb238a308403171429c8baa83d32b0c5f2920316c906664e38a8b2ac22ae20cac01b001e001c00b820c830714b42a289c280ff060c3f28183085e0cd4383809f00fe0ed41d783a90fc606545638a8b158a28c455089c70f0a4f620cad2d9078e1f8c30085cb1fc2027c30e830303a6422c4d88ff725261e9c0cc819525b6578cb33822725ba4ce40ee4183866a060c0e9840503d218943cf83d883d3060c03f83b5075207a45638ac514622a846488ac283d30cd490c87a506e6188c6a08271080a532c31c856906060ebc8249031257a3f4419f85a70b6e0df433593a90f52089c1638421057d060e03f83b50752060c5638a8b14622a84aa18ac2830701fc54583a900fe060c550407f83d21f94100807f088a1014580444583d21e7c3f0820100fe0ed41d4839517ce2c0453d8b891f6e1e141fe81d3030a244c82c83ca87b30f2c1b9c3b5075e1d5c19a41e9885e01fc1818373075e0ea419a81e90fc603941f1809f17d22e2c51283fd05f2372a0f4c07f06e60ebc0f483d901c907a6100807f03d10cfe3d28fd125521d3a0f4c7a506e60ea41ca8b0117ca)) (q (ReplayFast.packedGroup 6 0x55614c8cc282630f0c82b91dc82530f141e1887a80033f34000411b86a60622083c03711ad03167e58a4481833f2c0e540b1a0de12442c48131033d00060008083861202061d480f280b3436415840018f5618ec08d8001006e2a4c1d481a70002102c0408037010610d412184f700b1020e01b8081000227941d481a7081610d402c85cd011a290456484bb1611016617689e50f4a565438487ab010601647f78b2b11960a9429d88e916261cea041c7a50c6e1bc43d58fe113ca18ec04187a50c6e1bc4aca85690c463c6421b8f292aa6116420e408393ba158c85e8b2a80b3160c8fa93b72aa606a438e40018c761eac08d81a7081602043d5800100b2232c47483a9010602c4aeb84f6816300dc86c83a9081610d412185010712065c248813102e61622041c3a908161e94aca8083011a2a6a041c7090f4a1eac21a82ed01060f844dd854513b5016e1429307104500060d3840b0c761eac1f283a900b6000427b82432799000601b90d9075218ec01687a50c6e1bc49e68df11986090c12a8253017603042808da51bea3264000817d0b8e274c16e912480b70ea41f287ab034e102c3d295950102020c04685cd00b5023619d857d0679020e31b8569006e1bc46c7882319861b6414f966b1bee188c3814081834e102ca7585cf0756064cabe40598c1a016203fc0c51539016627692c7135500de01b830700fe03cc041808d0fca02043f0805917122f9c92e8b00810702343f28ac30103020c046807f0fc202c402c8107005e02042878b6915b6312c5264081811a016408380b10fc204a40408fcb118a3f642478fb715c502060408a3c8253183c58383171505041e02c80b103ba076a062cc4b145102c604687e1010618ec01b830700fe4d4c21a83ed0fd602c40178625208e173c22e89e90f7e1d9408381292206059cadc815516d2055c0628591040233a20abc93912760082062d5592af502c601b808d00fe1fac183843507da117c04181db15362ab455090470b8a14fc3c2870f003a18247ed40838162020c0ac8037060e01fc0628a3d1f96232481086bf01e62b8a062c0b1011a020c06280372256183c24788c50396190ca4186a68103020452d4083806e023403f87eb016200bc2e789e9060e1894191845f08ba1efc3b281070252020c0b38ebf02aa023c9f98f1b0cc2055a0aac1d704e23182062c08d0fc202c40628159006e0c1c03f843507da2c1c8568a828107173c01b807f0106440a062c037011a01fc3f587e1060e10d4058802f0b9e1894191879f08ba1efc09481072206059c06293d3057609c41df8da702ad03160a98159016a03140aa91f1040256c20aac9491296055a083c03700fe0c1c21a80cf29060aecb09810703b102c60e78037060e01fc0ed80b102aa07765188c4b151502c60ed81cf0646023401b8aa11462550c0588a8a83b725e404641cf811a1f84563803700fe0c1c079808d0fd60c8c65a808f27e603e40e7845d0b9e059c62a89e91e3619847ab83f902ae02ac63041cf806e32d403f830701e603e40478323003a0dec0bc85bf0c12498c0ea814b18c20aac09e851d0c7e23149ea8aa08203188c0b1408d806e01fc080808c81df1324951408d81de076c0e78037060e01fc3f380f3011903be0ed81cf006e1be43f3408d806e0c1c03f809f044a23fc04680ef271e4554679909683b71f8c23a41cf806e0c1c03f84750c761f8c21a81cf16d22d9c56d8a9b03920134201901f0a2d073e01b830700fe11d421a87e30c76073c1638b0517d2100c13741cf806e027c00e807f158e2b143ca875d039e05dc51888810732100c55041cf806e027c00e86130fd64cb45568ab10dca465430841b78f461af42cd8a0c836b038c0738a888347271c0178a2083330cfc314414795162b0c56389c711ce0be438780e30b2a1514558819910162314472862702324c6c05a9149155904a69759231057d04464e38159144102061d88a30806f00dc02cc40500b100de0888081006e1f9458041118252068c04088fb022204a40d1814715423edc48b90031d824d4c51841a98a8e177a0a3c129034625e401b41298af604a4088808115160f445714129810200dc3f08b068223044404089d30346271a088c0370fca2882040c07f03ee00dc3f28129022201641f6808117120ff45504081831602049058f251072231448c8fef1f6e2f9a040c18b158e2b0c3c280811c0d04a60888a27138e49744fe41118fc200da00ad573002a39fa087d4872a6d0396719922880b301fc02c40b38c761f8c072403780fe0c0c07980b300fe0c0c23a891b0fc600dc5128be917162c143c281c912a102ce01b8ac48103176c8ae40378af600da024cd611c8215cc724403788ea00dc0248225060601fc05980810b9618740ed83dd05f61aac35788ad04c10206112830300fe043c59280810352456c62393ca821f089484b9311127d02ce11283030ba202340ed88870c3a18cc0ee812907090236112830300fe02cc592808d271e03be329820919e630fa059c22500fe0c0c3f190972622498c36085d10c66124c0468cf302ea126467381470b75016e52689f316a212ec56d40578c02061c1e34049806e01fc23a83030fc610d41f68405009202cc11380ef00ae044421081b511b2016c134805f00ca3c3c38f810e80b7091402d41b580ae) (q (ReplayFast.packedGroup 6 0x234443f8301289a58cc21540b7816e035c5498025163e04c40ab87e31675055e59f82c7162104c605b87ab210d02de5498025163e00040ac8b1915a202dc59f83fb02b22b440e4901f168200940168b1e816f2a4c0128b1f00022c6406b8b1102b22b440ab8a45005e0d1405b813102be0ffc927413195a22c640128b1f0fc22d04433832b076a363205bca93004a2c7c00080b70b8a2c9c0178b1901ae2c440ac8ad102ae29141a2860f072a02540988b4107fe3714aad8171064a0ddc11a82610612114a0b8c72f222502de0ac8ad10c1e009458f87e1016d055e1cc922481af2a4c0128b1f02ae035c59d8159005e183c5688171208e1f840f08a4482e3009458f80e1167d04c601287e1163d035e0ab8a93163205c4012813101ae2c7c0be8ad121aa49620bec9b9004a2c7c20293530fc63fdc52292070b4e05f40ad8189206a4a344f24189937217042b288191036417477d8b3324f6517c595417182ae2c6406b8a93004a2c7c2e5809f13ca05c452287e313722d043ca859d1666517c2c98b2a82e3035c0128b1f0fc64d4c5a090d515a1055e5498025163e00041d18403204a532c18a8a951fe2458459d80d70f562b3421a911d04860d740ab809f027e0fc20abd3b3262609da0a8d539079252e20a3c52f07ee10342ed85d92cee165c8af4131803a2c7c0128a9081d30eb43c681931d1618942b480e908220e4478c82390c3504a601289c6820f009449a410187020dfc1e340c5879a0de463040c1818215a42e7819308e22fd40c983ab08061bda060c78f0cbe064c82383ad04761bdc1c780c12b7241c2060c0c5020201f4060850b0fd904061d685cf23cd031606283ad0202094c44841018182194c2e7856903261b74083812902021e3c788847902620eb43c7819304760e3c37b86630cc203a41dc8da3057904c62ae87068253041c18580c4820f03143c786610182064c18483ad04761bdc74a838f077210743f641018c4a1efc37d846102c503160c985cf0ad203141a283ad04760404942826282031e3c0c985690b9e08ec1c783910dba18cc080826304c21aa4360808f164615846438c6f05963172080c3b91865031631280c51dc600dc5fa85690b9e064c3c785bb08f23e0494286630cc218941d6838f04d2023c080810702ce368c3cf81a4820f064c2b485cf0f1e16ec23c84710cc6198406086250b0a440c26b8da3029e468a080c5cf032615a47c083ad0f1e0e3c37b80c507720aea062c6fb006e03040c985cf0c4a15a408082af0f7e058c062942482031efc37d80370326173c31285690b0e058c22280c597ea11c2060c62503264e22058c28b1a410236046829d05363332046ccb905423662041c27d196615cc6704081852a0a246b385731cb901fe72c827d065d0006041800080db10cc0ab800380060a3c14e8dd08007362414b8d988003100c000803700fe1f8454a806d0752000c040808d048613dc058408d80062b1401b8b3f06e206241ef812880db01fc00087e1006e2cfca1e8a95075653ac046806d0496090c0dd91e71822173c10e8f2880db000403f87e1287a06a40468037167e53ac20183ab03262cdc3d28a95020e43649ca8245158a06840008037167e18dc01781890ad2173c37881010b120f7c4bf817102a61444036408d806e1c0caa986cd0dfe1a44080800380062b1203fc40300fe0e8c18a8ff1006e4094aa091612ace0704a65911d086a1d4c121835d02a623541f8801c80ff03142018037075204c4040807f011a090c1c484f705b605dc7918ce480ff04c4060807f1f9a2a1a046c081026203140608fcd07521e7c2018001006e18ec09f833d067605dc8bd91590b0245b43df87c1011a03f45f9867920ae3ca41f384f50786292c9808ddb0a8a272420089b682634d4c06280c10c76051a062c0c100022b12036d31d19ea323467c806d195903060ac802f0806000401b863b034e030459f80c5118a0ea421a813f02a2023416d824309ed023659f808d06761efc098415193b22c542ca8ac882632cfc3cf8625086e1dac99b94cb0ae20cf48bd91590b02067c106803d01fa05440988d8d1bd2379466084c1089504c619e85810ad215c4098847d0396099c90e86c708920cdc6c98d990cfa32e20e5c24d047646ac4a9848a82a3272c6074131aa4e158c0db8b2d1be503061d480c081b332fc661828f197103060178a77266e18943cf84032996056431d81a70ad200dc21a813f018216842d385cd277213dc37b82430262304406c86ef104e158c0db8c148183056409f86250f3e532c31d856905b610dc3df8c111842415cb3786f107ce09d436c838b07860f7c1c4907d049608e412686db039a3d5c98a80c114962314251889f036e2d4c85e8150825330bc2b4833b067a363c8ac857f064e45b46eb81291045069e0178a770c4a00dc3cf84030756563407485cf032615a40ac843523ce4e24091824b027e3d5c1c88021079a16c4b3641898c1e05644fa8f9315b900060d387ab000200dc54a81cb034e102c27f8188839718ec0f441a98812066c3c694e1006e3caa0c4c63b0f5606249a98001006e45840f441898f56000400180371526062401b8a95000200743d580031d9623145638a8b0b2a271a0cbc75d153506263d58001003a000c7799555153502c686c80590be602c20abc70b1261) (ReplayFast.packedGroup 6 0x9e47aa43e184f24c0a1eec27924a90f5613c966e823f09e408f43d1a90602da111c27904450f2613c900a878309e4aa943bf84f252da1dac2792ca50ec684b80b68753478405b43a584f256021d1c279234d0e6613c92f2872709e486c438b84f256fa1c2c27920ad0e0613c954e86ff09e489a437d84f249e21bdd3f9016d0dde13c90aa86e7509405b437184f24e9a1adc27927c50d1613c929c867f09e49ee4339a6fe02da19bc279229d0cd613c8f28865b09e48f6432b84f24a3a193c2791e550c9613c8f08846709e411940d181a202da154c2a9016d0a9e15380b684e709cc05b40c9819202da112c225016d0c8613c8702862f09e438240db84f2036a15fc2bf016d0ade15b80b6861709e437f4305860a02da065c0cb016d0c1ea9080b686071bec05b40cf819e02da17dc35306a20202069c09b01a6069405283cc85e7149441d85972ced0bae61282eb04fa09ec62642eb98d20a0c624405986b6016214bccbf052e333216dc2cb03760a846f48d591d4e380c1b581df14550b2e6ee82a11bad0b0e00e8037016e068c05d8ac315422b1c9208a8a858342ec0b482891b7235242b98dc2810302043ba40838eea0074040d0bb0102020c67741898f3e062215ec79f0c4e1f1427a8f3b0c010a4e11283a506b9000e0018df71b1e0a4c6e4400d801a368a0a2c00d02890aee00692f682ff00340bf42b9801a0b0a07ac00d01e90ad6006848a8033003400c42b1801a1ff20f1c00d03c50abe006845a855700346424079801a01e2152c00d087903c600680f0854700349d5407b801a01ea14fc00d28690a660069110850b00341ea4277801a147a138c00d07e109be006904083b30034a3441cf801a2b920d5c00d22ed06960068f56831b003490e417d801a48420b2c00d0f3903ce006905a813f00343374021801a008204cc3e5296501de1848076811f23ec550407780ee027c19a4077886a100c03b87e5013e00740478be9003e10d41f68037016e0f94541867b12362c1a047c01f086a1f9403b808f15022e2c3c2912d080a2c12047c3ed006e09bc05b407781e62b1c48d843507da1f94562870f006e02dc179862f013e00742b2801f0f2a1f3448a891711d2276c39c86bb15424a1c51887850b861fe42338481254a2ab2026c3e50099007e00681a5076a023ca9e8309125200dc00f87e500ee1f843cf84bf208e2b3404c816518e2189c235818d0e3e00dc05b84b502f9063638f8037031a02da0bec2f31ba5059600683b51f8e069403b9047003a0c2465a8165011e24a425f8037016e1f9409e813310de578c078805f251e156c13486270d761f14370817d031b00bc179856b1ba505f65618aad0c124d0204cc00d196a069403b8165159a12fc0478309125205f47ab802106a2318405281ce803f00341da808f2a7a0c244948037016e026431985d3265a3a5421a812303b21c0c00f88ff031a00845c385510c8e06ac03f4099876a02620d2c3231f520c240d2426f8d065692130c351078d093e32d94a884531e7c3f3422787ca2ed2110c00d0971006e191801a841b0c8c1ef80b284173ca40984209806e304405b405d801a16cc2d6805d1eae3c540104201aa562e4450341fd8d0a00cc24192af044107e631192dd0b1507de95e89b103f23b420f3cccf197a0b64662408d811a0e2a0f0cdf3054233220eec5631991076e01b82f3016d073e0458132839b06ec7a3819326c5072e49681cb0a5a14c450941cb925a28442a28bba83830094492419b8f1a084c10b841503360e4a0d3c1a7020f041c4b841a985720cb405b41a7842a085c1e381a712b600dc05b866d042a084410b8431065a10bc96e8328834f532c4ad8431006e02dc10a8211065a084410b842f0f7e0ca20cfd51b016d05c632992e481c3104c7e8408b801a08549294077876a01dc04781710002067a03bc00d0f3e03840b8843129960f340eb81d50866418454d807703761ffc0174077802601dc04581ba834b0ed4047819f924e007a070c1710002085400fc037076a0c2465a808f0116007c070926282e305c45b2417d876a59a20b8c7e502bf2d3c09fc025153503869cd95508117003400781fc803f09a4346826080370f7c026400d801a007c4cf400d834a00dc09f819f08760034333801b0cb2027c89380d302be05c200fc1a5006e24dc09f89a5033e199c335801f003600040ac896b128e03840e490d512be0c844d4808b080e248c63d85f502f904fe0d3813f133d069e49b81a50002056430787e112d6251c4d4955b1b8a1474384888a833f067c0128936833f067c0d384a10876199c32c81a912ea266401b80b703821c144c487e3129a319448f9009017e219467f854d088625f20e0c19f034e199c32c86ff1eed06a64b9819f006e199c32c81a70dfe3ddc4c380b709421f8c6329009123a06a4432854d12f506960d28936835310ec4cb8987123a02fc64141a7827e067e49b8025133e00bc4b9413f834e319409f81a9006e006c333879f033d06a60d489010c4257620d4c159126d069e49b87e1034b00944b9419f84ee0626202959e82fb09dc8b7410f81c60fd4087402782fa15cc0138de482fb4f946f641718e0a05c203fc07f099505c6333801b04ee04c20afc4a1087610fcafc4157804637dc6da86f31b9104c615e8679016d035e2df86090c82))))) (q (q (q (ReplayFast.packedGroup 6 0x10c421980eb071213dc58d816903963a9c4d78ccc8397010c1a88f5282d300dc0758fcd0002012c13682ed02d20dd423386e90fc2284c5578bc50e1e54320b4c0370fca0862075c04b239a39b412180eb1bee330c2188433006e1ba448689fb153d03ae01b80eb066e10c402591cd1cda090c0e582a1197600dc2188243009639b48e680eb066e072c150816905ba32aa0e5cdab02d20b7468d40eb806e10c412a804b239a39b4121816901d636ac16f8e18809700dc1c282110862012c3f287e300ee187c46f88150e92095442a871f028a040c118858701d70a842b1404b861200dc40a80eb0c46012c1c284cf07d5012e2b4803704a6095410884310bda08ac13881cb066a012a0e5c56904ea3c6411483d4809717b401b8385048608442188433035e0c941d587510c0e00841e1804b04620b6c19581691fae0b2c150836b1b56385470d90e9108e39ba0b4ce03054233120a2ced1094a0a62075c037086210cc075814504a606eca9e91b9065647ac3f386270f3e1f141c085ed083d051600e8037086220541298385086605142678177072613d4313906f0d2e339485d816909fe0a847534145806e0844218822b028a0d449899311034a0df20a2c431006e073c2f6801d01d6072c40a825304aa0e14121814511be07a40f08697078a1f9c3ee85ab0c0e136c85d816905420af20f0c431086600dc24b82db03c107a62f68037086617d42ff860507860f549d98360828b10c401b81cf045617b407581cb102a094c12a83850486084421987e10c4e1e7c0a285ff078606941ea841f06c20b6c32e829323a6339c0f084951ffd0516313821124ee181c791831b0b5616a435c814481d7072c01b8431066a1b649a48007015e007407587e10c4e1e7c93b871f0e360f5479185470466118c621810b986a306c2b98c4481d700dc2188815066a02bc00e84a5000e0cdc0e58253070a090c21988df01d61c7c38d85470466118c0e784f50f6e41bc6218697037607840b482a11c06346c650810b033103ae00b800704a610c421987d3079603ac0dd8351043903ae0ba80eb045a07a2075c03704a608442188233039e0c6c0be858703c20a840758caa83c310c421982ed121a203417089ac839700dc218881504a609540e585f50c4e188c46f84f10d32011c23184f3066e080c775858703c21cc42b2458781d6346a279c5f309e6128c2da943e85b70b6c2b18ccc89e71694a1f41cb870a061c27983930da6237c0d785ed0f7a02bc1ea83e723ba16a44a741b78a3a072c77381b68b0b060c4e24581ab5a0a6c0b442c1858200722bfcdbb1be60a0c6ca457d9b2e332c14d8df48a0300dc3f285008af7283c1f289c08acb37d41508cca87570eac6f44563ad1e333a1d5cde105423302170d4e707550a1e14e8d1b1c320b846d540b19a4a0a1c14e80b11a491576b13962e8a774e4c52581cb187114be1418c1e8a4b589c3e884eb0146029c3de81168a3f1f9419045179cea3ad41418e4c8a232d9c1f28a9a8a1f10eca06450b827e2a62280c887064113fe52783e5145113b603f84ed052a0a3c13e8d871ae632f2276cdaf05120a0c65f8d731b11134601a803d0375133e0d780072b15132606c803688e311c46cc420f950e2a741078a96898f1e142f044c18c1656ca25fc5272a3e4caa25dc61d116512e611a8d08835719540d540e18f4a0382062c79f018903e618280f8861f0c3c46642ef8a620bba1d5c9311bc10e9e1d583a6841b083401b40b38fca02ca193c5290ef9002e32b800a8337066c1934033806651f2249c213092501de3f18076896b207401b42b799ba0ada17ed38d034d085e10b874b013d0abe1ed82fc8017002c157415181da1c4c0a842bf99aa0afa075c0eb143603b44e944a1954e0f945d1449990ba2e4a04bc4ab0c3e025a163c323058d0ca61a8835a80e301c4194817702964b6a061c385066a030a1d3c3a7169d0c4617a889a81b3126406c82950621126606c8dc90536362224bc0ab06f9124e050805f00410f3e0d283ce872f00941cb8aa088a7114c553443d882610f2248c377016f0c5405b448b804a0e7451844839be6332414d8d94812f120c45e80968907015445c448182b22a9a23fcf25118a20d4452923f0b1a43f21b6cdb106da36ca032c06525a511d623a8b990a62281a23ac5450a5a2812238cd9b0e4e3652235c5a10b66572a233c6e915e10c5e7a08691062d11860b3802087d70e4c27a43e987d600941f4445f8d260c2a22ec5c71461112e349844a88b731841e6840f26451166476900311ca227c91a8ac1156a2aa4386863d0bb24cfa0d5c65d095a06aa229c15917410aae10880210556011c27742bd9c2a382c70c8ca11ab219d470d42798c5a517a069c27901a5016613c8058852709e415e40b7852602da105c2790415112e13c8f58849f09e41274449aca202da07cc0f9016d003600680b6832b065405b4037806e02da222c279231910fea5a80b6887b09e44b341f184f207c221dc279295510de13c8f36885b09e4263442184f2389204dc2790135107e13c882686eb09e41ba40fb84f203ea20ec27922d9105613c842c881b09e437842b1856202da08bc279022d06be13c81ae8817107c05b440984f2228a203c279225d101613c8670880709e442043ff84f231c21fec27926b10fe613c8d5e87e3) (ReplayFast.packedGroup 6 0x13ac27480531dd61454a9185a30b520f043e9840d07c200742bf80192175014e0008037013610f49ef404d806e012c6084017806e10cc218804b0002005c3f083b5009a026c111962708420f1c110803d182210ec9d791eb0b4a4d9c5338c46809b00dc04d96270fc2029438082b324ea3c3420e91eb287a195432e80410b4a0904533801d187e3534ad682872175005e2198431002e1c7c0078001009600dc2109627076a189c0268385014a0acc93a8f0d083a3b8c020818718424b446a6835d078606ac6068c4105c630c2026c017000200dcb13800f009610cc60884e509d21efc2bf833b0306013401e82c510da00bc4f8853116b501360008037084210c43cf80d2803730f460f829d1859005e3f3800f8002012c21980370c761f943f1801b002e083411183b500a601c402d800f0ba6172ca5d8c470099016e1da805b016101c631d80a505663c3420e865500822b3c61f804d809a2d9a02dc09901d5014e21892bc803700dc00d9627005b221c2a493390e0e17aa00dd3b108763cfc99c4017886610c402580010fca1f8c00b871f006e589c1da885f110e07c400d8041007a2b3c01692bd158a1b9c7538d43147226aa016c86d071601c454d401b802e00dcb13888703e2217c04d82230e3e3c3456286e70a2e10ec007850f0b96099c1c581750482447432740178e3e00dc26885d30246003c00b958d03264d34abe8389029600840528c10802f598cac880371e1a0f640da80b0801f4ec430f84e50c9500060258431086600dc04680010fca1f8c12783210876003c2e982a328be4ebc081801b002e217c1ec81b51a6e32bc14d8d26802f023400087e5006e00b4369837f0866003c2e98123087610c402587e30a020c84a2f93af0036090412782a30206187c0d0850f0c66083402d80170afa00dc20c80891d060f9462c8c731826014c63b408998be31d460c80531901016e1af8b6907422d22016c001001e174c04680370fca10ec31985010642517c07d87e3086610c4025801b0f221cb4091824f0a1e0904133808900420a8c08181d72a61006e01b85d30642187c31981932afa0e241c885ab00b6005e36983c507a9003e04680010a0200dc3f2804b0866003c00b86d3035e0dfc414911d00e2144405989bb2666203200bc05b006d003e046803700021f94280850f009610cc00782671052005a007c43b0482003c00bc1af00b500060468037009610c42198169002e00b40008173003610ec07d824f1f8e02540574173805a005c0b4808d006e012c21884330fc2189c3df81730b06007430485bf005e189c000803700b60cec0d7811326260d9c107402d802e05a40468037009600b43f0805b26660664775871e8333016c31395150ad6302c620841e82e7025477f953d0b66107c02d402d802e023401b804b086210cc12780fb087600b47e3809524de02be8dc824104ce0e640c693c10fcd00b6046801702d2012c219801b806e016c36981af06160dfc00386910b0600746798172802f00dc025801700b5006600c85450a86089c55540198af614fc51183e51389005e0b4808d009610c401b86d3035e129400b87c309ce188c1bf801d0032006c01680af02e7160485d40af806e087493481a3015e0a042a28ac2815f2e2c1fd830e803700dc0468169002e13840258482803302343698037002e1f0c1e4843b02d2188c27384e126660e1425b86e100960bb47bf846d003215ac05781830afa366c706801b03f902be0258483006d0066017818310be116439d4017802e260404686d3006e0e1400b83bf0ac214740d780af02d24ccc83b863128ce1c245f68019006e2b0c05d81a28033007404686e105da48d45aa88ca802f023401b81af015e10c42528017000e05a43698385009610cc3f087bd0f7e477400c94d507ce18c480a84dd0b6617b49a48c0b02e615ac42f81c30002097c0cc8c070e5630120ccc0bb0332314414d8c7880331bd425785610c6a41dc00c85ad0dee0b0c5f64169811a00dc19087bd0f861f84025803700b60ff41c281af26663dfc057853a811b00dc025808c82270e14252832503ed03ae57c8a1d13a9014e029811281570e1410a80ab04a2051476880050b6e144cb33404b8862012c0758243006e05a40db828b1b5600dc1688906836f03ac01b804b099505a602580eb065e00da089c36f073e19ca075c1690486094c12a8309009610c4219803701d6112c08981cb2b06079c0db8c95051232620dbc1e1096e06dc0e782890a41073e0278db71b7219cc26e884b1b7620142449512836f073c0db41e19b3e0a246d241cf9802220c422804f0ce65a020dbcdad1b820b44702411388961a4c272803f1ae617b42928c3718761cac62040eb82d20c240258211086200dc31387bd0f7e06dc0698037009605a431387bf036e0dc43f0824304a60c2421880eb09ba062413b81e1039e36ec6db8c95197a044c0cc41cf8512073a0f0c4311bde1f240cc41cf99760b4466241cb9bc236cc1448cc0830716140c18531156d03ae01b8627036e0dc413080eb006d06de0e5803682d30c240258431006e05a475187bf0fca1f0c3de81b70397010c01f80470e420b020dbc0372c621a4c66f86d107460dc42f681e7088a459c0db8a4b186d05a6184804b0aba00da075c58b0581012e184803704a6012c8e68e6d0486)) (q (ReplayFast.packedGroup 6 0xdc73083dd096a1b646e987290e4e22242aa8dcc803300040138017000600da00bc027000200dc03f801909ca005c6e488c11b1e36d46f984c5048e08ba00bc001006e01fc00c84b7004e13942748017161e322c01e827d1b7636e40218c95022a12140158d9f048e00fa015c02b009e0db403788011006211444282370c9a111a021c259007f1cd46de403d800200dc013803d048a368401f811f1a1900fe00082d31b5d00f601b8001004e01fc00c84e51b9a322c21a803d048e00fc3ed821e807f0ab410f403d9b9e09a43958dd30fb60372013c001006e009c017c02f007a0a541448dae807b58b46e4402fac5632fa013c0370002007c565801d01b2237c01b87c3083d007e5f68c29052a30b200ec01d1bee374414a8ccc803b00741508296803b05546e44017803a005c0138c8b00020eec21a401d804e49d40138037002e006400f832909d64d1400e8693003213a400080372176042c0248c2704fa30aa013c037002e009c2678017005e014a013c037005e000400b8019003e009c21a402f877200bc3e18037002e006400f8001007a0dc401f806d0086007201fc03700020064017803f0e821ef41dd84d4805f020c01b8017005e0064273800108be237c3678741007e0eec089402f8002005c0178351006e006400f806d003a02041dc8083805e005c029c34b00a501b63118fe2805f006400b8037003e0dc4516835b0726000404184cf006d007e195874b06a61efcaab839303f1000e93a8002802f01b400c801709d6007a00bc001002e0adc1e2806d002e000415b86d3006e4d7c01783d4802f01b493a801680db00dc036800103520ee402940c7818e173c091412985aa361208bd6911aa5044e26a831681f7346468e87251a3503c63eb8f4481d7058422740db80224b1490d40d7a78e0eb47b440d38c7604440128aa1072e034c2a283011f5e1262069c1d30c761fb420987ef072e175406980db01720fbc06b40db8c4a535421395aa81a718ec08883ef0602009421580d710fa02e4801844d11e9031e0b6846080cb01942dd40c3872e2a9a05cc0b915790306182837b044a0ec413540bf8f122e8a059cb95004a2ac2058c183004a11d2057cb4b0a6227aa055c76b0eca030404f40a3817a18642fb927b088622c204dc58f004a105204cc5310a862e3a046c3e506423aba044c40102a101de112826680e307fc4df80bf1545017e24683db094100be0178291052a0a6c624405b914a140a02cc6d90d9a06a202ac4d9004a1332029c0010869013602a8020809704a4504403f984a00fc5fe827d17f100fe144827f18d1008e09f8a488037006c01f8815065a30946068c2d04fa30a412182d31845006e00d804b0a5e30b200dc01b102a008c61e404ba4ea3092017c02f0521010e17d82b680732b1c0ac8be6805f2fe41478bf0803f00042644019806e007c736801900020362013c037078e48bc1a5803d06e1007e029803707fa0d1419f83210032000415b86930f861ef43df809f07461b4400f9629005e00f411983af0072009a01ec2b7006e1c840238043010500e601b9629056e08cc01e8039029e05241b04039856e00dc01c801d02ea020201cc03900b100f699890ed026609a402f81a48073168c2e6855b01e2146a017c03700321d041a2833f07fa0adc349809f0da20c847a083e70ade00748dd90b10101009e1a2833f07fa0adc349809f0da20e8c09c813d00aa00e404981a5005e38e42de401f806e000400f9628803300dcb138019025a0c841fe8345006a036c051842d0256100c01e8093004d00f601b8bfb0d26027c3e1802f809637ca013c037003200d4b13801f06421f9420184050b7a00f431a85a90099006601b8019007e101cb13830902760c8402d86931ae60ff43f087bf0806059403b8e61003e0ffc37082770a3a00dc12083cf04d20d4435d86eb21ee00740138a7b003a48d401788cb10be1cda00cd275006e0c84b13801f080a000461982eb0f861ef43df804d07e24d14020801880b749d42198c8b148600da029c51f006d009e0138d511a9209f46a5404b80963d04637827d18cd012e612827d18d900f628e81f100f212cc06385bc802f082400b868f0f7e000401b82eb056e30cc127832108760124025803d1db201ec1c5403d80020adc10480170f7e00dc19084e517f60f0401e404b800200dc15b8209002e1efc19084e517f60dfc367843b00960f041758c3307c20e2c9678ed9007b388439a872b1c5200f4744404980963d0408b8cdf0f7a3daa01ec2831c69006615b8037003a52ec01e8018802f000415b8209006e005c0258049268a0074232803d97ee56b200bc01700a610bc1af8001056e00f401b82eb1866082402683bd07763daa029c001002e0d3421a404d80960c843de8408802f000400b803680971f0c275832080930adc9a28019856e00dc00e84651d02213c13d8048802f13b40ab400186120002007c4ab0099000600b86350002012c2188433006e589c04d84ab001e029438082b3064a10dca8a86550cba00649ef80c3237a138c2db85b50b52181c1e1838d27f61b14133401982264af427180aa801f000401b809b00a64f7c00c800f03121f9a029c0370096000400b962700323044255812f009b1454a9186b11e7d006600b8001006e589c2558635001e012c3f0804d025e) (q (ReplayFast.packedGroup 6 0x1f7c38f402b8f3e00ac0be802d0fd900aeab7933900561fb200fc3030262004c17e801106ba0c64006819f0eda0c8c3cf80370f560eec00f925704f23ccc019401f860604c4009819f00221db41ae82fd0632003419187ab2592007c019cc250bfa08f460d8c2d183e30f46208073117d007e18181a92592189c09880cf0026067c008810d06ca1db41ae82fd063200341dd83230f3e034406487ab200e181c15a84d708f2007c32580350706093415c80ff08e2049c019883d07d100d601b8f03004711e42dd80630d71007e1818131002204343cf862700260d741dd860709ae0d940cf876d05fa0ad480381a90632003400f83150ede034401b8023006a4b2463540358b4e092c249849f19a61f7c2eb4023802204340d5801306ca0634181819f00221dbc08683230f3e004c09880370f56175c3ef806e803f01f40dd40118f3e004c18181a905da04c406880cf016a00dc31381a7003e00442b781d5079e0f3483b831d029a0fb401a80db27be4d6c01181310352033c06d856f016a00dc12e892f08d6572c80385d3010611c402483431aad00d63cf801f03aa0f341f681a7060604c40688011079e067c313856f20ee004c06781a9006e3c8417680b501b6008e19e850b027e27ac56b8b4b015e07240e2401f834e067c3a98013060604c40678037001a007c01a803f00da018419e802280c300dc3a995710202008c0ce80c5066208e42ff85f90e960de408b85bb0ef211dc03082d702e212e41a18d8480db0c0c09880cf006e067c00f803f006a069c0068753002606a42d1802306620cf43a5877904b61a549918903020603143e785490a8e175a011c50b004604fc4f5844f1faa2b5a01fc3030262069c0068013035200dc01f806d0ba61fb420883ad039901b60c8806d018a06fa036c1910bfe17e40df81bd02021fc201fc035033e007c1818131034e0034009932318c24da40cf80d1019e02d4181803723a61f3c8f186490662020a01ac19f002600dc01a9323007d00d60098037006a00fe198815e806b0c0c098819f0eca1dac00981a9006a0eec96781a7019e00dc0af833d0492045c01f8acf09be1c1a01fc7ed287a05f4968804901620d0c6ca403580264b3c2b4830302621e7c01b86270f5641dc1e680c508220cf45fa806e803f1e7c0e9845a80270c0c09880d100fe004c31c801f034e05e47b394d9033e074c0d58c6101563152015c0f3211d007e009807f060604c400f802b006a0d640cf403581a200d4038819e806b223401a9598805700dc083401f8026054c01b80950ea61dbc229801f10a5004e01b802b01020c0c098807f0026003401580d1035201c401f81791eb61d942e780d129b200dc06780c90606031c06b825d08e601b42b0863508ee06cc78183c6810704fc4f58201169a2b5c5a2920107f6038ca61403f860604c4068807f00e2004c0068037019e00ac313832306b21db43b383551f8e278c03e8083020a099c3598165013e1fb4256803f0eb5020e1818131019e1eac03687b11c6e099c76c869d0132020c6c38db3192a36fc6d886a51b3d026670c8d9b1bbe36b46f58ca30cfe1e6a041c073025200ce01994f91c1501ce41f82d510e20fa46d2406d8f9e3182009c303026200ac03f806d0a3a00dc41581a70026054c06880c9010605bc04a875321f601ca04ac0370101020e068803700e202068a0830680e7113c039406d860600ac00980370262033c06480fd105601b429f80b10a8a3bac449406d842605046dd402b80fe0c0c09880d10c4e067c038802b09be516a02ac4d900aa0702015c303219a04c4068807f033e01c42e987df0c66221c01592fb06b20d5463085ff010200344538303026201fc006866308f619a41aa876706b203440388037036216ec03687908103174c091402b860604c4313807f0102134c068819f00e21e7c319904707ce069c0d2807d060604c4068807f033e01c43cf8627208e069c14287650fbe00dc01580d7075a105c1e340818e0e516ca5d407f8292052c6304071ac4a05d2037c71f019e01bc012885f1ab637e470c8d9b07d220f445f406f8e3e28249b780991882401c709406d809a0e3c3c78107053d0136109823b053d012e1cd83f30ca1007e46a80b8803b03cc80b401ba2f254d2001c01d00360a34001881500fd006e00e962700361e9431b84eb014e012a00ec01f003a0a34017401d803a237c14680d8803b0a3400e401f8f4a18dc00f801b07f2012e1ee8003851a000c521401f8fbe012c00f804d00da42241d980951f8e0a34931802f1cda0072036c025003e01c466183df13d60a3417f401f8c6e189c146801f051a00bc20f801c809b0094100807103b9012e02587df00960094026861f00e201b2026c04d009600943d2863700de167c2e58a79091a1ccc05d83e504ae330c41683e1014e1f44485804121761d4c1b4406f804a282402681ed009602ec036802528be136408195ef174501b604d962706423332029c1770b5d0136012843d15d1012e21e87cb004a012c0268a610a8a00940268a610c1e072402580bb05e101360128ba1013a012a024c561016237ca021c2510956040a01fc715096100d601a80a1009900f62d291e88057174c0e14027954e2e8457488e3169d00662fd9142802f1d943b5809e800300040ed8027002e006493a8dd1014a) (ReplayFast.packedGroup 6 0x28240838013006e0104023853500c212aca09800701721e940f14007800201cc504932d14c6060430f851d154e07242b8806707da0fec5b887a50fbe12341728b4f03b20c542b38751000e033402b87b305561104022886d072a3c9a033d2a301de20c4242807c808f00040208013006e01fc574807314122a9c0838ba50802011c030932d14c6123c58b88ab0f26078c05c80ef090a115a023c0130a6a00da020c013006e14fc03140138002147403f8ae900e62824553810708de004c031860f0a72018477580df1092298c03385d501223d8446288c7093a02e47928efb088216fc867857719b22dc2009c0010ba201fc574807314122a9c04080b90c2a010404185f10c3e450c03094371336037c0348a63112e170c0094041800214740398a091e2600462e8846f010e1274023804108a211549cb85f10c42479498f8011057d020e00080731e262822040c00100e6503c504407f800201cc504925108a501ce03980630a8a0004039845315d2038c55381c900c6183c084880700fe00dc2e288c310e620bc46288c711962e945b88f251df623a4019943d225214dc3848a630e7a15e484480e9090e2d3c05c80eb0aed01fe000807f00e6114c57480e3154e018c307846f010201842a38c3718fe21245b88a632c6e1fb2040c001154e01cc2298ae90392018c30780e3100e23da03fc00100e6114c5748063154e01b438888168057187c2e88553094634fc3d9802a80fb3bec22b407380022a9c039806d00fa34d4030407d800201cc0368887006e264429588a9114a298c41c8813122a174c177806900fa2ba4914886316e101f60008003111a2e941d68fb716e101ce000810900e6018430f88870a92516c01b809706ae298a039c001154e02f425b81090a7a01cc2e893610a9a11bc2f88cc925e21452039c0010a7a042429b8aa7017a00dc03e8a6311a60e1c4058ae91fb2000c039407d800201f405c87070c3a172c2b48aa7017a12dc084807f15d2000c0c78ba503a24e2438780d5199e578cacc407f80022a9c5bd8a3b174a141c5b8407d80022a9c05e80370a7a042429b84b7020e15c421180a3059e19240a980eb14c62d3c45082a515d228ec5b84073974a01c67db8fcd16e101be443800280db00044b08ab880cf000401281071fde130476594b11412018405c8f61006d018e000885880c3000405940558002009408381c921ce3c9446294b1098242b488d8037172a298c7b080b88037006c49e4049804a00ec191932d1462522c3ef8abd02ee1ddc562815d032e35f201dc02507ae225201ac7db0faa07ea00ec6e10f89000e00580030002114c00087df0919000e024803b00aa002c000908d0826532c90c8d4103a61e9401b8a090006405c38486d9154e298c035854305f214ac5cd8fcd003a207c40888e92612047439d8b95016a00d200ec001154e2824531803700d6172474c8b71030a0072001c001082616e46a0820501be1e342d585a514124234a6592190c6e00dcb1a8aa714c62dc400185c900d6061413990eb101e408400ed035227a22740a98b4f003a29e202ac00100162e82024c03b001600043d58ba10826532c6a0925115c210f4955834701963c2c5d893bb087e038201dc00b00021202005c00b00761eac019403b8002002c01280370076271c0248ab90bc635048468a3100aa0f5c285812517b62a8202ac0010bc6372414682a9054e37dc42a86e51561012601d8037211a0094518852b138d00ee005802524a22ae420992bd15c2037c0a18ab0801700940058ac50fbe2b0a005c0010c76009401b8107158a3504a5888d110fe01240058ab100aa17c42fd838500762a847fa80c30a16089401f40558002009431d8107006e012400594b111a2204c462885700aa414c80b80f70b6a4e4202ac2f71a8209b420987090fae29d431d802501be03dc17382e9022208d41f78541154228c41d693ec8017000420981d30f4a495c2558a750b5615bc2b6908f057605f4284800a809318ec20994b1118a227c29f81d30f4a18dc55c84690092189c02a8607094e13ec39184fc80ab00042d685ab040e43fc847404995721e9431b8ab1061a46c41f38abc807f182c2e285330c7e234443f88c71df6009475d8ff514620e5482387f7157900de0008498806b1b8442a401d8b96046c30e8f752cb60d3c10b801d01e61aa425d8266806700043f740318316171c1cd88f2805b0bdc7b8402b8f721432011c0010fd1007e000830506424cb43f7401580021fb2009c1c9225220c44128efb2bee12f40ef85768023082c182400d802200541d98303006e06a4008819f002a0d3c1e380131e6631840e9813103aa1dbc01185a30b4e175ca8a8037078e3ccc067825b049209740818067003e0032011c3030f3e55bc008819f002a0d3c098803700260f1c08681a901a20974781810718c217fc3cf83cf00460a7a00fc10300aa03ea009c011033e00541a78c6103a60f1c00980370fbe02dc20b40158022004c18184b70f56007c00a802b1b0e366c16c8d9080570c8c0184015806e0c0c008801306ca067c3b682fd003e00ac3cf83cd03a604c419180cf096e1eac01687ed002a00cc01a8031806220fc42188710ff60fa46fb8f631b6900d66838d911b1e106c26c4031843653e40188d588067353c6f48d8d1b66378479788be805b)))) (q (q (ReplayFast.packedGroup 6 0x234444f8efb10262f7c08c84a7016a13d4220844d0aea02e200ac001000e00947608ecb146202e4074904701a6142a002c0010026001c0128a8b002a1fbc000806309f2041c2098d41005601843138039257a599c0028144807314b40038025211a28c488395a1118a2344016889f10fe1b8475d8aa1033620dc25384488057000420981d30f3214b431c84f9000e009425b84a9061a0f9c05c9235118a234444f887f253e20dc06f8aa12b323aec518402780c6001c01b800b0a4e171401c83f7097e467c3224013800e00945458013004e148c2948040804f13e401380df26aa104c69740278002009c003802b0006221c3ef806102861232015c007004a0bdc27c871f158e3ac47488d3f1c5604844728d03005a0a8418240278c7213e40038025138e14c402388a9113e009c40988e50056002c697402b8c3e14c407382f709f21744016873d05de046437086bb00d202d4251803d0f6600ac2db85a92a51011e0038025138e14c407394ef253e010601b888700c1004e00380250a3a010400989c701ce53bc94f80370aa60182020c8a5122a001c0128a8b0026009c2a9800b158e131c0474027800e00944e38061000e00940738143158a229448a88a910b61f7c56383f7098e0bcc4848aa1002f1e4c13681d3081e0f32009c007004a2a2c2ac8557006e002c0308ac70626023a003c00100e62824003806d0026005c57484530ab2155c01b800300c22e949b791d1114a24540384017800e01b43888001000e01b40768aa70392004c28e80731412005c03185590aae00dc03092ad14322dc474a8a62802f072430792b503de16442cc92650c7d004e000800700da2a9c00b8ba526de004c229802715d1004e0008007002e4dbc009806d00e628243108f130e3e1b7c01b402783920066076808912aa0c7c2f288350b2e016a00bc0130fbe0004031845315d2005c0238b70802f0004003806d08a62ba4076806300262a9c2968711002e212405c80e914c5005e2df8ecb224a23142cc915080270004009801703261234003806d00e628245538019174a4dbc3ca80270c764cb416380610e0e0e9c05c906300ea00da013c001154e018c22988f88033000400b8013000e01b4553801900c6114c57481c901da009c03080010c6e004c00b8193091a001c036807314122a9c0839089287a2d3c86883e3017215a42e78f6101e200dc2938d32804f001c03680ed02f61c24a1e4019800201cc0f240178002004c246800700da01cc5048aa714c6005c011801915d207240768c8f143220c441a8061104a22944678327169e00dc0498377003b0c140678225067204dc99e82b680333fa47898002802f000400c40138002123400b801d004e2ba43838041002601bc011404180022a9c53180b902b62d3c1db8ec900a5004e00087e9000201cc504848d002e00740138ae90e0e02e403080130126001c0368aa70f12148c04683050752350411292ab03d61e0c13240278002298c003806d154e009c50c8060804f00045538a63000e01b46478835114a2dc424681b9169e03b400e863300e62824083861f064e00dc04980270ad201ec435858302d61b043b482b4804f00040398a09000e01b40768aa714c6323c41a88a5091a2dc4193803707f6024c4188efb03722d3c05c87630cf650841ca805f0ea603e4060822519e500760008a630033001c0368aa700c6114c68a8ae8802f00045b8800700da01cc5048aa7020e005c031845315d203b41fd90cf08fe018449580b91ec2300c01b401780022dc4246800700da01cc5048aa70e0e4cb405c80610026005c5748333169e148c00e40178002001c0368aa70392062c1fd94048027001c036869f006d001e000807314122a9c0038013002e154400c8a630ba64cb4a2d8621091a00745a780bf011a102a00ec57106460f8c3ae87771d65006600080731412005c2a88013154e01fc57481c90302170c00c90cf254644a45b8840101be2e943ef848d23e62d3c2b386030a2a16dca3d401982b620c441988251df64084afb8457113a02d42208069285200dc93d80610c3e404200bc001154e01fc57480070026018c00b80370032298c91a88c5091e2e942df882f16e201cc504803321122d3c013849b07a2018200cd235119240844638efb0b7e18540c096931092115c44e82cd05c6121c02840178002018c003807f15d22a9c00985bf105e2dc491a88c5091e2e943c688c92042231c41281c900e62824083854f002e0fb484787170e2a00645318181109257dc09a889c803311bc2a786350baa024438c9637093a17bc2fd85ff0d1609ba00bc00108de5a4c6298a6301be0064b1b40138002001c03f8ae900e6282455381070172004c01b804100c6011c307864316e2231400e8016808f00040398a09154e0fec02a40418002020405c401d8a9e11bc00e878d02fd00762e6808722c9004e00080b9000e01fc574807314122a9c0098a63281e018c2e2882f16e200740748032803b00040398a09281e018c2e28007154e183c31f88c500fe2ba400bc48f1749004e000807f15d2001c5538013174a1004b49800100e62824a0780628027004c30e86250065004e00085c9000e01fc5748aa7020e02040319693206620bc46288cb16e23c9447487a5006650f489487170e2a445c00b801c800f000403f8ae900e6) (ReplayFast.packedGroup 6 0x24563870f2a0630240258395073a2394550813f0fd2188400680610a6a4dec39d873d060a089437086bb1d22098c02c804d1dc5003600087e9000e00940058a31000a01b4009925115162b1ca81839d027e0bdc0258aa1072a154408384ab07a2504c3cf831503c64c3c475800f0f7e0e94851822b079d00260008007004a0bdc002806d002649445458037001628c40c083f50aa2041c3ef848d055e1e94182800d0a6a018430f84ab0092033c0f1813f239613bc0048085008a03d424880df154254dc7cb8d16801b00040038025000a01b4009925115160fd40058a3103021f7c24682af05ee0c143d280370b92154461b8e8d08222a8468b839b10ee513c0d68899038e179c6ec8001091a00dc00382f700c2185c3728dd1277a3a3c24384c280170004009800500da001c005932d0aa20184a2d862100220bdc24680370dca14d4708801f1b99002e002806d0026002c2a68007004a271c00a80270019005600380251516000c00a8ac6801b001c01289c700360c4400d8007004a271c005800d03da4e0c005800500da142428280130a9a00dc2a485d30c8e048c94893df069202a401783730039006e0008007004a271c005800d03da001403680130a9a00dc2a485d3020e006c28285092706358c091808b00424f7c0548647003a3cd49078130803b0004030800500da18d400e8443017215a40b186070f4a1eec3f4401d800a01b431a8007004a383461a870f0c0e1f54563401b800200340f6851d0026174c00380250246006c5638417284601a4448401b8002038c0098c0d000a01b42a480610ba61f6c3ef848d0dca346c28393bb27d6342a006c00701c60fd46898007004a0fd4002806d0a1238143878ac7000e0fd40f680130ba6191c0918c311e324a42005c001000e00944e380130ba60014036801b051a008c0069511003a002c54583f501c61f7c24687a5004e00a469c8eab032a0f5c9f4947300ee04fa014c001000e00940058a8b138e379c002806d186e18d43ed87d908222a8406180e5027e01a4112826700ca16dc0568518804f001c0128395075a41ac0c58aa0803b00043f480130c42516a006c0230036001c01289c705ea004c35d825d04be09344468a8b01c60034030801d0002001c01283f500261f7c24686e50e7e23947929317154210443c693ec801b00040118007004a271c002806d0026006c12f828d04ba223454583f5186e038c12682550ba6068431a81070c3e12ac00680351a723aac72a8ca91c964e0c6b1803b009e00a423e87a51e3201740788042801b000412a8007004a2b1c3f4800d0e1e0b247094023800e00944e380130ba60014036853d28be018200dc0130ba60014036945f00350076563848f24bd006e0038025138e0bd4030853d1b990046a0785510ba600444c74015802a3edc047401580020014036818f0026008c310945b2cbe00dc2e9945f00c2001c0128ac707ee0bdc083891112323bec43f82a50a16005405c93891d4a059c15d9598802b49ec30883410849004e0008063000a01b4003802500262a2c00a84c11d96006c03080b9158a12ac2b49108802b001c0128013002a0fbc04740158002005401b88d110fe23147ec8007004a004c54582f7000a01b4083842b003a2a840618ebb1f6e04fc5188ac7031e475c2ea8a7506c60aea00ec007004a004c47d40158002001c0128013151611f400587ec8027000400382f700c60fd40098429002a1fba00dc0010c1a001c0128107098252c4765945124e2018401b80b908ba3d844e34013800e0fd4002806d10ea21f47929003098252c4009806129a200da00ac00100c600140368007004a005405c801b208e142c1e9801d1542030c3a194c7138e21f41e890030982018200ec00101d21fb200dc0010f3e001c01283f505ee0014036810708ba28c4625818100622b1c4798aa1091650f499b813f0e2e0ddc1584015800e00941fa82f71d9623144688f25091e21fc56394c72c6604fc00a8a31218e00c400cc1c70ace2a8200ac007004a3b2c468887f298e0e54462848f158e3c942df879f07ea001403690891542237488d94e5138e071c2f380df002a018425592570a96552200acecb119623a446388990c1215c4002806d000e14e400a937b0dd21c242619409088600da00ac007004a2a84002806d044a03e401f8439006d004e0fa81f30b22514a002c007000a004c03183f501da14b438892b503ea448ca8585990bce5512009c0150026001c012800507ea03b40f684f9003a040c00c80610aa600dc00d818b154210446894019800e009400a800501da006200ec0150026001c012800501da155c03080198286225200ac007004a00540024013800e00940028013002b217c56380890bd20062009c0010026001c012800507ea03b40f684f9020e1f7c3e987db091a0bdc0a18061002a14c44e3932d009228c409f81810bba0abc1cd8751032a2a8403c801c802b001c00283f501da07b427c8d391d563a3408183db0609004e00087110fbe12347098007004a0014076814300c214c44e3932d146206042ee839b287a2a82002c711000e00945458013000a00cc0138063000e009400a855500c208fc0158ac6802b0004003802505ee00cc28e802700c613e4088855f01ce189c0a395a1158e00b43cc86e10f8a1d4c00a88c5118e)) (q (ReplayFast.packedGroup 3 0x1f32001c007004a00244e3800d00c214f417b800b1462003c01b800300d6043c545400f8002003403080130fbe12343728007004a00244e3853d000a01b4083854d08de17449b08e110be24ea4a0f817d23c90036009800500da001c0128009138e002c51888870a9200dc04b83568013004c004888700c20024002806d00261544006870923ca17c49b0400d80020024009800500da024c9c086bb000e00949288a8b07ea0bdc0058a31001a1f7c2468869143e0f5c47288ef027e3c9443f90c71a2e0062006c0010012004c002806d2cbe1fa2004c001000e0094002806d0026494454583f50aa20bdc0058a31006e) (q (ReplayFast.packedGroup 1 0x1c01282f7001628c40258aa100c214f401b806b2c2a2a2c00780df20fd003e003802505ee002c518804b15421c3c1fb90eb1016215c7ec82e9002e) (ReplayFast.packedGroup 0 0x2001c0128013000a01b400489c7001a000c56387e92cbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33883 : (runProg 6 (evenMask 217) (s33883,get4 s33883 0) p33883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h56 h60 h64 h78 h80 h84 h87 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33883 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4859,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u23 Z1592 23),Z6070,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2325 109),(R (R Z7372 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3620,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1099,(R (R Z5054 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1843,Z6618,Z1843,Z1843⟩,⟨(R u49 Z2530 49),(R Z7653 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3874,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1221 56),(R (R Z5304 u60 60) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2021,Z7023,Z2021,Z2021⟩,(R Z2783 u120 120)⟩,⟨⟨(R u43 Z519 43),Z4632,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,Z5692,Z1393,Z1393⟩,⟨Z2201,Z7270,Z2201,Z2201⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R (R Z4895 u60 60) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1636,(R (R Z6236 u16 16) u80 80),Z1636,Z1636⟩,⟨(R u109 Z2358 109),(R Z7414 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1115,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1115,Z1115⟩,⟨Z1887,(R (R Z6775 u16 16) u80 80),Z1887,Z1887⟩,⟨(R u49 Z2579 49),Z7745,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z382,(R (R Z4110 u60 60) u124 124),Z382,Z382⟩,⟨Z1304,Z5473,Z1304,Z1304⟩,⟨Z2051,Z7069,Z2051,Z2051⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z565,(R (R Z4721 u60 60) u124 124),Z565,Z565⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5780 u60 60) u124 124),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u107 Z2227 107),(R (R Z7308 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u87 87),Z4953,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,(R (R Z6282 u16 16) u80 80),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7454 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3737,Z267,Z267⟩,⟨(R u23 Z1149 23),(R Z5182 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1962,(R (R Z6922 u16 16) u80 80),Z1962,Z1962⟩,(R u84 Z2664 84)⟩,⟨⟨(R u1 Z414 1),(R (R Z4241 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,(R (R Z5507 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2067,Z7164,Z2067,Z2067⟩,Z2893⟩,⟨⟨Z615,(R Z4759 u78 78),Z615,Z615⟩,⟨(R u93 Z1507 93),(R (R Z5829 u60 60) u124 124),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u43 Z2244 43),(R (R Z7329 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1036 84),Z5016,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1780,Z6404,Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z7573,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3817,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1167 23),Z5252,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1983,Z6964,Z1983,Z1983⟩,Z2734⟩,⟨⟨Z478,Z4473,Z478,Z478⟩,⟨(R Z1356 u94 94),(R (R Z5640 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2100 u120 120),(R Z7193 u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z692 u16 16),Z4806,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1537,(R (R Z5861 u60 60) u124 124),Z1537,Z1537⟩,⟨(R u45 Z2307 45),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4865 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z6088,Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R (R Z7377 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3637,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1103,(R Z5066 u78 78),Z1103,Z1103⟩,⟨Z1856,(R (R Z6715 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2550 113),(R Z7657 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z353,Z3878,Z353,Z353⟩,⟨(R u84 Z1244 84),Z5434,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2032,(R (R Z7054 u16 16) u80 80),Z2032,Z2032⟩,Z2787⟩,⟨⟨(R u43 Z530 43),Z4644,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1407,(R (R Z5699 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2205,(R (R Z7295 u16 16) u80 80),Z2205,Z2205⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4908 u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z6246 u16 16) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2381 u78 78),Z7420,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z231 65),Z3688,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1125,(R Z5159 u78 78),Z1125,Z1125⟩,⟨(R u45 Z1892 45),Z6857,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z7764,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,(R Z4160 u78 78),Z389,Z389⟩,⟨Z1311,Z5483,Z1311,Z1311⟩,⟨(R u56 Z2055 56),(R Z7086 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z588 u16 16),(R (R Z4728 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1444 84),Z5791,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2232 107),(R (R Z7314 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨Z87,Z3503,Z87,Z87⟩,⟨(R u84 Z1020 84),Z4981,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1755,Z6302,Z1755,Z1755⟩,⟨(R u128 Z2478 128),(R Z7459 u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z283,Z3760,Z283,Z283⟩,⟨(R u23 Z1154 23),Z5209,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1967,(R (R Z6926 u16 16) u80 80),Z1967,Z1967⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z437 65),Z4250,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,(R (R Z5595 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2077,(R (R Z7175 u16 16) u80 80),Z2077,Z2077⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 Z622 45),(R Z4767 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R Z5836 u60 60) u124 124),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u43 Z2251 43),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3581,Z141,Z141⟩,⟨(R u84 Z1040 84),(R (R Z5033 u60 60) u124 124),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u43 Z1789 43),(R Z6458 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z7598 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3829,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u23 Z1172 23),(R (R Z5274 u60 60) u124 124),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1988,Z6972,Z1988,Z1988⟩,(R u56 Z2750 56)⟩,⟨⟨Z495,(R (R Z4503 u60 60) u124 124),Z495,Z495⟩,⟨Z1360,(R (R Z5651 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7218 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2982⟩,⟨⟨Z696,Z4812,Z696,Z696⟩,⟨(R Z1541 u29 29),(R (R Z5872 u60 60) u124 124),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u45 Z2311 45),(R (R Z7358 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4876,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1611 93),Z6120,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2334 45),(R (R Z7384 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z185,Z3652,Z185,Z185⟩,⟨Z1107,(R Z5096 u78 78),Z1107,Z1107⟩,⟨Z1867,(R (R Z6732 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z7675,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z360,Z3882,Z360,Z360⟩,⟨Z1278,(R (R Z5440 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2041,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2041,Z2041⟩,(R u56 (R u23 Z2797 23) 56)⟩,⟨⟨(R u107 Z547 107),(R (R Z4681 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1411,Z5756,Z1411,Z1411⟩,⟨(R u43 Z2214 43),(R (R Z7299 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R (R Z4918 u60 60) u78 78) u124 124),Z927,Z927⟩,⟨(R u128 Z1660 128),(R (R Z6262 u16 16) u80 80),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7429,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1134,Z1134⟩,⟨(R u109 Z1930 109),(R (R Z6901 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z7784 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z398,(R Z4170 u78 78),Z398,Z398⟩,⟨Z1315,Z5489,Z1315,Z1315⟩,⟨(R u56 Z2059 56),(R Z7137 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u56 Z2852 56)⟩,⟨⟨Z593,Z4746,Z593,Z593⟩,⟨Z1451,(R (R Z5804 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u107 Z2236 107),(R (R Z7321 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),Z4990,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1770,Z6320,Z1770,Z1770⟩,⟨(R u49 Z2505 49),(R Z7503 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z292,Z3764,Z292,Z292⟩,⟨(R u23 Z1159 23),(R (R Z5219 u60 60) u124 124),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1972,(R (R Z6930 u16 16) u80 80),Z1972,Z1972⟩,(R u113 Z2713 113)⟩,⟨⟨Z455,(R (R Z4358 u60 60) u124 124),Z455,Z455⟩,⟨Z1341,(R (R Z5622 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2084,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2084,Z2084⟩,Z2942⟩,⟨⟨(R u109 Z659 109),Z4774,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1518 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u107 Z2273 107),(R (R Z7339 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3602,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1076 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z1818 107),Z6480,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,(R Z7602 u94 94),Z2522,Z2522⟩⟩,⟨⟨Z330,Z3842,Z330,Z330⟩,⟨(R u23 Z1204 23),Z5287,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1992,Z6978,Z1992,Z1992⟩,Z2769⟩,⟨⟨Z505,(R (R Z4578 u60 60) u124 124),Z505,Z505⟩,⟨Z1383,(R (R Z5669 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2155,Z7234,Z2155,Z2155⟩,Z2992⟩,⟨⟨(R Z747 u16 16),Z4833,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,Z6042,Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3432,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,Z4884,Z883,Z883⟩,⟨Z1625,Z6158,Z1625,Z1625⟩,⟨(R u45 Z2338 45),(R (R Z7392 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,(R Z5117 u78 78),Z1111,Z1111⟩,⟨Z1876,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z7703 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3886,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R (R Z7063 u16 16) u80 80),Z2047,Z2047⟩,(R Z2834 u120 120)⟩,⟨⟨(R u107 Z556 107),Z4688,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1416,Z5769,Z1416,Z1416⟩,⟨(R u43 Z2223 43),(R (R Z7303 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z970 84),Z4930,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6272 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7435 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨(R Z1143 u94 94),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1950,(R (R Z6917 u16 16) u80 80),Z1950,Z1950⟩,⟨Z2626,Z7812,Z2626,Z2626⟩⟩,⟨⟨(R Z403 u80 80),Z4202,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1319,(R (R Z5496 u60 60) u124 124),Z1319,Z1319⟩,⟨(R u56 Z2063 56),Z7146,(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨Z607,(R Z4753 u78 78),Z607,Z607⟩,⟨(R u93 Z1503 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2240 107),(R (R Z7325 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3184 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),Z4997,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1775,(R Z6366 u94 94),Z1775,Z1775⟩,⟨(R u113 Z2509 113),Z7561,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3794,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1163 23),Z5241,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1979,Z6940,Z1979,Z1979⟩,(R u113 Z2720 113)⟩,⟨⟨Z471,(R (R Z4457 u60 60) u124 124),Z471,Z471⟩,⟨Z1349,Z5632,Z1349,Z1349⟩,⟨Z2093,(R (R Z7184 u16 16) u80 80),Z2093,Z2093⟩,Z2956⟩,⟨⟨Z676,Z4800,Z676,Z676⟩,⟨Z1533,Z5852,Z1533,Z1533⟩,⟨(R u45 Z2299 45),(R (R Z7345 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3616,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1095,Z5046,Z1095,Z1095⟩,⟨(R u107 Z1830 107),(R Z6572 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z7644,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z341,Z3861,Z341,Z341⟩,⟨(R u56 (R u23 Z1211 23) 56),Z5296,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨Z1996,(R Z7005 u94 94),Z1996,Z1996⟩,Z2779⟩,⟨⟨(R Z510 u78 78),Z4596,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1387,Z5686,Z1387,Z1387⟩,⟨Z2178,(R Z7257 u94 94),Z2178,Z2178⟩,(R Z2996 u124 124)⟩,⟨⟨Z761,Z4839,Z761,Z761⟩,⟨Z1582,Z6054,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4860,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1599 93),Z6072,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 Z2326 109),(R (R Z7373 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3632,Z178,Z178⟩,⟨Z1100,(R (R Z5055 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1849,Z6620,Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z7654 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3875,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1238 84),Z5305,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2022,Z7024,Z2022,Z2022⟩,(R Z2784 u120 120)⟩,⟨⟨(R u43 Z521 43),(R (R Z4637 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1399,(R (R Z5695 u60 60) u124 124),Z1399,Z1399⟩,⟨Z2202,Z7288,Z2202,Z2202⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨Z35,Z3451,Z35,Z35⟩,⟨Z908,Z4896,Z908,Z908⟩,⟨(R Z1646 u16 16),(R (R Z6238 u16 16) u80 80),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2360 109),Z7417,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3683,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1119,(R Z5149 u78 78),Z1119,Z1119⟩,⟨Z1888,(R (R Z6776 u16 16) u80 80),Z1888,Z1888⟩,⟨(R u49 Z2587 49),Z7759,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z383,(R (R Z4112 u60 60) u124 124),Z383,Z383⟩,⟨Z1307,Z5474,Z1307,Z1307⟩,⟨(R u56 Z2052 56),(R Z7073 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R Z2839 u87 87)⟩,⟨⟨Z579,(R (R Z4722 u60 60) u124 124),Z579,Z579⟩,⟨Z1440,(R (R Z5786 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u107 Z2228 107),(R (R Z7310 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),Z4954,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1742,(R (R Z6284 u16 16) u80 80),Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7455 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨(R u23 Z1151 23),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1964,(R (R (R Z6923 u16 16) u80 80) u94 94),Z1964,Z1964⟩,(R u84 Z2670 84)⟩,⟨⟨(R u1 Z423 1),(R (R Z4242 u60 60) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1324,Z5508,Z1324,Z1324⟩,⟨(R u56 Z2068 56),Z7167,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u49 Z2898 49)⟩,⟨⟨(R Z616 u80 80),(R Z4761 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1509 93),Z5830,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u43 Z2246 43),(R (R Z7330 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1037 84),(R (R Z5018 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1781,(R Z6416 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z7575,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3823,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1168 23),(R (R Z5255 u60 60) u124 124),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1984,Z6965,Z1984,Z1984⟩,(R u56 Z2737 56)⟩,⟨⟨Z483,Z4475,Z483,Z483⟩,⟨Z1357,Z5641,Z1357,Z1357⟩,⟨(R Z2101 u120 120),Z7200,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z693 u16 16),Z4808,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1538,Z5862,Z1538,Z1538⟩,⟨(R u45 Z2308 45),(R (R Z7354 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z6092,Z1605,Z1605⟩,⟨(R u45 Z2331 45),(R (R Z7379 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3639,Z182,Z182⟩,⟨Z1104,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1104,Z1104⟩,⟨Z1858,Z6719,Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R Z7658 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z354,Z3879,Z354,Z354⟩,⟨(R (R Z1251 u87 87) u120 120),Z5435,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2034,(R (R Z7055 u16 16) u80 80),Z2034,Z2034⟩,(R u56 Z2789 56)⟩,⟨⟨(R u43 Z531 43),Z4656,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,(R (R Z5705 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2206,(R (R Z7296 u16 16) u80 80),Z2206,Z2206⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z923 84),(R Z4909 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z6248 u16 16) u80 80),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7425 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R Z5160 u78 78),Z1127,Z1127⟩,⟨(R u109 Z1918 109),(R (R Z6885 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R Z7770 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,(R Z4164 u78 78),Z391,Z391⟩,⟨Z1312,(R (R Z5485 u60 60) u124 124),Z1312,Z1312⟩,⟨Z2056,(R Z7098 u94 94),Z2056,Z2056⟩,(R u56 Z2846 56)⟩,⟨⟨Z589,(R Z4733 u78 78),Z589,Z589⟩,⟨Z1445,(R (R Z5793 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u107 Z2233 107),(R (R Z7316 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3158⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨(R u84 Z1021 84),Z4985,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1756,Z6304,Z1756,Z1756⟩,⟨(R Z2483 u80 80),Z7462,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z285,Z3761,Z285,Z285⟩,⟨(R u23 Z1155 23),Z5210,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1968,(R (R Z6927 u16 16) u80 80),Z1968,Z1968⟩,(R u49 Z2693 49)⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5610,Z1335,Z1335⟩,⟨Z2079,(R (R Z7176 u16 16) u80 80),Z2079,Z2079⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 Z625 45),Z4769,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5837,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z7335 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z159,Z3583,Z159,Z159⟩,⟨(R u84 Z1041 84),Z5034,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u43 Z1793 43),(R Z6460 u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2518 113),(R Z7599 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3830,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u23 Z1173 23),Z5275,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1989,(R Z6973 u94 94),Z1989,Z1989⟩,Z2754⟩,⟨⟨Z499,(R (R Z4504 u60 60) u124 124),Z499,Z499⟩,⟨Z1361,Z5652,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7229 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2989⟩,⟨⟨(R Z697 u16 16),Z4828,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1544 u29 29),Z6032,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u45 Z2312 45),(R (R Z7359 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4878,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1614 93),(R Z6134 u94 94),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2335 45),(R (R Z7385 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3653,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1108,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1108,Z1108⟩,⟨Z1873,Z6745,Z1873,Z1873⟩,⟨(R u113 Z2555 113),Z7682,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3883,Z366,Z366⟩,⟨(R Z1279 u29 29),Z5441,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2043,(R (R Z7060 u16 16) u80 80),Z2043,Z2043⟩,(R u23 Z2807 23)⟩,⟨⟨(R u107 Z548 107),(R (R Z4682 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1412,(R (R Z5758 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2217 43),(R (R Z7300 u16 16) u80 80),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4922,Z934,Z934⟩,⟨(R u128 Z1669 128),(R (R Z6264 u16 16) u80 80),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7430,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z244,Z3713,Z244,Z244⟩,⟨Z1137,(R Z5170 u78 78),Z1137,Z1137⟩,⟨(R u109 Z1931 109),Z6904,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),(R Z7785 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4172 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1316,(R (R Z5491 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2060,(R Z7139 u94 94),Z2060,Z2060⟩,(R u56 Z2853 56)⟩,⟨⟨Z594,(R (R Z4748 u60 60) u124 124),Z594,Z594⟩,⟨(R u84 Z1453 84),(R (R Z5808 u60 60) u124 124),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2237 107),(R (R Z7322 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1027 84),Z4994,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1772,Z6336,Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z7531 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3765,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1160 23),Z5220,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1973,Z6933,Z1973,Z1973⟩,(R u113 Z2714 113)⟩,⟨⟨Z459,(R (R Z4359 u60 60) u124 124),Z459,Z459⟩,⟨Z1342,(R (R Z5629 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2086,(R (R Z7180 u16 16) u80 80),Z2086,Z2086⟩,Z2946⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4781 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1530,Z5846,Z1530,Z1530⟩,⟨(R u107 Z2275 107),(R (R Z7340 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3613,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1077 93),Z5042,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u107 Z1819 107),(R Z6534 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),(R Z7603 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z331,Z3843,Z331,Z331⟩,⟨(R u56 (R u23 Z1205 23) 56),(R (R Z5289 u60 60) u124 124),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1993,Z6980,Z1993,Z1993⟩,Z2770⟩,⟨⟨(R Z506 u78 78),(R (R Z4580 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1384,Z5671,Z1384,Z1384⟩,⟨Z2175,Z7236,Z2175,Z2175⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z748 u16 16),(R (R Z4835 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,Z6044,Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3433,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z904 u20 20),(R (R Z4886 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1626,(R (R Z6170 u16 16) u80 80),Z1626,Z1626⟩,⟨(R u45 Z2339 45),(R (R Z7393 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3675,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1112,Z1112⟩,⟨Z1884,(R (R Z6771 u16 16) u80 80),Z1884,Z1884⟩,⟨Z2574,Z7709,Z2574,Z2574⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4038 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1287 93),Z5452,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R Z7064 u16 16) u80 80),Z2048,Z2048⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u107 Z557 107),Z4692,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,(R (R Z5771 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u43 Z2224 43),(R (R Z7304 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z971 84),Z4931,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6274 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z7442,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨(R Z1145 u94 94),(R Z5177 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1955,(R (R Z6918 u16 16) u80 80),Z1955,Z1955⟩,⟨Z2628,Z7837,Z2628,Z2628⟩⟩,⟨⟨(R Z404 u80 80),Z4204,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1320,(R (R Z5500 u60 60) u124 124),Z1320,Z1320⟩,⟨Z2064,Z7149,Z2064,Z2064⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R Z612 u80 80),(R Z4755 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1504 93),Z5818,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u107 Z2241 107),(R (R Z7326 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1032 84),(R (R Z4999 u60 60) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1776,Z6372,Z1776,Z1776⟩,⟨(R u113 Z2510 113),(R Z7569 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1164 23),(R (R Z5244 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1980,Z6942,Z1980,Z1980⟩,(R u113 Z2725 113)⟩,⟨⟨Z472,(R (R Z4458 u60 60) u124 124),Z472,Z472⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R Z2096 u120 120),(R (R Z7185 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2964⟩,⟨⟨Z677,Z4801,Z677,Z677⟩,⟨Z1534,(R (R Z5854 u60 60) u124 124),Z1534,Z1534⟩,⟨(R u45 Z2300 45),(R (R Z7347 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z174,Z3617,Z174,Z174⟩,⟨Z1096,(R (R Z5048 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1833,(R Z6588 u94 94),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z7648,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z344,Z3866,Z344,Z344⟩,⟨Z1215,(R (R Z5300 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2017,(R Z7006 u94 94),Z2017,Z2017⟩,Z2780⟩,⟨⟨(R Z511 u78 78),(R (R Z4612 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1388,Z5687,Z1388,Z1388⟩,⟨Z2180,(R Z7261 u94 94),Z2180,Z2180⟩,Z2997⟩,⟨⟨Z764,Z4841,Z764,Z764⟩,⟨(R u23 Z1589 23),Z6056,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2322 109),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3357,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z775 u80 80),Z4861,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u93 Z1601 93),Z6080,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2327 109),(R (R Z7374 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3633,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1101,Z5056,Z1101,Z1101⟩,⟨Z1850,Z6660,Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z7655 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3876,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1239 84),(R (R Z5310 u60 60) u124 124),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2026,Z7032,Z2026,Z2026⟩,Z2785⟩,⟨⟨(R u43 Z522 43),(R (R Z4639 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1403,Z5696,Z1403,Z1403⟩,⟨Z2203,(R (R Z7293 u16 16) u80 80),Z2203,Z2203⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z920 84),(R (R Z4901 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1647 u64 64),(R (R Z6242 u16 16) u80 80),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2361 109),Z7418,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R Z5151 u78 78),Z1122,Z1122⟩,⟨Z1889,(R (R Z6777 u16 16) u80 80),Z1889,Z1889⟩,⟨(R u49 Z2588 49),Z7761,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z385,(R Z4122 u78 78),Z385,Z385⟩,⟨Z1308,Z5476,Z1308,Z1308⟩,⟨Z2053,Z7078,Z2053,Z2053⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z586 u16 16),(R (R Z4724 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u84 Z1441 84),(R (R Z5787 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2229 107),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1018 84),(R (R Z4963 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1749,(R (R Z6286 u16 16) u80 80),Z1749,Z1749⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7456 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z276,Z3758,Z276,Z276⟩,⟨(R u23 Z1152 23),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1965,(R (R Z6924 u16 16) u80 80),Z1965,Z1965⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z429,(R (R Z4243 u60 60) u124 124),Z429,Z429⟩,⟨Z1325,Z5588,Z1325,Z1325⟩,⟨(R u56 Z2069 56),(R (R Z7173 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z617 u80 80),(R Z4763 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1510 93),Z5831,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2247 43),(R (R Z7332 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1038 84),(R (R Z5026 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,Z6420,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z7576,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z309,Z3826,Z309,Z309⟩,⟨(R u23 Z1170 23),Z5257,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1985,Z6967,Z1985,Z1985⟩,(R u56 Z2748 56)⟩,⟨⟨Z488,(R (R Z4501 u60 60) u124 124),Z488,Z488⟩,⟨(R Z1358 u94 94),(R (R Z5644 u60 60) u124 124),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7213,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2978⟩,⟨⟨(R Z694 u16 16),(R (R Z4810 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1539,(R (R Z5866 u60 60) u124 124),Z1539,Z1539⟩,⟨(R u45 Z2309 45),(R (R Z7355 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4871,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,(R (R Z6106 u16 16) u80 80),Z1608,Z1608⟩,⟨(R u45 Z2332 45),(R (R Z7380 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3641,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1105,(R Z5071 u78 78),Z1105,Z1105⟩,⟨Z1859,(R Z6722 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z7661,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z356,Z3880,Z356,Z356⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨Z2035,(R (R Z7056 u16 16) u80 80),Z2035,Z2035⟩,(R u56 Z2795 56)⟩,⟨⟨(R u107 Z542 107),(R (R Z4662 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1409,(R (R Z5706 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2212 43),(R (R Z7297 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),(R Z4913 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R (R Z6258 u16 16) u80 80) u94 94),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7426,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1128,Z1128⟩,⟨(R u109 Z1924 109),(R Z6892 u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R Z7780 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,(R Z4166 u78 78),Z392,Z392⟩,⟨Z1313,Z5486,Z1313,Z1313⟩,⟨(R u56 Z2057 56),Z7103,(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u56 Z2847 56)⟩,⟨⟨(R Z590 u16 16),Z4739,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1447 84),Z5797,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2234 107),(R (R Z7317 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3165⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),(R (R Z4988 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1768,(R Z6314 u94 94),Z1768,Z1768⟩,⟨(R u49 Z2490 49),Z7483,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,⟨(R u23 Z1156 23),Z5214,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1969,(R (R Z6928 u16 16) u80 80),Z1969,Z1969⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,Z5612,Z1336,Z1336⟩,⟨Z2080,(R (R Z7177 u16 16) u80 80),Z2080,Z2080⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 Z627 45),Z4771,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z5840 u60 60) u124 124),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z7337 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z163,Z3585,Z163,Z163⟩,⟨Z1042,Z5035,Z1042,Z1042⟩,⟨Z1807,Z6470,Z1807,Z1807⟩,⟨(R u113 Z2519 113),(R Z7600 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3831,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z1990,Z6974,Z1990,Z1990⟩,Z2759⟩,⟨⟨Z500,Z4570,Z500,Z500⟩,⟨Z1362,Z5664,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7230,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2990⟩,⟨⟨Z724,Z4830,Z724,Z724⟩,⟨Z1572,(R (R Z6038 u16 16) u80 80),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R (R Z7360 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4880 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,Z6140,Z1617,Z1617⟩,⟨(R u45 Z2336 45),(R (R Z7388 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3654,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1109,(R Z5101 u78 78),Z1109,Z1109⟩,⟨Z1874,(R (R Z6766 u16 16) u80 80),Z1874,Z1874⟩,⟨(R u113 Z2556 113),(R Z7688 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3884,Z372,Z372⟩,⟨(R u93 Z1281 93),Z5442,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,(R (R Z7061 u16 16) u80 80),Z2044,Z2044⟩,Z2827⟩,⟨⟨(R u107 Z551 107),(R (R Z4683 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1413,(R (R Z5765 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u43 Z2221 43),(R (R Z7301 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4924,Z936,Z936⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z6266 u16 16) u80 80),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7431,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨Z1140,(R Z5172 u78 78),Z1140,Z1140⟩,⟨Z1939,Z6905,Z1939,Z1939⟩,⟨(R u113 Z2616 113),(R Z7791 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1317,Z5492,Z1317,Z1317⟩,⟨(R u56 Z2061 56),(R Z7141 u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u56 Z2859 56)⟩,⟨⟨Z605,Z4750,Z605,Z605⟩,⟨(R u84 Z1456 84),Z5809,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2238 107),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1028 84),Z4995,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1773,Z6340,Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z7540,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1161 23),Z5221,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1975,Z6934,Z1975,Z1975⟩,(R u113 Z2718 113)⟩,⟨⟨Z466,(R (R Z4360 u60 60) u124 124),Z466,Z466⟩,⟨Z1343,Z5630,Z1343,Z1343⟩,⟨Z2088,(R (R Z7182 u16 16) u80 80),Z2088,Z2088⟩,Z2952⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4782,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1531,(R (R Z5850 u60 60) u124 124),Z1531,Z1531⟩,⟨(R u107 Z2277 107),(R (R Z7341 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3614,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u107 Z1827 107),Z6558,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z7627,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z333,Z3847,Z333,Z333⟩,⟨(R u23 Z1209 23),Z5290,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1994,(R Z7002 u94 94),Z1994,Z1994⟩,Z2777⟩,⟨⟨(R Z507 u78 78),Z4584,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,(R (R Z5677 u60 60) u124 124),Z1385,Z1385⟩,⟨Z2176,(R Z7248 u94 94),Z2176,Z2176⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z749 u16 16),Z4836,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1580 23),Z6048,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2317 109),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z905 u20 20),Z4887,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1627,Z6202,Z1627,Z1627⟩,⟨(R u109 Z2356 109),(R (R Z7395 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3677,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1113,(R Z5126 u78 78),Z1113,Z1113⟩,⟨Z1885,(R (R Z6772 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2575,(R Z7733 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4040 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1292 93),Z5453,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,(R (R Z7065 u16 16) u80 80),Z2049,Z2049⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u107 Z558 107),(R (R Z4698 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1425,(R (R Z5776 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R (R Z7305 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z972 84),(R (R Z4934 u60 60) u124 124),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6278 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),(R Z7444 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨(R Z1146 u94 94),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1956,(R (R Z6919 u16 16) u80 80),Z1956,Z1956⟩,(R u56 Z2640 56)⟩,⟨⟨(R Z405 u80 80),Z4228,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1321,Z5502,Z1321,Z1321⟩,⟨(R u56 Z2065 56),Z7155,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R Z613 u80 80),(R Z4756 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1505 93),(R (R Z5820 u60 60) u124 124),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2242,(R (R Z7327 u16 16) u80 80),Z2242,Z2242⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1033 84),Z5000,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1777,Z6380,Z1777,Z1777⟩,⟨(R u113 Z2511 113),Z7571,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1165 23),Z5245,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1981,Z6959,Z1981,Z1981⟩,(R u113 Z2726 113)⟩,⟨⟨Z475,(R (R Z4459 u60 60) u124 124),Z475,Z475⟩,⟨(R Z1354 u94 94),(R (R Z5635 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2098 u120 120),(R (R Z7186 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2965⟩,⟨⟨Z679,Z4804,Z679,Z679⟩,⟨Z1535,Z5855,Z1535,Z1535⟩,⟨(R u45 Z2301 45),(R (R Z7349 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3618,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1097,Z5049,Z1097,Z1097⟩,⟨Z1837,(R Z6590 u94 94),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z7650,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3868,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1216 56),Z5301,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2018,(R Z7007 u94 94),Z2018,Z2018⟩,(R Z2781 u120 120)⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨Z1389,(R (R Z5690 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2197,(R Z7263 u94 94),Z2197,Z2197⟩,(R Z2998 u124 124)⟩,⟨⟨Z767,(R (R Z4846 u60 60) u124 124),Z767,Z767⟩,⟨(R u23 Z1590 23),(R Z6066 u94 94),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2323 109),(R (R Z7370 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3359,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z4863,Z776,Z776⟩,⟨(R u93 Z1602 93),Z6084,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2328 109),(R (R Z7375 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z1102,(R Z5060 u78 78),Z1102,Z1102⟩,⟨Z1853,Z6664,Z1853,Z1853⟩,⟨(R u113 Z2549 113),(R Z7656 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3877,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1241,(R (R Z5311 u60 60) u124 124),Z1241,Z1241⟩,⟨Z2028,(R (R Z7053 u16 16) u80 80),Z2028,Z2028⟩,(R Z2786 u120 120)⟩,⟨⟨(R u43 Z525 43),(R (R Z4640 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1404,Z5697,Z1404,Z1404⟩,⟨Z2204,(R (R Z7294 u16 16) u80 80),Z2204,Z2204⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z921 84),(R (R Z4902 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z6244 u16 16) u80 80),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z7419,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1124,Z1124⟩,⟨Z1890,(R Z6820 u94 94),Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z7763,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,(R Z4124 u78 78),Z386,Z386⟩,⟨Z1309,(R (R Z5478 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2054,Z7079,Z2054,Z2054⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z587 u16 16),(R (R Z4726 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1442,Z5789,Z1442,Z1442⟩,⟨(R u107 Z2230 107),(R (R Z7312 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),Z4965,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1754,Z6300,Z1754,Z1754⟩,⟨(R u128 Z2475 128),(R Z7457 u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z277,Z3759,Z277,Z277⟩,⟨(R u23 Z1153 23),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1966,(R (R Z6925 u16 16) u80 80),Z1966,Z1966⟩,Z2681⟩,⟨⟨(R u65 Z434 65),(R (R Z4244 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1326,Z5593,Z1326,Z1326⟩,⟨Z2076,(R (R Z7174 u16 16) u80 80),Z2076,Z2076⟩,(R u113 Z2921 113)⟩,⟨⟨Z618,(R (R (R Z4765 u60 60) u78 78) u124 124),Z618,Z618⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z5835 u60 60) u124 124),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u43 Z2249 43),(R (R Z7333 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3578,Z139,Z139⟩,⟨(R u84 Z1039 84),Z5031,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1784,Z6428,Z1784,Z1784⟩,⟨(R u113 Z2516 113),(R Z7597 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3827,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1171 23),Z5270,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1986,Z6969,Z1986,Z1986⟩,(R u56 Z2749 56)⟩,⟨⟨Z489,(R (R Z4502 u60 60) u124 124),Z489,Z489⟩,⟨(R Z1359 u94 94),(R (R Z5650 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7215,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2979⟩,⟨⟨(R Z695 u16 16),Z4811,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1540 u29 29),(R (R Z5867 u60 60) u124 124),(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R u45 Z2310 45),(R (R Z7356 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4874,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1610 93),(R (R Z6108 u16 16) u80 80),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2333 45),(R (R Z7383 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3642,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1106,(R Z5094 u78 78),Z1106,Z1106⟩,⟨Z1862,Z6725,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z7673,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨(R Z1276 u29 29),Z5438,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2038,(R (R Z7058 u16 16) u80 80),Z2038,Z2038⟩,(R u56 (R u23 Z2796 23) 56)⟩,⟨⟨(R u107 Z545 107),(R (R Z4664 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1410,Z5754,Z1410,Z1410⟩,⟨(R u43 Z2213 43),(R (R (R Z7298 u16 16) u80 80) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R Z4915 u78 78),Z926,Z926⟩,⟨(R u128 Z1658 128),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7428,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,(R Z5167 u78 78),Z1131,Z1131⟩,⟨(R u109 Z1925 109),Z6898,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z7783 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z395,(R Z4168 u78 78),Z395,Z395⟩,⟨Z1314,Z5487,Z1314,Z1314⟩,⟨Z2058,(R Z7109 u94 94),Z2058,Z2058⟩,(R u56 Z2850 56)⟩,⟨⟨(R Z591 u16 16),Z4743,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1450 84),(R (R Z5799 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2235 107),(R (R Z7320 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),Z4989,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1769,(R Z6316 u94 94),Z1769,Z1769⟩,⟨(R u49 Z2496 49),(R Z7492 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z289,Z3763,Z289,Z289⟩,⟨(R u23 Z1158 23),Z5215,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1970,(R (R Z6929 u16 16) u80 80),Z1970,Z1970⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z449 65),(R (R Z4357 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z5614 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2082,(R (R Z7178 u16 16) u80 80),Z2082,Z2082⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z657 109),Z4772,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5842,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u107 Z2272 107),(R (R Z7338 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3601,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1067 u29 29),Z5036,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u107 Z1815 107),Z6472,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7601 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3832,Z328,Z328⟩,⟨(R u23 Z1203 23),(R (R Z5282 u60 60) u124 124),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1991,Z6975,Z1991,Z1991⟩,Z2768⟩,⟨⟨Z501,Z4572,Z501,Z501⟩,⟨Z1365,Z5666,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7232,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2991⟩,⟨⟨(R Z746 u16 16),Z4831,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1577 23),(R (R Z6040 u16 16) u80 80),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2314 109),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4881,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u87 87),Z6156,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2337 45),(R (R Z7389 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3671,Z189,Z189⟩,⟨Z1110,(R Z5115 u78 78),Z1110,Z1110⟩,⟨Z1875,(R (R Z6769 u16 16) u80 80),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z7695,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3885,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1284,Z5446,Z1284,Z1284⟩,⟨Z2046,(R (R Z7062 u16 16) u80 80),Z2046,Z2046⟩,Z2830⟩,⟨⟨(R u107 Z554 107),(R (R Z4684 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1414,Z5766,Z1414,Z1414⟩,⟨(R u43 Z2222 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z960 u20 20),Z4925,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6270 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7434,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z249,Z3716,Z249,Z249⟩,⟨(R Z1142 u94 94),(R Z5173 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1943,(R Z6908 u94 94),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z7792 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,(R (R (R Z4180 u60 60) u78 78) u124 124),Z402,Z402⟩,⟨Z1318,Z5493,Z1318,Z1318⟩,⟨Z2062,(R Z7142 u94 94),Z2062,Z2062⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z606,(R Z4751 u78 78),Z606,Z606⟩,⟨(R Z1462 u124 124),(R (R Z5814 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2239 107),(R (R Z7324 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1029 84),Z4996,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1774,Z6352,Z1774,Z1774⟩,⟨(R u113 Z2508 113),Z7543,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z296,Z3774,Z296,Z296⟩,⟨(R u23 Z1162 23),Z5237,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1976,(R Z6937 u94 94),Z1976,Z1976⟩,(R u113 Z2719 113)⟩,⟨⟨Z470,Z4364,Z470,Z470⟩,⟨Z1347,Z5631,Z1347,Z1347⟩,⟨Z2090,(R (R Z7183 u16 16) u80 80),Z2090,Z2090⟩,Z2953⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4783,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1532,(R (R Z5851 u60 60) u124 124),Z1532,Z1532⟩,⟨(R Z2294 u124 124),(R (R (R Z7344 u16 16) u80 80) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨Z172,Z3615,Z172,Z172⟩,⟨(R Z1091 u87 87),Z5045,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6570 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z7643 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z335,Z3854,Z335,Z335⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5295 u60 60) u124 124),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1995,(R Z7003 u94 94),Z1995,Z1995⟩,Z2778⟩,⟨⟨(R Z508 u78 78),Z4592,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1386,(R (R Z5684 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2177,Z7255,Z2177,Z2177⟩,(R Z2995 u124 124)⟩,⟨⟨Z750,Z4837,Z750,Z750⟩,⟨(R u23 Z1581 23),Z6052,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2320 109),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3436,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R Z4891 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1630,(R (R Z6234 u16 16) u80 80),Z1630,Z1630⟩,⟨(R u109 Z2357 109),Z7411,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1114,(R Z5130 u78 78),Z1114,Z1114⟩,⟨Z1886,(R (R Z6773 u16 16) u80 80),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R Z7739 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z380,Z4044,Z380,Z380⟩,⟨(R u93 Z1293 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,(R (R Z7066 u16 16) u80 80),Z2050,Z2050⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z559,(R (R Z4700 u60 60) u124 124),Z559,Z559⟩,⟨(R Z1434 u20 20),Z5777,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2226 107),(R (R Z7307 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,Z4936,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6280 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z7451,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z263,Z3735,Z263,Z263⟩,⟨(R Z1147 u94 94),(R Z5181 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1959,(R (R Z6920 u16 16) u80 80),Z1959,Z1959⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z406,Z4236,Z406,Z406⟩,⟨Z1322,(R (R Z5506 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u56 Z2066 56),Z7160,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R Z614 u80 80),(R Z4758 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1506 93),(R (R Z5825 u60 60) u124 124),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u43 Z2243 43),(R (R Z7328 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1034 84),Z5001,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1779,Z6390,Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z7572,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3813,Z300,Z300⟩,⟨(R u23 Z1166 23),Z5248,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1982,(R Z6962 u94 94),Z1982,Z1982⟩,Z2731⟩,⟨⟨Z477,(R (R Z4460 u60 60) u124 124),Z477,Z477⟩,⟨(R Z1355 u94 94),Z5637,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2099 u120 120),Z7192,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2966⟩,⟨⟨Z688,Z4805,Z688,Z688⟩,⟨Z1536,(R (R Z5860 u60 60) u124 124),Z1536,Z1536⟩,⟨(R u45 Z2306 45),(R (R Z7350 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z176,Z3619,Z176,Z176⟩,⟨Z1098,Z5050,Z1098,Z1098⟩,⟨Z1841,(R Z6592 u94 94),Z1841,Z1841⟩,⟨(R u49 Z2529 49),(R Z7652 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z348,Z3873,Z348,Z348⟩,⟨(R u56 Z1217 56),Z5302,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2020,Z7018,Z2020,Z2020⟩,(R Z2782 u120 120)⟩,⟨⟨(R u43 Z516 43),Z4624,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨Z2200,Z7269,Z2200,Z2200⟩,Z2999⟩,⟨⟨(R Z772 u80 80),Z4848,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z6068 u94 94),Z1591,Z1591⟩,⟨(R u109 Z2324 109),(R (R Z7371 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33883 ok33883)
