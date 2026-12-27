import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s23769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 1144008871808794668) (lf 7046766631) (lf 7046766631)) (node (lf 8412670172895966150788) (lf 8560027921910960783380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1908841)) (node (node (lf 110511187370117) (lf 1144037463741677664) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243499) (lf 882780299325898760) (lf 4228243499) (lf 4228243499)) (node (lf 131405532717199) (lf 7674692301558441803812) (lf 131405532717199) (lf 131405532717199)) (lf 16846332147)) (node (node (lf 5435957261) (lf 7822131139562495524888) (lf 5435957261) (lf 5435957261)) (node (lf 7852204069) (lf 7674485120582419595272) (lf 7852204069) (lf 7852204069)) (node (lf 2023635) (lf 1062947377185128498) (lf 2023635) (lf 2023635)) (lf 3252619)) (node (node (lf 1269899) (lf 918821193455861790) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 846770192460890124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2089183) (lf 3178821))) (node (node (node (lf 1597579) (lf 13087522846) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 8265069182209072152622) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 801722106122747924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235)) (node (node (lf 11476787339) (lf 711647914015047696) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 950352990869733412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858317001) (lf 8560118003799113007142) (lf 114912858317001) (lf 114912858317001)) (lf 8121147447)) (node (node (lf 7748434236364146507923) (lf 95667712540696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 8707628889501600137224) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 9003074060844199149628) (lf 8120901705) (lf 8120901705)) (lf 3391763)) (node (node (lf 4228112399) (lf 95668786282536) (lf 4228112399) (lf 4228112399)) (node (lf 34638307647519) (lf 1098979471933243404) (lf 34638307647519) (lf 34638307647519)) (lf 1990885) (lf 3440975))) (node (node (node (lf 13221798021) (lf 900815593925050414) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715851) (lf 123157516910646) (lf 129204361715851) (lf 129204361715851)) (node (lf 5302231115) (lf 6789149506826970382372) (lf 5302231115) (lf 5302231115)) (lf 15906676941)) (node (node (lf 25840603750411) (lf 6715398548333900709904) (lf 25840603750411) (lf 25840603750411)) (node (lf 3154485265) (lf 950362886877184042) (lf 3154485265) (lf 3154485265)) (node (lf 8265082710607389065360) (lf 8707691958588081111082) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 70926620893241)) (node (node (lf 3691241495) (lf 116558433779736) (lf 3691241495) (lf 3691241495)) (node (lf 8120639543) (lf 1062924287440945160) (lf 8120639543) (lf 8120639543)) (lf 1007643) (lf 3211559)) (node (node (lf 1400995) (lf 139649252048936) (lf 1400995) (lf 1400995)) (node (lf 140200551866543) (lf 1071986461069115404) (lf 140200551866543) (lf 140200551866543)) (lf 7047258181) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 765702105196740644) (lf 130306155323589) (lf 130306155323589)) (lf 140203773452463)) (node (node (lf 7600770206283894702214) (lf 8265060158517142978576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 1098994319904112696) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 1062942979138617386) (lf 134704470204565) (lf 134704470204565)) (lf 115457138711704186097745982)) (node (node (lf 101715094462613) (lf 7379481342685233922078) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665770) (lf 828752495148040204) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1810525) (lf 3277107)) (node (node (lf 88859811084653856798556166) (lf 8265042159511796252716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 7674674275065304383502) (lf 1630403) (lf 1630403)) (lf 16443547813) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 8264961095818015064110) (lf 7046766629) (lf 7046766629)) (node (lf 15503794375) (lf 9002758786880050085908) (lf 15503794375) (lf 15503794375)) (lf 13282128667113555558440)) (node (node (lf 110512261243017) (lf 6198790635077291409424) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436111) (lf 122606552645644) (lf 3154436111) (lf 3154436111)) (node (lf 8781650092566125297806) (lf 846766898489557028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056519836713138)) (node (node (lf 114908697059465) (lf 7527028270378879615000) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236821) (lf 6567779555349635563528) (lf 7852236821) (lf 7852236821)) (node (lf 2023623) (lf 9003074058645175894072) (lf 2023623) (lf 2023623)) (lf 3514795)) (node (node (lf 12550660251) (lf 113260301500446) (lf 12550660251) (lf 12550660251)) (node (lf 173726931304492) (lf 1062942977795899404) (lf 173726931304492) (lf 173726931304492)) (lf 106390194929471084095537232) (lf 3342661))) (node (node (node (lf 872488965) (lf 107213658980392) (lf 872488965) (lf 872488965)) (node (lf 1044928033423917192) (lf 123156980039726) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455614601) (lf 9002839851673342902292) (lf 114912455614601) (lf 114912455614601)) (lf 16846282987)) (node (node (lf 909820593553129611) (lf 8264898028930557345808) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015105904783) (lf 950360687451242532) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448521) (lf 8560136018197622521894) (lf 14027448521) (lf 14027448521)) (lf 16577880247)) (node (node (lf 5704425477) (lf 7600896311467144855576) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841255) (lf 7231970428395444469768) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1098982771273924670) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 999903581552459918) (lf 8264979106917989695528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819325111) (lf 1044938474622779404) (lf 12819325111) (lf 12819325111)) (lf 1990887) (lf 3375445))) (node (node (node (lf 4764803079) (lf 927848737299611694) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 109963645616186) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 8707610890496253411364) (lf 13893197963) (lf 13893197963)) (lf 1957999)) (node (node (lf 96216999387275) (lf 9371729694952907980816) (lf 96216999387275) (lf 96216999387275)) (node (lf 1369119578441187344) (lf 1044951123436044330) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1990867) (lf 7231970447087142141994) (lf 1990867) (lf 1990867)) (lf 113643749955257345633878072)) (node (node (lf 12282175639) (lf 10201530392) (lf 12282175639) (lf 12282175639)) (node (lf 8120639529) (lf 846754799297871884) (lf 8120639529) (lf 8120639529)) (lf 1810635) (lf 3162411)) (node (node (lf 88255274378863047984037892) (lf 7379517379178834346028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551768223) (lf 134149009473548) (lf 140200551768223) (lf 140200551768223)) (lf 7315693605) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 13423370312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 139651667968076) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 7231925407792333471780) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16040960209)) (node (node (lf 7600842271574514024582) (lf 116557896908816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825623061) (lf 116011094245436) (lf 3825623061) (lf 3825623061)) (node (lf 9002984002601856041108) (lf 8707691962986127622194) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310388927)) (node (node (lf 119309428007061) (lf 7822239229252087496734) (lf 119309428007061) (lf 119309428007061)) (node (lf 105016045559987) (lf 1044925280483049484) (lf 105016045559987) (lf 105016045559987)) (lf 15101305045) (lf 3522869)) (node (node (lf 100617059360903) (lf 8265060173910305767468) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 8560136005003482988558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047274567) (lf 3391859)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 101716168335525) (lf 8264979110216524578862) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9002776801278559600660) (lf 1646665) (lf 1646665)) (lf 15638241481)) (node (node (lf 7379454317793297612932) (lf 6198817656675055681552) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449468943) (lf 116011093688332) (lf 7449468943) (lf 7449468943)) (node (lf 44535523156041) (lf 9002947946860493013028) (lf 44535523156041) (lf 44535523156041)) (lf 134706416615636)) (node (node (lf 114358941237384) (lf 6862963498122637312024) (lf 114358941237384) (lf 114358941237384)) (node (lf 11363716797751540088852) (lf 9002749773083725561864) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1777753) (lf 855787291883847740) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 14832607381) (lf 1008893186003435550) (lf 14832607381) (lf 14832607381)) (node (lf 1548461) (lf 846774590507466764) (lf 1548461) (lf 1548461)) (lf 123709958095056) (lf 3408201))) (node (node (node (lf 4630618117) (lf 918828892922937388) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 7822257256844736544822) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311039013001) (lf 9002866873271107174420) (lf 119311039013001) (lf 119311039013001)) (lf 15772246187)) (node (node (lf 81000834017446539126980612) (lf 6420241635954756255760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 1098994318561935396) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 1062940780115361830) (lf 14027432137) (lf 14027432137)) (lf 1144050111280365750)) (node (node (lf 10268876933) (lf 102264782405656) (lf 10268876933) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 846751505326768136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 1099005861018108008) (lf 778333) (lf 778333)) (lf 3473695)) (node (node (lf 6509813777) (lf 7822338313941447966760) (lf 6509813777) (lf 6509813777)) (node (lf 12819292335) (lf 103362683437068) (lf 12819292335) (lf 12819292335)) (lf 1925283) (lf 3539285))) (node (node (node (lf 10134560903) (lf 1008913531129298998) (lf 10134560903) (lf 10134560903)) (node (lf 4094009387) (lf 123157785346106) (lf 4094009387) (lf 4094009387)) (node (lf 44535388921925) (lf 6936741473815424745508) (lf 44535388921925) (lf 44535388921925)) (lf 16040943791)) (node (node (lf 113809185431687) (lf 9371765723749927010320) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959873587) (lf 950360688390766642) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 8781496949281563050026) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114816747)) (node (node (lf 12282224791) (lf 92369580261406) (lf 12282224791) (lf 12282224791)) (node (lf 101717107875993) (lf 801722100888010764) (lf 101717107875993) (lf 101717107875993)) (lf 1826971) (lf 3326251)) (node (node (lf 774711505958748292) (lf 8264961094718503436332) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12752224440) (lf 6789140487533087719438) (lf 12752224440) (lf 12752224440)) (lf 15906709733) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 13691805772) (lf 92918464454791) (lf 92918464454791)) (node (lf 130304812884139) (lf 123159530176596) (lf 130304812884139) (lf 130304812884139)) (node (lf 61028331806735) (lf 801730902215770148) (lf 61028331806735) (lf 61028331806735)) (lf 130857723298000)) (node (node (lf 1140973577) (lf 9664659472) (lf 1140973577) (lf 1140973577)) (node (lf 7852236851) (lf 765686706262343688) (lf 7852236851) (lf 7852236851)) (node (lf 974871) (lf 846774595070951474) (lf 974871) (lf 974871)) (lf 1148553160883421374)) (node (node (lf 972878684850667668) (lf 7379535385880762466334) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 103916399648923) (lf 90168543707148) (lf 103916399648923) (lf 103916399648923)) (lf 1810645) (lf 3473719)) (node (node (lf 8486285992611741450374) (lf 8265069181109560524844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747322053) (lf 8560145012202737745934) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 10939990040) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 8265042160611307880494) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 7010564470111323176980) (lf 57729796874309) (lf 57729796874309)) (lf 1925227)) (node (node (lf 1006739467) (lf 7526983229984559317008) (lf 1006739467) (lf 1006739467)) (node (lf 61027123585067) (lf 950362884998135822) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750395977) (lf 1071946879858491428) (lf 53331750395977) (lf 53331750395977)) (lf 134706416615636)) (node (node (lf 10403094675) (lf 774702706844860440) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 8560036922513145774088) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385241) (lf 936852085176664124) (lf 5973385241) (lf 5973385241)) (lf 3195149)) (node (node (lf 14765490330) (lf 139648580960286) (lf 14765490330) (lf 14765490330)) (node (lf 69823216705591) (lf 97865125216268) (lf 69823216705591) (lf 69823216705591)) (lf 876647) (lf 3440973))) (node (node (node (lf 11074084997) (lf 13087637548) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 109963377180726) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 9003074038853966594068) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429720636300764741676)) (node (node (lf 1171471) (lf 7600833256674315042832) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 1004403883113906214) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027432081) (lf 7010564482205951082538) (lf 14027432081) (lf 14027432081)) (lf 70926621122649)) (node (node (lf 954846693886673028) (lf 112160387203096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 8707800026287440527368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 680011) (lf 3227941)) (node (node (lf 352291) (lf 113260972589096) (lf 352291) (lf 352291)) (node (lf 17114325167) (lf 107760730013708) (lf 17114325167) (lf 17114325167)) (lf 8929278100447367282850) (lf 3490135))) (node (node (node (lf 13355835527) (lf 900827140340645946) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 8265096218100487585864) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 8560054952304818077732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 17114718415)) (node (node (lf 96217938911371) (lf 7527172381168909221904) (lf 96217938911371) (lf 96217938911371)) (node (lf 133602945163411) (lf 1098976173398679602) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704738771141) (lf 855777396279197738) (lf 134704738771141) (lf 134704738771141)) (lf 1144052310303654074)) (node (node (lf 1677910037) (lf 7600833264370896437278) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399019) (lf 81372450553868) (lf 34638710399019) (lf 34638710399019)) (lf 2056395) (lf 3244337)) (node (node (lf 1026915284114751620) (lf 837764096744439852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1540280) (lf 6936723447322287325198) (lf 1540280) (lf 1540280)) (lf 16443613413) (lf 3309929))) (node (node (node (lf 84122371432581) (lf 15033172003) (lf 84122371432581) (lf 84122371432581)) (node (lf 129754989961386) (lf 1144037459111116896) (lf 129754989961386) (lf 129754989961386)) (node (lf 100949364644900102929432590) (lf 8707691955289546227748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1990771)) (node (node (lf 1140957193) (lf 6420178589958019465240) (lf 1140957193) (lf 1140957193)) (node (lf 4094107685) (lf 1044909887320064008) (lf 4094107685) (lf 4094107685)) (node (lf 1777863) (lf 9002947954557074407474) (lf 1777863) (lf 1777863)) (lf 3162371)) (node (node (lf 1269787) (lf 102265185058846) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1062940778772611084) (lf 105015911211163) (lf 105015911211163)) (lf 1040479) (lf 3195197)) (node (node (lf 2751782949) (lf 116559775957036) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172896167502018) (lf 6789140490831622602772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911015) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 139649520484396) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 8707601874500905631764) (lf 5302198343) (lf 5302198343)) (lf 66527500509225)) (node (node (lf 92919001391241) (lf 1597560) (lf 92919001391241) (lf 92919001391241)) (node (lf 3154468879) (lf 950373879711924232) (lf 3154468879) (lf 3154468879)) (node (lf 131405532684431) (lf 8560136017098110894116) (lf 131405532684431) (lf 131405532684431)) (lf 16443662515)) (node (node (lf 139273) (lf 711652312061558808) (lf 139273) (lf 139273)) (node (lf 7852204053) (lf 7674512142180183867400) (lf 7852204053) (lf 7852204053)) (node (lf 1728663) (lf 1098976174204158002) (lf 1728663) (lf 1728663)) (lf 3285391)) (node (node (lf 1532059) (lf 112160789856286) (lf 1532059) (lf 1532059)) (node (lf 9224227824150619963546) (lf 855777391849848844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1826975) (lf 3195205))) (node (node (node (lf 1597587) (lf 783718705078321192) (lf 1597587) (lf 1597587)) (node (lf 128105521160329) (lf 113261375242286) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135164195684672269221896) (lf 6936804515414115024916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846266603)) (node (node (lf 13624270987) (lf 86871082516496) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904807) (lf 1004396186398179364) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085573325) (lf 7010609516003201613862) (lf 123709085573325) (lf 123709085573325)) (lf 8523800691)) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7674647250169005228040) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 1062952874743267388) (lf 8120901657) (lf 8120901657)) (lf 3375385)) (node (node (lf 86441664369572064459407374) (lf 8264961092519480180776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672815) (lf 101163660148748) (lf 69823216672815) (lf 69823216672815)) (lf 1876163) (lf 3457359))) (node (node (node (lf 1105927) (lf 900827139535339566) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 9371954895824997842998) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 6936723459416915230756) (lf 13893214411) (lf 13893214411)) (lf 15906676909)) (node (node (lf 43432789794827) (lf 7527055287578597376016) (lf 43432789794827) (lf 43432789794827)) (node (lf 3154452497) (lf 950363986388828202) (lf 3154452497) (lf 3154452497)) (node (lf 696403) (lf 9002839863767970807850) (lf 696403) (lf 696403)) (lf 113643749955258445950812216)) (node (node (lf 10268893331) (lf 1008889887468552216) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 1098953084459974664) (lf 31339772715033) (lf 31339772715033)) (lf 104576584825608356753915930) (lf 3227943)) (node (node (lf 1466531) (lf 7527055302971760164908) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 1099008059235991564) (lf 140200551866527) (lf 140200551866527)) (lf 7047258149) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 918844288233209928) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009357) (lf 116561923440716) (lf 4094009357) (lf 4094009357)) (node (lf 130306960662733) (lf 6789203550022498926628) (lf 130306960662733) (lf 130306960662733)) (lf 140203773255855)) (node (node (lf 7600842263877932630150) (lf 112159850332176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273685835922) (lf 1099000916973879352) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406084) (lf 1098971776157646890) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 115457138711701987074490430)) (node (node (lf 101715094462601) (lf 7822203200455068467230) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 846766893925957644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6510321749) (lf 3375413)) (node (node (lf 88859811120682653817520134) (lf 900814491527741484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 8707691943194918322190) (lf 1663171) (lf 1663171)) (lf 15369543845) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 3825541129) (lf 819750797746552878) (lf 3825541129) (lf 3825541129)) (node (lf 13490512007) (lf 6567806583544469602324) (lf 13490512007) (lf 13490512007)) (lf 13282196222757367775272)) (node (node (lf 6198790635083801870468) (lf 7526956208386795044880) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449468967) (lf 116009885581324) (lf 7449468967) (lf 7449468967)) (node (lf 8781650092566125265038) (lf 8707718976887310499876) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157)) (node (node (lf 9731948680) (lf 8264898033328603856920) (lf 9731948680) (lf 9731948680)) (node (lf 7852040213) (lf 6936714436824497684488) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 1062950675720011832) (lf 1630359) (lf 1630359)) (lf 3547567)) (node (node (lf 12550627475) (lf 954849990474891294) (lf 12550627475) (lf 12550627475)) (node (lf 12685107373) (lf 1098971775351734284) (lf 12685107373) (lf 12685107373)) (lf 1013431976714764496) (lf 3162439))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468488) (lf 9371954891426951331886) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035269) (lf 828743703887020052) (lf 128107132035269) (lf 128107132035269)) (lf 16040943819)) (node (node (lf 42334217707533) (lf 756683910288834576) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458746027) (lf 1004403882979688484) (lf 131404458746027) (lf 131404458746027)) (node (lf 15101206735) (lf 8781496947082539794470) (lf 15101206735) (lf 15101206735)) (lf 17114783975)) (node (node (lf 10268876947) (lf 7822257240352062128152) (lf 10268876947) (lf 10268876947)) (node (lf 105015642742935) (lf 7674692286165279014920) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272265) (lf 1062957272789778500) (lf 15101272265) (lf 15101272265)) (lf 3522841)) (node (node (lf 999903581552427150) (lf 102265856147496) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325103) (lf 1062952873400696844) (lf 12819325103) (lf 12819325103)) (lf 1892547) (lf 3391829))) (node (node (node (lf 2617368583) (lf 1008901984982138926) (lf 2617368583) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 112162668904506) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772246155) (lf 747687706687225892) (lf 15772246155) (lf 15772246155)) (lf 69826438094895)) (node (node (lf 113809185431691) (lf 6863008529720864587792) (lf 113809185431691) (lf 113809185431691)) (node (lf 167128854790160) (lf 1062965521945559082) (lf 167128854790160) (lf 167128854790160)) (node (lf 1728659) (lf 7674692304856976687146) (lf 1728659) (lf 1728659)) (lf 2056315)) (node (node (lf 10671546515) (lf 139648178307096) (lf 10671546515) (lf 10671546515)) (node (lf 8120639513) (lf 78073915621388) (lf 8120639513) (lf 8120639513)) (lf 2056413) (lf 3195179)) (node (node (lf 95119098552453) (lf 7527091331768779194412) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371806279240076607646) (lf 6936642382528994508814) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7852564549) (lf 3162467))) (node (node (node (lf 79791760605869320014209030) (lf 927853686511222860) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 123159127523406) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472298815690) (lf 7674647265562168016932) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16040927441)) (node (node (lf 1187857) (lf 1008885489422041104) (lf 1187857) (lf 1187857)) (node (lf 7852204083) (lf 122608164012092) (lf 7852204083) (lf 7852204083)) (node (lf 9003002017000365523092) (lf 9002839868166017318962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1148555360443678942)) (node (node (lf 119309428007049) (lf 8264961087021922041886) (lf 119309428007049) (lf 119309428007049)) (node (lf 105016045559979) (lf 1062939679260966924) (lf 105016045559979) (lf 105016045559979)) (lf 15101305037) (lf 3359031)) (node (node (lf 127005875298439) (lf 918828890037256236) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681079912863791333380) (lf 8781496933888400261134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1144021517400522768) (lf 1597573) (lf 1597573)) (node (lf 92919941079177) (lf 102266258800686) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 765693309103718420) (lf 57729259987013) (lf 57729259987013)) (lf 15638241449)) (node (node (lf 7379454317793767399558) (lf 6420178585559972954128) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 34637770743847) (lf 14966325260) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412365) (lf 9003056033251550101540) (lf 53331750412365) (lf 53331750412365)) (lf 16443654372)) (node (node (lf 13959831688) (lf 7379472332187444281368) (lf 13959831688) (lf 13959831688)) (node (lf 11363716799950965997588) (lf 738665114269679624) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6510288981) (lf 8560172059089269456956) (lf 6510288981) (lf 6510288981)) (lf 3293449)) (node (node (lf 12617728148) (lf 123155906297886) (lf 12617728148) (lf 12617728148)) (node (lf 1564735) (lf 855781789896425484) (lf 1564735) (lf 1564735)) (lf 123709958062288) (lf 3424585))) (node (node (node (lf 4630683653) (lf 918841537910636588) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 8264979114614571089974) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 855765301651292180) (lf 128107132035209) (lf 128107132035209)) (lf 1941613)) (node (node (lf 9887797121270329483274) (lf 6715389541134645952528) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 131403384938639) (lf 1099000915631702052) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724066449) (lf 1098969577134391334) (lf 114912724066449) (lf 114912724066449)) (lf 70926621139061)) (node (node (lf 14295441557) (lf 7527172385566955733016) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 7674701293364533772296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1099008060041363564) (lf 761931) (lf 761931)) (lf 3490079)) (node (node (lf 6509764625) (lf 8265060171711282511912) (lf 6509764625) (lf 6509764625)) (node (lf 12819292319) (lf 1062953972912341004) (lf 12819292319) (lf 12819292319)) (lf 1990851) (lf 3359063))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 3020251149) (lf 9371954898024021098554) (lf 3020251149) (lf 3020251149)) (node (lf 44535388872717) (lf 7010528450110397169700) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439)) (node (node (lf 96217938927759) (lf 7822257235954015617040) (lf 96217938927759) (lf 96217938927759)) (node (lf 7717969971) (lf 1004403883919212594) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 846770197024440362) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114816699)) (node (node (lf 12282159239) (lf 6715389548831227346974) (lf 12282159239) (lf 12282159239)) (node (lf 12416524441) (lf 828743699054886924) (lf 12416524441) (lf 12416524441)) (lf 1728715) (lf 3457327)) (node (node (lf 1026915284316102818) (lf 819749698234925100) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12752224440) (lf 6936714440123032567822) (lf 12752224440) (lf 12752224440)) (lf 16443580645) (lf 3178857))) (node (node (node (lf 110510650499207) (lf 13826023502) (lf 110510650499207) (lf 110510650499207)) (node (lf 130304812884133) (lf 14228062292) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 6936804524210208047140) (lf 61028197523471) (lf 61028197523471)) (lf 15973843152)) (node (node (lf 139279) (lf 139647641436176) (lf 139279) (lf 139279)) (node (lf 3422855189) (lf 828737101985054728) (lf 3422855189) (lf 3422855189)) (node (lf 103367511432038938879508502) (lf 9002866889763781591090) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9408965512754617893054)) (node (node (lf 7969822186296669536392) (lf 7527109338470707314718) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916399583387) (lf 765703198936973324) (lf 103916399583387) (lf 103916399583387)) (lf 1810637) (lf 3506487)) (node (node (lf 8486322021408760414342) (lf 927836089292013612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 9003056021156922195982) (lf 125908377215173) (lf 125908377215173)) (lf 15638257863) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 13087473688) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 109962840309806) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 7674647256766074994708) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 2885787659) (lf 7600770206279531741200) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810447) (lf 950352989795991572) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 1098968477622763556) (lf 44535388905489) (lf 44535388905489)) (lf 16443539668)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 747672313524437000) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288969) (lf 8781695117560772362300) (lf 6510288969) (lf 6510288969)) (lf 3244301)) (node (node (lf 120958896783508) (lf 7527046293573482151976) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576082975) (lf 936849882931986444) (lf 34638576082975) (lf 34638576082975)) (lf 106994141370981130044981282) (lf 3457357))) (node (node (node (lf 13221568645) (lf 878301994572759086) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 112162400469046) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262138234951729288) (lf 1062930884510711828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429720636300764741676)) (node (node (lf 25840603766799) (lf 8264916043329066860560) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 950362886608748582) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206729) (lf 8707664936990316838954) (lf 15101206729) (lf 15101206729)) (lf 70926621122617)) (node (node (lf 1237015) (lf 7822347312344609701912) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8781587002582412951560) (lf 1515577) (lf 1515577)) (lf 1007699) (lf 3309861)) (node (node (lf 417827) (lf 116559507521576) (lf 417827) (lf 417827)) (node (lf 17114325151) (lf 1062977062656868364) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 3539287))) (node (node (node (lf 11208417415) (lf 954870335869190202) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 116561655005256) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344237589254090412032012) (lf 8707628904894762926116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114718383)) (node (node (lf 96217938911367) (lf 900799098364952592) (lf 96217938911367) (lf 96217938911367)) (node (lf 837769598262853778) (lf 1099000916571226162) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 8707746001783609655338) (lf 134704738771093) (lf 134704738771093)) (lf 2089087)) (node (node (lf 1677893641) (lf 8264916051025648255006) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487979) (lf 747687700647411724) (lf 33539064487979) (lf 33539064487979)) (lf 1663131) (lf 3309873)) (node (node (lf 30239724216359) (lf 102266124582956) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 6936741461720796839950) (lf 565315) (lf 565315)) (lf 15906676933) (lf 3342697))) (node (node (node (lf 92918464454789) (lf 15033720928) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989961380) (lf 139653010145376) (lf 129754989961380) (lf 129754989961380)) (node (lf 114912858300559) (lf 9002839860469435924516) (lf 114912858300559) (lf 114912858300559)) (lf 7852679219)) (node (node (lf 44531361882121) (lf 7379409281792660979736) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094107669) (lf 1062924286097981448) (lf 4094107669) (lf 4094107669)) (node (lf 2023641) (lf 9003056040948131495986) (lf 2023641) (lf 2023641)) (lf 3187075)) (node (node (lf 3959676955) (lf 900806794946347038) (lf 3959676955) (lf 3959676955)) (node (lf 138001528610987) (lf 91268055351308) (lf 138001528610987) (lf 138001528610987)) (lf 778271) (lf 3326269)) (node (node (lf 57727112241189) (lf 1008900882584829996) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 6936714443421567451156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577781927) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 3825541157) (lf 7379517380278345973806) (lf 3825541157) (lf 3825541157)) (node (lf 98531217785703672605851654) (lf 9002749779680795328532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282196222757368004680)) (node (node (lf 110511187435657) (lf 17046986878) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468971) (lf 1004417075240370184) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 8707709969688055742500) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577880243)) (node (node (lf 5435957257) (lf 86871619387416) (lf 5435957257) (lf 5435957257)) (node (lf 4093943829) (lf 6125057697579801018376) (lf 4093943829) (lf 4093943829)) (node (lf 2023647) (lf 9002857885863061717048) (lf 2023647) (lf 2023647)) (lf 3318163)) (node (node (lf 10671579283) (lf 9371864810638310735902) (lf 10671579283) (lf 10671579283)) (node (lf 1548349) (lf 882798990016725004) (lf 1548349) (lf 1548349)) (lf 1843297) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 878297596123529256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828755251310133384) (lf 116559910174766) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 7010591491709087449108) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726091)) (node (node (lf 11476885643) (lf 9371657637358869921808) (lf 11476885643) (lf 11476885643)) (node (lf 96218744414351) (lf 950357388916310052) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448525) (lf 7231970444888118886438) (lf 14027448525) (lf 14027448525)) (lf 8523800631)) (node (node (lf 5704425491) (lf 100065759117336) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091751) (lf 9002812823478508863496) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1071960073998024764) (lf 15101272277) (lf 15101272277)) (lf 3408153)) (node (node (lf 999886538786652302) (lf 100066832859176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216672799) (lf 882808885621522444) (lf 69823216672799) (lf 69823216672799)) (lf 1876131) (lf 3490127))) (node (node (node (lf 1006706695) (lf 918841538044854318) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695816810658) (lf 12214796342) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 13758980235) (lf 7674593222366639472676) (lf 13758980235) (lf 13758980235)) (lf 15906480301)) (node (node (lf 43433863667727) (lf 783705508053106704) (lf 43433863667727) (lf 43433863667727)) (node (lf 3020234769) (lf 950367284923760682) (lf 3020234769) (lf 3020234769)) (node (lf 1745107) (lf 828755798514925610) (lf 1745107) (lf 1745107)) (lf 113643491687329514818043960)) (node (node (lf 10671562903) (lf 123155503644696) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136297) (lf 738668406630367244) (lf 66524279136297) (lf 66524279136297)) (lf 1827037) (lf 3260711)) (node (node (lf 1351717) (lf 7600842279266732589100) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 129750962896908) (lf 140200551833775) (lf 140200551833775)) (lf 7852630117) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 927851487487967304) (lf 40134926016521) (lf 40134926016521)) (node (lf 7315365933) (lf 123158993305676) (lf 7315365933) (lf 7315365933)) (node (lf 130306960629957) (lf 6936777502612443775012) (lf 130306960629957) (lf 130306960629957)) (lf 9372022478413690945710)) (node (node (lf 7600842271574581174410) (lf 927820696129224720) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094107699) (lf 1044951124644003900) (lf 4094107699) (lf 4094107699)) (node (lf 8117540287063797563540) (lf 6936804531906789441586) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 115457101795695841518534718)) (node (node (lf 101715094446217) (lf 8264925058224903012382) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 855774093314916364) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510321741) (lf 3391797)) (node (node (lf 100617059377319) (lf 109962706092076) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 7231970431693979353102) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3342721) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 100067235512366) (lf 7046897705) (lf 7046897705)) (node (lf 15503843527) (lf 6789167512429386874900) (lf 15503843527) (lf 15503843527)) (lf 13282196222757233557544)) (node (node (lf 7379382255801213173892) (lf 684626316250775568) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243471) (lf 122606955347980) (lf 4228243471) (lf 4228243471)) (node (lf 8781650092016033906830) (lf 9002866882067200196644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528306159701)) (node (node (lf 114358941237384) (lf 92369177608216) (lf 114358941237384) (lf 114358941237384)) (node (lf 11363464596172407341076) (lf 7674584199774221926408) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 2023575) (lf 1098979472739041336) (lf 2023575) (lf 2023575)) (lf 3178761)) (node (node (lf 12550627467) (lf 116558836432926) (lf 12550627467) (lf 12550627467)) (node (lf 1548475) (lf 93467078639628) (lf 1548475) (lf 1548475)) (lf 1013431976714764496) (lf 3227975))) (node (node (node (lf 4630585349) (lf 1144021519011135528) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962452104) (lf 11677925422) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912455598217) (lf 9002857866071852417044) (lf 114912455598217) (lf 114912455598217)) (lf 16040943787)) (node (node (lf 9887652990688889487364) (lf 92368640737296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 1062965521542905892) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027448465) (lf 846767998001184806) (lf 14027448465) (lf 14027448465)) (lf 17114783927)) (node (node (lf 117108257235091) (lf 8264979098121896673304) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802505322663) (lf 8560136001704948105224) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272217) (lf 1098986069808808004) (lf 15101272217) (lf 15101272217)) (lf 3359007)) (node (node (lf 2080579601) (lf 7822320299542938452008) (lf 2080579601) (lf 2080579601)) (node (lf 12819325087) (lf 1071960072789655564) (lf 12819325087) (lf 12819325087)) (lf 1990891) (lf 3473749))) (node (node (node (lf 4764852231) (lf 1008913530592428078) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 8265096210403906191418) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 6567806592340562624548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13503584176538450182190)) (node (node (lf 87420906365063) (lf 8264961079325340647440) (lf 87420906365063) (lf 87420906365063)) (node (lf 167128854757392) (lf 1071972721200316458) (lf 167128854757392) (lf 167128854757392)) (node (lf 1744981) (lf 8560136020396645777450) (lf 1744981) (lf 1744981)) (lf 8523833403)) (node (node (lf 12282159251) (lf 7379454321087469649950) (lf 12282159251) (lf 12282159251)) (node (lf 12416639145) (lf 738671705165299724) (lf 12416639145) (lf 12416639145)) (lf 1810587) (lf 3244331)) (node (node (lf 125905692598437) (lf 7600878308063751618604) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819341497) (lf 6272631653468280750094) (lf 12819341497) (lf 12819341497)) (lf 7852564517) (lf 3195235))) (node (node (node (lf 79791760605869320014209028) (lf 954875284275494988) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 103915460059301) (lf 13825409102) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 8707664933691781955620) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906709713)) (node (node (lf 9346855575561) (lf 123154966773776) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094058533) (lf 639585914816921608) (lf 4094058533) (lf 4094058533)) (node (lf 778329) (lf 828760196561436722) (lf 778329) (lf 778329)) (lf 1148555360443547838)) (node (node (lf 828746454143238280) (lf 100066161770526) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001528627387) (lf 1071946878649925644) (lf 138001528627387) (lf 138001528627387)) (lf 1843421) (lf 3408183)) (node (node (lf 6715398561535624495238) (lf 112161729380396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115941660810297348) (lf 9002857862773317533710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449927719) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 783709901133471768) (lf 1138823) (lf 1138823)) (node (lf 128104447402149) (lf 7527172397661583638574) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 6789203541226405904404) (lf 40136939708425) (lf 40136939708425)) (lf 15638012073)) (node (node (lf 7379454317793767399556) (lf 6715326490739862650896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 25841409253391) (lf 1004392886386851854) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412361) (lf 9003074047650059616292) (lf 53331750412361) (lf 53331750412361)) (lf 16443654356)) (node (node (lf 3422724115) (lf 7600833261072361553944) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 6936723444023752441864) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 9002893916859104002108) (lf 5973385289) (lf 5973385289)) (lf 3326217)) (node (node (lf 14765211796) (lf 9371954882630858309662) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148527) (lf 1062947375842476044) (lf 34638576148527) (lf 34638576148527)) (lf 843877) (lf 3457353))) (node (node (node (lf 4630814725) (lf 107213927415852) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267570048622626) (lf 102266795671606) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128107668906121) (lf 9002893894868871446548) (lf 128107668906121) (lf 128107668906121)) (lf 59930564993069)) (node (node (lf 9887797121270128132100) (lf 7379472327789397770256) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 122606553399332) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206733) (lf 6789203553321033809962) (lf 15101206733) (lf 15101206733)) (lf 70926621139001)) (node (node (lf 117108257235077) (lf 7822320290746845429784) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 7674728314962298044424) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007709) (lf 3178789)) (node (node (lf 303139) (lf 918826691014000680) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 104462195081228) (lf 17114325175) (lf 17114325175)) (lf 1990819) (lf 3424599))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 12483231802) (lf 7315234859) (lf 7315234859)) (node (lf 59928820162573) (lf 7231889378995314442276) (lf 59928820162573) (lf 59928820162573)) (lf 16040911055)) (node (node (lf 113810124972175) (lf 102264245534736) (lf 113810124972175) (lf 113810124972175)) (node (lf 7718002739) (lf 1062972119552196658) (lf 7718002739) (lf 7718002739)) (node (lf 102762974726248130400632852) (lf 8560145027595900534826) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16846315707)) (node (node (lf 6715326495144419672198) (lf 7379472335485979164702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717040758936) (lf 1062930883167813644) (lf 101717040758936) (lf 101717040758936)) (lf 2056403) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 100067101294636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1556668) (lf 8707601871202370748430) (lf 1556668) (lf 1556668)) (lf 15638241477) (lf 3211625))) (node (node (node (lf 92919001325703) (lf 14228676692) (lf 92919001325703) (lf 92919001325703)) (node (lf 103365704237220) (lf 139652204838996) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644900102929465414) (lf 7674674287159932289060) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15973810384)) (node (node (lf 5435957263) (lf 6198817661073102192664) (lf 5435957263) (lf 5435957263)) (node (lf 7852154917) (lf 846751500762972168) (lf 7852154917) (lf 7852154917)) (node (lf 1777875) (lf 855781794325708850) (lf 1777875) (lf 1777875)) (lf 70927023808609)) (node (node (lf 972878684850667656) (lf 7822257243650597011486) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 138001394393259) (lf 846767993437601804) (lf 138001394393259) (lf 138001394393259)) (lf 794719) (lf 3522871)) (node (node (lf 8486322024707295297670) (lf 113261241024556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 6272631656766815633428) (lf 117111478853765) (lf 117111478853765)) (lf 15638257831) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 7600977388355065577518) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 8707664924895688933396) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763)) (node (node (lf 2885804043) (lf 7822131135164449013776) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585063) (lf 1098959680724262932) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750395921) (lf 6936741474914936373286) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 12013723795) (lf 7527055291976643887128) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6936741458422261956616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 9003056046445689634876) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 14765490324) (lf 94569274638376) (lf 14765490324) (lf 14765490324)) (node (lf 69823216705583) (lf 1044936275599491084) (lf 69823216705583) (lf 69823216705583)) (lf 1892581) (lf 3359055))) (node (node (node (lf 11074183301) (lf 837765199141748782) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 113261912113206) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262142083443769480) (lf 1098959681529741332) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1639370194458083372)) (node (node (lf 43432789811215) (lf 774698308798349328) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176664227982) (lf 950357389318963242) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027399313) (lf 9002812842170206535722) (lf 14027399313) (lf 14027399313)) (lf 66528306077753)) (node (node (lf 2080579607) (lf 113259898847256) (lf 2080579607) (lf 2080579607)) (node (lf 3825655849) (lf 9002947931467330224136) (lf 3825655849) (lf 3825655849)) (lf 1007691) (lf 3326245)) (node (node (lf 1351843) (lf 123156577386536) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 1099005860212703244) (lf 105015911309471) (lf 105015911309471)) (lf 7315726437) (lf 3391835))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 123158724870216) (lf 4094009381) (lf 4094009381)) (node (lf 130306155323595) (lf 8781415881189735350308) (lf 130306155323595) (lf 130306155323595)) (lf 16040714415)) (node (node (lf 113811198828687) (lf 109960827043856) (lf 113811198828687) (lf 113811198828687)) (node (lf 1089973376620322978) (lf 97865125486642) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206597) (lf 8707908131370195288106) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634747998)) (node (node (lf 31337759285257) (lf 774706005379743774) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 765702099425329164) (lf 34638576115755) (lf 34638576115755)) (lf 2056347) (lf 3326257)) (node (node (lf 88858040197222780681601030) (lf 7527172396562072010796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 8560054940210190172174) (lf 581699) (lf 581699)) (lf 15906676901) (lf 3178861))) (node (node (node (lf 110510650499205) (lf 15033172035) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 17046683768) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 828752499980042276) (lf 114912858267791) (lf 114912858267791)) (lf 111830139851395719213236274)) (node (node (lf 139277) (lf 7526983234382605828120) (lf 139277) (lf 139277)) (node (lf 7852236857) (lf 74775380721672) (lf 7852236857) (lf 7852236857)) (node (lf 1777815) (lf 1044932978675613746) (lf 1777815) (lf 1777815)) (lf 3195139)) (node (node (lf 1302683) (lf 109961766567966) (lf 1302683) (lf 1302683)) (node (lf 102816351084699) (lf 801734195516096524) (lf 102816351084699) (lf 102816351084699)) (lf 1843423) (lf 3350935)) (node (node (lf 3825541159) (lf 123156845821996) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 7010501419716539875348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15503777959) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (node (lf 2751766537) (lf 7600878309163263246382) (lf 2751766537) (lf 2751766537)) (node (lf 13893181639) (lf 738671711339446292) (lf 13893181639) (lf 13893181639)) (lf 13282196222757368004648)) (node (node (lf 110512261177481) (lf 17047249022) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228243495) (lf 116009482878988) (lf 4228243495) (lf 4228243495)) (node (lf 8191291231262545068174) (lf 9002857874867945439268) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699)) (node (node (lf 663569) (lf 9371657641756916432920) (lf 663569) (lf 663569)) (node (lf 7852236837) (lf 6272631650169745866760) (lf 7852236837) (lf 7852236837)) (node (lf 1826967) (lf 846777893605834808) (lf 1826967) (lf 1826967)) (lf 3350935)) (node (node (lf 10671579275) (lf 8265069173412979130398) (lf 10671579275) (lf 10671579275)) (node (lf 4094124077) (lf 1044928579017981964) (lf 4094124077) (lf 4094124077)) (lf 8657838161) (lf 3293509))) (node (node (node (lf 1089541) (lf 900827139132686376) (lf 1089541) (lf 1089541)) (node (lf 1044936279962468516) (lf 1008901982096457774) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 8707691946493453205524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726059)) (node (node (lf 13624500363) (lf 7527028265980833103888) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 1004400584444756004) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858316945) (lf 7674692302657953431590) (lf 114912858316945) (lf 114912858316945)) (lf 17114783987)) (node (node (lf 5704458261) (lf 9371765728147973521432) (lf 5704458261) (lf 5704458261)) (node (lf 101717107859607) (lf 7674674271766769500168) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 1098981671762296892) (lf 14564368585) (lf 14564368585)) (lf 3424537)) (node (node (lf 999903581552459926) (lf 9371765736944066543656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216607263) (lf 936852081955274764) (lf 69823216607263) (lf 69823216607263)) (lf 1925351) (lf 3539279))) (node (node (node (lf 2617319431) (lf 927837191689322542) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 139650191573046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 8560036937906308562980) (lf 15772278987) (lf 15772278987)) (lf 1067481769849749676)) (node (node (lf 87420906365067) (lf 95667175669776) (lf 87420906365067) (lf 87420906365067)) (node (lf 167128854790184) (lf 950373881993625642) (lf 167128854790184) (lf 167128854790184)) (node (lf 1728707) (lf 7010609518202224869418) (lf 1728707) (lf 1728707)) (lf 113643749955258445145505848)) (node (node (lf 10268893319) (lf 9371954879332323426328) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 828740400519954444) (lf 66524279136281) (lf 66524279136281)) (lf 1810643) (lf 3326247)) (node (node (lf 3020234789) (lf 95669054717996) (lf 3020234789) (lf 3020234789)) (node (lf 140200551833759) (lf 130850474541068) (lf 140200551833759) (lf 140200551833759)) (lf 7315693637) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 109964249989192) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234829) (lf 13691191372) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769924) (lf 7010564478907416199204) (lf 990906280989769924) (lf 990906280989769924)) (lf 16040960233)) (node (node (lf 7600842271574581174406) (lf 113259361976336) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3825623077) (lf 1098994320172548156) (lf 3825623077) (lf 3825623077)) (node (lf 9003002018649834406036) (lf 8560118010396182773810) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204578824383)) (node (node (lf 119307280490633) (lf 95668115193886) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124557991190806554) (lf 936838887815544844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6241820749) (lf 3506485)) (node (node (lf 100616656707719) (lf 7600977387255553949740) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 7674692289463813898254) (lf 46734412161093) (lf 46734412161093)) (lf 7449944167) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 7046766601) (lf 9371765740242601426990) (lf 7046766601) (lf 7046766601)) (node (lf 8486430125394151096454) (lf 8707628896098669903892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638257833)) (node (node (lf 7379454313395251101828) (lf 83572547584016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 122607894986764) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8560226089090658467876) (lf 1712209) (lf 1712209)) (lf 8121131093)) (node (node (lf 13959831694) (lf 6715389545532692463640) (lf 13959831694) (lf 13959831694)) (node (lf 11363716799950966112276) (lf 8560027915313891016712) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9076798002143725928598) (lf 8781505966376422457404) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3211529)) (node (node (lf 12684845205) (lf 9371900839435329765406) (lf 12684845205) (lf 12684845205)) (node (lf 12685107373) (lf 828760191729549324) (lf 12685107373) (lf 12685107373)) (lf 123709958095064) (lf 3375433))) (node (node (node (lf 2483134469) (lf 918828887084204067) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 139649654702126) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 846758102396534804) (lf 128106595131529) (lf 128106595131529)) (lf 16846250155)) (node (node (lf 9887797105876965343236) (lf 9371702673355143708688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 1062972118612672548) (lf 105015105872015) (lf 105015105872015)) (node (lf 123709085556937) (lf 8560226090190170095654) (lf 123709085556937) (lf 123709085556937)) (lf 16577781943)) (node (node (lf 14295408787) (lf 837753101628162072) (lf 14295408787) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 8781496930589865377800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 1062977063999078504) (lf 14564270233) (lf 14564270233)) (lf 3440927)) (node (node (lf 6509813785) (lf 109962437656616) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 1098981670956531724) (lf 17114325179) (lf 17114325179)) (lf 1925315) (lf 3490133))) (node (node (node (lf 9597689991) (lf 11678277678) (lf 9597689991) (lf 9597689991)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (node (lf 1679437) (lf 6789167521225479897124) (lf 1679437) (lf 1679437)) (lf 17114718443)) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (node (lf 167128720539664) (lf 1098994318964588586) (lf 167128720539664) (lf 167128720539664)) (node (lf 64327135043605) (lf 8707709972986590625834) (lf 64327135043605) (lf 64327135043605)) (lf 17114816755)) (node (node (lf 10671546503) (lf 8264898036627138740254) (lf 10671546503) (lf 10671546503)) (node (lf 12416639129) (lf 765693303332175884) (lf 12416639129) (lf 12416639129)) (lf 1827019) (lf 3309867)) (node (node (lf 125905424130181) (lf 7822239236948668891180) (lf 125905424130181) (lf 125905424130181)) (node (lf 12752224440) (lf 6567779558648170446862) (lf 12752224440) (lf 12752224440)) (lf 6778560549) (lf 3228003))) (node (node (node (lf 84122371432583) (lf 1008918479804039244) (lf 84122371432583) (lf 84122371432583)) (node (lf 130303739125925) (lf 139651802185806) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472298815684) (lf 9002812838871671652388) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 15973843176)) (node (node (lf 1140973581) (lf 9371954874934276915216) (lf 1140973581) (lf 1140973581)) (node (lf 4094058517) (lf 747672307484426248) (lf 4094058517) (lf 4094058517)) (node (lf 729159) (lf 9002857882564526833714) (lf 729159) (lf 729159)) (lf 1148555359906676926)) (node (node (lf 972861642219094152) (lf 9371765731446508404766) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399648939) (lf 1098968476816801804) (lf 103916399648939) (lf 103916399648939)) (lf 14832804045) (lf 3424567)) (node (node (lf 8486322024707362447522) (lf 9371864818334892130348) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943859833552900) (lf 846754803861651470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040927463) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 878297595049787416) (lf 1204359) (lf 1204359)) (node (lf 101716168335497) (lf 7600959373956556062766) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 6936777493816350752788) (lf 57729259986953) (lf 57729259986953)) (lf 1049465172316979368)) (node (node (lf 1138699) (lf 7379409277394614468624) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 950352989393338382) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523123217) (lf 1062939680603734052) (lf 44535523123217) (lf 44535523123217)) (lf 134706416615636)) (node (node (lf 82814444134824463330082835) (lf 7822194189957278826520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307680295) (lf 7674593206973476683784) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 882808889648119868) (lf 8120901717) (lf 8120901717)) (lf 3178765)) (node (node (lf 120958896783508) (lf 10604183582) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148511) (lf 1098976173398310924) (lf 34638576148511) (lf 34638576148511)) (lf 876645) (lf 3391821))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 9371783759039157452854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 9002947938064399990804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1639370194860933164)) (node (node (lf 9887797121270329483268) (lf 7527046280379342618640) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176664260774) (lf 950352991003951142) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 6936777505910978658346) (lf 123709085556881) (lf 123709085556881)) (lf 70926621122665)) (node (node (lf 14295408773) (lf 109961363914776) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 8560226073697495678984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761883) (lf 3195173)) (node (node (lf 319523) (lf 112161460944936) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1062957271447273484) (lf 12819226783) (lf 12819226783)) (lf 1597603) (lf 3473751))) (node (node (node (lf 11208351879) (lf 1144021519950659638) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 139650460008506) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928551661581) (lf 7674611236765148987428) (lf 59928551661581) (lf 59928551661581)) (lf 16040911023)) (node (node (lf 113811198713999) (lf 9371783738148436525072) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031319406406267060242) (lf 1098994319501459506) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102762974708232082422267924) (lf 8707718980185845383210) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16846250171)) (node (node (lf 1253401) (lf 7527046288075924013086) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1098959680723648524) (lf 1531963) (lf 1531963)) (lf 1728667) (lf 3211569)) (node (node (lf 1026913085091496068) (lf 8264979109117012951084) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1556664) (lf 9002749776382260445198) (lf 1556664) (lf 1556664)) (lf 15638241445) (lf 3228009))) (node (node (node (lf 110511187370119) (lf 123158389522528) (lf 110511187370119) (lf 110511187370119)) (node (lf 129753983303844) (lf 15033368672) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 8560118002699601379364) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15839592656)) (node (node (lf 1140957193) (lf 6346391613663047041048) (lf 1140957193) (lf 1140957193)) (node (lf 7852154901) (lf 936823494652559368) (lf 7852154901) (lf 7852154901)) (node (lf 1827033) (lf 9002893911361545863218) (lf 1827033) (lf 1827033)) (lf 211114890608736)) (node (node (lf 972878684850651272) (lf 8264979101420431556638) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015911276715) (lf 1044926379994693644) (lf 105015911276715) (lf 105015911276715)) (lf 778319) (lf 3391803)) (node (node (lf 1384489) (lf 954857687056285740) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 6567779561946705330196) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 8265060175009817395246) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 9002812830075578630164) (lf 57729796874249) (lf 57729796874249)) (lf 7449960491)) (node (node (lf 10403045515) (lf 8264852992934283558928) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 1004393987374891044) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 8707628905994274553894) (lf 53331750363153) (lf 53331750363153)) (lf 8523817079)) (node (node (lf 12013756563) (lf 783709906099617816) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7674611221371986198536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 1044938476233752636) (lf 6510288921) (lf 6510288921)) (lf 3326221)) (node (node (lf 1302559) (lf 7527055300772736909352) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1062950674377408524) (lf 69823216705567) (lf 69823216705567)) (lf 1925349) (lf 3408207))) (node (node (node (lf 13221666949) (lf 878304193596047406) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443753096) (lf 6272640672762163413028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906726061)) (node (node (lf 43433863553039) (lf 94567664025616) (lf 43433863553039) (lf 43433863553039)) (node (lf 3154485289) (lf 950360687853895722) (lf 3154485289) (lf 3154485289)) (node (lf 15101206673) (lf 801734200750653482) (lf 15101206673) (lf 15101206673)) (lf 70926621024313)) (node (node (lf 3691192343) (lf 8265096191712208519192) (lf 3691192343) (lf 3691192343)) (node (lf 3825655833) (lf 1044909888931430408) (lf 3825655833) (lf 3825655833)) (lf 614427) (lf 3162407)) (node (node (lf 1368227) (lf 11275272232) (lf 1368227) (lf 1368227)) (node (lf 140200551866551) (lf 127551939608588) (lf 140200551866551) (lf 140200551866551)) (lf 7852597349) (lf 3318163))) (node (node (node (lf 1122313) (lf 102265521111098) (lf 1122313) (lf 1122313)) (node (lf 3020201997) (lf 13422755912) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871749) (lf 9002776810074652622884) (lf 130305886871749) (lf 130305886871749)) (lf 140203773485231)) (node (node (lf 6420178585566483398790) (lf 7600977371862391160848) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1089971177395601554) (lf 1062972119954849848) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134705007206549) (lf 9003074050948594499626) (lf 134705007206549) (lf 134705007206549)) (lf 115457138711704186634616894)) (node (node (lf 84628054252196339615170568) (lf 94568603549726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94902964506261946789871642) (lf 801730896981164044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 9224371956932425629850) (lf 3195187)) (node (node (lf 88859811120685952419553314) (lf 7600959372857044434988) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 6936777490517815869454) (lf 1614019) (lf 1614019)) (lf 16443547845) (lf 3244397))) (node (node (node (lf 92919001325701) (lf 15033983072) (lf 92919001325701) (lf 92919001325701)) (node (lf 3154468903) (lf 950352988990685192) (lf 3154468903) (lf 3154468903)) (node (lf 131405666967695) (lf 7231970443788607258660) (lf 131405666967695) (lf 131405666967695)) (lf 16577896691)) (node (node (lf 5435957261) (lf 7600770210677578252312) (lf 5435957261) (lf 5435957261)) (node (lf 3825508373) (lf 6936615357632695353352) (lf 3825508373) (lf 3825508373)) (node (lf 1728711) (lf 9003074055346641010738) (lf 1728711) (lf 1728711)) (lf 3219847)) (node (node (lf 1269907) (lf 9371846796239801221150) (lf 1269907) (lf 1269907)) (node (lf 138001260109995) (lf 828755793682972684) (lf 138001260109995) (lf 138001260109995)) (lf 1827023) (lf 3547567)) (node (node (lf 2751782921) (lf 11543707692) (lf 2751782921) (lf 2751782921)) (node (lf 8412670170696942895236) (lf 7674584206371291693076) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9076870068535266164902) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p23769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ac6bb8625164607dc0de81cf007a2bdc581826704c60bdc08a8b3916562cf4313824906d62ccc18b869303be19e43a2870305ad00166c2824d04222c5c6bb8625164607dc0de862d048e0ab41558b011666012c18b81dd0e7e1d0437d86ff0f021f4c37e875f0f9a00140ec8027008200f457b8b35160602641ed81150011001610f8b3704222c5c2f58625164607dc2dd85dd0bc6178459c8b35167a0f6c33d86070b360b5c3478635000a0fba6c2c24d037a00340ec8d7995ee17741338b389aef189459181bd04fa35dc12685f7164e08446bc8b168bef06f417482eb160617dc59e4d778c4a2c8c0de86d7163e357c1088215164e2cdc17282e905d62cac5818b3d007a17840ec827315ee2ce404d85bd0c3a08e43a486fb0fba18e43bcc44f08ae355c59a46d784fa06f43578b270422087c58b828b05122cec580862d0142091c13786768d5f06f417282e905d62cac5818b3d04da17de01e85e103b1120e34d84db09c2143c21c83e100b2120c2fb840e8c4b06f46bb8b03007a046c3128d3b03b216842ee8d3705c22ce43bc86af04fa0ca412386d701422ccc1468b008ef309541328d85163d1abe0fb82c70eaa1d5c37d86ff0e921de411a8b1f06de0e2459542358c3a08d2312c1f7049a1abc58f8625164e08446af8db99b7236f2312cdbf1aee2c0c0de8dcd1a6e1a0c59e82fd1b9d188e31186250abd37363578b1f065236f43a486fb0eaa37326e7c38f165537361268dca86530ca458f4dbf8d5e2c7c1268d771606046c0de8d8d05b62cf418a8dbf164e0bf4595827315ee2ce404d861d04721d2437d87551b960ca66af828106522cca6e5c1f7058d37060c8855e9b7f370458f46af9aee2c0c08d81bd04da2cac6df8d8d0d5e0b6a6dfc26d16560734126811b007a07dc0de837706fe0df411e823f166636fc2d98683004a2cf402182fd164e084410f8b17166e0a1c2f581e1058e372639f87f90ea936fe59581bd1a6e07ac357cb3d05fa0d3459341eb837a34dc08d803d15062a146df81eb07c6157c26f869883d716e401281eb0b7200943578153066d36fe0de834d1a6d35de6bb8b1f1b8e09b40e68dbe9b8f06f46e3859f0b42178459e830916560dbc170801d0491371e0de81d9001a003c6e382e10b5a09226e3c12306de0df45958309167a35b42b8819a9b532bdc00681bd04c6099c5958b3906de36a26bbcd771b77094c57b4d779b760c546e38dc9167a0c0c593821f166e08bc1088d5f162e07dc6e585dd0bc635dc59c8b3508ae2bda6e5c5eb037a0764007802700820b7c57b8b350b5a360422784570c8e2ce26e4c1bd0bc21a0c0ec800f05bd371e117824d039a37245938211043e357c59b8dc7167218742de82350c6f1d2437d87dd0c6d371e1398dbf96560c246e34dbb845e07dc6dd8dc91b7e2c9a6e4c1cd0606371e59e8dc58d061a4a6ddcdc3164e0bec1818b2b1b762cf26e1c22f1b8307dc6dfc211043e2c5c6af8b370bd6077c3a086ff0e9636f657b82338136094c1194dbb83ee06f42f081d9001e363457b83690136094c5998281046636e63a486fb1b6f1d541634db58e8236ce3fd874a8ec306f400681d88e071c0c3b04db1837a07626d7cda50e2d35ce0de8d729b5b0f7c02085e307f936ae1ef80410bc60ffa6d4c6270491369e0de85d703a536963fc87489b470054123446f89fa0cda234c46f0a9211a26d0c44508d5367e6aa819a9b3b18ec05a8d9b8fc236663df871c9b2f149c6cac57109cd35fe6bf87489b271c6c6c8c7eb0f0935fe37d8d7e9b1f047c0c94d8d8d060b826c5c1bd03a136260de80410bc60752586c7df0e731fac39c483190620ba41798b27161a07640e9821f042220bc59b4d878c62029c1244d8586de2caa4e1c5e10d060b8400781d893370284300883103b2167c2ee8247055a19c2417c9c3162e1804100899b0bd609f44178831001e009c0e78af71ade360458f82ad0ce2360e31386469b03026c6bf86fb0e7e1d240ef8233062a0b441ab82db164535fe38b80b49afb1d3430f8d7b8e021f3c2cd49c3962e20c44e18d799abe0a241458b011676028431682469aef16ec2ee8b390c3a08d46bac6390e921fe43ee4d7386d235c616d82dd001e16840ec4d6f95ee2c0408680ef116d1cb60dc804b052a0782073c8010e590396072801501cd35b634186969ad7070c0bf818305c135a602385eb03c1359e27b84f503023596053855e9ac713dc27a809f0146157a6b0c0a10c4e092a3cac7e70f29357e58b827f163d35760668d58961f08040fc8b0e9ab704e40ca4d5982fa06926a7c57f1a9d1b5e0e1837705c216b412246d58dae1b542dc443f830e009221cc43f09f210e26abc3df09c2177c20048f9837a178c0ec462b84fa02ec47c46298c5618a42af48ff8cfe1a4a47cc8f9017e23fa6aac17f030200926a9c52f02e935463e1860d8ffa1eaa305c60d0b2a182a3d2c1870151116e220845a8e131c243d24d4f880e122a6a6c6d30ddd352e369868705c13526316824a82ef090c12381830c5e18c42af416d82ee13f40b6437386e6029412446378c3a18da6a3c2b303e935160c481a69a870b4418e4d41827e049c0af45318a460d1c36144ed898613b429884d49a7f05f40d34d3d8aca15d424e851f0b1134ee2d8859f1a7300f40ec4d3782360b7a69ac1b50391) (q (ReplayFast.packedGroup 6 0x3bc05646718a4e143a270c4e10d35017602e81f28c7b00fc6ab463b8c0e1d640c6c7eb0fad062e0c6818b004918de3fd87188c6b20043f640098df200222fbc2a500ae091c2d381f489070a3c16344019b920b321f7c3db0b96133c1f7435b837a34e21acc46508be157a195c70b0e55075e0de85d703ad0ca62ee82d5837a075a169c3df080108d602e850e83b3015c0f841d38e321fec3ab41d183da07bc00a85a70495073e0c181928397178408ac1bd03a500160de81d1000a0d5c0e581d9049a073c0eb800f046a2cf408a8d8d04de09cc5918b1f06b62caa11ac1cb037a073c0eb803d16062bdc013800f03b209343128b3503a200141ab82f706122c8c59582db04da09cc1948b1f167208d404d84571afe08da0e7caf703b209340e585dd039e2c7c59c82350b76189459a80310136115c6ce41d9839606f40e985dd167218ec16941cb83a200141ab81bd0396076459385f716460b5459e830306550b560de89c283b3072c0e8800506ae06f416a85e103b2003c01e8d8d16062c8c1778b2b06b22c7c1ae83cd16650d660de81d1000a0d5c2f081d9001e3634591803d16062bdc020800d0492189c59c82670e850b5659e82d506b22c8a16ac21f166e16fc1088b170bd6072c0fb81d1000a06f416a82d105ee2c0c01e81d90bba178c59c8b3507b6120c58f8d5f0c3a077c2cd87410ff61f32241cd3b007a07440028357037a09246c2863486b3072c0e8800506ae0d3411c432b960600f408d81d90b420b8211cc1bd1ae1072e0e88005037a093411c8b1f03962c8c1958b270422087c6af8b3706b22cac1398af71672026c30e85bd0c6e08da1acc35706b22ccc19082dd05b61a0c08d8b3d06122c0a195c1cb164607440028357037a0cac59c827316560bec17e8b03167a0cb608d8d8c8657072c5918239163e09340e8800506ae06f430e8af701360cac59e83031606046c16d8329046e1d2437d87551b950cae0e58b23039a37120e5c239163e09340e8800505a20d6c595827315ee2ce404d861d0c7a2c9c1758b3d05d22c0c0e8824d047200141688b1f06b62cac57b809b04e62ce430e835d1666072c0e681bd15062a143bc8671042a2cdc2de86390fba1bec3a4823705060a145808b3b00ae17e46a3832b065a120a338cb1f0c3a07dc58b8d5f046e1d243a586fb0dfe1f743a081df0b2a18e231ecb1f03ee084410f8b171abe2cdc2f581df1b6a08da11cc1cb049a07dc0e8800504de09b459c8b2b15ee08e459182ef0d5e1b5c17882d116062c9c59e8211043e1de458b8b370bd6077c2de874706fb18f411fc7070fc508e60e8800503ee0d5c0de823f02362c0c18482fb167a2c9c3418211043e0b7458b8b37062a0c8411c423f83a200140fb8357037a363416d8b3d062a0bf45938211043e0c8458b8b3704732ccc2f582870e060b1a0f5c7f90e7d07460de81b7037206ec58b8b1f164607441088b27047207341368b2b05f60bf45818b3d02363634341823d047e0ddc1bf837d03d508e60db8b1703a2084459381bb164606e458f81bd1b8e2c0c01e811b03b216842f082e1167a0dbc17e8b2a83a306e458f81bd03a2073c2ee826f03a507460dd8b2303722c7c0de824d1b5207420e7c11505a6073c59e4005837a001411c824d1af2074a31dc26715ed08e600281bd047217740e981d704e600f45958b0306120bbc59e8dc5164508e60028115167a0b4c0e78b1f046a2ce42e28625166a2bdc04d84571aea08e2312c1bd0082178c0eb42d788ae18ea169c115167a2ce40de8d8903a6074459a859d0bae002c01e8b3715ee11a458184571ade0bdc181882f0ce22c8c59383231a8d08d608a8b3d167206f430c861b0c3a2cec58f81cf1b12074459a800d048e2bdc23482ad08ae35ba0e7cb39037a09b45958af705fa0bc41848b2716462c0c01e811b03ae16842eb85e31a6e0b8459b8b3508d20c8c190823b08ae2c5c0e78b32822b2ce40de85e103a6075c0078013004e010401e8af7166a11a45818457022a186430d861d16762c7c1368b2b05f60bbc5938b230d06363416f85b906ee08ec19185ef16662c5c59b81cf84020a1c4cf41159672171c22b83db0bc218e43ef87e10e021c143c2871d07de133405a809b163e09b459582ef1ada2c8a002c1f70c4a2c8c6bb8005164e1abc2fb8b1f049a36e2002c115000a09bc10f8676800b07dc6bb8b1f1b7a1d2437d80051b6d0456002821f166e084458b85eb1aee189459181f7037a08d4006800f004e01040e7803d15ee2cd458183db0b820bbc17b8b2b167a045458f8dc304663604169874d089e115c3808b390f9e166c30c8646822b045459a85c107b617ac3a186270492191c1b5844f16660c5c0ef873f0e821bec37f87810ebe0fbc16b84cd0cf21a5a3a1cb3515ee2ce42348457106108d6002821f166e084458b85eb1aee189459181bd03b216ec2ee85e30bc22ce459a8b3d07b619ec11a8635163d1c0e3ac81df0dfb1c043a14635837a07642f18b350bba2ce457b846908ae266c6b74235846a18743a881dd8b361c1c3e84005800a36ec58f4005849a087c59b8211162e17ac6bb8625164607dc0de8d85000a2cec0ee81d90b3e16ec2ee85e30bc2092459c8b35167a099430d83db0cf62cac2cd836b0f9a2ccc37f83170e82077a0eecd85049a087c59b8211162e) (ReplayFast.packedGroup 6 0x1ab437647fd808223e23fdc44108e91fe601f83fc8fe7079419747f188ba157a3f5c73b1b3202da3f4c037007613923f3c0550a1d13a601e84e8829b0534012412d8a5204b20bbc1c102ed1f963528dc28fb714646a047cd861237623e5c4a9164d122e2bf848a806b173c01a41d1838207422fbc1c10bed0a560db82948e57070439547c983fe2c3a3dfc2031ad108ce0dc82328eff06fc6a341e1836e07820efc1b703bd08de0dc823687d70f6c1f543ed87b60fb21f4c3db07d1135e26184d688ef15dc23b44d589861352268c4c309a116262ba85888dbf15e436f41a38af6068a370c5790dc11b762bc86dc8dcb15e437244798aee11e223ac57708e91da63bf87688f171f243c547218fd61c82388c7eb0e211ede3fd87b68f071fec3c147378ff61cda3cdc7e70f351e363f9878c8f7b1fcc3f8467d8ffa19f22a1c7fd0a85045e3fe81168f2f1ff43cb47658ffa1d923bec77d10191eee3be87e48f731df43ed47898efa1e22389c7bf0e25166e3fc859a880b1fe420240098ff2002233ec7e90cf9166e3e5859a8f6f1f342cd45438f7a150a279c7b709e51ed63dd84f28f1b1ed4279478b8f7213ca202c78b08091c863c68404822f1c8408b41e3836e078a1bbc377048a16b41218df9803a0b826fbc17d1beb05140d346e38af21b8a298c6a10a611f5e2c087d6967315f459c4dd78a5e375a3c2c4c50f090fbe01983ee8e3b06fc38e429b83720a6a0ecc1bf03b12a0e2c18a829ab3160c6ac4d61838235826c6c1c31b1935362c08d4c9a97070c6a54d49838235221fcc3df07f10ffe1ef83fe86e707041b94121899604820eac1bd03a907ce0df81f283eb06fc0fa42438382090a2c8c57d0b2107c60df81f083df06fc0f741ed837e07b2275c4c509d5139626284e489d31314274444d87c611321fdc3df07f50ff61ef83fc890f15fc24345938afa164a207c3e1081d092e0e0824a848b0704122424983820922123c1c1048d12262bf8488890b15fc242448d8afe1232379c5810de51bae2c086ea8ddf160437742e183860b82171c1c305c50b7e0e182de85bb070c16e4d37838634da0d5c583035506962c181a4834f160c0d346ed8b021bb2378c5810de112be29584ae8d131a9c3444d878382361a6f9c025105e050c0b74df18ada357a6f7c56d097537b601d84669a7f160c69f4deb8a96065a6f4c5730329379e00b81389bcb373c21141a98b0606a26f1cd790d851f5e35587d69bc315c409b81949bbf14340b84ddd8afe101c2874ddb95ea2dd41018ba89bb30c0c1858c72825b05c40ba812d1b45061e2c18186895f15f425747918806116c21187910f2d16363d58420819b031c0668024895f15ac257858c8f271fcc3c94dd7828a02140b749e9892227a2400c6c70fda1ffe40085790ffe1b7a6eac6cd0af20e6435286de9ba70d146e8c6a10d8d373e3ce878e89a7130c269458f8afa163a6e6c085097a04426e5c4bd0ce90efe2c083be964f101c5934dc78a1605ba3d7c7c90f5d1e76400879c938707044e14dc387460c7a39fc4c50e7d36fe301852100ca100c24b842483930f0c2c081c8863f076c18f4d4f8952353a3a9c7e70ea536de6db86c28663110c2af432f865e1434198475f826605242948170877b160c1de43bf877e1d7a6dec47f01c936ee05c810a9b7302146a94d5f8afa357a6dbc60d0fdd36d66aa81949b53123c0894da380f201bc0124d9d8d1e1b0a6cbc4c51b2d36561b1876d0eef1ff43bb4d8589860f9c26846358c6a0c723b5c8010ed536062b685830a5a163a32fc65f1aed35fe36186358c6a1daa6bcc99b0fd91ece40087b309e535de35386ab0b7135c62c08b1f07761434376458b898a365225dc57d097614ac2c544bf8a5a15f42b684bf0b1935be40387a38fce1e8a6a1c6a10682350a6afc4bf0b2135162c183c31a8935761d4838d079d355e0be8af69a7313242af4b3d81b20092245c4ad09152cee2c183ad1a892ce62b584b70b192cde0848174966b0c743b7c7f30edd1c9e3f98726966720043b5831c964f19642424b238b020eec376855d034d2c7e2c083bb1a7d2c5e36886cf0b711a2626486cf0d11139e26284e68f8f15cc253844308cd138e26284e287931f243e340958b020f2432d86f08127024c00580948cc3197c33085b89607193c32985b896030cfc18e4af78b060ecc0a881a6950b05f40cc4a83829e35720c3c187018e06923bac77f0ee9270e3138246933f1f044cdc8010ffd20c62bc86a5074a1b7a417c131025600923f1c2d1061d1f7e21387ab8f561e463fe8790877b0ef40a88d448e4b1eac3fe87248fbb05140b847d78bde1baa399c7c90e651f4636187cf8f8e1f243fa478782921ab419941c9828a351201ac03503911e16293857109c91cfe2b783f109c91c36034873f0ff21c323bcc5fd0bf6143a3afc6d30d5a1bb23a5c5bf0d6e181a02ec1bf0bfa01722d8c5ad0b62047c17047298f921ca2270c5df09c11d262d486928e8b16b4349471d8bea1c723a1c5d90c8d1d06052855e8e5717e43168da303e91c7602b81f4865b070c196429b8c3e0a6c04e82368e33046c16dc1c305b50a5604e8295046d1c2e09c87078ae20662382c5990c711c0e3df87868e03070c2d082de8dff168437dc5ad0c8d1be62ec86928daf102c01246af87b6133c1f646798132))) (q (ReplayFast.packedGroup 6 0x295c37a8a5086cf24b41b3896992f224c40d78a5086cf0d9c4928a4712d229021b3c67d1bce0d9c5384de78dea252c6bec1af13310d9e34784c30d42251453d8993027e0e641b3492d9d1a24b43508d7c925b24b46f38a4e9afb3a346be8b351bce264a746cb351482379e2b18e989afb05041cb8e9d0a6a35f440286df1d1935f63b78d4298a33144127825f04ba2e02628cd7d16ba098c6284d7d84a609445b14d79849e097c5c54a4d8016379a51bc03d146317846d8496f801a007409c49698a3a1a7c0d78968927f28dc34f8a30925b3a4c49f8a33125a29344bb8a530d1e3aa46bc467d8a3a24fa276c4c309da1ea43d8860d0f660cac3f7815f082e1b121b3c17b0d9a15e46a182d10eda1dcc3b5876f0cfa1d943bb87330f161fb440287e306220d9c0d183dd0d8a1b9414d81b50b8617a46be496992d625a4724896e946328cc5188a371c931a3c49147f79d4e17ca391c0d7022113b626184ed09ae3ab40af872306561ecc3fb8e489d5b105420e87b30fda1b1249fc5170a4624fa2f9c56709a917c62f985f10a1d1f8e1c387e29d57178434b4ea98a6a384a491c6f51d211ffe3ff8588919b248c4b581ad11993a9e3ba87b09d4b160c2c083ca9d23158c709490392063a42751c5171d431a3c2b38e129d3f0f9c2694e8191d23a044a04e87835a23ca4c8c33b069a0d4c0918e871322060c1c681990ac215b41ea83ad1cae3a7674c8a711d3725040d7898c9d33145c74ace990d423a5274cc517148e1a3c34f8e129d2f1b0c3e7c7cf0b11249e34f86a1124d3a563478e129d271a7c3508a429ccb25140d8890493230e341a683af0da6399469b89438d0a1bb2481c991120606c44a14991836606b44c84e91911a22840d788ea9d1f29cc2b18a769d1b29d42b18a7a9d0f3a1c745c38d07a93a2600682469d0f0d4c091834d075a0ebc73f85610ada395c743894b133206bc53d4e878af21a7c37a8a71128a29044c984c30a2e1a3c09f84d5035a1ea43d8860d11da1ecc19587ef1c2238dc02f8417022612f452e4e85928a06b44c94e8389561642740c1ad131939fe0c18e7d871a066273dc949132e06b44784e5794ee252467bc1af132d202e2b981988fb71dd440544af8986145c3d78a471296295c350813f0a620b4470987ed0fea2b6467b85630ace1ecc3948a7b14d23844257841514c11ebe28b869f1c261b0c2b185670fda1fbc3fa899b0c1a1ca436f84d7133615e42618de30f5e3754708813f1cee1ecc20a8a488f5f0e4c2bc8a35148228ec1cf84af12da28e40d3813b1cae057a3b3c7af0ecd14de4a0894b1262249437a82d1128a33dc2c884bb096a24dc1f3893883bb04fc261852306761bd43ed84d509ae14dc2b381dd14a2292c73cc4b50b2107761ed85790d420cec16883991cea33cc3b687730ed61dbc1e687650eee19f43c587ed100a33bc18883670d8a1b941c381b50b9e187c2f4803503ba1cf273bca51095e292a3edc5790d4204fc26185230f521ec4306876b0f660cac3f787db0d8a105c73a8a510976292273ac3991a85372e30a8dca9ce7018c0d98a5f097629da35cce6f0d7239c63478a3e9cdf1a3c4a046b99cde1ae43478a750732293a737c68f14ea23a437a8d5f14e11ae609f86b90d1e29d452786f51a8629c43b984bb0e52296c0318e109bd715746f54e6d8b1e0f3427e81a69bc724944a4894b12621a8428b868f1bc52cd64a08a3f14ea29cc527813f0d4237541cc82d1166a20126d9cdb30ead39ae2ae854b0329378e6f18dd498670f346194e69880e12a421e4e6781120d440a48d529ccb060c1c043f587ea04dc3c24e63847e18e2730c65b0de1397e32d86ee8fff1ffc3e04e4d875239324a9c34712a5397625c810c811b003404644598a2a116272dc0a1004917de05085f69cb30ea41e84e57882a1eca72ac62d054e091a729c6cd073a1b7a728c2e906c5127e24e849f13b9393e1f1855e9c9b0d341e84e4b8cb63532724c4130d89391e32c84848cc70ee433186f09c8b2c5c3754e438d3e1b0a720c1e5044d0e0636983809c7f364c1f54e3d876a2c5c3764e3b8a5a38d271cc5db07f938de35083410d8938d62b6858e9c6702f46ec479b8ace116c3cd84d09c631a043494e2f86821b0a716c407090938ae0a481749c53051c0b74e27810a05b2712c4b908d5388e27d850d02dd1fee20187fa9ad3158c289849907ce35a2710c0d10049387e2b987c7088638761ff85db08d5036606c80db0049386e02b877e9ba7180c6e94e19810605b270bc145030e2a0c4174e158bc60b4a6f9c1471be50f1e1e381a68fbf0f9c2b387df09a5384e6db84d49c2304fc19f815e9c1f15b40cc4e0d8a1a069a705c55908d93826027808c87870f0c703c6d30dd9147e28f81271a81381629e86dc884b13cc3ca84249af320c46bc85309c0700dc04647ab8f561342700c0090e6937fe6bb86ea9bfb1b3434f86f50dbd18a63148481089937461a38dd09bf711142334dd9880611da3dbc6070f6e1f526dac03b07f505360a9814c9aa335442684d6f8ae636d23d6cd6f08e911661f384d308b21e6e3cd87ac9b871f043b58d429a83158c3478d409ad3134c30687c30b1116362b383e70b1a134a6a3c14b00491a6e2ef83fc8d2b1a6c2d086949a8316246a884d4964f05f4587c571032923e636686de901b) (q (ReplayFast.packedGroup 6 0x31c0c98391071a27e412182db09a5061626b8a72829706140a581a689af030452b804901820d4c1a68949148a049c67b817d14aa0b4456c83cd034e06a40a582db183206cc1ca88f101a628b2024c197009229da0e7c4d7032901260cb8a711a8e32e40cb80c106a60d340fb80491b9632e406081f7069a0d4c0cb8d470092073a6c7c4bd02250d9e1d783d4839f073c52840498d2a049c33e833b06ae0d9c6ca8993148201246c782da9b2b1a3c1e68c3114820e5c4c94d47832e0d345208d47032e36546e5c38d14a136565288d71875a0f526a3ccb9024e1a3c0cb80c1069a0d5c1688695183e0b7416d811d0b5216b400b801d030a069c1db81f504963024608827f145132e61a9819712892c9669f8cf302960b6a54ec39715392b660be8192953b05043f1817b0ee61ccc0d14a7d8182295e0c1838d0325264675387e28c7718ec166493b924a0b4449849358c1201a438987d89267015c0fa492b8dea241a469c14f1a8d21f61d6887987160f522b5c0d303510c462b583108f5f21e4498479585a20e5c6ca87e28ecf145c29089348ec70edc06981aa8a57135c2c784fb09fa2c8a26bc54d0a960eec70683bb0dd912de2b58e78884b15dc201842489471e542794311896e1642187c0dd0351065e1a6835301820c44187852b0ece145c35084d70ada12bc19d868f05a2128c093813f0d2a2a740cb84ed0ec61dac6a18397097625f2251c68f0ece145c26b84a30ace1ebc1f384d10f521dac43cc9050fc7050452b44a38ada164428b84c309ae1f8c3508905127215ec0a083970946350c49e877308061e2a3f1c4bb1cf224ca3d7c56d097624da3b3c4d70ada12bc6f88979126206b446a452b8ada357c06084d7131a15b406084af06a614ac3d7892a8a5715b41888141061e1a841a9833b05a205ec1cb831d0ee61ccc0d188e9035a02f4741893a882b0e141e683630d961bb2187c3530182135c2b68414832f307c18782db070a05fc0cb431181820c4426bc56d02fa39b40cb44af83060e340cb43118ada0d4c1a6896d124a06b46af88ce81831d9c295834d018225b41a683530182045c52041dd872209ea08bc1af124903061a984af0cfa14ac0ee8695069a264438c81230676234c0608a71035e2502060c353067607dc024c4c3028215ec3508a7d10f2251443e8a510d1e0b440bd83971a8633cc3b6877307721d9430681170e521ccc3c58a290fc60c4426b8e110346030401a802d0092380253ec56302821a3c26a87a90ed606bc4988a57872e350a469c67d131a234c527c993120a29260d988a291a71a844c98979120a1a3c2ba82d1027e13b4748897d0b0e12f467c47af835a234a3b3c3530ada163c28884bb0a5612bc34a8a4d069a264438c8123067637c470187670f5e24c44928e6f111e0b4452447af8f5e06b446747af8f5e28d60d688e88f5f1a8409e857b0d1e13b40d688dc8ecf25b44bc897d120a228c4c682d100c61a3c59246f38e66057c0d1805f1b751ae66b8854b150914ae1a9899103ba0eec0be81a9163e14340a58139007a14ac27e84af0d2a25bc1a6871902460cec6b8854b0da22a142c78249070a19f435c87670de61a3c2b18a4114a20b445cb825f18dd1d9e4fc856313f91ae635c89d513f2276c168868f09aa1d9c18746b98d721bce04a84d28d731a3c26a87b10ed235e418944d3949e28fc51282d109a514de39c871a8a570e4413a827b033235842a582ad0de512be0ee835312de0d344c8871914aa29144a482d1095e29dc0d78997077605f40d48d710a961b44542839113fe09242698a2d01a606cc47844d3872a08c465c44af86a607742b6858f09f613f459184159abe39ea0eec99102460d4c1a6833b03ba295453e8a73148a252416883990af2130c28c86a5027e0c743b687730c1a1ca43c5815f095e39cc4788d5f00be29cc74784d307ca105452f8615097a10e2257c1dd069a0d4c4c88a7d148a1a9452a86cd0732252409f833b05a20c743b788050dca1924539851902461dcc394815f098615e43c5876d0c1a15842b684d314ee10540d98a5f1b9623c20eec7af06a615b4257858f0a5614441a6899102461ae434a8719067624fc51a81dd14ea252c5238a61027e0b4456c84ec83bb0d4c3d7856d095e1644247858f0a5614441a6899102461ae40ee8a3f147237c473c8e83119e28ec51e83e701fa1e6a0eec34d06a6264434a87af095e15b409186b90a6e0cec2c785110a5628d43668a4d0e3207dc0ee82d11be223a47018a4982062c9229bc56d0b1e14ac38c8537007e39e41fd4a35927e28d452b89311492293c09f857909d912be3d785850d2a0d344c8871906a6048c19d8b350a2e24fc2578a3514ae24c409f868f0af2384c27685671cee2922257c4af127f1a8434f8a46895f378c34785171c261b0c29a87ed0fde1dac4cd860d09ae0f94257817d127e291c4cc82d1027e0e5c18e493f8dbe37541cf896c8f5f1a541a689910e320d4c091833b03ee379c3d7867d127e1a8459a8a571c9229423d7c1f7069a0d4c09189910e321a546f3833b06ce05f433e8b351d1a29ec34786cd0f5d3a362b18e949bcf24b433e833b1bce29044a28a7b14e204fc3668e750d1e1db40ee860d0ac213526f3c67d0aea1bd453a894b148e1a3c09f86a105a213b42c381b314c233e425e88f2925b) (ReplayFast.packedGroup 6 0xf8c1f08e469dbb12f40454edb8ae2139219ec2d106793b661d583d48893032c22484869daf144c2c449c58c92180433743618ad213921afc3610a820d7a458c8b1138a02ec45c48b1818a02f44584e73814218b47394ed58cae19442dc48d791ae0e5c4684eaf8b0215f43dfceaf138106de0db87be9da7141c27b816e9da3070412485af00493b3e1338ade9d9b0c94765c5f503dd3b262eb82210072075275fc21b1d7d3b1e389873a9cf3094c73c4ec588ae2772761c5f903e53b061d883ce957317d40f94a9f9d822a7c1028ab89d8307f40fc8aaa9d7f17d475ec05303e53aee30e82369d7317e40f74eb780ae07b275ac61b0c713ace02981f09d63014c0f64eaf937e1bd44de4ead9b3202b274ac0471d29078e02381e29d53107c3044ea78afe160c74ec04f01d1077e0f581de9d37187c11b4e998bce182214fc04b053e3a52382c0070e093a562f681e09d2702846a44e8f8c1222a63dc87469123013c07048899112253c47a81b31121222645481af03622222454c90b035a22a2278c5f903b10c6e17d82ff190d0c6618d84f106313a3605082a5048d3a2e01883eb1b2602ba73dc02b1a692c362e48e77161a18e2092c5e7024939e604d8db2824b170c0928e77805e34d26d9c61f050a0b246d982369b93012c6e44e73855a091a736c2c903a602c26e4c5eb05120b24382cdc903c116562ca87049c931e2438a4e37813609fc11b456b876e15aa59cc52d16711b8632586e09c37100c24a84769c23384417f82e918d9384663c82f319d110be21785d500760ffa08cc51b092a162204fc119013e0092706c6a10c061b12277c80710121e8c1e4847509de1622700c133161d379e01d85d5085e0ff26f1c26f164932de09984e4818312640604b05841208041078b0497232e44641825f17512e46131825d16d109a632c84c10ced096e01b809084af096c12b8cb704d22df212bc25704b22e4212dcc4d18ca096c5af4dcb854e07ba6cac00906a924be168833f125d351e1338cd68ed3094c5c743138f621da41894c9598be095464a4cfd96de099c64a4cfb85ea30f264bcb7104ce325a67bcd0d05d230f266cccd919cf094c5da4cb98c5a091203ac07f00ea009256cc17b0fc60e5c56c433d867a318a60acc15197231bc1818bf699730c0417f8c1e982b33ac60a830b18c530266048ced1a061af467e4c09981233ec35d8ce698131afc35b8cea967b094c1278b5e966b2df412f8c4c964b177408a4ad98eda1ddc1af4a7d8bf2386a29bc5371a69250e2b485250b1d249e37786f10d562c5a483c17d1bc22a0c06683cd08b523e634f88f8902b15942c447ef877603323d7c67708fe19ba3d6c03d09d51e9e01e804109c91e662b884e28f2f15c425745398e621e8c397857b017a100c3c6853908ed1e2e0c181988eff1a0c37c473f85ba1a1c4a146c982962c9c69f817d035204dc0a78b3c8707152c2a6838289cf196c37886ef09f61aac2a584e509ce177c58b467d8eea1e9a32fc5270e7d13b61d184ec833b15c409b819c89db192c20184410f5a1b92269c571150903360a580cc88b7355438340cd819a10fe0a581ab0352053c21f44159aee1bc2209c0c9019e0092202c18102fe01ee03d80710049064e0c9854d03390c76376865f0ddd073e25486590ce9065e1d78e8a830b168416e41258c121ee439e40c187ce100c2b1879b08b61e643cb87930f86108435b8588812b06343044049831206a2004ca7d030a134c3478095024e0cec02481af06a6065c33e856309aa18343f780090aea03041a681f70d2a06cc09281cf0d4214c42768587186e0c7445184bd12f90c766188d3f02fa052c286814f03520b6c60f8de7062e1bc460486530efd073e33e868f0ac6049c26a87b106560cec0d7860d024a057c02f87ef12da34fc0a584fd0a160b6c0e7851f0d92123c300841f087a28e20e7c17d039e379a092c13b027e34fc4b6409594fa002402484d3030a1a3c1a9834d0d2a049437a894b124a24c449d83d5012a2c9467987af120a0b743b6817b0d0a1ddc20a4095872a0e5c49089051a7e143404a4125869a0d4c0c281970cfa134c53e869500120304092869d124e04a673586ec824b1a3c1a9834d06761b0c3f6876b124a24ec3d78d0302960b6a004c04909a606143478353032e19f419d8009075a0ebc0928127035e248c4cc412580120ebc0c284d30d1e0d4c0cb867d00920d3419d892701863a44492833b0d861fb43b583af075a0f341c98125120e050434a831d05de349a092c33b0d861fb44cd80e707560eb41c986e30dbe1504482892102820a440d140098092134c0c28353032e19f41a6833b15b200246f180c38dea252a004c33b069a065c024818506a619f42698ad907760ee449285630d1e241400484d50f521dac3d7400983ee24c40a0812502521a842b1868f098615d43f18a9d0eda1dcc3b5860d0f161fb426883dd009a38dc2e084130bd218243e98405018a030c40a800895b30e4c56c83bb035e25b43478563024e13543d4876b027e350c4bc4ad98d1e049c491856309aa18343f787a90ed6291c09f85311a8624b2491c69f1245134e1a9818500920d342698ad907763a6a56cca7506761bd459a83ad1d351f6e0a084d79baa1f6c73a44d3809203041a9834d128206bc0d9898d11d205f40a581a901a6)))) (q (q (ReplayFast.packedGroup 6 0x3a7a223c1e700490fce05082bc81cf0fcc07389050d4214742b28347027e111c74f878508a216243e0876b1336207c4108979131a14ec6a18393072a139c4b34451893225f2223c3470d42111c28f8e9f0f0a1144298868b1b2e2632228c4bd0a3a113c3f687f513360f2440a849309d614ea223c3470d42111c6cb868b0a621fd41e48450888f3a7c44e40e787e614740d780e7088e205424c8936888f0d0435087c10f8a1dac3de87e30a8624c43cb894081cf14742278f21097a11cc6ee87ed0fea1dac1e4881509261f8c2238931129612bc2a480e6888f147c25e844688e71a2c6cb8e6e888f11cc0cb8928836b06d40e78559088e18446ff4541875e353229dc9791baa2662275c98908e719640da8f17039d114669e88a281cf0e940a086a101ce266c29d88310dc6150432481a31c5a11cc49e43f388a2241422883f30a3a1594227896d069625f424c84070b121f043e2879d13361ef42ba8785131a26644bc85710d3e394c36186c712ce1a2c300860309d625446d6834d1c811e163cb898c8aeb0ed435686f10c9219643fd898888a30fcc28e8565035e24942288571095e24dc24c85890f82266c49885751e52252a2bac9311032206c1da857507aa139c2cf839112420914795891a8a3f0e440c94451926e2504203c51d0aca35421f9c451120a11444b6851f098a0fd42938d970f0a0f7c1f98a570fa212f41a5868b0a3a15943498999080e1a7c4c486c309261f3a3e8c51f1b2e1e141ef83f314ae1a2c1a5851d1146266469e869f0fa1295e79386928a3f147c4c6834b1d3e1a7c4cc451f876a1ab4378898d0cb2147c249898888a33c9425e8117035e114426283f50a4e365c3c2879707be0fcc2ba851d0aca24c4349894b073e1b34203869f0ffe124c49e4575876a1ab43788f2710322c0a203c6a90b6a101a228ca571e46252c036c69f0a3a15942ba8931128239bc0bd839f0d9a3c6c3ff88030c1a11440364f238db639bc7914f2b87363362794c39f1e3517ce093868f0be53c9e35485b50b5238f2792c1af1e413c8e34a894b12620ed43568d291cc20e6c4904f218362223a228c45109a13c7e31f85b888df13ec237426984d219ba44ec1b311393c7635586cd12f13c6e35581af0d9a24c278cc39f11f10f4e1da83d29e2f184433984470c8d381e1d78e069e2b12743ff4dd79c2e375a6a8c68f1aa138be06a8d589bbb1a847174d5189320f9c6a88588889315c47834407880e3774224814c9e27178434944278c06109a788c6a11d46048c0c94f0f9b5a13aa786c5290b15135634784d49e1701cc21e4f09869a3572783c183071e0662782c00b001a037a309c12f026e0092307c60f0c262c5a781c18103313c06124859f1b613bfe1f084c70a1d1a6e65b85290d36162a6f9c4fd1be5325664a8261049e337a189c3130be53ba6133825319b5377e2cf85a70c2d04860a181209b8f13ec6ef4723895a1c8a6cecb5504c22d326a3c1c3037e0cd23e1c2531a8d13e627c8dc68f5702143e18ee88a87145c6ce442190061ddc1b1406d8986159c2a1406b8f561082000c06b000201b277ec81f1042009277cc14700ee05ba6dbc5210ace0f9c3478db68b1704cc2c54ed794a2135c5204e9f8a46049c750453b8af2266c3d9853b0d5538de2b38e9e819f033c038810a961b09ac5864e0d868a38326e4c2011b9124be1a0892e924714744914ad985a22b623cac17b0f2918a62a486289a8314746a047df8a2a1f7a2c6c5150b1938961298e3686370c0c18d4dd18a463742390c5731c490f761ee87209bf7158c76b4dcb8bf2372a3b3c5230ecd1f2e2b98dfa878f05441e341b58b021f2a01ac1b500691cae153872a8dbf051459d43618a4a0d82355c69f0dbd1a9e35586a7162e2c0c3774671898a19c26dbcdb709a111d624a840308e93bde26285710abe18a605186289ddf0f7c2d985a30ae23bba67bc4411c35219e0be856a81830f641c680c110530e441ec47c38b56168c582861681830f7c65b85b30b461a643e18e19160a16ac30b802305c216bc01082490f8e191c4148c0907be32dc2d985a30d3220d467b80c1107120d634788749053168c0098db107be32dc2d98699106a20a40e380c1192d1f0e2d780211dee0934124812307be32dc06087c310e903062d18013049a36c471d887f07be32dc43a8867110609342d785a30d1e1bd44438b051dc221a443987c70c8e21c464a825f01811f1e1ef83e30ae612e423347c38f86158c6f8887e8f87219c1ef88830d1e135430687c31be221fc76b848f1dc621a46b4811910e21f1c43948678a26145c28a88771bde219a77bc5af00423bdc12580130b4620e41c883d904ea0d4c16a4ef79dee0e4441c4ef79df23bdc1ea82a902163bee0b283d89df3004c2d182d506a60f6277bc2751071348668a8d2108ae2eba1c0c38d03060ebc1c04ef58b66168c34c4cb78ae232da2b4c5250ad2138a779c3df0b66168c29285691ddd3bc61dc83d69ddf1a4c2714eed8db2157a775c4b308cd2c6660a8c2905ce3012582c4bd1dc51f2658287c9188e081c58c4ee987be0f84297843a9dcf0de42af4ee586aa33261d883d490d700241ec486597ca0a0c664486390c6124c24c886490c721ac24a8862996f14a465b4ee387be0f84042852f086d3b862568ede973f2e7c12a8b7e9dbf) (q (ReplayFast.packedGroup 6 0x1a3c693869f009a30f404482fb05de0d3c2a18a410fda05041d28b3281131a7c04a869514e201fc02686350a5e1a7c347851702da02240b889bd027605241a48a410a863a8468283a50bbd18d6538868f0d2a113c4048a5d07ce36dc68a82fb1869177e177863487f7013c06f407f812a01341c6869500fe0d3c1e68a7114a2290434783971a5101fe04a8695009a113c538868f1a1a0d241a089bd1482399c52e83e71a5a0fec098807f02d9162e19b832f0d520b8225dc0851b1d0256227804d012a26f465b85290b16177c099851f13fa36240cf81c70c8e325a04ac133196e0d4c0b6808900761a6a026c09509760132485c0411c2920261fd803f03251346313824a897712ec6f884d08f3f19a437544d18ada25044478def1d06145c2b38591126e24f424783e7088202f420184770f3e183434784d0897737c4485833b09763a1c34f8e9f146912ee6f8890b0ada163c27d800909761644404892908e63652494c00901260cec291838507220f34378866b146a24a44f281c70d1e049c18949298c06019c59f490b9be20d2c34a8d0d035a235e34788e891970ec46ca489d807a0b52418c2a91ac1203601e8110901306b445647f58b3e168436c47e982360b82342c25f175507be34286b083db07b40f7805b0ef11f460d6890c87fb10b43f483fc8f6b06b445f47758a4604f40af4745814e092a39fcd870abd1ca631382488e4706f40e082748de71bcc1cf839714851bce52983a514651b8e2758944867315740cc41e983d20ce236ec56d1cfd111e27e84fb066a351c22346c78d021b620cfc59f0e8902560cf8943012918462b68f068c03235c1cf83a5119517a61da880c8a631a8434f89a6882f0d2c1a4890a87bb1ab437840e789ee157a068c6831e2501360cf804c8197145c2908a58812b039c0268993120a025406586a101a10f2622084930c9613bc37140cb8366228c06586a10791032e09f83150e3204dc28e856512f20b441ee80cb07aa16241c98dc287bb0e444af8b9904be099c63881111a01025604a819713321a7c068c3c903060e3438340cb891e126424980d0812b292404a869f01960f26228898c819702544b6851d0aca032c2c487c113361e7434f881f104225e478e86cd1ca60e4c36e89670c920f240898723021612f44c480b919ee25f21e4c363057a043c0f281e9097a096a1b1c04f0192184a065c48f0932124c06540d1903e20844be898901a2116a065c81f104225f44c48113021e01cc065409592da02542398998812b0e444cc895f0d5a0ed41eb8e61069a259c15f895080db189c122404d81ce01b404a804d071a048c0d781830d420d04751870712810136073806d012a3c9418a81af0e3203ac1b183d906aa07dc49883410a3a0504350857b0fc62a7416887730ed61dd46788add07921fb43da8387059e2054363804d0eb2126424985e907b90d8e18a8385072224c449d891b1732094c56c4095928a039c036809503060e341a386a102463a8c39f409589d601b430880e7062a1c640918094822317746d8409581d60d1c29181410d420c542bd83d906aa07dc52887e305a21dcc3b5877519e22b7439487ed070e1ed4167815f1ba214c43ac85bf0bd2105c04a406d86c606bc49280e706c606bc03681230de61a7c1c68d5d06760d347518f210a3a159440d8819121a250409b845b022216243e287bd0d8e18043018937097a149c2058f0a8223123c24c849302211bce1df894a80db06bc3e88f210fea0cec379869f0a3a1594498881b10320e7c366806d1e361ffc09b845b100a126424987bd126e24f4363852700e6180473447f58de611cc4a547d18de611cc4a58f210d3e14742b283cf1262206c40c83930d9a01b43ff8137091e1264249845b022324dc49e80d181a201cc08846f3872224c448d86f3076a1ab473086f1124232e479546f39032206c498851d0aca252c790869f00da0e7c36687ff091e124c089810f127a013c065c0cb0c2515d60658e2086c725140738363071a0d9c073836303060e3453d869f0aea1bcc19d8e9f0e7f1c1c538457594821a7c7848d5d067628a44de8e9f14e215c478382bf13f90e6e0c1870686c70d8c52083b50d5a39845288a4114520ed4356847307361bc41c88cb919b227f21b1c36309d50d962f082d486c70d8c528813d0a46048c0bd83650de60cec39f8a7b0d9a15d4355473f873e29ea379cec114810d960bd83850722290453d89fd07620e7c36686ab10061ddc673836486c729441b1812302f604f42918a7b14520d2c34f8e53100a2024393873302be068c02f80b9018a04442568a6a8aeb201440487270de50d8e1b1839f074e28421b1ca53073628aa073c0e713260d8c073873f0ae91f3e25684888f0b15c46cb8f0e8e7f25141a386a11d3e1e5c53841b58cb206d22baca510a3e15d41c389fc8c230e141c8857582820c542ba8ed714a227f453d8ad9077208c4514457582820c54528839705a215d476b8a7a8aeb1cfc67a436381ce0d8c4c9453b8ae2157a1b1c0e7128a039c1b18a4089d706b447643638a3e0d8c1da86ad077e1bc473089fd14a232e47958a2886c7147c0c98523070a0e344fe8a7b14a20d2c34f86cd02f60e7c3558803100a1ddc3de836306ca1b0c11882f7145230cc1d88c2489cf197406b848888e70ed41ea44518696) (ReplayFast.packedGroup 6 0xfd62f6861f052e0fd214ac1eb1b4a1cb42cc82948c0f0784454860682771a3c1a5813a9e9b361c313874104913d2e1738cfe9b5f02d46d782369e9313241704f47888a20ba6d1cda31cd13d1641a88829e2f265c347898c9b27364c05a4147828e1f9a46bc8d711e1103e2148055081d34763478a249277060c1bd893a99cb0efc7918cb90dd531ce0268a1e98470eb41d982e28f9b1f3435f86bb1a391f3669386bd1a3d01fe61187cd00fd0c1e1838c6285e30bc41724c6598e60bac1808c6498e731cc17a8ce49a97046c69b83a905c11e1e1da86ad0f0e352c3764e7786de0b82591c5c904d639da370c3b707a9027e1dd81451bea06ac59184fb013d108616884211ba913be325844109de1b826a9c48f0b2133be78b809f034d307e0a88d3e80ef051c03b8d52949b25bc52680e295b30e1c56c429f858e1d6437e829e982f091c1d582488b270a942fa81d887f310ac1fc43278a5a164a182c4fd064e0c125fbc64508d10c1602e81f300b6143a177c26f1d910bb61778305182e0c1c1768c1e85df2fdc1778c8705ee3192177c2ef061231ba5fbcbf717f60bc46024c17860a305c17a8c2c860b0c2c18282f319dd24ae4958e8591da1bd4479492b9d0a06c40d9892a9c930054006808a98ff31fc0fc8ca4886b05ac21a80928e8f00b4724806889671d1c3a883f583c2001c11b407389660fd432f83f10f9604bc03986129e870e44542430f876e0c3a7a0c133164d1e5e09987969e7f0c8416d4c2b98560bfc1798cec985730ac1738c209e7b3cf479f8c0705de31c279fc30505da308279ecc89185e0bcc6784f3b9662107468b4ec78d3e3a8a724cec7006900062e0841d000239241f5401f8042007c00a845a9e730ca413c8d8a9e6f051458f409f82ea05c40278037013d339e0de8ce705a93cd601c81d69a0b028412148678d060b723d2c17b02820e5c0d140c79b1e15c4262858302fa2a0c54288671bd2184c1c880c7088a1e94791855e808b011401480ed00d13216642827b106209d2642c03d06520b5413c859f01420aa412546858d0a32121f9c24507e60922675c62f04910b961728c6f19de0be467542e585ca321c1738d0485cb0b941768c7a9c9f160c0be8e4e867b071c19e4f33870e0b440e38c649e6304c40c9475f869e1d7a797c56d1cf93cb600a81f09e0309b41b78f1105c200747804f2b841239da058c09901613ca6025828903c13c9e63b820118812fe65fc82f718f53b060be81a88d0b098412e8684990b32141328ec0990b2dac1318c849e4718bc1224f21898a132434c4f1d8d420d1418f4e7d82fa39f2285c50b03493c6e2e886169e2f05140d546d38da61baa788c00f001a0dbc13682490b5a0b82787c1830e153c2e01485bd08ae3c2620e83ea9dff09bc0884c2985b60b7400b85a903e9308e6118c29060e2fe2318c631048d3a461a08e909c1b148470646298ab618a272fc3b91cbd032e28e80ca9c6f145471b47458c621d1229cc4970a7113b635284ec88b7067422d4e918a2e3a4271ec6ad1c791e4624887909df319d4230866e9ddb12c42354ed784f20ca413a4ec184ce2d8a750c023002604e274fc5d706b53a5e1b4833689ab147426a4e4f898e393a74ac49513e9110e22184888aff1a3c6ee44d58ac613521c7c183071d139622184a508d50cc62bf833087ef0fdc2724e2d818a239a69ccd9107d9128622184a11c591b562dc86d51a713a1e35683b50de1391e22184a51c8d39fe2568e469cd3104c0854e678ab606521e4c565079138762208e1c8d131a2458146a78d4e1bb2729c1e50449392e2ed82d29c67178c1ff4e298f761d1a4d9c04d13653886312827a90031a7c4004e1f807a362a253c4a71c3d295e3508a570fc5387608581130172123c23b4e1583fe3a52709c64504f537fe2018491084537b615b82bb00ae07ca18fc14107420c7a6e9c5db0bb2138a6e8c4bd0879363e0c18d8e9b87020c0894db78c4e0dca6c7c38d101536262b9855b1bda35526b2c3b507ad35762ad81988c6718cc1338b9e9aa3043c08980c9009e00926a3c5211ba534f625c81129a5b04f40a089249a2b23a446e83e711c533de70e84669447288c05e88c699cf168c01244058972101261ec4b9021d10166f48405022530d602b80de98673a0c32c8549895615242a584850ff7142437546d789221fea1e2c1e50d5a0f1419b417f9c0214a40998cb7030205fc1fb80251b4638a221bc4b908d101ce1f885270dae01cc21b4c258a3a3a5a59fccb70d3604cc01d816c871f0e3c0cd4b338bb60fe256ec52f02660fd477c8cb707be2b7252bc76b14ad2b766aa8e0094b31a3c5384a578fda150a226c631089928d624d84411c650f061e08e4a8daf0f8436b4a338306383a508c6ad078a39824d3c6ad0dd524ee6b281768e1b06dc023870c925335243a281810abd1f3e32c87ce8fbf13f477747798b3e190c12582768e9316743a4407f9a0a0c1463d404d809a38ec03f46b18b421ac2354c1f5081a17e424646358ef207ca2efc5ab0b661ac477f43d38b6616bc1f18eec8693089438e822c812b02ec54e408980ca126c30187de80ff025434a807f009a0224538868f06920cec1a78f1114810d2668683d30682290209dc5171c25022603f809514e229ec34f808902463a8c19d83d8811301fc04a869514e2))) (q (ReplayFast.packedGroup 6 0xd1e09f82d1160101260be856b138e027c6c783ad009227b406a83c913e90c4604f8e3b13fa0d1c289831112be051424b89d50dbe276c58f8a031baa20143de857f13fd125e18884279aae257a188ce3b13fa0c444ad4347862222fc71d89fd13a23d044fc4311862227541a3875f13f10d1e18889d5069e38ec4fe834713ca146c04f849713da12641f38d691bf6048c4ff87c502da38643c9805f084e267224bc4cd062227541a7834713ca38ec4fe809f13fe125c0b68123026235042538e94892f13341a38839106e1e72188c9ff062a0d1c4f2831112be38ec4fe8839106e027c24b89f90f2e3d44786817f13b63cc44338b3f072e0b441e68cf4892f0d0404f840714ae27b46c789da868f0d1c091852f010a0f1c4ea8e3b13fa20dc04f8add13f211e64ff84238d1e1a8474843c7869e38aa1a3c0850622257c41b809f02da0cec1a789ff13aa2b740c989f9071a295c4ed4311828a0c4458f8a0286231b7c4ed81450ec6271c1ce8e3b13fa20e441b8d591bae38bc05c89e513ea14cc4ff409f8622027c6f789e486230c4404f856d1d0627d2188c09f1c760d1c188891a868f027c2b68d528623125c0d6806308060d1c29083110f421e4c211809f12860f1c1f389f8878f027c25b89ec8623100c4af809f0ada163c27e8d59017211dc23c84410622027c1e384b713de192c3ee89c6893737fc02f86aa868f027c6f789e30e4a027c1e385390fba271c25b89eb0622280424d834709fa2cec4ec86cd0ada355c74189d309da27ca29cc09f12ba14e44a189f68a73275c45e809f1c7615b471a89191bde3a0c2c88511096e278c4f9848f13d6018c2018a3507ce379225acdf1117d0c46188849793ae22fa188c0eb0f6a152429c865b013e14ac18886b50bd214844e380e5092e06b448d44978c92027c1e3895911ee100c24b80bf00c611e45f087a1096a19a43c9895717c62d1c22b8dfe8a73027c295895f1d0e15042f487b50a921ad4290809f0a561b0405e81ad121e24447b086a10a721e92360c1ad12291ad604f852b0f6a37bc4aa81ad122517a604f8e3b13ae22f404f852b12ba06b448c45498cb215221a3ce35013d0c4618885e91d0e274c4a9809e86230f1c45885e90f6a1b0435a8e870a82027c2958def116a15ec2a4831113f605041a380c5122624443d284030e5e1e3426189168623027c6f786bb0d7e243c4e489cd11660c446af89431396158403589ce8a93027c2a48e8293f727341a3891492a70cfc71d891891633bc44e347b59c76027a2f4c09f1c76196c04f852b13ae196407283c70bd213341eb83b5116a22c42b685910d2a19ac3da86bf0d762fca2f4c09f0bd2245e4a189168bd3027c29585e91eba22f22f4c09f0cb6271c295865901ca1afc1a388b30d5a17a41da8ce50a96254c33589fb05060a3466a49fb97e20a045ee48b3916622d24ebcdf1013d1e9e3d38a3092a7164404f48b592ba254c47b47b58f6a2462035c51507ce1244201806a893f127c45b84991169051e0a3808e813f027c7ab47dd876e0f5a3b2c7650ed91cb604c872c8f9f385c3ee409f93fa027c48d83c707ae0eec7ad409f93ae275441b8839078e027c4af89ff036222fc1eb8ef1075e271c4ed8a9d017203143e789f493af0f1c6b249d18362257a4adc1b1117d22a601688a891770ed41ee86531c791fee1048ca08f230f9c3c846cb864a3ae2364c03702711b161db86c8878f1b2c3628f5f1eb226744fd83c713a2271c4eb895b1e3a1dcc39987fb1175275e7ac83c71ec622ee7af8f568d8b3d7c7ab8f59078e1b147b1895e8d8b27fc0cb89db0d8a1b2c4e346c58d8a3d644ce860313ca0f1c4ea8f1d0ee606c40d78733117e246c3d280b91b991b163658f5f078e3d644ce833b1eae27544e389fd13fe14743508f6312be3c743b587ed0d8a1a2c0d7891b1e1a1a3c4fc47fb8ff61e940cb89d68ff702e405d80c5117627c43e7c6590f9e122c2ac87fa9ec705f41dd8df506a91b2e7af83c71eae27541dc89ff1cbe39841e083d50d96157428689db070a069c3ca895e9ec3243c0a088f69ebf0f1c7ac8e3b06a922ce0d688b28f6b06b445e47259be222f21e3c34f12360f1c3da415f8e4a057a1e3cdf1078d1ed66ab87b512bd3d760d6895c878f0d3c7ab86ad076a1bb42ae89fd12360f1c7ad4f59869a3d7471d8f589ebb3d644a18d949eb327f41a9891b1eb23d6e0d7895e9eb30d4c48d8009106e20e448381b3117d3d5e4ff89fd0dea280a4f4c56d0b21278609386d693bb277424a89e893bb278424989dc9e8f250c004436986d20b72747c2030bd610742e386af9d1e06da019c0330d5d38762b787ac811701440b1808a9c3700ec71c4e05833e191a701c80d0f09266e22988d8900f380c0ca46d78dae38da3d6c0410f591ea6469850e8f3b01bc03c8573097235bc7a38cf68d57100c70e453d8106042a29ac403092e11e2299c6f50a3a12542998e1b0f3a1e8c3e088070b1214d435545338a3a1a7c29e85330ffd11d63458f0d11ad0db60be8583098e393c1b683d28233046432587c10f3a266c70284748daf1ea43ce86d69eab00e40b644ef8aca124c2774f438ae63d0a7a9c57302fa385c0ca4f5182fe2b7434d4f4f873a192c36686e49e1315cc7834d5d8ae63574236432f838606fc19748a98b823c22396c0f70159) (q (ReplayFast.packedGroup 6 0xc460d8887e8393363c2bb41878dba15da08cc18710c2046443f81c910423bcc0c48013004615b46ad41c99042160c0a283110392131c2968530898f046443f41c990420724188c119030e38ec42e41199042160c0c385210dbe046442c852f02fa0c4208cc1870a421b7c2638411028a160c441887307be13b40be8d57196e2c7c060831110b6158c08c44ed89da1482263c521098e13b2290c18710c20eb41de80130b66008c2d185ab1dea0b7c6ca8ea1079e0e2c29045ab8fbe2cea2bbc18710c114c61de85de87870f0c2868d44830f061c44144c7828a1d8a08cc01b0b5607d400985a306a605ac30b82d50f92209c41688250a621bd408c43d3869e3592188c311064f0eec6fa431195ee17a20c3c357030e0c9c1e984c71de612dc0098023062204e40c943118b66168c34880130b5e00841c882490c8e3d146d88c95013e0c42290cdb10a3513be1dc8e60898f21fc1e9c327030e06bc40d4327830e21cc01183d309de0c9c1a780c10a42204a193c4c7102214741ef8cb70f8e2c1442a85770d4205044388875064e21a2277c3d31c76061c4398023017a13bc4408521153a2142290c34f0f0d13be0d8818687a7061c1e988110362131e71d887e87a738ec1ef8cb7030e1f1c58280cb10fe1bd426b8f19133e1ad20c3c82110e61a5c3608d5702fa160c1ab84c7030e13bc1e985711b2a1afa277cd57163e0eec27e83d71dde36520c3c6b91aae05f42c18357098e0f4c2b984ef030e0f52277c52110aa21fc438888707321bd427746c182fa160c1ab84c70ada14ac1e946bf8b66168c348835700460b8c00983911b623a8428d469786ae008c2d98d5705c6160c1ef80130b4632dc6fb814509da0eec06085df00120f340b482d50d2e0bb235ac8151bf621b2355c5270f3117a60a285de8aff334c12a8d228ad312e45fb436186c228dc2b4456b8366206a28dc51b182a0bac17a8bf88a930f7c1f185731dd512d625a8c5304a62d92276c14509d90c1e1728539060e319229cc2e505fa3192299c18f1b8113b6010801b09d9148636688868a37305458c82e905e631ea279c2211e6913b66fb8d59076e038a26bc48f1dc6218a03ec07d022512d612f824f1705129e3138e8c8947128c35b86bb18ee097c5ce44a389461afc63d825f1741128e649825f1779126e3218f1e806716fc20e8032892b04041674493843a0d9223bc61d1c49057e28a815f1c6d0ffe2b68e82879303cc57f412d830e38ec096436d96c2093c5bf412d830e250c09683b702fa15b471a8e8309fa35645268194868f100c1f384411bfe373c23b43438806128c6ff4187830e0edc1d68a12830f061c1a18f4107660edc1dd839304ae28b468e834711f228ba1a3c51d100a1ef46ee8a0c830f0edc0c38343876e28a2096c12d076e37c4514433d88b60022193c40309860f9c3d984f30f1e1e8c24d412d825a0edc0c3c92107760edc51783b7075a061c19383930792284a193c3b70776095e51686f5145d061e1d983b7141904b61db83ad14260cf40a283b3076e0eec1c9812d141e282c41d8d591c5e375c6c080b9140e28142998a08825b0edc51683b7077628bc3668145075a356409683cd06a6095c642851e825b1a841938517072604b40c385630dea1ffa19ec3b7109d0c9e1db8f411449061e0a283b71ab203040c3884b1c2e386428f8256830f14b459b8326825b05146dc83b7067a061c096884b109a286451084911ea6287a096c145076e36e419e848f076604b408980830686125412b8a0686870edc1d9825714090cf60a28e2e830f123c193412d891e05146dc8187075a0edc08780d5025a0cf41a38343109a210c59c849110890d1e1db832710950d0e24781130f9e059c28f433d81aa0edc1938a20825b123c08980791b720cf41a18847142e04b424c8a1d0c8a0d1c2344343891e044c03c8db906861254420812d068f38cc3bc83fe8687123c249849517ee28520c2c18505a90cf6421849510910c360be880a84af0eb41db804904ae0c340e181bd104620f479981bd03860f3419e4257876e0eb41dd80490b46008401185b30b5e004c41f882503aa090c6118257102e0d0c1a383cd06da18cc3e38647032238446134347876e0eb441f80230b66308c7994257804616cc61183b7075a008412180c1079a095a186c315076e2a0c0be83ad07760c340a28f531c2e375c0c38e2f068e009409082dd0b4216a42d686470cca185c33743479e6201e41e6816c861b05f41d683b70726012425386a5096a37845098921134228941c382d1067e0d1c0e381270eca0c3225ac3b7075a284c25386a5062a0edc0be83ad072601246c584b5070a0f3449089a1067e0d1c16881c70eda318c3bb82dd0e320d7c2d085ad1bd20954129864716d512d66c5817d076e012438384b5124226845128387038e049c5fd44b582fa1c1c6c58315076e0eb4024896f0e32090c12bc2d104ad129e1db83bb145d125e1c68d7088f31dbc1688318884f0e641e4c6a507910c460268832809301244ea8427062211e448d40498622246c024895f08f306bc0d684b513f9012602489fd13fe0c4448d813f013e14ac50184d71e5e276a024c311123620e441b809f036605f445f804914061fbc6f089f9024e11e2024c17d0ad6271c188891b013e1a941d1804913b60f266ea88050ede) (ReplayFast.packedGroup 6 0x28407146cf8f1a1c3a330c0290e1909ce2ee827306b5105636786d10cc210522eacd110baa33c23fdc1bf03820ada3f7c6cf0da22c0c20a45d586ba334a18dc3e1018213c418d865909190f161a683c48ba7374c33785d50ba6138a3e7c34d05651eee28e851314e5181e13a8c51013d012e02585eb0512181a3dac9a305a226a23d5ca7d1959075e01e81d68f1f132c7a4475185523412350c0f9016d0fe62ea83f88aaf10b46da455385220b2227fc1d30591133e6cc80fd016d0b5e30d82d689070844350436b855609b41b5443b802a35221b5c36b19710fbe19282af1d6d0ac62fc82b103e90bfe1098eb2838b187c0ba85e70ea21eec3264175850a3a6a0aec2850c3e36ba000c1c51542000427981c51542000401c8553099213142658547159205745628a8b02ea2b3c17f87b5043a2a6c19484cf159611b422b89b104020bdc55b8abd06460b7a17fc2ff038a2a840ba8acf15922afc35e820d1516057456285530a8e1774565846d04ce115c4da81cd13d50bfe0e28aa10f3a00040ba8acf157e00e416a821309060bac55e417589921314755415d898a07145508dab000210b4485879d0aa6151c23582730ff900060e28aa10f3a000455f8a7f02ba175c3d5821f05fe2b3c6d38625113a009c545824d04e62b1454d80f91596115c1f781738f121c7c05b415d838a2a843ce8a7f1592083c545815d049a09cc56585bd02e62b1420e8f0b08ae1c0c3f087d90b2a18220b9c1c51542154c262854712163bb46d5415d959207145508a7f09fe13d43fe8ac5087610740b986dd101a2b3c0ae8a9a82e72b1454585530a8e2b2c23682671d89057653f81c51542000455f87fd158a107410784c5099e00244d64001951605cc0e28aa109ea131427f8001121636ac258843c800329fc07c817315920714550833b02ea2a6c0ae820b158a000422b8acb06061b74567417394fe0714550833b02ea2a6c0ae84f50a0605cc1058557042a2a2c3ce81c51542154c2a38da70c4a09cc562846d1596115c484455786761e7424182e91579120e26484cb0a02140c1708e9705bd0bfe10f81d682eb1314265850309ea00f40ba813885f317ac79442778076392a0fdc5c303f617ac30441c585f22afc0e287b505fd071653f81c5158e041401582070f1e1cdc3ab8557049a0b3a0e2ca7f038a1f3c564866b14fe07143e78ac9159a1fbc0788483152d071653f82070aae071413b87fb0cda2b22241cac914fe120c56647fb8aae09340e28a8b04ee19a40928acc8f9f155c0e287cf04ed1a5e03480070159120e01582070f1e1cdc3ab873503d6155c12682f9157e1f7c2418ab715860abc34b47ef8056081c3c787370eae1cd40f58557049a0be455f87df156e08642fa82c904fa0a440ec8a968fbf0a2c70a47dd84fa0b223e7c4c508221074562846116651e3e2ab824d0f1e34d23dac4c509961b260b286c88aaf012412f8a8a85ff155c2a3819485f3132417c82ff05ce2b0454d8abd0f670e343f447ab8ba63c823cec5570a8e06623c7c5bb0b9a3c8456740e789ea039a3c6c637015d1e1e20d8453114e185446c47798ec61d945aa476d84a22eaa3b2c24d04aa0d6c5a746338c662e7c1298cc08ec71d8c12f826704a6316a3b1c72516d6093c5c4472584aa09845ae470784be099c55646e986023d2a36ec5d91e4114ee262853a8a1332cc698820316850c6e00d802101bd0c1e28a8d8485fb15cc67b42f18a121ba4242407f80fe0bf418d8bfb060230b2172c2f118ca0b92178c2f1060d0bf603f831b05f20bf460246cb86f63b9a361c02901f601a21b6c36d04be094c62746c1944602ec71646bf825a37da286c41d07d90c162868304800300b400046b584da0372035c56700d51ab63568ce48a93097c79540738a9201ca04ec25501391a8615886ca86d30c841b44435844610d234bc2191d9918a62a98628892700e4249469184e236da226c0a7089918c605386308bd33b7c06044f19dc2030222cc62d125108d62b3845880b73a940fa805b04690b4e2b9857105a50ace15984f08b57172469a409d8506027475d437186e2047c6c6457798fa31dc35b8c7a8a630bcc17b8c9a87ef15bc1fb452d8a5a07e41008c8e8a5b32bc1048c448a43034c68244ed98f2099c5b041fd89da07e40fe8f2689db13b410287fa89db31041068c4681b707040a581c91da2090c00d80db087d069e2c1855f0a06069a26bc6270e850b8e6038b4d1806099c04f41c98382003401080a1087d037608a8d8b0b3e003412440818722072417180811a0a070406e80c10d8a00241eb431196a62d5c1758b5082df172473d408187220b8c05082490c4e169c2cf81c90296341406d8ed11ce6070406e80c107ae19bc0408d570d8a3652040c1450c2e14bc040816e85c73b040e4c391025a0edc1d983cd00da091468282431972167c2d6800d003a0b8c1888db103910c46188826104be2de41458bc08623027c61541c983920c4404f8c4b05163262188c26716b60a2c5b641c998920a245ea4187855a3a4a08cc41d0b8234e43ac40cb90fe1bd444340c1818215dc1c6801300463c3c0c940c1830e21fc2bb87971106061c08c80c100121eac0658835069e0cec0e484d706221bd40cb888686231ad43e287bd0d861a8434f819710ad04660c3811906222042263c04d10dd))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc39d87371b321d5c33c80ad05922fbc04b809b04fa1ebc66983f90ae205da44bcb3104ce00a407c83e508ae171c46c80b71e761c7c68f823f0cd60b5c692462b9762348c13380f908aa127c46c827b083618aa435c41910d5223605b8d9b1d6921ae22985c11d152056599819d1c71200622a84531a46386c68b47f388aa115c68c87ab885a345a38ecd2508fe2fba370c5d70c2d18ae6d68d16829f3d1c1ec40bf829e28cc05f8497029d163652c8a76817f053c05f899307aa0ea41ec8ed915d22bac31580090ae23c1c49d8cd3133e1632315c7f3111502fe76c8897017d14ee13789c2817f227c4b282c3129e39344b280bf1a220a34143828f0f5502fe4b2899f19a6227c161894f017e060c1bd8aeb10d603cc083853b17de11ec68c458d943e013451344ef9b9232b221dc4bd021d053e0a786e109dd053e2778d5707aa04b44cf8cd3029e35840c3866f1a4a1c74292414f97de053c6ac42b188760ac20a7c14f05220a2469282b1195914961458cac872b294c52183951455018603088fb00ca23d2030c061102913be27788e50ada38ec6f78df11c6a3a0c29288091a2e163431583d911960f52315c0e517de18ac0d688e9018a0f9c46d458d9bde38d429288091a2e14446f88e3b0b1a25fc44686cd07b20f5419d8f470726024c4008b311e76083c4a6489791c203f45d8488b936626fa3f9c7f3122232b23f9c20103f207fc68f87f3191113be4728897186638ec6f88e3509f613bc0728bef0c5606b4062804d1141031646180c511bd18ae445862b1239225e6198e3b1bde37c471a8943101213ec68b84ef11fa03945f780f311d2225c44d8899123e0a444f0491f92c20f9c4b148e59326239453b40bf92ca261c07280bf113d23ae4c988e5809a2992470c8eb009a238205fc0bf17dd16364c0858d13152236472897491172234026888a91b7013446d491d923a013448f497f930a263c1f3897e933f09fc14182850f552656313874512f71d0412549019e06092a2d8c5b10abd23f647e890107ce23ea4bbc97d07ce2632317c62f0db125ce0e4872892e300dc69e496b83fe312a41bc25f106d257e4128d8b007a05b2274c1cb09d2362a4aece6f1291256e5b582f517291fce2798b308f5734943d58bee810b02146e840d5818203543f9464d8c3e011c2f6829703c30784714864c8e4b0034392431983b60c62392c44519ed1256133849488431b34210470d8b7a3ad229cc2670e4914362e0850c8a070cec29c43058a060c1226bc4570e1909c613884d68a93170c2a441358a5204d2314c54f0c511f1e329864f0cb203042dc429f85120a7a210c399084110163e38404891b1764702413b824e04ea1b0c7fd06c1105625c8da087ef11041fb433587c20f8c246431d882a0c720f3c15303ce0cd24acc66d0225124606084ad11610fde2488dd8826b04d41fb4515854e1992274c7fd09d10d1e28a8491068d255e060841292ab00540fa48e592e20f9c4b948c58cb2353a450c8c5114230cc07288e5018a2fba2c6c3e712f5100e20184910b191b4602786d092a709c4036431b87c60c6a49ac1f91901139e25684e68fdf00241e846a78fde1a9a494cd8d1a4d15a61ce8dfc861315a43128e1285f70bec1848e42891b1234060491b889a1b2a285c0391e71122e01c83288913035425684890916156c285425d9236097412f8bae9237321c1318b6e8dd3246c48c82610dd1246e17382eb19f91cfe39f8ced18e20c04681491996be099c636491786a6386239fc73f18fa0bd46864915967a2cd2489c90f06d9244675b8eb10215243e17382eb10852426426825304aa23e65e182f717292156426885485f30a2420082f891ef011c2f58934809716fc35b804a917f33441488bda8fe70f8c3f948bd963a334445ac7df193922ce57a8bad0fbe2dd2128c25119a6098c5c6425184a609445d848b187c20f8c24280c091031bcc4b5897707322652439c21d07b1121e2428e730cba18c4243486f8142043a183c567060d19ce33985ef0ced12664ee89f113ce12644ef47f387c21fcc060486d90da09741318b7090db2ec412f8c8890cf19740608ed490c7218c10081ff15f1218e577820f16ed1db6431886704a61db2433c863199e098c5c4486384ca099c12a8b8090c30a2464e485d9b16216e01c810a8fe712b4243443f8072044219bcc6304c233a206cc0d9087d05260a487f303ca162c19b811b1b8d06961218d05014a069242cc859181a330c17b8cb490b3216460882e91979216618182eb1815215e175885090ab303c1338b4e90a32e2c1338cde909f09545e1484d84a609545aa484b86b616843f44761848a090c2cf876090930444319484790663c446d847a78f4e138a422c24f04be2e32421cb6f04a6317a41fc83f1512098456a82e715bd20fe767883f1083099c557483f85ce09ac56a483d8be2185a41dc2eb154920e65b8825318c120de1338c78906b2a3c12f8aaa9067167c2d08df9049120b666282531745209e10a8da6904b00e46c5482385ba0b6c2d6801d049120865d9826116c9205e64b826104be2f1240ac0631299204e01e87e90b420b5219cc54b06711ffe03c816c8dcf1564373848c80eb0d4c03a816c8f1b04b46fa473f85ce0bac64d470f86e61cfa23fc2ad009e11fc08486d08e1b171c01883ea8da3) (q (ReplayFast.packedGroup 6 0x2ec464480ad049a09646c18cd2815b001c68b80431bce347c2e18bb1005e00fc2168d1901fe09dc2b8803b0bb60f7c2088aeb020208242a481250e761cf439b8d251b321ee43ab86210cf202b40fd860905922fbc04b809b195a179413e804f0c52334c0df8d491aaa1b52021c0071a2e03fc05f80411dfe09445d8803f01fe001c68b85db017e010477f8cd301362cc416b80f905a606f401483df082205bc68c842b1a3e02b438d87110d3601a42df80431a4e18f46cf416f81fe2cc405f80071a2e010448582d7176203e401f85270bb60b4c0de802907be1044247816f03b21d6c3ec8d1f087a0714205871b0c16367c388863d0d861f3419480471a0e084465642d783ee0ca20eccb31176203e40038d17017e010401480ff007e10440b7875b038a1c6c38886c3008e0ca410a8cac838b02b404b809b0592334c13e853a817f2ec45988029000e345c07f85db007e1044644886d01f2081c05f8c891a6a1734693863d1e7a1a0c6b5819b0ae21a620b7c0291b321c4c24f80ac81ff001c68b803f01fe10b46f3867681ff348c0038d1707be00fc2088bb1166200a407f81bd0082178c48582d301f2099c0b78bef038a34642158d1f041e16f447b8cad00ae367c30980a104f21ff20e2cb31176200fc0038d171a4603fc133816f17de03e42f1804105a6242c0de802907be104422a80b70e361c4416a87fd03ee09e436180a10086184c6cf41b9849a1ff20b7c0071a2e178c0208bb1005200fc208872d0e361c4402281f705a903fe59880290822322413580f9040e05bc05fc73b1b321c4c34b4007807e2ec400380ff007205cc6918413007e001c20880ff176205cc69181d90866347c2e0848f00620f6c05f837d19a606e404d82d70aca19a469282850c3e179c0ba81c50e9a06346c88d7b1d3218141f686a3041a1a34612437d8bba189c14dc26f0c8d07665d88d190202076412682511d92347c33a886b1ce602645f741d988a60404018837d016e165c2e087171a3e369417781d919a505ce20887f30b8e135c13381730e060df416b80ef0fc2346404d8bef0536334a07fc007176200fc2088c890b9e03fc691886d06fa34642198d1f0a92082439e87b90c290df6018810108a638fc05b42d78062364c1f540ff991200c420887f309ae09ac38187890fc21c7c05b80b5013602646698bef053603fc68c429b886611fc68f870d1a49001e1f2803f08222ec459880f9053605cc691800704a2225c16b8438800f2ec401f8411166203e40b98d23053600c41be84991a3e083c2e0869b0e3619e40568bef000e026c0348cd30e2a09bc73987b91d32349234dc20f031a185674c85258cd2349224ccbb1007e1044598829b06fa03e40b9866d1a450df62088b3101f205cc691803107ca346421c8453016e1c6c38b8d911b4a0fac2cb81d919a60b5e30a8de283b3026c7128237195a09f414185f5042a07645f741738062099c22b817309ad0a6e5d880f9006232244368207006a1d1c39d80071d5905de01e8192807f2ec401f81771a2e36b46da803b1bce3224436869b1a3e00bc2a4873b1b3219e416b8bef1a3204247044177807e2ec40bb837d00720a6c209c24d02210a6e01c84131a3219b43348d1f1a4a126438b8d991b4a1d6c07e829b17de013c29286558212023a292c1f704261494164429b8bba0a6c1488cd3059209bc0fb81d48933179c01c80310cf22fbc0278109011e07dc1098cad051603f405687050591104e018880105ae1c6c38b8d911b4a104c68f85c108320faa209c66705de34941fcccd3013605d21bec177176200c401f80bf0b0a2ba45758c8910da173c17f873b0e7a1cdc6cc87b90eae19e416b8bef1a32042433686690982347c692847b04123a6407e80b7059239e41f3827d051e334c4748d611a2215c436542ff991200d42a481f703f2347c65685d10bea185a16bc101100202da0bbcbb1006200fc69182670b8e115c0bb8d1907f20df469185c704ce00c405f85850982104c5f780ef0cf21c7c11f82d71a4a19ac32a865d1a3e0bfc27744138072013c3d78221011d0fe65d88d2308ae171c133803104f60fe41bec0eb016e0df438f43f99a46115c13380fd116d05de5d88d2308ae171c1338031007e02fc2c28101111a02dc692871b0e72364426b84191a3e17bc2798bb11a46099c644827b006a12640fb81f90cba3acc656403f8fba345c40a8b310fba345c6d68c89040e21b41ef83f9176200a407c8ae915d6348c13d816f0e76366433c80ad17de025c04d8cd3032620240e0803f0ae204bc20981768fbb1f7468c8b3117621fe469188978cda19a468f862b1a4914de5d8802901f2322443682070b9e14dc05b47f99a3200a407c82670b8e115c05b871b0e3e364411f88a905ae347c3358d248fbb36a41fc449f800e1b0a1fccbb1166203e405f8ae915d60fe424f8d190cda19a468f8d25041e39e4669862b1a2e36b459985db191221b42b887f90a9237ac0cd873703061d5c3ee89948c57083c07c8e7919a6189c014841d0b823a6447b87d50fb232b439b87130a9201146448bef04de3a3224fcbb101f218ac68b8dad1666176c71c8c8910da15c43fc800f093e0e3c617830b12523cf2315c41b13350fe65d88b31005203e405f858515d22bac69182670c56346426088971a2e36b4644827b040e) (ReplayFast.packedGroup 6 0x2fc059814f00563acc1448b4902022f9a0aec2c917b609fc5ec414f8cd603c412b81870142125c1fd8258819f001c0de816f02ba19dc0a784ad07b20f540608009069a116c2b88907019e0f2c2578f0706b634ec159c59d0cc9053e001816f000e0b1c0a782b5056602fa15ac2b507a90a26077828916e90b1e001816f058e001a164c28310c10b1e0ae8677029e02fc13b82b390e6026a148caff05062c7213bcdbd092e061c07842599656040457a4257820a03e45d3423f8bde1b8211bc2ab07a908ce4958902805700ac59580f515fd086e5728abb1532012c57342138c5a17e428a41e18bda0782106c5010aaa1baa102c6170fae02fa0fdc6f5133101a6014806883b32eb41458b7483af08441ec416f82de19ba0c5c5ff1c8900be050802e82eb022c1ec416f800e05bc0b9c1d7032505be003815d843e0f62092c89d0325001657a8101000903c613c876d013d02fe74288f0816f38ec6f78092816b083c0ff8ca88167095c51440ad963a2cbc58a827f058e1d643aa86fd1b4a0fd204ecbcb17da0bdc5ef409b82060f2204cc8bf050a0a0c5f54007800e000a022c2a307a901060208b0b041e320a020c209040e2cb201fc21707b100be1528c34805704140788be6800f1a1413d809e800700ac00180411a3200bc02280390bba00fc68f8007049a07540fb8213195a2ec412881011ce60be45f740078082346401f8d1f008a00bc001802b000e113c5d881010132334c05f809b01661c5c6cc8da50eb608cc16481f7040208346568d0700a63b0c24183230ba902662ee803904de39cc0ea8bef042613ba022c86d191200fc68f80411a32001c227809c807f00bc3338002805f000c015802f049a10fc436402f808234646928007089e00bc6698bb10202026c01f8174805f00bc001802b00723bfa01fc16f0e9d00be0208d19000e113c64480ad191200bc6928bef0522010468c80f5000e113c5d88099016636643ad82ca805f010468c8d25000e113c01f8cad03f20a2c5d8802f020213fc05b403f9a4a00ac003844f007e334c5d8802f008901060158041000600e420980030a4a000c02085dd005600e40038bb108c2345c018846308ba113c5748aeb008a334c313826f03aa07dc109821d195a0f4414586cb04921d4404b8bef01de39b2022c09b02b90106001800710da32245d884611a2e00c422780451a3e01042a440458006001c4368bb108c2345c018802b089e10cc17f8041899e1cea01fc21b0b25000e0158007089e348c01f81bd007202d468f85bd024a34645d8846904ce04041ef80031a4a010465682010bd637240228bef19a6013c0c3818b1015000e2de870d111a1f84001816f9b3202ca020cd2304260acc2fc8bef1d660a9c669857f0081049669180b51a3e16f401f802b000e113c5d88267024a05bc6928173195a08042f5804519a611fc5f781c581de37220b9c03900a6084c25c808e82df348c003802b007e02d45d8812504ce347c227870d0fc208fc6cc875d02de32b4100828b058d05be01c8007089e014c1098043011e2fbc07580990165049601581730f5503fe1268d8a816b00fc279802a8087013c32a403f9a46001c2278c8904c200fc68c8043015b347c04ecbb1020200bc3f58548808b187413f8e630965010e691803f1a32322413085c90056001c2278bb104f611a4080802f085e02dc446856f0e361c7c692846b0e7208fc2228b230c7207e430e8cad1caa334a020c61d1aea027201fcd2319120984003844f176209ec017803f195a010468f82090a922c3439d861b0c3a36646928cd3016a025c72a403f805e09842e4802b000e113c0fc85ab0e6a1cec39e8da51b3208fc23b803e808300ac2198c8904c2014c75f821b133a0814683832300763cf201fc6791d6a1c74669403b82ca096a015c007089e2cc401d803f049a010468c810517620944313802b1a3e083c20f804317de39cc7468d25195a0a2c330404380520264367804480572cc4015803b007e09340208d19104e32b402181ff020a1f7c1458400808314940038bb108c2345c3158040807f00ec5988007089e02b468c8105176200a405b8d990eb600fc01d800700562cc40568bb10052113c68c8105016e1c6c37e87171b4a199c5d88b311a4a1f7c65683f91a4a2cc468c810504de129c5f7810d088611c445c40ad800e113c2308d17176200b407c80b70e36364445480418cda347a01dc02b1662001c2278d23176200a413380f9016e1c6c38f8d99031a1bf411f875b0076346423485950082347c2de820f1d5101065d882670052001c22780f9016e1c7c11f871b0dfa36643ad803b1a32010465681ff0929010610a86248077113c133803b1a4a03e4335803f9a3e083c167403b9d6a1f7c38685c70b8a32b468f8d171a4e0854020836480572cc4003844f191200ac103803f176221b429b80f91a2e02dc232845f0e36366439c875b0a92347c01d80438cce349201dc0f91cf2334c5748aeb00760b245f7827d051e35843658d10807f2cc464482070056001c2278d2304c216ac39d8d990d422ec201dc0f10aa5001e5d8803f0822001c68b80ff008610b401d8de71a32347c0568eff19a6026c08082d704a236cc69280bf05921d643aa818d1b4a08dc2cb85990c1102fe141827f17de32b410982b2815b001c68b80ff0bb6))) (q (ReplayFast.packedGroup 6 0x3bfa070c627038235dc49386d3106102964e183c10e51022e07a8ba68097012c12e4071800e010c0458071014a19d425c837c814b022c33a8043000e01c413785dd0c4e191c252846304de177477f835b001600344e18729014a03840c4819a814b0af41bc819a80e3022c00380430c4e01c43228675097212c40f08229044e0d4c159808d802a0232038c08b008607040f08229044e0294248807106790296052824d01f1076600782da81f302fc02183d501fa03e40ec82a90165029605281e080972dd40258b48814b022c02180070c4e191c2ec85a1044e0d4c1a683d5182e003400e80a505be1c2c17641e1811607560f787be839f0be45a440ad88f61132045c043011602b400382ef04de189c3368055017e39740508c1707a2087c6f140ad800e010c04586270ba20a6a045c08b044602b20c5c0bf016b04040778be6815b001c336808b016a19146f387bf015a0ac463f84530b0e299207ccbad16ea02b414f8b48816b022c11180070cda010c05a886f01f104261d483b1048903e631382b2816b001c05a808b008615cc54280f91df6064a07cc6271c92024c60b89c30942224415e40b5800e17446c18042815b2dd40fc8b628117001c3368055022602fa02ac0550202095c595405584ae2bd2023c1ff0115010e00386070bba010c1ec821d0249010e30381bd0212001c2ee804309221b6c02a8675097202b40fb822b0012042c023863f0316016422d40ad8652181a045c0b516290156003866d0226010e0038607021202b404588730cea00e42ee81bd03aa191431f805500860bfc0e780c080ab0cd43538d7703161bac2148054811700e410685810bba06f433682211d9222c431f8d770dd62c5c04583d8815b042416a86db03c2086c192820501f22c7412980ac840b042416a80070c0e078410d82050cea231c1348213013e0eec18d82fe843707fc19c8cab193a0a14463420582ba026c46341e182120b5400386070bba06f433688b1000a1a9c14e88c70776057407281b505ae156410241098c0e086c07582b905a619d4084832903ee078413482cf015a1d6437e828b1956334468d827f036d0ca600385dd02490b4e10d80070c0e17744ac822102490a2e73c88b484d30a2c16687590dfa22cc12988bc8437181c1948873065202fc16980b304d203e410d43298c0e0ca43df80bf0a160ce60ff8ddb01f22c52194c0070c0e19b405f84f30009011e192809f0c8e0a2c1298619008d0a760fb86db0bba06f4110829d0c3218fc04f828b064a094c023cc9d19a2011c58e4325975a2dd45c0864d15e90bfe2ee81bd0c8a18fc6bb818b0dd611f458b840909810bc66bb83390dd50a2e1348253051507860f08b7485af1214178840d1c890a2e64e828b19a10ae60ae82b90165062e6bb818a85ab0ee415b429d9aee0a72169c2b7076e0f641a98232856324d465342a3864a0f520b1c05302c60d3c0b5863485270a8c15842898cfe3c4a11fc293047d07b615d81ec83a30a242a08e8703a10a261538288859700b40148ba4859308641ec42c78b260cd42fa81bf162e1a9c4d382a31d950ad62fc8f2d1ca9088e11183d88567305c1ea429d8c1e1baa0f0c1d908022bd43ef8bac808f011c0f0405180a21f9a045c435011617c20ffc20103fe2cb2034c04700d10a6608a8d8b0b3e3a2214bc54b1c150a4e2fd895504850a262fc8dcb03e200541df8d4884ef09dc144421b963a086c5974289883e2ca213bc41908362cb2134cbad16ea0a5c5c0423f8dd61b4c791408f9a9a3c8c37740558982023c02a86e684370a5c58a42138436084c655829319a1086e6638d0f052e328a0f6c20d0b020f7437884fb03d9084e14e82991939051e0a380928413113448d897a800b095c00241ef83de07e41008c8283df310c1048ca8839b0ebc0c34175849a09120b9c7fd1ab905be365845881e3344c5f28dc9194903162c187a8813b234c6ac400782de000c003809d01e2193c32d857307aa0ebc480409d800e05bc00180c50139033e16080be818b08dc078409d8ae6139407882130c5a12dc33280b30ce612e40ba80bf051203f45a4400782de000c04e865b000e0f640cb80f10326061c6a4810b003e05944b7400782de027432d80070006033c07882c702e6175c2f185e10cee09a4355817507b2196432d84730d72064c6ca81650136235c6908bed018a22620bacdbd092e061a0b9c65b0cb2030432781bd1aee381c6a4800d05a9033e327865b01e2033c2d081cd048e1ab4122801d05be0e02067c6590182194c327865b037a35dc71e80cf1c0e15c46a4801d0d2a0b6c34440cf8cb20304329865b0b021f1c58b86a70992033a0a7c6ad0e55033e48d8458813b001c0b78003019e02741ea81730cee12b407881250c5a0aac159409d819e001c0b78003029e197432b8277047e19dc15a8039016e05d420780bf098210c40b7800307b20f542498483076207bc757821b013a143c358889c83df03cc5f4820117b102760018eaf043603cc28781ef01390ad615a8e3b1dca0f6215ac259000508fe13b816f0006001c067866b047e37bc05f84f3005509de001816f000e033c15a814f829e19dc13b80f1058e02fc05982c3013600e40ba83d91ab2064c0b28888858f15f42b68e3509ea1e2c0cc855d08b1096604d80be829f17bc335823f1bde) (q (ReplayFast.packedGroup 6 0x11043cd8127069608d41358312800f250c00c8e3b096e299c4a48a730ada37bc1c885190b22297c02480630156001c2558a6c803338ec0238a75016a011c4a5856d1bde0d2c093802b14c21ec4031801906561dd44cc404781d612dc06c8047128215b46f783911d06296c04f8063003206b404c404781b202d428b856d1bde0e442c8809f091e02ac02381ad126e39bc74183e70f3624f2023c047011a2412023c0b50722027c0558def0ada145c00c897d1d06018c0038988803303ac6ab8019008d036606f8e3509fa0e44075804901b23a0206fc0b50b0a013405a869f1c6a0e4427e804901b2114448240d99a7e0b0409640b5816a12dc0d68938816b12dc4c1808d81d6355c04680479b2a011c01f40b18a5624dc482893d1292012449880bd153a249474386490a6a1e843c98dbf058224341e28920814b37a4052855b00160bf2046c56d011902966f4855b1b12004417e4099914626344be89831312145c0558006811b37bc00c407190920db200cc17d0032006c403401982fa201c046800b0032013c04e405b84be2f0a023c34b008d0156482804d1271011e1a08924808b040c07980fd15d9010e033815e807f03f40818af2806b06b44a84031835a2522017c14b01b100ae29185f2800f159c3c8400380060016002802b000e0f641f783d4800f001401f8035008600c4002802b000e181c6b08d71005d00d6021803100560014003860700ae129c6b080a110fa03a4256803504320d3453e8674806b39641a44031800a00ac15783d4805700140158045006a3acc2fc8eb100623a1c05987bf058602fa01ac02b007e0012015c09b006201140158259006a001446381d1013101062ce8054805700d40228031000a06fc00385f91d7207c400d8667008e19a401588ad0082177445d4047817e19a40154035808a00c400281bf000e026c01a8335017e231c74385410b02026403887450c4e08fc12586750c8619141378015003a1a9c6bb822d0d5207d41dd8353001213042fe81550ce100d604d80450062001400380bf118e011c04f814f0069011e32c80c10cce17e4310809b03ee06fc126864309361a9c6bb88bb09920ebc02d82931852011c14886890d2a133426c88650596046416740718bea08540fa8607002a1342022c00500e202940224071814a01c40188005037e001c04d80bf115a196c1dc8041066a1774353404581c20112052c005007e001401881bf04b2196c72f83b9066a1bc4493854b0fde021e27d85d280e3001c33380710ba200142fa80310c2e029404380be814b0b1c1dc81ec80e30b2400240558b4e191a018c005006201541ec82a31221015602a8031000a001c592804480ab00c4002800700aa0116022860680ab09bc303885b1e7100c61ec80310009012e016850c808f2fa41418ccc8087075c002403583ae3142018c2170215001601880050086196432d804700aa181c36880070086015430380050cb6188401a8367048900d602180070cce01540f786070cd201c406f81c1000a17a432986590cb61604310824d0c8619140258b171aee1a9c1048607038217a4353822700e207bc32d8e07001200d46a484dd003a3cfc3444055800e010c00286590062196c0de86690bd2177435380b5000e010c3348071014a0012023c007008619a43338055008e02c411480df806222b2058c0070086001401880b1037a19a42f485dd0d4e196c32c80b587760392058c0050086001c3348055014b00c432d80b1118e02940ae40b184de05744634031816a001402186590cb602c4027803101be181a018c0b500620386245800681bf061c05083c301d102d600380430cd2044a018c005000e010c33480308163001c021808b8cd2043a043c0710866026a025cabb15322a440e28ae4806300c430383d5039a043a013c11d05b500160138007008619a4025800500630f6410e8112800b001c0218005004e00c43228667045209d411382ad030e028400483d51d4e0de41bd8ef68097001c02180270cd202fc02a88730062001c0218669000a02fc02a804f04ea0ab40c380a1011500c601381f7000e0014322824d008619a43338071017e012c08680871c3600d413782cf01e21d643aa8757031a18dc0188be917b22f9c2f585c108321822018c0310162114c6658295194d00d616780f10eb21ce401a8c4319060be45e94071816a01c2045c49701bd009e00380050c86010c33387bf024a07ba002c007000a10fc013404b96ea073c5d44027813e001c021866918a239cc0878027000e010c333822700120d4c04f8c511ce600143348621009615bc0458631048e119c1f8808c8117010c04f823718a1012e04f86470bb2062c0254027800e010c33381d4800b027c00380430cd2199c310808b0bba0014323844f01c208ac05f80091cba36c43fe84cd0ade1eb4739802708ce1d24240866504fa03e40c482771996094c5d34189999a094c5d440f9808e0b343ac86fd1b220fa45948ca5036e344a070c0070086188404585dd0c8e19a43338005008e34f4456408b8086001c3338229008e1efa025c1ef00962e42038c08b1691010e02180070c4e01c42a080f904de190c0c480e11ac2030445883b90cc619b427d81ef10563bbc3f74189800e010c31380710a8203e432181c1066a0bc207cc3f307720912052c0a5001a) (ReplayFast.packedGroup 6 0x2340b2815e808f00c4046804700c20d341a98f47011225e404ac905132625b40c481d881133c943714061915a25440d889bd1c761f42023c04706a63d1c5278f4706a61b8c1a98f24808f00c41c888ad12a206c44de8e3b08e60d52021c39107aa0ee42c080090ae2131440586450ab6157413d8d5d04f205bc10f8ef880630e4419d81f7006237c428f812300c211cc04483090086265c4c98999131a260c34f81891d45010e19d80311be2147c09181f7008e01841c8847301120c2404a808d027a06bc5388a6500860f5452e8c85087502564a48945018624e44a08ec7129502261c8879d0a3e02342b8819d003e066476b85510aba054c0ee8cc91329018601881f706aa011e1c8851f03ee02340b2815f07a900c6023899711e200c471d81b114ed011e04a81f7008e228c4cc85790d3e026c0c489930ada3a0c6f78e3b096e163c4a1898912fa018448289830a2226340448977098605641a1409b8d3e228c0fb8391013624140f0898308a226340aa89431325026e34f808d12f21b341c8834f03da07844b6851d13060e6402ac5651e29011e04a808d0136015405b81ad0176030c4a2856d1d0637bc25b8943127a24dc49c8941017a011a05dc34f1c7606c452080f3153902de4968e3b035a24c202ac09b03ee0e4405b834f03c2015205bc09b03ee07ba02ac1b1035a015204dc57b012a07dc1c888f30d3e026c05f856d1d0637bc71d84b70b1e02dc4a188e711ba223c47185111a2a2024033813d15020d0a04dc08d11aa07dc1c887db119e0d3c0f0888f11c606bc02640958722023419d847307aa0e4c1dc8095132e29544788a45145a076c05d87a508f21cba04ac39107aa0ee40f480e507220f541dc831b08e61b6c0fb808d049a055c04d81b503620d5471d8a29012a29020dac3890ef606c43be86f682af055c467880f11aa1dcc3b587330fda1e943608c33036a23b446e81af1c1a11d444740e587220f541dc81e901ca23c41618a2c83d3228c161896681cb02341c8847307aa0ee407281f703d207be0d8835503db0e4471d81e111d507a60ab88cf0ee61dac39987ed0f4a351c05c86c1118a2372072c8d50586284a04dc0050ada3a0c05b80e5013507863228e211ab90766213899883af28ec525842714d107564a889bd035e24320a9c12f069a18941b2889d19ce204c3cc859f02a613ec12583b103d106de0ea8155036d0756732888e83a324c440d81c5953a01ec6dd418b8362235a0c2c1b112f105860ec818482af231c4678f1d11e105060a0820712d50236308808c82832c4c0fc8b1a811b055c0c5838b02c221e41d483af1e0e15cc046818b0716064c0a081698f7e05a20a0c99314f60714091833b06aa1e5c5208a6514ee29c40a087e514b2145c3fb41c5944e02cc63941b789d6264a0b4c88b129d02361c5818b011a058611d83ab07060e3c76b803d04e9023604681579aae1b7c0b0408d83060e2c19d808d02ae265c1df899903121a7c405851f1e0e260c09185711d4626320abc1af011a0d3c19d89491e1224e41df894b01861a7c28f8f07024615c47518940811b02340ab816183160d520aac1af1491023619d808d124a1e5c5228a3f1ce206dc52389230246147a046c33b032e071428f8f07024615c40468999131a3c5c4918996811b050478385470a8a0e2c391851f03160cec04687bf018602cc79884bb02c205940b4812b0742076c76b81130216177c117823d091e12b405c802502aa0164287869d063e1dcc3b887330e121d4c0d182a10a7e192c6ec8a60811b3c1c2b8851f0246062c04689bf084626ea046c18b06aa3c1c2b887bb0ac2151c2a2838b0e46147c0c5833b1e6212ec0b0816502d23b5c089810b0bbe08f4247882f0b1201643e087c50a1e1dac3de869d063e023451641c5832e07440c481d1032e07120e8c19706760744451890513321e5c35289971e12263478b89830ac6127461241d18316075419d83550f2e1eec0e881b111e2235c49f8d7f1e3907560d888ac83a306c446341cf835e06220e6c8c1074e22520e2c1b1017d06de1c58366833715c473e418b889200220aac15514dd06260fd8996830f1b5c4e2840282c724b452a402f876e00ba0afcc850215053e0a788f282bb291c37a8a4482ab1bd453640c3818625220a7c8c711e215a446a414986a6058a078c26701e104961fe8556810b14bc042411d854e0ad208cc50706090436003819281f703ec3c34103840623da07cc351029103c63b2853881d3080c33040e19af2210a06fcc510e521a1206cc345063102d61ce86cd0dca3d3c324848914d502c60a28cee80fb12f403e8d50813f093404c806d102d02664228838811f097c5a7407d897a01f2046c9a11a8e286a043ca39147a0fdc51d40818cb60ee43fd865b1cbe0ee4730831d0a96021a031c25319c100662fb8080800f0e440248007186637c44f4848f128637bc71d84b7070a018c46b801911e1018e0038c331c6a13f41c8838d1bde38ec0588007186637c429589431bde38ec25b81ad120a228c4be899700c60262032ccb9011d011e0328346805719a465c8762800f37c400388f1000e12dc1c28e3b0ada37bc1c885911286123c015809f1be2235c741801991d21d9c471888f1a2a237400c88e68057250c71d8007096e37c447488f30d3e238c228888e8033)))) (q (q (ReplayFast.packedGroup 6 0x299a042c1f7003e021406e80ca810b12fc00f804907aa03040a183b90109050e002838702c5030600f886d0091021602e806d18a1017600f81fa802f050c0fb89110022005c0b6810b026204ac0234017802607dc00f814300ba005c042895f0022012403c8ebd1ea216a43a480c105ba057a00bc01303ee004455c8ecb0016005400b8da28287004c00f81f712be07f40a1852f1bbe14a4008804904261d8c2e880a50c8d084e0fb895f03fa14bc6ef85290d2a208c12480a10216059c28d4143803e07dc4af81fd153e004402484bb0426050c25c866d167e1d8c34a882302bd050e0098ddf003e01240878113019201e46d182490996050c3b185d11079084e00f81f712be00446ef8245041a174430b87491e1a0302106c01f0ec60122104c4bf003e01241d483b1013e0ec41da801f0092081e15f80b2840b010433741ff8b5a168400f864683f71a1402441f983ea2aa457082f515a107d60fa883b156107d6173830115ad07861298a8883bb21640f081dc83e3001c2c641ef83da2d7c5b782eb16c107b60f68ba105ea2e3a0f6c2e706022e5a0f4cab504be2a4a0f2c91506da0b9c17481cc83c30c0c17b876883bb094c18841db8f1e16c20ecc1d919860b9c65e41d986020bd465a41d58106370c336822c83a32a3412f8aa2839b2fd41298b4c81e309540e482e901e107261338b7c838b056c12a826715e103a666d8cd7193e2c8466e80e9171106fe0df863282df18cc0da82e902dd053e0a781c519d20bdc68441c5829e0c0c1748cfe837f06d41758bc304a6337a0dacb9504a632ea031c01f0092037403140e981fa107414380e880c7018c5e2416f909a303a0a7cc39183a0bac61341259916097c4104019871a007c0be8ec11aae07240a78191003103e600f8823036a20cc07c8dc50237007c4118d570092071c4198d87000e016c180830b029a1fa40c78191023616b434380e70266138c12488890142042c092810e829b097c6ce411b803e208c6c3878f00921fa40c781910b5a1a1c2af824912de0d3c7678a8e81f3004c00f801100920d340f28e411ca611bc6f3816f065a046c01b80f90f32162c4b7814c82df3b6c6b6805b06020c2c0df826b16a5016e0b7826b00b506fe180830b184d06d600f83b106ed069e2a285510329067629988411511047e00f88331046012408f811b05b22c3c34c8cfd0606066600f82e283171c1c543417984be05bc130895a82df09845e1415f8dd20cdc41b8ba105ea2d820accc6b19220bac63a411184e63d540884157922624520aac26716e5054e7748b84829f361c3a88ceb034d04ee2988cfb180d004600f80490b6a07040de85a5038604ec008891502a60bd43498d78802304ec0a783cd037a053c00f8049038200440e1838d122a01c4168834110bd054e0e081bd037e070c25a8915062e30fc1298b5a8277053c09d83cd003e01242da81c1037a00442d281c30d26245448780708277214c0a78007065e0d3c6ab813b10f5053e0e081bd003e3144024413b903206bc40f41178026070472d410181420db2065cb2501e90306009801f014a0102011c22b1d3e0892010c013122e020c09581311cd1006e6ea88030eee0e6400f8049070e0b4400d835f02f208c43c6401b870e1082009c013019604047798117029e04ea009c1011dde0f7c65b881b09fa030400980230042006c0d988111c5e06bc77e411782023bbc27e85710b5e16cc0cd8b1f0db2393a065c883022e040406083df07c60f84065887f1cfe204465b856a820303041ff8100822f0ffc060410190fe045c43a8883003e03042d785a3029e191c43881010952101c4344101803e03041f183e1090e04020a7c0c107be0f8c252857308cd045e00f85b30b46004c2d780230b6e008400d887f1106032c37a81170f8e191c2a08ed1020104ee43b84c71039045e06083e11c8e221a080c01f0092004c2d18db10ec503d63b6827900910396023810a81b306747a840d782fa0c3c06086c481ab1a7c28986cd02f60e7c78c8803100a1ddc30687bd09aa150c17d8e50814b15cc25c8d3d0e4a01bc41780a4817b001c70740bb8ada001c54240b7877a0b8204dc09b01de03d45cd409b97c204045a34095808e0aea046c7fd0f4d022634789be810f251453d8a41084e2942023c0d712ad00c6018804680f7158c09d406183163c5a00fc01f1051015600383d8806300c444983a30399011e46888a507422322021c39507320e745044031874a073200fc391003e355c018806101aa1c8c4838d9480630e4400f803109a60022018c01f1e86355c046835502fa355c6fb8f411c761afc1938393076e010c01889bd058623b2021c9bf058623c2018c7bb006224fc02188ad0f7e27044db86cd00a9010e02182c3119d010e16880d90ede2014161814e8063235416189aa803f011c030851f07221c8c6f8808d008600c4004834d003e04bc4b48095069a25a403d8a7710fe0714520407b869a045c72b81af03a100c602380611be200c40ea406187220d4c03083d48087011c28f83910e4637c404684f108e60f541c9808900120d4c0218571033a007c097819900f605e40858113017215d425e8969010e265c482896d130626244be813f1a8619f41fb40879a5a068c39787310ede1e8c04387e31cad02261c883d508e60d54030c51f0722) (q (ReplayFast.packedGroup 6 0x84e3c781f88413118c3f841fd806e3b7412d403b806e00ec0b28edc827704ec63881fd1a05081e1038c8d05ee319a103c30b05e633ca102cc1917fa0bd461841fb83f6324463582f717fd07ee0fd8cf905e630da0fec30b184107ee17a830b1835018603081f082bb0dbc0ae41d981be0652042c00711d9020e31185db016101be0cf80a880b304dc262806f0106016404241d78d163c34030409f803e027c1ec41d59cce11b2081c5c1083a040a0e5cb9916b20bdc5e441a59ba602c20d1cc5704a62d9a023c24d008d066e126884680cb0934032408d849a1bfa024c24d0119007e00f8048808309340204109849a04220ccc24d06c1065e1268824830f0934419417f849a3a7a0b9c24d109505b6126876082c309340d2415d849a208a0a0c24d0e1d04fe1268f4c81b7093406d4131849a1ca2095c24d1c3d04a61268da6824f09347014125849a1232091c24d0e85048612681ca823f093460b411d849a33aa08dc24d1e45045e12683f2822b09345184111849a2032036c24d00d903e61268e7281d3093459240df849a28da06cc24d06ed034e126835a819b09346c340cb849a35ca064c24d0471031e1268d3a818b09346d840b9849a0dca05ac26d009102ce12681148163093432340a9849a092203cc3b900f1029641082670249027e10f809f0011028e1438e8e813f09341b08003013e09341b0800304c609940c98a37101a2f0c5dd86b71789027e1c38a54813b094c074408b83b2313462f82eb189d022600f8973076e254a023c299019500be06189448047007c024814d05c5008601080470045004e009802e80fb004c03e4087802602c2040c0130101021600980c48107004c04e4075802601d203dc0130d4d01e6009831c80ef004c45d407380260d8a038c0131be501be009861280bf004c066404f802638f2015c0130b71009600980248047363c015831500461a7c6f88017003e01244a2808714a204fc3668e75070e1e5461e876f1326034c40280b5016500ae0118df11b1e29045288d5713260e7c6c78a511aae264c0bd8017128a04f41a58c3d1a7a00ac05c805f14e2068c093872f0e4e1dd2023c02100461bd400f8049009e0264023801f0ffa10dc02bc01f002209cc2028b24809f007c6c78d87009e1ca4390404f8ae6363c023804f019230f2027c01f0486254c20a40479b1e007c024880b0302037c0c9880d02e500ae009801100e6005c00f8049097230f469e804f1b1237a46f0812f04b6045c1a68070804737c400b8a7b129635f40098023002e252c4428df114f6031c6ab8a75127e01ea011c0131b1e005c4a588851be229ec00f8049097230f469e804f1b1237a44b8834b035e06240638d570a423654038402194d237c45328023004237c453286f500461a7c6ab807b03ae066c5314023802e24e2010c1af1305005e00b83530041005e00b8011002605fc0454017897e005c01184bb00561efc4de89b7135e26ec20389be8057008c00b89bb1e6e065c01084bb069e005c4db89af137e26944a889ab011226441834023802614a400f8049002213a406c8f0d1c0212340cf83730ec500861ec8013004201bc03b8015010a004409881330256020c00b801f0092368c085824300ae008c70f8763014a00aa010c013010a00440958083003e012441780f90042361c22580a30a7a21743b186470e86168417081568043004c042801101f212ec417818f000e04c4099812b0106005c00f8021022207540158ef1008e02a412082710c8e20cc3df873e8057007c0888049013e1a544df802b094500860098085002220bc0988083003e0124010811b0a7a02843b1807906b5046e04281330256020c00f80491c3e1d8c122859f0b5a0b8434c815e8043021400880f9097604cc091801709ce00844db89af1372061c4dd40f9802602140088133011712ec05240858026064c3ff80111ea205b40378d6f003e245c4af8e270106005c34a851b137e0214419808b1cee1bec28d801f0092046c0cc84ed060633f2045c01f00920074121872901f2047c2764085803e0124038876301c20c0401583030d7a3002041c38d07b101e600985a10b3a020c70c812b0fd201e41e98e2b088e1fd429e80f50322358a03cc0131c3204ac041801f004614f47348932802f005c1a781f7003e257c10483d680b7016c67e406382ba2902015c0411e35005e0fb801f0056005c7988d8a802f00ac00b84bf07aa0eac1d7801f0092081c436402b871a005e00884bf03ee007c0248017010a0f346fb80630056208c0328129013e004c00f83cd03ee012408e814102ca01bc03c8d550242205c08b808b05790476152811d187a05842fa820482c33af4085406580261a9c032859d0b3e196c1f98249002a07ca094c163038e04a4520888105a2319a094c18902ba0b441cb8c668057018c00b8085079a007c6fb8011097e012409484b50056058c4408161031100ae009801f00921d8c1e681f70d4e16742e885db0bb232dc07081f10b0e00ac32d8dec805707dc00f804912221f242968165005639ac3774161872e0572094c06301bb007c04c804880c7005c04283cd003e37dc25f81f700921ff46c580dd164a072c08a8da702c2387c4128cb7001610dc2ce8e23025207cc43181fb04ce018a0fdcee902c6242442880e903e23c5c22b815d15b2) (ReplayFast.packedGroup 6 0xae00885d910ce1a0432b8651005602e413986690cce1b7400f865b04fa03d448a8099071a063c1ac806d0082044c08780730d2901060c783cd000e004411980131aae035c0d48037001229f43e48041121a06cc3da406d802e1afc65b804c800300041278253150d01ae099869480d3076c0a040559a020bdc61d401b80362292029c007003623ba020c01b115d00ee20e87d50fb21e0c38988a9015601a201ac055003e00d406a80090256043201ac035000e017201ac4b7001d006e1c68385006a00ec46a801b02f61084467401b8076233c45188d5006a006c46a8035084e223a01dc0851aae235445188f101a206bc474875f111d00d636d80bf006a23c200ac0f70059003e00786270382007c01d8007071a1a441388041011a02c403681310bba17442ed8187002a003400e8053079a036c032862f00d604ec587800900ea0d3c03f87bf005e0b140e380bf01c601f40484075840a04c400a862703e62204076811680d70034050801d002a001c0c88d670f32002409c86c9002e0f1c02281f3017e22b446b850880cb070400f8081142200240324053801e00ec1c6801f0c4e02c40c385dd02620334036808d04e2026c0fc851b020214cc778862e807700ec0078627003e023405885dd0bb201ac1e7403b801e189c00f803b001215c40ff81a509ee1e2c262801f00da04fc040862e80770f5400f800f00ea04c40c0801d001a00540368627016217440c98053038203bc15580bd10da19d4002803b01ca037a03ac01f00a6003c31380b10bb209742e88b910326060c03a801501420f5407780bd10da1adc0418017021607f40874083836e075c53b4075801e02bc1ea405386fa003e007801f00ea064c007c01f071a023402985dd04e600fc07480c5024e003c00482e100cf216412981dd01e22e82029c01f011a030c07080fb00a6019c185808e80cf0e3400f8bf505ee0c0c05b8c4c80a7030c07d8001003e038407a808d00820e340c8818f0fd2188c041808b122a02c41e682f50b76174425a809916ba315462c80fd0d6e027461f805300ce0a3c1468c5d179a1f3c53e4067803e0b3431d87590bce063462e860b0cd210640d1405381160f3400081f7041e04645838d3f0292014c12d86ab00cd02762f58287062e080404e874a81f7007c12980fb003e03d4046838d150e040c0c8818f0fd2188c48a80b10172174407081ef16d20f3425a809906ba1adc52a4103803e02341c680c3169a038417b8303122a02de1b68d6b05ba02dc1a78b0f00cd03ee127801e81eb074412781e081e3077418882e9172d00a66318aa7005103be00f83ad076e01b206fc0df003d03b62c3866903f5038e602815b162101fe6ca8d5700cd01ae035807e81bf0e1c05dc8d5030a2942035cd4b05c9019e78b81f1035e2572026c0610d2a038201ac00707b2250c05d8e3b009a007c16280090069013625b8def128600246f880bb07fe38ec3b389e9091e23a445688dd0b0a238c30184c3111e239c451806700d604f402686b3084903560cc801e815f189c05740b381fe02cc007870081a31bd406a404386ae010a016c02d0205015e3438056819f042400f40b5833602d2061c125003d02e6091801e815f047c00f402b83861a0c015409d83be1f4a03ac0f50222314201ac0351219015e1bf862e807f01d4005833b0372037c0688695007e05bc0928057196e001c59381b680eb00fc00585e101a203c2037c41d0b8217ac3574031971a09545e2400b824200c400580df161e0022018c0310c6600fe08a800d071a01ba018c5e1006215cc0cf80b080630764005c1150072003400581b9024215342ad855d00ea1a44789867f011a119c3cf866909721294003803f07ae08441a68009056e012407184fd008a06ac05f803119b100fe00383cd007e02fc4164075822a003c006812101be06f403a809c814709540aa815317062e1c0518af0813b04541b8855d007206e4090800701be17841c6817d033e0a2405c863304220d3410f83cd0dda02bc440809d0ef2033c12a81c501862e32067c1b5178a2de418b8062813b099c04e40af99b2018c0b182d1015b1f0c5c94087843a065a014c029003e07b463780ad002e140c003833b0a36021c39f80970776033c09640878022021a056c33b07ae07b400f8c6f0a06001c19d851b03ea1cfc35d80ad120606440af838d02ae01b409880a1027e3bc461e808d0c5d02b61dd83b312920cfc0314087802e059c04380979e1a0182014c0ad02260cec0f680ad02b22c24082820b003e140c28d81f50322057c0778157005203b42278097071a04fa04bc3750262046c04b827d015e074c16640ed8322063c584833b01da020c63440ed88a603ec11688a6815b07b4584801f067602b45e780ef01da042c584833b1232082c336822d181222aa056c33b003e081c050851b03ea140c374869102620dd410480ad0a65081e19d815683db007c19d81508203040418082e715b5040655982eb154d03be0f68206814f2b8c17a8aaa81370b9400f81f90a36040410a80a702a22aac5e88b6101de0e34299809b023631d4778866d0c5e15dc0468c3d11e108561b6801e81370b9400f815118f60404247809b000e0e34087808911da075c0db415184be07b2013c151004d081e5af82eb16dd08161038204816f0da40a580b705bd))) (q (q (ReplayFast.packedGroup 6 0x6600c800d0039006600880130032006c5938020803715c40128135003500960c081948043005400580070465006e2628e2309f23b4c29480710a1d006600c800f002634f4000800d003e0f3425a838d0036007c00a800b001a001c0b18055009a02fc1cf81b1035a04cc4a3401b80020f3400f8015001600340038c1f02960e3416d891502c60b4403140138002004400d803700260f3402f801f02ca0054005800d000e083425a800f089e0e340108055005e058c1cf81cf14f1004e00083cd003e006c01b8165002a002c0068011000e0e3425a802f017e058c0d981ad00aa355c00980428037003400d801d801e083200dc00d041a113c00083cd003e006c00a800d0dba1be434a867f0cbe03d425a801d06a6005c0b58135028d00760058007005e0e34593816300aa073c0d6839f004a014a00dc38d0036005c00083cd003e0054005800d000e00740b1802f00aa083425a800f039e0e7c2278025804229e200ec001079a007c0068d3f004e00ea00dc001079a006c00e8df7012d00760038015001602fc000801b005e00741aa80931aae365c030401d80020054005800700122c9c0d6805480370034070801e803300341064015801a083400083cd001e00440464001803e00341068019071a1764007801506da1dfc48a82e700d6063c07a80010016004400386951c62138447f892f09b604dc09782090f9600940d1805900a2161c69e8903119a079c20b4019801a0db4070830102ae03d4000820d071a002c008800f0ae6190400a818f0e321fa41eb8d5700ee0ec434383310abe082422281a300fa161c0838052802b00341b6820d03ca1dfc070806d06060732005c01d003e005419d800b0035005600f803f0032007c0068015022200a41298ce2805300ac00f4019803a00c400f80190037005400d802301d100660188bc9003a007c01480188063007401f801e805700ac129801880570e340068cc506060c041758c1318c205cc65f402984e60052011c00f1c3a002200ec00d01b9006e209801480332d641818ba2801b007c00c800f0d22001c1c6857312a604c400e80a1001a0f3404481950056008c014896f0d920d3c00b804511ae006c05f86011a5100a600c838d12a60034348800f0ae606540158089026202840038f0d187a06da011c019071a00344a983cd00c9003600c838d12a6003c008864100f2008c00c838d0262003477f80a1001e189c00380570d8e026c39f815100522f5c61e80f3017d008e00c800f071a04c40068eff003a03344a985730d22189c0738e5f00461b7404a8d8d0a0e14140f488350062001c34a8063067e00bc09981708063033c199402380320e34098800d1dfe003c2b9862704260504018815d019e0f5a00cc38d004600641e6804107620aac0ae815f007a05fc337404181b205b40af4023871a1a540cf84c50ae202a40ba801d1b1a008c0408094804700fc41f802b034d00661c6802303220f5c00c86b502da031c06980090152012403287f51acd006601183d700320e340668007014a205c02581790082047408d80a1009e068403280558312264a027cb4504ce2f52025c38d019a0044003815d0fd201540c3834d009e1a1c3df81c70081008e1eb838d004606e435a808b0f0a0022011c1a71cd6016c011804b05ee062c48c815d00d20d3c2b8807e812b02a436380cd0e81024633b800701d613043d78044811b190403d408587360022039c03f007a023401f863300e6215203ec1131d3a043a039c303010901be0dc8087064201cc0378267014501be0dc803310c601f45c48bbb176e2bec5bc828100dd023e42a808f006623e2047c85504aa214417b81c8811b0dbc05a402d96f22edc0168afa80d30dbc0668068811715cc0ea408590a200cc427407d8f862ecc12a8b8280ab169c2d48df90151012e185814c807b053c133807d062100c608080a715a5005640b801500622f140258265178e2ec407c836b007e2d2c5da81b91792022c042828d177203142d085d71e022efc5cc82eb1746021c1088afd1d1e2dea00ac26704c6094c6918ce1007e34cc00a803d1e22015200ac26704c6348c0dc8d2b007e34cc1298ce1018a03fc2d085d71e0234bc68082eb1a16021c1088b41002a32c2025c81700622f1430d8265176200fc0dc8bc9177217141ed808b03ee021406285a10bae3c045df8b990bce06ec175867b17461edc2cd821d0d1e1e040258afc810b00f4042408b81fe04ac042cf11039500a618082eb0051020e31981bf04aa215c0e4407d80fa2e5c1748ba080fb0c0c17b8b8e80eb087c094407386460844059403384a6099c019406d84be093c1858b4e8077038448a82f505ee0732019ccdf0066303c06985a10372336c2e5812b007618cc17587b3197500ee0dc8cdb010e00ec59040338372336c2e5830305ee330465d8087164200ec09480b319ba0c541918033193e1e042f5820303d6078a01dc1f7043e084466e8c9f083a17ac01d86088083062c0ce402b80d61a5426f84c509c2067c00380110676007c1e6808100160e3406b86c7005602941068817028202a401780410142073c4408993069a06840b481c7152900ae0cf84e10d2a131426f833b003e002c1c680810d8e004406b812f026e0f340358007017201040a080990056025411940418a9e07a423384b90465) (ReplayFast.packedGroup 3 0x3a4088800b001a001c008838d0046003c03380c91aae34f405f8001003e03a4209803f004600e41eb804507623c12008c00100121774008807b003e00fc088800d079a01dc06580668013007c00980150002034c2d0812b069a34dc108835300120f340438075007e06e41c687990d5613ec27e8d3f00321bb414b8091000200fc0dc800d0066028c0168bba8033002c0068007005e018c02a8163039e0b4437980ac802700540008075007e0034047806f002500560008073000200fc06985a1001a020c6a583d680270e3406440018002004c006820d1a7a003a000c019003e0054000800b000e002405f82c50f7d)) (q (ReplayFast.packedGroup 2 0xc006800500220004060400d870e2942001c00d000624c400b80bb000200340018931003e1afc0be8327028a09f40b0814304a100360d78001003e0034008c177013e03fa006c0070002003c001830d12f1000e000801f070e000a005c0011015002600083d8800f0174000c0010012007c2098039007e) (ReplayFast.packedGroup 1 0x6a000c0c18001000e002c0074001806a0024000800307aa000400f83ab010a011a001c001003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23769 : (runProg 6 (evenMask 217) (s23769,get4 s23769 0) p23769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h26 h62 h70 h78 h88 h90 h96 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s23769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z996 24),(R Z5507 u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1782,Z7197,Z1782,Z1782⟩,Z2628⟩,⟨⟨Z182,Z4708,Z182,Z182⟩,⟨(R u24 Z1150 24),Z6001,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2038,Z7455,Z2038,Z2038⟩,(R u113 Z2924 113)⟩,⟨⟨(R u24 Z369 24),Z4931,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1322 26),Z6742,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2233 107),(R Z7729 u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3322⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5289 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,(R Z6962 u70 70),Z1515,Z1515⟩,(R u109 (R u107 Z2420 107) 109),Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4248 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,Z5567,Z1031,Z1031⟩,⟨Z1858,(R Z7247 u128 128),Z1858,Z1858⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z232 65),(R Z4781 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1174,Z6298,Z1174,Z1174⟩,⟨Z2076,Z7526,Z2076,Z2076⟩,(R u43 Z3009 43)⟩,⟨⟨Z455,(R (R Z4977 u62 62) u126 126),Z455,Z455⟩,⟨Z1387,Z6814,Z1387,Z1387⟩,⟨(R u43 Z2250 43),Z7792,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3403⟩,⟨⟨(R u16 Z732 16),(R (R Z5338 u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1589,(R Z6999 u70 70),Z1589,Z1589⟩,(R u113 Z2508 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1084,(R (R Z5700 u62 62) u126 126),Z1084,Z1084⟩,⟨(R u45 Z1892 45),Z7401,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2772 120)⟩,⟨⟨Z314,Z4814,Z314,Z314⟩,⟨(R u24 Z1204 24),Z6414,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2097,Z7593,Z2097,Z2097⟩,Z3071⟩,⟨⟨(R u43 Z531 43),(R (R Z5045 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1417 26),(R Z6880 u128 128),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u45 Z2311 45),Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5417 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1613,(R Z7031 u70 70),Z1613,Z1613⟩,(R u49 Z2525 49),Z3758⟩⟩,⟨⟨⟨Z158,(R (R Z4548 u62 62) u126 126),Z158,Z158⟩,⟨(R u24 Z1108 24),(R (R Z5816 u62 62) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1981,(R Z7422 u128 128),Z1981,Z1981⟩,Z2831⟩,⟨⟨Z348,Z4878,Z348,Z348⟩,⟨(R Z1305 u90 90),Z6562,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,(R Z7629 u128 128),Z2201,Z2201⟩,Z3235⟩,⟨⟨Z594,Z5226,Z594,Z594⟩,⟨Z1488,(R Z6936 u70 70),Z1488,Z1488⟩,Z2329,Z3559⟩,⟨⟨Z959,Z5476,Z959,Z959⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7131,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2557 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1002 24),Z5527,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u107 Z1818 107),Z7213,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2651 u56 56)⟩,⟨⟨Z187,Z4735,Z187,Z187⟩,⟨(R u24 Z1154 24),(R Z6044 u70 70),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2046,(R Z7460 u128 128),Z2046,Z2046⟩,Z2942⟩,⟨⟨Z386,Z4944,Z386,Z386⟩,⟨(R u26 Z1326 26),Z6782,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2238 107),Z7764,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3337⟩,⟨⟨(R u109 Z660 109),(R (R Z5296 u62 62) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R Z1543 u14 14) u32 32) u62 62),(R Z6967 u70 70),(R (R (R Z1543 u14 14) u32 32) u62 62),(R (R (R Z1543 u14 14) u32 32) u62 62)⟩,Z2456,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4304 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1038 u88 88),(R (R Z5579 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1870,Z7255,Z1870,Z1870⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z244 u70 70),Z4794,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1188,Z6310,Z1188,Z1188⟩,⟨(R u120 Z2081 120),Z7534,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u26 Z479 26),Z5005,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1397,Z6849,Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R Z7817 u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3437⟩,⟨⟨(R Z774 u80 80),Z5368,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 Z1599 96),(R Z7004 u70 70),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2512 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4396,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R (R Z5723 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u109 Z1931 109),Z7407,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2787⟩,⟨⟨Z329,Z4825,Z329,Z329⟩,⟨(R (R u24 Z1224 24) u56 56),Z6430,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7598,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3078⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1428 26),(R Z6892 u70 70),(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u109 Z2315 109),Z3517⟩,⟨⟨Z906,Z5445,Z906,Z906⟩,⟨Z1618,(R (R Z7036 u70 70) u128 128),Z1618,Z1618⟩,(R u49 Z2529 49),Z3763⟩⟩,⟨⟨⟨Z164,(R (R Z4616 u62 62) u126 126),Z164,Z164⟩,⟨Z1112,(R (R Z5837 u62 62) u126 126),Z1112,Z1112⟩,⟨(R Z1992 u70 70),Z7437,(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R u120 Z2869 120)⟩,⟨⟨Z352,(R (R Z4892 u62 62) u126 126),Z352,Z352⟩,⟨(R u26 Z1310 26),(R Z6598 u128 128),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2205,Z7693,Z2205,Z2205⟩,Z3255⟩,⟨⟨Z607,Z5252,Z607,Z607⟩,⟨Z1493,(R Z6941 u70 70),Z1493,Z1493⟩,(R u109 Z2356 109),Z3570⟩,⟨⟨Z979,Z5483,Z979,Z979⟩,⟨Z1753,Z7140,Z1753,Z1753⟩,(R u49 Z2578 49),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4044 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1017,Z5537,Z1017,Z1017⟩,⟨Z1837,Z7225,Z1837,Z1837⟩,(R u120 Z2666 120)⟩,⟨⟨Z191,Z4768,Z191,Z191⟩,⟨(R u24 Z1158 24),(R Z6066 u70 70),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2050,Z7477,Z2050,Z2050⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4955,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u26 Z1331 26),Z6791,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2242,(R Z7775 u128 128),Z2242,Z2242⟩,Z3353⟩,⟨⟨(R u78 Z716 78),(R Z5304 u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z6983 u70 70),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,(R (R Z2485 u80 80) u128 128),Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4338,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,Z5657,Z1044,Z1044⟩,⟨Z1881,Z7270,Z1881,Z1881⟩,(R u113 Z2726 113)⟩,⟨⟨Z270,Z4799,Z270,Z270⟩,⟨Z1192,Z6342,Z1192,Z1192⟩,⟨(R u120 Z2087 120),(R Z7563 u128 128),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u78 Z496 78),(R (R Z5010 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1408,(R Z6855 u128 128),Z1408,Z1408⟩,⟨(R u45 Z2297 45),(R Z7848 u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3464⟩,⟨⟨(R u16 Z786 16),Z5391,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u96 Z1603 96),(R (R Z7008 u70 70) u128 128),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u113 Z2517 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1097 24),(R (R Z5745 u62 62) u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1944,Z7414,Z1944,Z1944⟩,(R u120 Z2817 120)⟩,⟨⟨Z333,Z4848,Z333,Z333⟩,⟨(R u26 Z1255 26),Z6494,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2176,Z7602,Z2176,Z2176⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z557 107),(R (R Z5206 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1447,(R Z6906 u70 70),Z1447,Z1447⟩,(R u109 Z2321 109),Z3525⟩,⟨⟨(R Z930 u90 90),Z5449,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R u96 (R Z1673 u88 88) 96) u128 128),Z7072,(R (R u96 (R Z1673 u88 88) 96) u128 128),(R (R u96 (R Z1673 u88 88) 96) u128 128)⟩,(R u113 Z2549 113),Z3774⟩⟩,⟨⟨⟨Z173,(R (R Z4644 u62 62) u126 126),Z173,Z173⟩,⟨Z1130,(R (R Z5855 u62 62) u126 126),Z1130,Z1130⟩,⟨Z2006,(R Z7443 u128 128),Z2006,Z2006⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1314 26),(R Z6718 u70 70),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2224 43),(R Z7704 u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z614 u80 80),Z5259,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1498,(R (R Z6945 u70 70) u128 128),Z1498,Z1498⟩,(R u109 (R u78 Z2362 78) 109),Z3577⟩,⟨⟨Z985,Z5489,Z985,Z985⟩,⟨Z1768,Z7147,Z1768,Z1768⟩,(R u113 Z2603 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4114 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,Z5554,Z1024,Z1024⟩,⟨Z1849,Z7240,Z1849,Z1849⟩,Z2681⟩,⟨⟨(R u1 Z195 1),Z4776,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1163,Z6134,Z1163,Z1163⟩,⟨Z2060,(R Z7487 u128 128),Z2060,Z2060⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u65 Z437 65),(R Z4963 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z6801,Z1381,Z1381⟩,⟨(R u43 Z2246 43),(R Z7786 u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3373⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R Z5312 u62 62) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1585,(R (R Z6991 u70 70) u128 128),Z1585,Z1585⟩,(R u49 Z2495 49),Z3674⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4364 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5678 u62 62) u126 126),Z1067,Z1067⟩,⟨Z1886,Z7288,Z1886,Z1886⟩,(R Z2757 u56 56)⟩,⟨⟨Z300,Z4806,Z300,Z300⟩,⟨(R Z1197 u88 88),Z6364,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2091 120),Z7580,(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z3064⟩,⟨⟨(R Z509 u90 90),(R (R Z5034 u62 62) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,Z6870,Z1412,Z1412⟩,(R u45 Z2306 45),Z3491⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5401 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u96 Z1607 96),(R (R Z7021 u70 70) u128 128),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u113 Z2521 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4520,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,Z5802,Z1101,Z1101⟩,⟨Z1964,Z7418,Z1964,Z1964⟩,(R u120 Z2821 120)⟩,⟨⟨Z340,Z4868,Z340,Z340⟩,⟨Z1296,Z6527,Z1296,Z1296⟩,⟨Z2195,(R Z7611 u128 128),Z2195,Z2195⟩,(R Z3153 u126 126)⟩,⟨⟨(R u16 Z566 16),Z5215,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1468,(R (R Z6916 u70 70) u128 128),Z1468,Z1468⟩,(R u109 Z2325 109),Z3547⟩,⟨⟨(R Z934 u90 90),(R Z5461 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R u96 (R (R Z1677 u80 80) u88 88) 96) u128 128),Z7086,(R (R u96 (R (R Z1677 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1677 u80 80) u88 88) 96) u128 128)⟩,(R u113 Z2553 113),Z3799⟩⟩,⟨⟨⟨Z178,(R (R Z4701 u62 62) u126 126),Z178,Z178⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5867 u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2021,Z7449,Z2021,Z2021⟩,Z2893⟩,⟨⟨(R u24 Z365 24),Z4923,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1318 26),(R Z6726 u70 70),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2228 107),Z7721,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3317⟩,⟨⟨Z618,(R (R Z5266 u62 62) u126 126),Z618,Z618⟩,⟨Z1506,(R Z6955 u70 70),Z1506,Z1506⟩,(R u45 (R u43 Z2394 43) 45),Z3599⟩,⟨⟨(R u24 Z990 24),(R (R Z5497 u62 62) u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1778,Z7192,Z1778,Z1778⟩,(R u113 Z2614 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,(R (R Z5508 u62 62) u126 126),Z999,Z999⟩,⟨(R u43 Z1789 43),Z7198,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2648⟩,⟨⟨Z184,(R (R (R Z4724 u62 62) u124 124) u126 126),Z184,Z184⟩,⟨(R u24 Z1151 24),Z6006,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2041,Z7456,Z2041,Z2041⟩,(R u113 Z2928 113)⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R Z4934 u124 124),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u26 Z1323 26),Z6758,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2234 107),(R Z7732 u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3324⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5290 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,(R Z6963 u70 70),Z1516,Z1516⟩,(R u109 (R u107 Z2421 107) 109),Z3633⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4258,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1035,(R (R Z5570 u62 62) u126 126),Z1035,Z1035⟩,⟨Z1859,Z7248,Z1859,Z1859⟩,(R u113 Z2712 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4782 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1185,Z6300,Z1185,Z1185⟩,⟨Z2077,Z7531,Z2077,Z2077⟩,(R u43 Z3011 43)⟩,⟨⟨Z459,Z4997,Z459,Z459⟩,⟨Z1388,Z6833,Z1388,Z1388⟩,⟨(R u43 Z2252 43),(R Z7793 u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3432⟩,⟨⟨Z750,Z5358,Z750,Z750⟩,⟨Z1590,(R (R Z7000 u70 70) u128 128),Z1590,Z1590⟩,(R u113 Z2509 113),Z3684⟩⟩,⟨⟨⟨Z88,Z4388,Z88,Z88⟩,⟨Z1089,Z5701,Z1089,Z1089⟩,⟨(R u109 Z1918 109),Z7402,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2773 120)⟩,⟨⟨Z315,Z4818,Z315,Z315⟩,⟨(R u24 Z1207 24),Z6418,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7595,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3075⟩,⟨⟨(R u107 Z542 107),(R Z5048 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,(R Z6883 u128 128),Z1421,Z1421⟩,(R u45 Z2312 45),Z3501⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5423,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,(R Z7032 u70 70),Z1614,Z1614⟩,(R u49 Z2526 49),Z3759⟩⟩,⟨⟨⟨Z159,Z4592,Z159,Z159⟩,⟨(R u24 Z1109 24),(R (R Z5826 u62 62) u126 126),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1983,Z7434,Z1983,Z1983⟩,Z2833⟩,⟨⟨Z349,(R (R Z4881 u62 62) u126 126),Z349,Z349⟩,⟨Z1306,Z6564,Z1306,Z1306⟩,⟨Z2202,(R Z7632 u128 128),Z2202,Z2202⟩,Z3236⟩,⟨⟨Z599,Z5229,Z599,Z599⟩,⟨Z1489,(R Z6937 u70 70),Z1489,Z1489⟩,(R u45 Z2330 45),Z3563⟩,⟨⟨Z960,(R Z5478 u124 124),Z960,Z960⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7133,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2558 113),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),(R Z5529 u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u107 Z1819 107),Z7216,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2653 u56 56)⟩,⟨⟨Z188,Z4743,Z188,Z188⟩,⟨(R u24 Z1155 24),(R Z6050 u70 70),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2047,Z7464,Z2047,Z2047⟩,Z2946⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4947,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1327 26),Z6784,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),(R Z7765 u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3339⟩,⟨⟨(R u109 Z663 109),(R Z5300 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 Z1547 96),(R Z6969 u70 70),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2482 u128 128),Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4308 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1040 u88 88),Z5580,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1875,(R Z7256 u128 128),Z1875,Z1875⟩,(R u113 Z2719 113)⟩,⟨⟨Z263,(R Z4796 u124 124),Z263,Z263⟩,⟨Z1189,Z6312,Z1189,Z1189⟩,⟨(R u120 Z2083 120),Z7536,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z486 78),Z5006,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1403,Z6850,Z1403,Z1403⟩,⟨(R u107 Z2273 107),(R Z7829 u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3439⟩,⟨⟨(R Z775 u80 80),(R (R Z5371 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u96 Z1600 96),(R Z7005 u70 70),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2513 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4402,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1094,(R (R Z5730 u62 62) u126 126),Z1094,Z1094⟩,⟨(R u109 Z1936 109),(R Z7410 u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2807⟩,⟨⟨Z330,Z4838,Z330,Z330⟩,⟨(R (R (R u24 Z1225 24) u32 32) u56 56),Z6434,(R (R (R u24 Z1225 24) u32 32) u56 56),(R (R (R u24 Z1225 24) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7599,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3105⟩,⟨⟨(R u107 Z551 107),(R (R Z5056 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1429 26),(R (R Z6900 u70 70) u128 128),(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u109 Z2316 109),Z3519⟩,⟨⟨Z921,Z5446,Z921,Z921⟩,⟨Z1624,Z7044,Z1624,Z1624⟩,(R u49 Z2530 49),Z3765⟩⟩,⟨⟨⟨Z166,Z4624,Z166,Z166⟩,⟨Z1114,(R (R Z5845 u62 62) u126 126),Z1114,Z1114⟩,⟨(R Z1993 u70 70),Z7438,(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u120 Z2872 120)⟩,⟨⟨Z353,(R Z4895 u124 124),Z353,Z353⟩,⟨(R u26 Z1311 26),(R Z6600 u128 128),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2206,Z7695,Z2206,Z2206⟩,(R Z3258 u128 128)⟩,⟨⟨Z611,Z5253,Z611,Z611⟩,⟨Z1494,(R Z6942 u70 70),Z1494,Z1494⟩,(R u109 Z2357 109),Z3572⟩,⟨⟨Z982,(R Z5485 u124 124),Z982,Z982⟩,⟨Z1754,Z7142,Z1754,Z1754⟩,(R u49 Z2579 49),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z5540 u62 62) u126 126),Z1018,Z1018⟩,⟨Z1840,(R Z7226 u128 128),Z1840,Z1840⟩,(R u120 Z2667 120)⟩,⟨⟨Z192,Z4770,Z192,Z192⟩,⟨Z1159,(R (R Z6100 u70 70) u128 128),Z1159,Z1159⟩,⟨Z2051,Z7481,Z2051,Z2051⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4957,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1333 26),(R Z6792 u128 128),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u43 Z2243 43),Z7777,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3357⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R Z5305 u62 62) u126 126),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1572,(R Z6984 u70 70),Z1572,Z1572⟩,(R (R Z2486 u80 80) u128 128),Z3654⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4340,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z5658,Z1063,Z1063⟩,⟨Z1882,(R Z7271 u128 128),Z1882,Z1882⟩,Z2734⟩,⟨⟨(R Z271 u14 14),Z4801,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1193,Z6344,Z1193,Z1193⟩,⟨Z2088,(R Z7566 u128 128),Z2088,Z2088⟩,Z3053⟩,⟨⟨(R u78 Z498 78),Z5021,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1409,Z6857,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z7851 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3465⟩,⟨⟨(R u16 Z795 16),Z5392,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u96 Z1604 96),(R Z7012 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2518 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4506 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1098 24),Z5746,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1956,Z7415,Z1956,Z1956⟩,(R u120 Z2818 120)⟩,⟨⟨Z334,Z4853,Z334,Z334⟩,⟨(R u26 Z1258 26),Z6496,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2177,(R Z7604 u128 128),Z2177,Z2177⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z558 107),Z5210,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u96 Z1456 96),(R Z6907 u70 70),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u109 Z2322 109),Z3540⟩,⟨⟨(R Z931 u90 90),(R Z5451 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R (R u96 (R Z1674 u80 80) 96) u128 128),Z7073,(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (R u96 (R Z1674 u80 80) 96) u128 128)⟩,(R u113 Z2550 113),Z3793⟩⟩,⟨⟨⟨Z174,(R (R Z4668 u62 62) u126 126),Z174,Z174⟩,⟨Z1139,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1139,Z1139⟩,⟨Z2015,Z7444,Z2015,Z2015⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4903 u62 62) u126 126),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u26 Z1315 26),(R Z6721 u70 70),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2225 43),Z7710,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3263⟩,⟨⟨Z615,Z5260,Z615,Z615⟩,⟨Z1500,(R Z6946 u70 70),Z1500,Z1500⟩,(R u109 (R u78 Z2364 78) 109),Z3578⟩,⟨⟨Z986,(R Z5491 u124 124),Z986,Z986⟩,⟨Z1771,Z7165,Z1771,Z1771⟩,(R u113 Z2604 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4116 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z5557 u62 62) u126 126),Z1025,Z1025⟩,⟨Z1850,Z7242,Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨(R u1 Z200 1),Z4777,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1164,Z6182,Z1164,Z1164⟩,⟨Z2062,(R Z7488 u128 128),Z2062,Z2062⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u65 Z440 65),(R (R Z4964 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z6805 u128 128),Z1382,Z1382⟩,⟨(R u43 Z2247 43),Z7788,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3375⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z5319,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1586,(R Z6995 u70 70),Z1586,Z1586⟩,(R u49 Z2505 49),Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4376,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5685 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1887,(R Z7289 u128 128),Z1887,Z1887⟩,(R Z2759 u62 62)⟩,⟨⟨Z308,Z4808,Z308,Z308⟩,⟨(R Z1198 u88 88),Z6366,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2092 120),Z7584,(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z3065⟩,⟨⟨Z512,Z5036,Z512,Z512⟩,⟨Z1413,Z6871,Z1413,Z1413⟩,(R u45 Z2307 45),Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5406 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1608 96),(R Z7027 u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2522,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4532,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1103,(R (R Z5805 u62 62) u126 126),Z1103,Z1103⟩,⟨Z1965,Z7419,Z1965,Z1965⟩,(R u120 Z2822 120)⟩,⟨⟨Z343,(R Z4873 u124 124),Z343,Z343⟩,⟨(R Z1301 u90 90),Z6528,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2197,Z7614,Z2197,Z2197⟩,Z3211⟩,⟨⟨(R u16 Z576 16),Z5217,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1471,(R Z6932 u70 70),Z1471,Z1471⟩,(R u109 Z2326 109),Z3550⟩,⟨⟨Z941,(R (R Z5462 u62 62) u126 126),Z941,Z941⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7098,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2554 113),Z3800⟩⟩,⟨⟨⟨Z179,(R (R Z4702 u62 62) u126 126),Z179,Z179⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5868 u62 62) u126 126),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2026,Z7451,Z2026,Z2026⟩,(R u49 Z2902 49)⟩,⟨⟨Z366,Z4928,Z366,Z366⟩,⟨(R u26 Z1319 26),(R Z6727 u70 70),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2229 107),Z7725,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3318⟩,⟨⟨(R u45 Z634 45),(R Z5282 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1507,(R (R Z6958 u70 70) u128 128),Z1507,Z1507⟩,(R u45 (R u43 Z2395 43) 45),Z3604⟩,⟨⟨Z993,(R Z5500 u124 124),Z993,Z993⟩,⟨Z1779,Z7193,Z1779,Z1779⟩,(R u113 Z2616 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1000 24),Z5523,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1807,Z7200,Z1807,Z1807⟩,(R Z2649 u56 56)⟩,⟨⟨Z185,(R (R Z4730 u62 62) u126 126),Z185,Z185⟩,⟨(R u24 Z1152 24),Z6008,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2043,Z7457,Z2043,Z2043⟩,(R u113 Z2934 113)⟩,⟨⟨(R u24 Z372 24),(R (R Z4935 u62 62) u126 126),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1324 26),Z6779,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2236 107),Z7739,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3326⟩,⟨⟨(R u109 Z657 109),Z5291,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1519,(R Z6964 u70 70),Z1519,Z1519⟩,Z2435,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4260,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1036 u88 88),(R (R Z5575 u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1862,Z7249,Z1862,Z1862⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z237 65),Z4783,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1186,Z6306,Z1186,Z1186⟩,⟨(R u120 Z2078 120),Z7532,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u26 Z469 26),(R (R Z5000 u62 62) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1391,Z6837,Z1391,Z1391⟩,⟨(R u107 Z2269 107),(R Z7795 u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3433⟩,⟨⟨(R Z772 u80 80),(R (R Z5361 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1591,(R Z7002 u70 70),Z1591,Z1591⟩,(R u113 Z2510 113),Z3686⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4392,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1090,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1090,Z1090⟩,⟨(R u109 Z1925 109),Z7405,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z320,(R Z4823 u124 124),Z320,Z320⟩,⟨(R u24 Z1213 24),Z6422,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7596 u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3076⟩,⟨⟨(R u107 Z545 107),(R (R Z5049 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1422,(R Z6886 u70 70),Z1422,Z1422⟩,(R u109 Z2313 109),Z3503⟩,⟨⟨Z883,Z5424,Z883,Z883⟩,⟨Z1616,(R (R Z7033 u70 70) u128 128),Z1616,Z1616⟩,(R u49 Z2527 49),Z3760⟩⟩,⟨⟨⟨Z160,Z4596,Z160,Z160⟩,⟨(R u24 Z1110 24),(R (R Z5830 u62 62) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1986,Z7435,Z1986,Z1986⟩,Z2839⟩,⟨⟨Z350,(R Z4886 u124 124),Z350,Z350⟩,⟨(R u26 Z1308 26),Z6582,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2203,Z7688,Z2203,Z2203⟩,Z3237⟩,⟨⟨Z605,Z5230,Z605,Z605⟩,⟨Z1490,(R Z6938 u70 70),Z1490,Z1490⟩,(R u45 Z2331 45),Z3564⟩,⟨⟨Z967,(R (R Z5479 u62 62) u126 126),Z967,Z967⟩,⟨Z1731,Z7138,Z1731,Z1731⟩,Z2575,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3892,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),(R (R Z5530 u62 62) u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u107 Z1827 107),Z7217,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2654 u56 56)⟩,⟨⟨Z189,(R Z4748 u124 124),Z189,Z189⟩,⟨(R u24 Z1156 24),(R Z6052 u70 70),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2048,Z7466,Z2048,Z2048⟩,Z2949⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4950 u62 62) u126 126),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1328 26),Z6787,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u107 Z2240 107),(R Z7768 u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3351⟩,⟨⟨(R u109 Z664 109),(R (R Z5301 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R Z6970 u70 70) u128 128),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,(R Z2483 u80 80),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4312,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1041 u88 88),(R (R (R Z5584 u62 62) u124 124) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1876,Z7263,Z1876,Z1876⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z268 u14 14),(R (R Z4797 u62 62) u126 126),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1190,Z6334,Z1190,Z1190⟩,⟨(R u120 Z2085 120),(R Z7538 u128 128),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u107 Z3044 107)⟩,⟨⟨Z489,Z5007,Z489,Z489⟩,⟨Z1404,Z6851,Z1404,Z1404⟩,⟨(R u107 Z2275 107),(R Z7832 u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3460⟩,⟨⟨(R u16 Z782 16),Z5384,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u96 Z1601 96),(R Z7006 u70 70),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u113 Z2515 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4404,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,Z5738,Z1095,Z1095⟩,⟨Z1939,Z7412,Z1939,Z1939⟩,(R Z2809 u56 56)⟩,⟨⟨Z331,Z4844,Z331,Z331⟩,⟨(R (R (R u24 Z1226 24) u32 32) u56 56),Z6438,(R (R (R u24 Z1226 24) u32 32) u56 56),(R (R (R u24 Z1226 24) u32 32) u56 56)⟩,⟨Z2155,Z7600,Z2155,Z2155⟩,(R u45 Z3121 45)⟩,⟨⟨(R u107 Z554 107),Z5199,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 Z1444 96),(R Z6902 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u109 Z2317 109),Z3521⟩,⟨⟨Z922,Z5447,Z922,Z922⟩,⟨(R u96 Z1652 96),Z7069,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u49 Z2531 49),Z3767⟩⟩,⟨⟨⟨Z167,Z4628,Z167,Z167⟩,⟨Z1126,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1126,Z1126⟩,⟨(R Z1994 u70 70),Z7440,(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u120 Z2878 120)⟩,⟨⟨Z354,(R (R Z4896 u62 62) u126 126),Z354,Z354⟩,⟨(R u26 Z1312 26),(R Z6713 u70 70),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2211 43),(R Z7696 u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z612 u80 80),(R (R Z5256 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1496,(R Z6943 u70 70),Z1496,Z1496⟩,(R u109 (R u78 Z2359 78) 109),Z3574⟩,⟨⟨Z983,(R (R Z5486 u62 62) u126 126),Z983,Z983⟩,⟨Z1755,Z7143,Z1755,Z1755⟩,(R u49 Z2588 49),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4065,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1019,Z5551,Z1019,Z1019⟩,⟨Z1841,Z7238,Z1841,Z1841⟩,(R u120 Z2673 120)⟩,⟨⟨Z193,Z4772,Z193,Z193⟩,⟨Z1160,Z6112,Z1160,Z1160⟩,⟨Z2054,Z7484,Z2054,Z2054⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u1 Z414 1),Z4959,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1360,Z6797,Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z7780,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3359⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z5306,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1583,(R Z6988 u70 70),Z1583,Z1583⟩,(R u49 Z2490 49),Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4360 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1064,(R (R Z5661 u62 62) u126 126),Z1064,Z1064⟩,⟨Z1883,Z7276,Z1883,Z1883⟩,Z2744⟩,⟨⟨(R Z272 u14 14),Z4804,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1194,(R Z6348 u128 128),Z1194,Z1194⟩,⟨(R u120 Z2089 120),Z7578,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z3059⟩,⟨⟨Z500,Z5023,Z500,Z500⟩,⟨Z1410,Z6863,Z1410,Z1410⟩,(R u45 Z2300 45),Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5394 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1605 96),(R (R Z7015 u70 70) u128 128),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2519 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4508 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1959,Z7416,Z1959,Z1959⟩,(R u120 Z2819 120)⟩,⟨⟨Z335,(R (R Z4857 u62 62) u126 126),Z335,Z335⟩,⟨(R u26 Z1261 26),Z6520,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2178,Z7607,Z2178,Z2178⟩,(R u109 Z3150 109)⟩,⟨⟨Z559,Z5213,Z559,Z559⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z6913 u70 70),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u109 Z2323 109),Z3545⟩,⟨⟨Z932,(R (R Z5452 u62 62) u126 126),Z932,Z932⟩,⟨(R (R u96 (R (R Z1675 u80 80) u88 88) 96) u128 128),Z7078,(R (R u96 (R (R Z1675 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1675 u80 80) u88 88) 96) u128 128)⟩,(R u113 Z2551 113),Z3794⟩⟩,⟨⟨⟨Z175,(R (R Z4688 u62 62) u126 126),Z175,Z175⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5862 u62 62) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2017,Z7447,Z2017,Z2017⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨(R u24 Z363 24),Z4921,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u26 Z1316 26),(R Z6722 u70 70),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2226 107),(R Z7711 u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3270⟩,⟨⟨(R Z616 u80 80),Z5262,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1501,(R Z6950 u70 70),Z1501,Z1501⟩,(R u45 (R u43 Z2383 43) 45),Z3579⟩,⟨⟨Z988,(R (R Z5492 u62 62) u126 126),Z988,Z988⟩,⟨Z1772,Z7189,Z1772,Z1772⟩,(R u113 Z2605 113),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5559,Z1029,Z1029⟩,⟨Z1853,Z7244,Z1853,Z1853⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z206 1),Z4778,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1166,Z6227,Z1166,Z1166⟩,⟨Z2064,Z7492,Z2064,Z2064⟩,Z2999⟩,⟨⟨(R u65 Z446 65),Z4971,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z6809,Z1383,Z1383⟩,⟨(R u43 Z2248 43),Z7789,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3378⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z5325 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1587,(R Z6996 u70 70),Z1587,Z1587⟩,(R u113 Z2506 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4378,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R (R Z5691 u62 62) u126 126),Z1076,Z1076⟩,⟨Z1888,(R Z7292 u128 128),Z1888,Z1888⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z309,(R Z4810 u124 124),Z309,Z309⟩,⟨(R Z1199 u88 88),Z6406,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2094 120),Z7586,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3067⟩,⟨⟨(R u43 Z519 43),(R (R Z5040 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1415 26),Z6872,(R u26 Z1415 26),(R u26 Z1415 26)⟩,(R u45 Z2309 45),Z3496⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5410 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,(R Z7029 u70 70),Z1610,Z1610⟩,(R u49 Z2523 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4536,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),(R (R Z5809 u62 62) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1972,Z7420,Z1972,Z1972⟩,(R u120 Z2823 120)⟩,⟨⟨Z346,(R (R Z4874 u62 62) u126 126),Z346,Z346⟩,⟨(R Z1302 u90 90),(R Z6529 u128 128),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2198,Z7623,Z2198,Z2198⟩,Z3232⟩,⟨⟨Z579,(R Z5219 u124 124),Z579,Z579⟩,⟨Z1477,(R Z6933 u70 70),Z1477,Z1477⟩,(R u109 Z2327 109),Z3551⟩,⟨⟨Z957,Z5473,Z957,Z957⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7102,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2555 113),Z3810⟩⟩,⟨⟨⟨Z180,(R (R Z4703 u62 62) u126 126),Z180,Z180⟩,⟨Z1148,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1148,Z1148⟩,⟨Z2029,(R Z7452 u128 128),Z2029,Z2029⟩,Z2916⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4929,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u26 Z1320 26),(R (R Z6730 u70 70) u128 128),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2230 107),(R Z7726 u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3319⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5283 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1509,(R Z6960 u70 70),Z1509,Z1509⟩,(R u109 (R u107 Z2409 107) 109),Z3613⟩,⟨⟨(R u24 Z994 24),(R (R Z5501 u62 62) u126 126),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1780,Z7194,Z1780,Z1780⟩,(R u113 Z2617 113),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1001 24),Z5525,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u107 Z1815 107),(R Z7201 u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2650 u56 56)⟩,⟨⟨Z186,(R (R Z4732 u62 62) u126 126),Z186,Z186⟩,⟨(R u24 Z1153 24),(R Z6042 u70 70),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2044,Z7459,Z2044,Z2044⟩,(R u113 Z2937 113)⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4936,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R u26 Z1325 26),Z6780,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2237 107),(R Z7740 u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3328⟩,⟨⟨(R u109 Z659 109),Z5293,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1524 26),(R Z6966 u70 70),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u16 Z2455 16),Z3639⟩⟩,⟨⟨⟨Z35,Z4280,Z35,Z35⟩,⟨(R Z1037 u88 88),(R Z5578 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1863,Z7253,Z1863,Z1863⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z239 65),Z4791,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1187,Z6308,Z1187,Z1187⟩,⟨Z2079,Z7533,Z2079,Z2079⟩,(R u107 Z3037 107)⟩,⟨⟨(R u26 Z475 26),Z5001,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1394,Z6842,Z1394,Z1394⟩,⟨(R u107 Z2270 107),(R Z7796 u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3434⟩,⟨⟨(R Z773 u80 80),Z5362,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1592,(R Z7003 u70 70),Z1592,Z1592⟩,(R u113 Z2511 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4394,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z5707 u62 62) u126 126),Z1091,Z1091⟩,⟨(R u109 Z1930 109),Z7406,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2785 u126 126)⟩,⟨⟨Z328,(R (R Z4824 u62 62) u126 126),Z328,Z328⟩,⟨(R (R (R u24 Z1223 24) u32 32) u56 56),Z6426,(R (R (R u24 Z1223 24) u32 32) u56 56),(R (R (R u24 Z1223 24) u32 32) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7597,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3077⟩,⟨⟨(R u107 Z547 107),Z5050,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,(R Z6891 u70 70),Z1423,Z1423⟩,(R u109 Z2314 109),Z3506⟩,⟨⟨(R u26 Z894 26),(R (R Z5429 u62 62) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1617,(R (R Z7035 u70 70) u128 128),Z1617,Z1617⟩,(R u49 Z2528 49),Z3762⟩⟩,⟨⟨⟨Z161,(R Z4612 u124 124),Z161,Z161⟩,⟨(R u24 Z1111 24),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1991 u70 70),Z7436,(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u120 Z2867 120)⟩,⟨⟨Z351,(R (R Z4887 u62 62) u126 126),Z351,Z351⟩,⟨(R u26 Z1309 26),Z6594,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2204,Z7692,Z2204,Z2204⟩,Z3252⟩,⟨⟨Z606,(R (R Z5233 u62 62) u126 126),Z606,Z606⟩,⟨Z1492,(R Z6940 u70 70),Z1492,Z1492⟩,(R u45 Z2334 45),Z3569⟩,⟨⟨Z970,Z5481,Z970,Z970⟩,⟨Z1742,Z7139,Z1742,Z1742⟩,(R u49 Z2576 49),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4042 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),Z5531,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1833,Z7223,Z1833,Z1833⟩,(R u120 Z2661 120)⟩,⟨⟨Z190,(R (R Z4749 u62 62) u126 126),Z190,Z190⟩,⟨(R u24 Z1157 24),(R Z6064 u70 70),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2049,Z7474,Z2049,Z2049⟩,(R u26 Z2962 26)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z4954,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1330 26),Z6788,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2241 107),Z7773,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3352⟩,⟨⟨(R u78 Z703 78),Z5302,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u78 Z1553 78),(R Z6982 u70 70),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R (R Z2484 u80 80) u128 128),Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4337,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z5586 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1879,(R Z7264 u128 128),Z1879,Z1879⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z269 u14 14),Z4798,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1191,Z6336,Z1191,Z1191⟩,⟨Z2086,Z7552,Z2086,Z2086⟩,(R u107 Z3045 107)⟩,⟨⟨(R u78 Z492 78),(R Z5009 u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,Z6853,Z1407,Z1407⟩,⟨(R u107 Z2277 107),(R Z7845 u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3463⟩,⟨⟨(R u16 Z784 16),(R (R Z5388 u62 62) u126 126),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u96 Z1602 96),(R Z7007 u70 70),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u113 Z2516 113),Z3713⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4414 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1096 24),(R (R Z5741 u62 62) u126 126),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1943,Z7413,Z1943,Z1943⟩,(R u120 Z2815 120)⟩,⟨⟨Z332,(R (R Z4847 u62 62) u126 126),Z332,Z332⟩,⟨(R (R (R u24 Z1227 24) u32 32) u56 56),Z6442,(R (R (R u24 Z1227 24) u32 32) u56 56),(R (R (R u24 Z1227 24) u32 32) u56 56)⟩,⟨Z2175,Z7601,Z2175,Z2175⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z556 107),Z5203,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1445 96),(R Z6904 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u109 Z2319 109),Z3524⟩,⟨⟨Z925,Z5448,Z925,Z925⟩,⟨(R u96 (R (R Z1672 u80 80) u88 88) 96),Z7071,(R u96 (R (R Z1672 u80 80) u88 88) 96),(R u96 (R (R Z1672 u80 80) u88 88) 96)⟩,(R u49 Z2532 49),Z3769⟩⟩,⟨⟨⟨Z172,Z4632,Z172,Z172⟩,⟨Z1128,(R (R Z5852 u62 62) u126 126),Z1128,Z1128⟩,⟨(R Z1995 u70 70),Z7442,(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u24 Z356 24),Z4897,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1313 26),(R Z6717 u70 70),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2212 43),Z7703,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z613 u80 80),Z5257,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1497,(R Z6944 u70 70),Z1497,Z1497⟩,(R u109 Z2360 109),Z3575⟩,⟨⟨Z984,Z5487,Z984,Z984⟩,⟨Z1756,(R Z7144 u128 128),Z1756,Z1756⟩,(R u113 Z2602 113),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5552,Z1023,Z1023⟩,⟨Z1847,Z7239,Z1847,Z1847⟩,(R Z2678 u124 124)⟩,⟨⟨Z194,Z4775,Z194,Z194⟩,⟨Z1161,Z6118,Z1161,Z1161⟩,⟨Z2056,(R Z7485 u128 128),Z2056,Z2056⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨Z429,Z4960,Z429,Z429⟩,⟨Z1371,Z6800,Z1371,Z1371⟩,⟨(R u43 Z2245 43),(R Z7781 u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3372⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (R Z5310 u62 62) u124 124) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1584,(R Z6990 u70 70),Z1584,Z1584⟩,(R u49 Z2491 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4362 u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,Z5662,Z1065,Z1065⟩,⟨Z1885,Z7281,Z1885,Z1885⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R Z273 u14 14),Z4805,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1196 u88 88),Z6350,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2090,Z7579,Z2090,Z2090⟩,Z3063⟩,⟨⟨(R u78 Z503 78),(R (R Z5027 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,Z6869,Z1411,Z1411⟩,(R u45 Z2301 45),Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5395 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1606 96),(R Z7018 u70 70),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2520 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4512,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1100,(R (R Z5752 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1962,Z7417,Z1962,Z1962⟩,(R u120 Z2820 120)⟩,⟨⟨Z336,Z4858,Z336,Z336⟩,⟨Z1280,Z6526,Z1280,Z1280⟩,⟨Z2179,Z7608,Z2179,Z2179⟩,(R u109 Z3151 109)⟩,⟨⟨Z565,Z5214,Z565,Z565⟩,⟨Z1466,(R Z6915 u70 70),Z1466,Z1466⟩,(R u109 Z2324 109),Z3546⟩,⟨⟨(R Z933 u90 90),Z5459,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R u96 (R (R Z1676 u80 80) u88 88) 96) u128 128),Z7080,(R (R u96 (R (R Z1676 u80 80) u88 88) 96) u128 128),(R (R u96 (R (R Z1676 u80 80) u88 88) 96) u128 128)⟩,(R u113 Z2552 113),Z3795⟩⟩,⟨⟨⟨Z176,(R Z4700 u124 124),Z176,Z176⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R (R Z5866 u62 62) u124 124) u126 126),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2018,Z7448,Z2018,Z2018⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨(R u16 Z364 16),Z4922,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1317 26),(R Z6725 u70 70),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2227 107),Z7716,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R (R Z3288 u32 32) u56 56) u62 62)⟩,⟨⟨(R Z617 u80 80),Z5263,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1503,(R Z6954 u70 70),Z1503,Z1503⟩,(R u45 (R u43 Z2393 43) 45),Z3591⟩,⟨⟨Z989,(R Z5496 u124 124),Z989,Z989⟩,⟨Z1775,Z7191,Z1775,Z1775⟩,(R u113 Z2613 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4246 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,Z5561,Z1030,Z1030⟩,⟨Z1856,Z7246,Z1856,Z1856⟩,(R u49 Z2694 49)⟩,⟨⟨(R u65 Z231 65),Z4779,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,Z6296,Z1167,Z1167⟩,⟨Z2067,Z7497,Z2067,Z2067⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z449 65),(R Z4976 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1385,Z6812,Z1385,Z1385⟩,⟨(R u43 Z2249 43),(R Z7790 u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3380⟩,⟨⟨Z724,Z5332,Z724,Z724⟩,⟨Z1588,(R Z6997 u70 70),Z1588,Z1588⟩,(R u113 Z2507 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5696 u62 62) u126 126),Z1077,Z1077⟩,⟨Z1889,Z7398,Z1889,Z1889⟩,(R u120 Z2764 120)⟩,⟨⟨Z310,(R (R Z4811 u62 62) u126 126),Z310,Z310⟩,⟨(R u24 Z1202 24),Z6410,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u120 Z2095 120),(R Z7587 u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z3070⟩,⟨⟨(R u43 Z522 43),Z5042,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1416 26),(R Z6877 u128 128),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u45 Z2310 45),Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5415 u62 62) u124 124) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1611,(R (R Z7030 u70 70) u128 128),Z1611,Z1611⟩,(R u49 Z2524 49),Z3756⟩⟩,⟨⟨⟨Z141,(R Z4542 u124 124),Z141,Z141⟩,⟨(R u24 Z1107 24),(R (R (R Z5814 u62 62) u124 124) u126 126),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1975,Z7421,Z1975,Z1975⟩,Z2828⟩,⟨⟨Z347,Z4876,Z347,Z347⟩,⟨(R Z1304 u90 90),Z6556,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2200,Z7628,Z2200,Z2200⟩,Z3234⟩,⟨⟨Z589,(R (R Z5220 u62 62) u126 126),Z589,Z589⟩,⟨Z1487,(R Z6935 u70 70),Z1487,Z1487⟩,(R u109 Z2328 109),Z3555⟩,⟨⟨Z958,Z5474,Z958,Z958⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7119,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2556 113),Z3813⟩⟩,⟨⟨⟨Z181,(R (R Z4704 u62 62) u126 126),Z181,Z181⟩,⟨(R u24 Z1149 24),Z5978,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2032,Z7454,Z2032,Z2032⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z368 16),Z4930,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1321 26),Z6739,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2232 107),Z7728,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3320⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5284,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1510,(R Z6961 u70 70),Z1510,Z1510⟩,(R u109 (R u107 Z2419 107) 109),Z3620⟩,⟨⟨(R u24 Z995 24),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1781,Z7196,Z1781,Z1781⟩,Z2626,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23769 ok23769)
