import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s21538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138461597726) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 105564659515436) (lf 97318121824421) (lf 97318121824421)) (node (lf 12249124504285802504260) (lf 12752027684) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1974385)) (node (node (lf 110511187370117) (lf 15033720928) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189365777) (lf 116561655005256) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632900) (lf 17181573200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248985305)) (node (node (lf 114908697059465) (lf 864770297587679248) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 1004403882979688484) (lf 1515577) (lf 1515577)) (node (lf 2056347) (lf 8707691958588081111082) (lf 2056347) (lf 2056347)) (lf 3178789)) (node (node (lf 1261716) (lf 8265006119719660945432) (lf 1261716) (lf 1261716)) (node (lf 46734412161093) (lf 6494019600652427411464) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 8781713156148537688168) (lf 16040911015) (lf 16040911015)) (lf 3211625))) (node (node (node (lf 1597587) (lf 11544059948) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 8855274919476792344620) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8191291231262545068174) (lf 11408998442) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507192107185)) (node (node (lf 11476787339) (lf 107214866579514) (lf 11476787339) (lf 11476787339)) (node (lf 62125695639569) (lf 7822284278442500816950) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104419557378146326) (lf 7674611236765148987428) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1007675)) (node (node (lf 10268876933) (lf 8855274904083629555728) (lf 10268876933) (lf 10268876933)) (node (lf 33539064487979) (lf 116010288382000) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668568) (lf 8707908131370195288106) (lf 140752589668568) (lf 140752589668568)) (lf 3506487)) (node (node (lf 417827) (lf 10603577374) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 936823494652952584) (lf 13893181639) (lf 13893181639)) (lf 16175145161) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1597486) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 13825065006) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 129754184122416) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088)) (node (node (lf 43432789811215) (lf 116561319460940) (lf 43432789811215) (lf 43432789811215)) (node (lf 11289920815357025861650) (lf 14161084424) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510288981) (lf 1062953976670814244) (lf 6510288981) (lf 6510288981)) (lf 25636585582)) (node (node (lf 1253401) (lf 7084261376612771282968) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 140753059340392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925283) (lf 8707800048277673082928) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 8264979101420431556638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485861384) (lf 96766553096206) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 13087408144))) (node (node (node (lf 1122313) (lf 12483584058) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 131953610063926) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085524113) (lf 15570108476) (lf 123709085524113) (lf 123709085524113)) (lf 16443547861)) (node (node (lf 927828394321764490) (lf 6862900443329807499280) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 135802102669491) (lf 14966669354) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 8560081975002093977638) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 972878684850667656) (lf 864774695634190360) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926222979120) (lf 134149546344456) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638241477) (lf 1044949469739221052) (lf 15638241477) (lf 15638241477)) (lf 3424599)) (node (node (lf 31339370061863) (lf 837761894768394280) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262142083443769540) (lf 855785093800067086) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584211047) (lf 954870333587488792)))) (node (node (node (node (lf 1138821) (lf 1008895937332641822) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 116559775957036) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 17181212708) (lf 61028331806735) (lf 61028331806735)) (lf 62129856913489)) (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688745) (lf 14227767372) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470204565) (lf 17181769832) (lf 134704470204565) (lf 134704470204565)) (lf 16443449529)) (node (node (lf 14027202705) (lf 102264245534736) (lf 14027202705) (lf 14027202705)) (node (lf 35737953443865) (lf 1044957720103157796) (lf 35737953443865) (lf 35737953443865)) (node (lf 6241820749) (lf 936842186350624810) (lf 6241820749) (lf 6241820749)) (lf 3309861)) (node (node (lf 157232243359758) (lf 756691601904173086) (lf 157232243359758) (lf 157232243359758)) (node (lf 97926681079912863791333380) (lf 8560054936911655288840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1908841) (lf 3260781))) (node (node (node (lf 4630585349) (lf 878301994438541356) (lf 4630585349) (lf 4630585349)) (node (lf 8560118009301034107016) (lf 927836086473424940) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712209) (lf 127554758180906) (lf 1712209) (lf 1712209)) (lf 141303419363505)) (node (node (lf 1187979) (lf 1080971125435793466) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 7822347334334842257472) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 792723698397610020) (lf 2023641) (lf 2023641)) (lf 16846315707)) (node (node (lf 2080579607) (lf 8855337954478412857360) (lf 2080579607) (lf 2080579607)) (node (lf 11585104750433446215706) (lf 1044951123838697520) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106994141370981130044981282) (lf 8560118009296671146032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244349)) (node (node (lf 1466531) (lf 100066161770526) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 140746615652360) (lf 13893165191) (lf 13893165191)) (lf 8855486620552901755048) (lf 3359103))) (node (node (node (lf 2617319431) (lf 109964249595950) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723179) (lf 837769590141796398) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418129) (lf 12752142386) (lf 62127843418129) (lf 62127843418129)) (lf 7852679219)) (node (node (lf 43433863667727) (lf 1008922877850550356) (lf 43433863667727) (lf 43433863667727)) (node (lf 1089973376620322978) (lf 1004403881100640264) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288921) (lf 8560226089090658467876) (lf 6510288921) (lf 6510288921)) (lf 2105569)) (node (node (lf 10330573028832560988180) (lf 8855148807692109463576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864796144299327646) (lf 90169080578056) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315726437) (lf 1153049059767681072) (lf 7315726437) (lf 7315726437)) (lf 3391821)) (node (node (lf 127005875314855) (lf 927833887449923624) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 134149948997646) (lf 128107132035271) (lf 128107132035271)) (lf 62129722712141) (lf 1008913528579162128))) (node (node (node (lf 40134926016521) (lf 13087801408) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189316623) (lf 113262180548666) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322158224) (lf 2097212) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 974951)) (node (node (lf 26939175854089) (lf 6862945479326081286160) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107859607) (lf 14966784056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007691) (lf 882809991709884454) (lf 1007691) (lf 1007691)) (lf 3457297)) (node (node (lf 2080595979) (lf 102264782405656) (lf 2080595979) (lf 2080595979)) (node (lf 141300197695665) (lf 6493992579054663139336) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676901) (lf 140753058463804) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 57728185999399) (lf 7600959370658021179432) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769480) (lf 1071961174449176590) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960495) (lf 1080971123154092056)))) (node (node (node (node (lf 1138823) (lf 11275624488) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 7379517379178834346028) (lf 128104447402121) (lf 128104447402121)) (node (lf 12322920481182758518798) (lf 11140562982) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 62129722695729)) (node (node (lf 7379454313395251101828) (lf 878304194132918326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416605737) (lf 123159127523406) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098995421161226388) (lf 6494001601647080685604) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153056760913526968)) (node (node (lf 12013707411) (lf 113259361976336) (lf 12013707411) (lf 12013707411)) (node (lf 101717107875993) (lf 1004399485067329574) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 1062953977073467434) (lf 1843297) (lf 1843297)) (lf 3309863)) (node (node (lf 999886538786652302) (lf 7600815249972386922526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125907571875973) (lf 792708305234821128) (lf 125907571875973) (lf 125907571875973)) (lf 13282128667113555558440) (lf 3375473))) (node (node (node (lf 1122437) (lf 107213927055404) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 8265069181109560524844) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523155985) (lf 17181261866) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856689)) (node (node (lf 11611021445) (lf 954870336271843392) (lf 11611021445) (lf 11611021445)) (node (lf 132504104607913) (lf 1080973869248512072) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 828752495416639524) (lf 1728663) (lf 1728663)) (lf 17248985325)) (node (node (lf 10671562903) (lf 8265069165716397735952) (lf 10671562903) (lf 10671562903)) (node (lf 1126004372998078634) (lf 1044957721445335096) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 936845484885508144) (lf 1876163) (lf 1876163)) (lf 3408193)) (node (node (lf 10773348921001831055364) (lf 10603823134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120453641) (lf 8781532959386884407304) (lf 44535120453641) (lf 44535120453641)) (lf 7449960491) (lf 3473791))) (node (node (node (lf 11208302727) (lf 123158389325870) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723173) (lf 1080977167783411758) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192721) (lf 12752191544) (lf 62128917192721) (lf 62128917192721)) (lf 2007157)) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796967) (lf 14966439950) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777877) (lf 1153049058962374692) (lf 1777877) (lf 1777877)) (lf 17248821441)) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550622) (lf 97865662087176) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852630117) (lf 140750240497714) (lf 7852630117) (lf 7852630117)) (lf 3457359)) (node (node (lf 1035920284480454790) (lf 105564391079976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 8781397854696597929998) (lf 128107132035269) (lf 128107132035269)) (lf 16175177963) (lf 774708756306296856))) (node (node (node (lf 84122371432583) (lf 622627) (lf 84122371432583) (lf 84122371432583)) (node (lf 61026049810471) (lf 109964048269376) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080987069898621072) (lf 15973466222) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023655)) (node (node (lf 1225023080250851336) (lf 8855193839290336739344) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418983) (lf 1827006) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 6789194546121779052586) (lf 1827019) (lf 1827019)) (lf 3424537)) (node (node (lf 1269899) (lf 113259898847256) (lf 1269899) (lf 1269899)) (node (lf 140750441922736) (lf 8560027915313891016712) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 1099009163713740910) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 57727649128485) (lf 8855446054063609479208) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 93468420816916) (lf 15772278987) (lf 15772278987)) (lf 132507192090831) (lf 878296495940796446)))) (node (node (node (node (lf 1204363) (lf 1008898686447255592) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 7379535393577343860780) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967695) (lf 130853024677926) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488242360368)) (node (node (lf 1171595) (lf 954870335600754742) (lf 1171595) (lf 1171595)) (node (lf 62126769446957) (lf 131956428636256) (lf 62126769446957) (lf 62126769446957)) (node (lf 729111) (lf 6789167521225479897124) (lf 729111) (lf 729111)) (lf 1153055660596461752)) (node (node (lf 46730922074131) (lf 6863008529720864587792) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953526425) (lf 1071979318001647654) (lf 12953526425) (lf 12953526425)) (node (lf 193520556802128) (lf 8560172049193664806954) (lf 193520556802128) (lf 193520556802128)) (lf 3522863)) (node (node (lf 8191210140077751713934) (lf 6862963501421172195358) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276495052932) (lf 828737102253850632) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15638257833) (lf 3228021))) (node (node (node (lf 1220741) (lf 1008913530458210348) (lf 1220741) (lf 1220741)) (node (lf 8633913990596238000266) (lf 12482723886) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 12752126000) (lf 62128917192783) (lf 62128917192783)) (lf 141303419314353)) (node (node (lf 1171471) (lf 927851487487967304) (lf 1171471) (lf 1171471)) (node (lf 1080969475564863656) (lf 1008919572671742028) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 936838887815741476) (lf 2023623) (lf 2023623)) (lf 16779215084)) (node (node (lf 12282159251) (lf 6346391613663047041048) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026797) (lf 130856850538606) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 1062953977476120624) (lf 1892547) (lf 1892547)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 131951999451166) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 1153049057083326472) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 107214597963811))) (node (node (node (lf 13355835527) (lf 12215148598) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 12214435894) (lf 11879686309) (lf 11879686309)) (node (lf 114912858284177) (lf 17181376568) (lf 114912858284177) (lf 114912858284177)) (lf 2007283)) (node (node (lf 113810124955783) (lf 8264825971336519286800) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512781245968597014) (lf 140752454795278) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15101272217) (lf 6494019617145101828134) (lf 15101272217) (lf 15101272217)) (lf 141303419248833)) (node (node (lf 828746454143238280) (lf 774702703892070424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187618913452080) (lf 107761266884616) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7852564517) (lf 17181425724) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 26940786663461) (lf 123156577386536) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 792711603769704462) (lf 128106595131529) (lf 128106595131529)) (lf 16175177901) (lf 13087473688))) (node (node (node (lf 110511187370119) (lf 13826023502) (lf 110511187370119) (lf 110511187370119)) (node (lf 11142328842871013425166) (lf 123158187999296) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1990867) (lf 127557308317776) (lf 1990867) (lf 1990867)) (lf 16577896633)) (node (node (lf 9731956873) (lf 7379472327789397770256) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 2097375) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 8560081977201117233194) (lf 2056403) (lf 2056403)) (lf 3440927)) (node (node (lf 12550660251) (lf 6863008534118911098904) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 6789149491433807593480) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 8781695128555888640080) (lf 16040927463) (lf 16040927463)) (lf 3162467)) (node (node (lf 31339370061833) (lf 94563100639276) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947140) (lf 93469494558756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1080995317913796814) (lf 819744752982736926))))) (node (node (node (node (node (lf 90119) (lf 89620801486878) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 109962706092076) (lf 101716168335525) (lf 101716168335525)) (node (lf 1695823) (lf 114360215797796) (lf 1695823) (lf 1695823)) (lf 62129856946281)) (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (node (lf 62125695688749) (lf 123158724870216) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 129757942218856) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17248985273)) (node (node (lf 114910844559503) (lf 927820693310390288) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558569) (lf 116009483075620) (lf 35737953558569) (lf 35737953558569)) (node (lf 1126021966727823514) (lf 1153022671085568042) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3195173)) (node (node (lf 1302559) (lf 1008889885857775640) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 765686707470549000) (lf 55531042054213) (lf 55531042054213)) (lf 16577781927) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 11543273516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 900814488574951468) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8781650092566125297806) (lf 12752076842) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192074449)) (node (node (lf 13624270987) (lf 954870335869190202) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446929) (lf 7822320309438543102010) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777875) (lf 8560054952304818077732) (lf 1777875) (lf 1777875)) (lf 2056435)) (node (node (lf 14295441557) (lf 8855301925681393827856) (lf 14295441557) (lf 14295441557)) (node (lf 33539064487963) (lf 116011228856368) (lf 33539064487963) (lf 33539064487963)) (node (lf 140752589668560) (lf 8781713122063677227050) (lf 140752589668560) (lf 140752589668560)) (lf 3227961)) (node (node (lf 1351843) (lf 819741997224280094) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 1044909887320457224) (lf 15503794375) (lf 15503794375)) (lf 16175145129) (lf 3187075))) (node (node (node (lf 13221798021) (lf 107214597963822) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416811) (lf 14227767342) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388905489) (lf 130853695766576) (lf 44535388905489) (lf 44535388905489)) (lf 9445818464106941382832)) (node (node (lf 43433863553039) (lf 123158389325900) (lf 43433863553039) (lf 43433863553039)) (node (lf 102816619585683) (lf 1004392885984198664) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 7674728330355460833316) (lf 5973385289) (lf 5973385289)) (lf 25636552814)) (node (node (lf 31337759285257) (lf 7379409281792660979736) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115691405471) (lf 140753059438696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990851) (lf 8781587024572645507120) (lf 1990851) (lf 1990851)) (lf 3408201)) (node (node (lf 88859811120682653817520134) (lf 7822284265248361283614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 9529950222) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 878301992559493136))) (node (node (node (lf 40133852209157) (lf 12482797626) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941189349415) (lf 105565599039546) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178546321) (lf 15838576700) (lf 132505178546321) (lf 132505178546321)) (lf 2023543)) (node (node (lf 927828394321764486) (lf 8264852992934283558928) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015777091751) (lf 14161412144) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 1153018272770555942) (lf 1007709) (lf 1007709)) (lf 3293449)) (node (node (lf 972878684850651272) (lf 83567984361496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115691389105) (lf 17180983304) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241445) (lf 1062963868517138492) (lf 15638241445) (lf 15638241445)) (lf 3490135)) (node (node (lf 26940786663433) (lf 8265006128515753967656) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 8781478919489890746382) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7584211023) (lf 1008895936929988632)))) (node (node (node (node (lf 1204357) (lf 1008913529518686238) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 123156845821996) (lf 128104984289447) (lf 128104984289447)) (node (lf 12322920481182758551622) (lf 93469628776486) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 62129856913457)) (node (node (lf 110512261243017) (lf 16107044931) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622097) (lf 15033172044) (lf 35737416622097) (lf 35737416622097)) (node (lf 1098997070630109380) (lf 130857722298476) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 17248886969)) (node (node (lf 936845489248256136) (lf 105562780467216) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1405158271937331224) (lf 1062965521542905892) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843423) (lf 1044928579018129450) (lf 1843423) (lf 1843423)) (lf 3326245)) (node (node (lf 157232243326990) (lf 92369580261406) (lf 157232243326990) (lf 157232243326990)) (node (lf 97926681115941660810297348) (lf 8707628889501600137224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129453998121) (lf 3162479))) (node (node (node (lf 2483200005) (lf 837764099630121004) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 954857684640301100) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523156041) (lf 129753781469226) (lf 44535523156041) (lf 44535523156041)) (lf 132507191877809)) (node (node (lf 11611021451) (lf 900827140743299136) (lf 11611021451) (lf 11611021451)) (node (lf 132504104607917) (lf 8265096213702441074752) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 8560081973902582349860) (lf 1777815) (lf 1777815)) (lf 16846250171)) (node (node (lf 3691192343) (lf 927820693310636048) (lf 3691192343) (lf 3691192343)) (node (lf 105015911211163) (lf 1044957720908464176) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892581) (lf 8707691961886615994416) (lf 1892581) (lf 1892581)) (lf 3277117)) (node (node (lf 10773096719422698307588) (lf 102265185058846) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503777927) (lf 882809989696618504) (lf 15503777927) (lf 15503777927)) (lf 1925227) (lf 3383707))) (node (node (node (lf 2617368583) (lf 13086851118) (lf 2617368583) (lf 2617368583)) (node (lf 33538393350181) (lf 927843783054671918) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 114361155321906) (lf 62128917192777) (lf 62128917192777)) (lf 16443662515)) (node (node (lf 81605370723237347941498886) (lf 1080980471888609364) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1089971177395601554) (lf 1044957718224109576) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 8707800041680603316260) (lf 5973286937) (lf 5973286937)) (lf 2105537)) (node (node (lf 84628054252196339615170568) (lf 92369177608216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565935583414) (lf 91268592222216) (lf 105565935583414) (lf 105565935583414)) (node (lf 7852597349) (lf 8781713125362212110384) (lf 7852597349) (lf 7852597349)) (lf 3457357)) (node (node (lf 127005875298439) (lf 1008898681950552104) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 17181032462) (lf 114912455614601) (lf 114912455614601)) (lf 62129722662989) (lf 1080971122617221136))) (node (node (node (lf 40134926082057) (lf 13422362659) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026184060967) (lf 116560715481146) (lf 61026184060967) (lf 61026184060967)) (node (lf 1080978823360086160) (lf 13960200272) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 974903)) (node (node (lf 44531361898505) (lf 7084306408210998558736) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669479) (lf 1728572) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 1153035864956862502) (lf 614427) (lf 614427)) (lf 3522833)) (node (node (lf 3959676955) (lf 105563317338136) (lf 3959676955) (lf 3959676955)) (node (lf 106115624272048) (lf 6789140484234552836104) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 1071986461069115452) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 57727112241161) (lf 8265042157312772997160) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 7674728318260832927758) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449927759) (lf 756694358199435294)))) (node (node (node (node (lf 1204359) (lf 13087604776) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 819749695282135084) (lf 101716705222821) (lf 101716705222821)) (node (lf 12322920480632667160590) (lf 12752044070) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 62129722499121)) (node (node (lf 7379454317793767399558) (lf 878307492667850806) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055115281) (lf 131955220676686) (lf 26941055115281) (lf 26941055115281)) (node (lf 729171) (lf 8560036937906308562980) (lf 729171) (lf 729171)) (lf 1153056760913395896)) (node (node (lf 12013723795) (lf 116557896908816) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 1004403883113906214) (lf 12416639145) (lf 12416639145)) (node (lf 1585320401323098192) (lf 1071961176328224810) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3326247)) (node (node (lf 999903581552459926) (lf 7822176178857304195102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 7231916385199915925512) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16175145191) (lf 3457393))) (node (node (node (lf 10000343173) (lf 927836092177694764) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 8855364991469339918380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750412361) (lf 97868346441776) (lf 53331750412361) (lf 53331750412361)) (lf 141303419347153)) (node (node (lf 1417361) (lf 1008913531800387648) (lf 1417361) (lf 1417361)) (node (lf 132503030800529) (lf 8265069196502723313736) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 8560118002699601379364) (lf 1827015) (lf 1827015)) (lf 140754267570412)) (node (node (lf 10268893319) (lf 8855364976076177129488) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 122609505796156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 1044931877553012784) (lf 1876131) (lf 1876131)) (lf 3440961)) (node (node (lf 10773348923200854310916) (lf 113260301500446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874309) (lf 8707800026287440527368) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3506559))) (node (node (node (lf 13355786375) (lf 131952334995502) (lf 13355786375) (lf 13355786375)) (node (lf 11879686315) (lf 102266795671606) (lf 11879686315) (lf 11879686315)) (node (lf 101553901283135817486237712) (lf 114361557975096) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 204517015437412)) (node (node (lf 113809185431687) (lf 6715299469142098378768) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437233557518980268054) (lf 1004393985898496014) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14564368537) (lf 8781713118765142343716) (lf 14564368537) (lf 14564368537)) (lf 17248952545)) (node (node (lf 101715094462601) (lf 6715389545532692463640) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015844192414) (lf 101164197019656) (lf 105015844192414) (lf 105015844192414)) (node (lf 7315693637) (lf 140749836877880) (lf 7315693637) (lf 7315693637)) (lf 3539279)) (node (node (lf 8486322021408760414342) (lf 109962437656616) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 765690006005432334) (lf 114912455598217) (lf 114912455598217)) (lf 132507057873069) (lf 878296495538143256))) (node (node (node (lf 92918464454791) (lf 1335372) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026049810447) (lf 12885524544) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 2097342) (lf 696403) (lf 696403)) (lf 2023607)) (node (node (lf 1225023082331250702) (lf 94567664025616) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 135802505322663) (lf 14161674320) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 792726996932493354) (lf 2056415) (lf 2056415)) (lf 3522841)) (node (node (lf 1532059) (lf 116558433779736) (lf 1532059) (lf 1532059)) (node (lf 140750441873584) (lf 8707601867903835865096) (lf 140750441873584) (lf 140750441873584)) (node (lf 7449944167) (lf 8707800059272789360708) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 31338833158153) (lf 11543101484) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 9932603412) (lf 13893197963) (lf 13893197963)) (lf 132507192058063) (lf 107212987285534)))) (node (node (node (node (lf 1335435) (lf 1008913530189774888) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 837764093791649836) (lf 128105521160357) (lf 128105521160357)) (node (lf 113813078204559) (lf 17181229094) (lf 113813078204559) (lf 113813078204559)) (lf 13577312604388730732592)) (node (node (lf 1269899) (lf 1008906383028650038) (lf 1269899) (lf 1269899)) (node (lf 62125695672337) (lf 837769591349788726) (lf 62125695672337) (lf 62125695672337)) (node (lf 974919) (lf 765702100633337892) (lf 974919) (lf 974919)) (lf 2056315)) (node (node (lf 46730922074117) (lf 7379517363785671557136) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416524441) (lf 1004417077522071594) (lf 12416524441) (lf 12416524441)) (node (lf 193520556769360) (lf 8707746001783609655338) (lf 193520556769360) (lf 193520556769360)) (lf 3309875)) (node (node (lf 303139) (lf 774706002426953758) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8560117987306438590472) (lf 1630279) (lf 1630279)) (lf 128108608430249) (lf 3277173))) (node (node (node (lf 1351813) (lf 1080958479508570156) (lf 1351813) (lf 1351813)) (node (lf 1053944578863022218) (lf 12885426222) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412305) (lf 107763951239216) (lf 53331750412305) (lf 53331750412305)) (lf 141303419117745)) (node (node (lf 25839664226315) (lf 954873085252239432) (lf 25839664226315) (lf 25839664226315)) (node (lf 1080961228892078224) (lf 1080977167783411788) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1630359) (lf 1044925280483246116) (lf 1630359) (lf 1630359)) (lf 17181868268)) (node (node (lf 10671546503) (lf 86871619387416) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670715281452) (lf 1004417079266902084) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1892515) (lf 7674728336952530599984) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 1026913085091496068) (lf 6863008537417445982238) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 90169483231246) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 734173610343907344))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577765) (lf 113261912113206) (lf 130304007577765) (lf 130304007577765)) (node (lf 132506252353743) (lf 1556540) (lf 132506252353743) (lf 132506252353743)) (lf 16443662549)) (node (node (lf 711647915559436422) (lf 8855121781696298680336) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015777091763) (lf 14161313828) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777865) (lf 765703200144965670) (lf 1777865) (lf 1777865)) (lf 3227907)) (node (node (lf 972861642219094152) (lf 7600833261072361553944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187618913452080) (lf 114358336749576) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 936856480001851452) (lf 6778560549) (lf 6778560549)) (lf 3473749)) (node (node (lf 31338833174565) (lf 131952670539816) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668971721) (lf 855780695753490446) (lf 128107668971721) (lf 128107668971721)) (lf 15906676909) (lf 878307490654584856))) (node (node (node (lf 110512261111943) (lf 14228414548) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 129756331606096) (lf 1728659) (lf 1728659)) (lf 17249001705)) (node (node (lf 11879456911) (lf 8855211853688846254096) (lf 11879456911) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 1004393987374891044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 8781442906086034505770) (lf 1728667) (lf 1728667)) (lf 3473695)) (node (node (lf 12550627475) (lf 7084369463003828371480) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 747672308961034248) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1153049061915164752) (lf 16577798375) (lf 16577798375)) (lf 3195235)) (node (node (lf 57728186064937) (lf 1008900880973807660) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249052440094493458500) (lf 96768029491236) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 131957436268750) (lf 878301993499017246))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212987531294) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 11543347244) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028331806791) (lf 127554355527716) (lf 61028331806791) (lf 61028331806791)) (lf 62129856946257)) (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (node (lf 35737416622121) (lf 131954818023496) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 130857453863016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443580633)) (node (node (lf 11879456905) (lf 1080943082922688528) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558553) (lf 950373881590972452) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321749) (lf 104465013637162) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 1288046537603203086) (lf 1080947480969445400) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 55531042086981) (lf 7231889363602151653384) (lf 55531042086981) (lf 55531042086981)) (lf 15503777959) (lf 3342697))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (node (lf 8560081976655523119240) (lf 8265042159511796252716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8781650092566125265038) (lf 107763548586026) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192074417)) (node (node (lf 11476885643) (lf 1008908582051905594) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766697) (lf 1080966172667117626) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 1153014974101405732) (lf 1827033) (lf 1827033)) (lf 2056427)) (node (node (lf 14295408773) (lf 900799095412162576) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232299) (lf 122608298623024) (lf 67624059232299) (lf 67624059232299)) (node (lf 876647) (lf 1153052357899960362) (lf 876647) (lf 876647)) (lf 3391803)) (node (node (lf 1368227) (lf 1008893184392413214) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 1062924286098374664) (lf 13490512007) (lf 13490512007)) (lf 132506789159081) (lf 3219847))) (node (node (node (lf 1105927) (lf 107214866432046) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 15033172014) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192781) (lf 134152230699056) (lf 62128917192781) (lf 62128917192781)) (lf 9445818463007429755056)) (node (node (lf 43432789794827) (lf 131954482479180) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 950356287525617672) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385241) (lf 8560172045895129923620) (lf 5973385241) (lf 5973385241)) (lf 210014909153390)) (node (node (lf 10330428896601853558792) (lf 711652309108768792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691372703) (lf 78074452492296) (lf 106115691372703) (lf 106115691372703)) (node (lf 1597603) (lf 8707908134668730171440) (lf 1597603) (lf 1597603)) (lf 3424585)) (node (node (lf 88859811120685952352403462) (lf 94569274638376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 114358739402766) (lf 128106595147973) (lf 128106595147973)) (lf 9224444023324234301610) (lf 878307490117713936))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189349391) (lf 109963645616186) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353681) (lf 15972810812) (lf 132506252353681) (lf 132506252353681)) (lf 974963)) (node (node (lf 927828394254614662) (lf 756683905322778640) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105015777091735) (lf 14966718512) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 1153022670817132582) (lf 761883) (lf 761883)) (lf 3244303)) (node (node (lf 1269787) (lf 1008889885857529880) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 6125057697579801018376) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 140751447654460) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 57727649128487) (lf 8855301938875533361192) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 882783596854083598) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7584210991) (lf 1008913529116033048)))) (node (node (node (node (lf 1335429) (lf 1080971123556745246) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 131952938975276) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322785372643846045710) (lf 96768163708966) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 62129856716849)) (node (node (lf 6198790635083801870468) (lf 16107724912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446959) (lf 16107044940) (lf 62126769446959) (lf 62126769446959)) (node (lf 972894631594852500) (lf 17181802604) (lf 972894631594852500) (lf 972894631594852500)) (lf 15638143161)) (node (node (lf 1204243) (lf 109960827043856) (lf 1204243) (lf 1204243)) (node (lf 106115288719513) (lf 140751649669156) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827023) (lf 1071950177185005610) (lf 1827023) (lf 1827023)) (lf 3162407)) (node (node (lf 1288046537603203086) (lf 6862945487022662680606) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 125908377215173) (lf 1153014972222357512) (lf 125908377215173) (lf 125908377215173)) (lf 13282160193960349040680) (lf 3285391))) (node (node (node (lf 4630683653) (lf 878304193461829676) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 1008900880974053420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412365) (lf 130853293113386) (lf 53331750412365) (lf 53331750412365)) (lf 141303419347177)) (node (node (lf 1417355) (lf 107215269232704) (lf 1417355) (lf 1417355)) (node (lf 132503030833297) (lf 927851479636213832) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 1153018272636338212) (lf 1728711) (lf 1728711)) (lf 17249034477)) (node (node (lf 3691241495) (lf 1008885487811264528) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 1062965522348212272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925349) (lf 104465416290352) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 10773348923201055662114) (lf 105563719991326) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8486430125394151096454) (lf 7674728314962298044424) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449976939) (lf 3408255))) (node (node (node (lf 9597689991) (lf 116561319460910) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 954868679756480558) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 127555295051826) (lf 53331750363153) (lf 53331750363153)) (lf 16846315699)) (node (node (lf 87420906365067) (lf 1080987068958376032) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089973376418857106) (lf 140751649439752) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 15101272277) (lf 8707908128071660404772) (lf 15101272277) (lf 15101272277)) (lf 17248952545)) (node (node (lf 10330573028832560988168) (lf 7379454317788934766616) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 864796144299327646) (lf 93467615510536) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 1153051258790969392) (lf 7047258181) (lf 7047258181)) (lf 3359055)) (node (node (lf 819747502366670982) (lf 100066832859176) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 8560027918612425900046) (lf 128106595147913) (lf 128106595147913)) (lf 62129722466349) (lf 734173610880778264))) (node (node (node (lf 79791760605864921497911300) (lf 13423108168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026184060943) (lf 123157785346106) (lf 61026184060943) (lf 61026184060943)) (node (lf 1080987069898670224) (lf 15570813032) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986798647)) (node (node (lf 44533509398543) (lf 756683907336044560) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642841239) (lf 1826876) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007643) (lf 1153049059096592422) (lf 1007643) (lf 1007643)) (lf 3375385)) (node (node (lf 1302683) (lf 109961363914776) (lf 1302683) (lf 1302683)) (node (lf 1153027620231119024) (lf 738665109706276872) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 936856487383924804) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 31339370061861) (lf 1008898681950797864) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 8781587005880947834894) (lf 1663051) (lf 1663051)) (lf 7449731119) (lf 878294296917508126)))) (node (node (node (node (lf 1335431) (lf 878301994170105896) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 7600878308063751618604) (lf 97318121808009) (lf 97318121808009)) (node (lf 131405666967755) (lf 114360350015526) (lf 131405666967755) (lf 131405666967755)) (lf 62129454063665)) (node (node (lf 7379454317793767399556) (lf 900827140072210486) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (node (lf 729159) (lf 1153012775078117412) (lf 729159) (lf 729159)) (lf 1108019664322756792)) (node (node (lf 7748434236364146507923) (lf 123154966773776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 122608298541094) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401323098192) (lf 140750240432170) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162411)) (node (node (lf 999903581552459918) (lf 774706000413687838) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 8560081958509419560968) (lf 954873085387358340) (lf 954873085387358340)) (lf 132506789404841) (lf 3482023))) (node (node (node (lf 11074084997) (lf 927848737165393964) (lf 11074084997) (lf 11074084997)) (node (lf 1053944578930204834) (lf 8855446056262632734764) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62127843434569) (lf 101166881374256) (lf 62127843434569) (lf 62127843434569)) (lf 141303419347121)) (node (node (lf 1417349) (lf 1080971125838446656) (lf 1417349) (lf 1417349)) (node (lf 132504104607889) (lf 8855365006862502707272) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 1153022670682914852) (lf 2023647) (lf 2023647)) (lf 17181917428)) (node (node (lf 12282175639) (lf 8855446040869469945872) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998013082) (lf 129756532932668) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 1098975073886765104) (lf 1925351) (lf 1925351)) (lf 3473729)) (node (node (lf 774711505958748292) (lf 116558836432926) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 1153035862943596552) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 3539327))) (node (node (node (lf 10134610055) (lf 131954482479150) (lf 10134610055) (lf 10134610055)) (node (lf 11611234469) (lf 105565330604086) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573321) (lf 127555697705016) (lf 123709085573321) (lf 123709085573321)) (lf 1675403390463279188)) (node (node (lf 113810124972175) (lf 6862873421732043227152) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512781245968695334) (lf 122608298344462) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 15101272265) (lf 1153051257985663012) (lf 15101272265) (lf 15101272265)) (lf 17248952513)) (node (node (lf 101715094446217) (lf 6862963498122637312024) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 9127297032) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1153049060304551992) (lf 7315693605) (lf 7315693605)) (lf 3244369)) (node (node (lf 1035927981061849222) (lf 11274911784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 855777397218557966) (lf 128107668906181) (lf 128107668906181)) (lf 15906726061) (lf 107212584632344))) (node (node (node (lf 110510650499207) (lf 1597516) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 113262583201856) (lf 61026049777679) (lf 61026049777679)) (node (lf 1745107) (lf 114362363281476) (lf 1745107) (lf 1745107)) (lf 16577880247)) (node (node (lf 10035389090457605750792) (lf 6715389541134645952528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7010591510958326464662) (lf 14966980688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 855780697632538666) (lf 1826971) (lf 1826971)) (lf 3359007)) (node (node (lf 10671579283) (lf 123155503644696) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 1153011673687425032) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 8707908145663846449220) (lf 7047274535) (lf 7047274535)) (lf 3514795)) (node (node (lf 57728185999397) (lf 819749693805674540) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 792714902304587796) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1080995317913796814) (lf 10940039198)))) (node (node (node (node (lf 1597579) (lf 94568939110444) (lf 1597579) (lf 1597579)) (node (lf 101716705222793) (lf 7600896322462261133356) (lf 101716705222793) (lf 101716705222793)) (node (lf 131405532717199) (lf 96768432144426) (lf 131405532717199) (lf 131405532717199)) (lf 141303419363565)) (node (node (lf 1400971) (lf 1008913531129298998) (lf 1400971) (lf 1400971)) (node (lf 35737416572945) (lf 7822257256844736544822) (lf 35737416572945) (lf 35737416572945)) (node (lf 581655) (lf 855777398694952996) (lf 581655) (lf 581655)) (lf 1007731)) (node (node (lf 10268876947) (lf 8264961079325340647440) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495894168) (lf 950360688256548912) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1153045214564909264) (lf 8560226092389193351210) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3359031)) (node (node (lf 319523) (lf 7600833264370896437278) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 1153022668803866632) (lf 5302198343) (lf 5302198343)) (lf 16175145189) (lf 3342709))) (node (node (node (lf 1613957) (lf 1080971124496269356) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 13422362670) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 114361021104176) (lf 62127843434513) (lf 62127843434513)) (lf 9445818464107210014928)) (node (node (lf 25839664226311) (lf 1008916280780783688) (lf 25839664226311) (lf 25839664226311)) (node (lf 1080969475564863632) (lf 1080987063388209228) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 1071946878650122276) (lf 2023575) (lf 2023575)) (lf 210014909153390)) (node (node (lf 12282224791) (lf 6715326495137909162008) (lf 12282224791) (lf 12282224791)) (node (lf 173726931304492) (lf 1071972723750453328) (lf 173726931304492) (lf 173726931304492)) (node (lf 1990891) (lf 1153029268558086192) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 7084369466302363254814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 91268994875406) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943819) (lf 107212047761424))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (node (lf 15906250925) (lf 116560447045686) (lf 15906250925) (lf 15906250925)) (node (lf 132505178595473) (lf 13153894460) (lf 132505178595473) (lf 132505178595473)) (lf 2007269)) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101717107957927) (lf 14966620196) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 6567833615037838524454) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 972878684850667668) (lf 8855211858086892765208) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926223011896) (lf 127552476479496) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906709733) (lf 1044942872669356092) (lf 15906709733) (lf 15906709733)) (lf 3539285)) (node (node (lf 22542605918217) (lf 6863008542915004121128) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013001) (lf 8781442890692871716878) (lf 119311039013001) (lf 119311039013001)) (lf 1080994218402152620) (lf 900827138058944536))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189365801) (lf 13422395464) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 130855843250256) (lf 1744981) (lf 1744981)) (lf 17249001657)) (node (node (lf 14026940559) (lf 9664053264) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651826838) (lf 950356289404665892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 1153018273038991402) (lf 2056395) (lf 2056395)) (lf 3490079)) (node (node (lf 12550627467) (lf 8264961083723387158552) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 8781713142954398154832) (lf 15638257863) (lf 15638257863)) (lf 3309923)) (node (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285802504266) (lf 101166076067876) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 131957436235982) (lf 878304192522305566))))) (node (node (node (node (node (lf 1106053) (lf 954870333990141982) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 113261241024556) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523106831) (lf 129753378816036) (lf 44535523106831) (lf 44535523106831)) (lf 62129856946225)) (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189333009) (lf 13825065036) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771093) (lf 134155988795496) (lf 134704738771093) (lf 134704738771093)) (lf 16443580601)) (node (node (lf 14026940553) (lf 100065222246416) (lf 14026940553) (lf 14026940553)) (node (lf 31339772715033) (lf 1004417077119418404) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321741) (lf 882798990016872490) (lf 6510321741) (lf 6510321741)) (lf 3260709)) (node (node (lf 157232243359766) (lf 8855446045267516456984) (lf 157232243359766) (lf 157232243359766)) (node (lf 46734412128261) (lf 7674611221371986198536) (lf 46734412128261) (lf 46734412128261)) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 2483101701) (lf 819749701120606252) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 8855337969871575646252) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092016033906830) (lf 114360618450986) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419363537)) (node (node (lf 13624500363) (lf 1008913531397734458) (lf 13624500363) (lf 13624500363)) (node (lf 132503030833321) (lf 7822320312737077985344) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 6789194542823244169252) (lf 1777863) (lf 1777863)) (lf 2056379)) (node (node (lf 954846693886673028) (lf 8265042144118633463824) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439015923739) (lf 950373882396278832) (lf 32439015923739) (lf 32439015923739)) (node (lf 942183) (lf 828759092486406192) (lf 942183) (lf 942183)) (lf 3195197)) (node (node (lf 1400995) (lf 1080950779504082974) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1071931485487333384) (lf 15503843527) (lf 15503843527)) (lf 15638012073) (lf 3416479))) (node (node (node (lf 1006706695) (lf 107215269134382) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964965) (lf 16107044910) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 17181311024) (lf 53331750395921) (lf 53331750395921)) (lf 1990771)) (node (node (lf 43432789794823) (lf 1008919579315667022) (lf 43432789794823) (lf 43432789794823)) (node (lf 837769598262853778) (lf 1004399483054063624) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510288969) (lf 8707745998485074772004) (lf 6510288969) (lf 6510288969)) (lf 2105585)) (node (node (lf 10330573011789929414664) (lf 7822131139562495524888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911309471) (lf 639585917903945736) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 8781695110963702595632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375437)) (node (node (lf 100616656707719) (lf 11274666024) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 130851414065166) (lf 110514274869385) (lf 110514274869385)) (lf 1941613) (lf 1008895936393117712))) (node (node (node (lf 40133852274697) (lf 12886237248) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060971) (lf 12482871354) (lf 61026184060971) (lf 61026184060971)) (node (lf 1080987069898670280) (lf 16375513148) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 7986896951)) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 135802505339063) (lf 14161477688) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007699) (lf 882796790993616934) (lf 1007699) (lf 1007699)) (lf 3375377)) (node (node (lf 2080595987) (lf 100065759117336) (lf 2080595987) (lf 2080595987)) (node (lf 141300197744817) (lf 6272631650169745866760) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 1062977062656868412) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 31338833174537) (lf 900812289551695912) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262138234951729288) (lf 140747018305550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960527) (lf 1080953530968047640)))) (node (node (node (node (lf 1597573) (lf 107213658374184) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 6863008545114027376684) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758551566) (lf 101166210285606) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 62129722695761)) (node (node (lf 7379382255801213173892) (lf 837769597188259894) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 62125695688721) (lf 116562057658446) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098997070630109332) (lf 17181818990) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1153056760913527000)) (node (node (lf 10134659219) (lf 9664299024) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 140752454975524) (lf 12953526455) (lf 12953526455)) (node (lf 1826975) (lf 140748897353770) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 105014032031887) (lf 7379454321087469649950) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111478853765) (lf 6789194527430081380360) (lf 117111478853765) (lf 117111478853765)) (lf 108807456308923179341512744) (lf 3342703))) (node (node (node (lf 4630814725) (lf 94568939356204) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 1080958476085723180) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 134151828045866) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721)) (node (node (lf 1187973) (lf 954868685058244672) (lf 1187973) (lf 1187973)) (node (lf 106114751733905) (lf 1008916274136842312) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023635) (lf 855781796741529636) (lf 2023635) (lf 2023635)) (lf 16846332141)) (node (node (lf 10268893331) (lf 1080943082922934288) (lf 10268893331) (lf 10268893331)) (node (lf 855786745484361882) (lf 140751649767472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 882802288551755824) (lf 1990885) (lf 1990885)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 109961766567966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 8707745983091911983112) (lf 1646665) (lf 1646665)) (lf 7315742763) (lf 3441023))) (node (node (node (lf 10134560903) (lf 123156241842222) (lf 10134560903) (lf 10134560903)) (node (lf 59927477755949) (lf 1080969471201902638) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843385361) (lf 17181327410) (lf 62127843385361) (lf 62127843385361)) (lf 9224480056519836713138)) (node (node (lf 113809185431691) (lf 6346364587667236257808) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 140752454746120) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 8781695104366632828964) (lf 14564368585) (lf 14564368585)) (lf 17248952513)) (node (node (lf 10330573028832560971784) (lf 774702701878804504) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565935583390) (lf 96766150443016) (lf 105565935583390) (lf 105565935583390)) (node (lf 7047258149) (lf 1153052358302613552) (lf 7047258149) (lf 7047258149)) (lf 3408207)) (node (node (lf 1035927981128999074) (lf 102265856147496) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119311039013061) (lf 855775198195269646) (lf 119311039013061) (lf 119311039013061)) (lf 13429734148749317144620) (lf 878288798956634136))) (node (node (node (lf 79791760605869319544422404) (lf 13423370312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 25841409253391) (lf 131953878499386) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906933904) (lf 15839248492) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023667)) (node (node (lf 44533509398537) (lf 8264898028930557345808) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322675) (lf 1728702) (lf 135802505322675) (lf 135802505322675)) (node (lf 12765696388744587329562) (lf 1153052357631524902) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3408153)) (node (node (lf 1269907) (lf 10201169944) (lf 1269907) (lf 1269907)) (node (lf 140750441922744) (lf 7231862342004387381256) (lf 140750441922744) (lf 140750441922744)) (node (lf 15369543845) (lf 140750643249220) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 26940786647049) (lf 1080956277062467624) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 1153035863346249742) (lf 5302231115) (lf 5302231115)) (lf 110620845065368920025317422) (lf 774708756708950046)))) (node (node (node (node (lf 1597575) (lf 900827139132686376) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 8264961094718503436332) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858300559) (lf 127554489745446) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510795824)) (node (node (lf 2885804043) (lf 107214598144054) (lf 2885804043) (lf 2885804043)) (node (lf 35737416605713) (lf 131955623329876) (lf 35737416605713) (lf 35737416605713)) (node (lf 974937) (lf 6494019616045590200356) (lf 974937) (lf 974937)) (lf 1153056760108089528)) (node (node (lf 1220629) (lf 131951059927056) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 1004417077253636134) (lf 12953526441) (lf 12953526441)) (node (lf 193520556802136) (lf 7674728333653995716650) (lf 193520556802136) (lf 193520556802136)) (lf 3457327)) (node (node (lf 999903581552427150) (lf 94568603549726) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1026930679425286276) (lf 1153018270757289992) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15638257865) (lf 3178869))) (node (node (node (lf 13221568645) (lf 1008900885470511148) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 12214255662) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523123217) (lf 11811651632) (lf 44535523123217) (lf 44535523123217)) (lf 132507057660081)) (node (node (lf 94567664795780) (lf 109964249628744) (lf 94567664795780) (lf 94567664795780)) (node (lf 864788446778294416) (lf 8855446071655795523656) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826967) (lf 104464610983972) (lf 1826967) (lf 1826967)) (lf 17181917420)) (node (node (lf 10671546515) (lf 6198817661073102192664) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 17181597756) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 140749300006960) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 1026915284316102818) (lf 123155906297886) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 8707908112678497615880) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 13086605347))) (node (node (node (lf 11208351879) (lf 12214255651) (lf 11208351879) (lf 11208351879)) (node (lf 15906218155) (lf 109963377180726) (lf 15906218155) (lf 15906218155)) (node (lf 132505178595529) (lf 129754720993336) (lf 132505178595529) (lf 132505178595529)) (lf 204517015322708)) (node (node (lf 113810124955787) (lf 684626313297985552) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512781245968695318) (lf 1004417075643023374) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1843417) (lf 1153052357497307172) (lf 1843417) (lf 1843417)) (lf 17248821441)) (node (node (lf 119309428007049) (lf 7379472332187444281368) (lf 119309428007049) (lf 119309428007049)) (node (lf 35738222010417) (lf 12751798280) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 129755123646524) (lf 7852564549) (lf 7852564549)) (lf 3375445)) (node (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 8781415869095107444750) (lf 119310502109321) (lf 119310502109321)) (lf 16175177957) (lf 10939990040))) (node (node (node (lf 92919001325703) (lf 13825761358) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328842871013457934) (lf 116561118134336) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728707) (lf 17181474884) (lf 1728707) (lf 1728707)) (lf 16577781943)) (node (node (lf 1225023082331250696) (lf 6862963493724590800912) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 9076653869361651925158) (lf 15839518828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 7231916403891613597738) (lf 1728715) (lf 1728715)) (lf 3408159)) (node (node (lf 10671579275) (lf 131951596797976) (lf 10671579275) (lf 10671579275)) (node (lf 565315) (lf 6494001586253917896712) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707908152260916215888) (lf 7449927719) (lf 7449927719)) (lf 3539297)) (node (node (lf 57727112224777) (lf 837764092583591980) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 91270471270436) (lf 59928820162629) (lf 59928820162629)) (lf 131957436268774) (lf 13087522846)))) (node (node (node (node (lf 1335443) (lf 11543085091) (lf 1335443) (lf 1335443)) (node (lf 128104984289417) (lf 8264979109117012951084) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092566125297862) (lf 101166478721066) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192107217)) (node (node (lf 1663115) (lf 900827140340645946) (lf 1663115) (lf 1663115)) (node (lf 62126769446953) (lf 8264979114614571089974) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 7231889378995314442276) (lf 974871) (lf 974871)) (lf 1007723)) (node (node (lf 14295408787) (lf 8264979093723850162192) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1004403883784994864) (lf 1531963) (lf 1531963)) (node (lf 123709958062288) (lf 8707800044979138199594) (lf 123709958062288) (lf 123709958062288)) (lf 3424567)) (node (node (lf 352291) (lf 8855211861385427648542) (lf 352291) (lf 352291)) (node (lf 6912860231) (lf 882780298319200264) (lf 6912860231) (lf 6912860231)) (lf 15638241449) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1335342) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 622638) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 127555160834096) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014896)) (node (node (lf 25840603766799) (lf 113262784528460) (lf 25840603766799) (lf 25840603766799)) (node (lf 1080969475564830864) (lf 8855446074954330406990) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798002143725928598) (lf 140748494700580) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 25636585590)) (node (node (lf 12282159239) (lf 6862900447727854010392) (lf 12282159239) (lf 12282159239)) (node (lf 173727132655660) (lf 1071979320820219984) (lf 173727132655660) (lf 173727132655660)) (node (lf 1925315) (lf 8560226095687728234544) (lf 1925315) (lf 1925315)) (lf 3227973)) (node (node (lf 30239724216359) (lf 837756397210255390) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 93468018163726) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 12482723875) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 123157516910646) (lf 15906218149) (lf 15906218149)) (node (lf 132506252353737) (lf 13959299132) (lf 132506252353737) (lf 132506252353737)) (lf 2007253)) (node (node (lf 927820697673220230) (lf 6715326490739862650896) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101717107957911) (lf 14161362986) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777817) (lf 792724797909237798) (lf 1777817) (lf 1777817)) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 10200924184) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926223011888) (lf 129751499767816) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443580645) (lf 140750642249788) (lf 16443580645) (lf 16443580645)) (lf 3359063)) (node (node (lf 57727112241189) (lf 7379517376979811090472) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 8781451897892126474254) (lf 128107132035209) (lf 128107132035209)) (lf 1957999) (lf 107212584878104))) (node (node (node (lf 92918464454789) (lf 15033172003) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622125) (lf 113263120072776) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 134154378182736) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 97316511015049) (lf 837748699420803088) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653868811560468630) (lf 1004399484933111844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 828755793951522858) (lf 1663131) (lf 1663131)) (lf 3522847)) (node (node (lf 1269909) (lf 837753098675372056) (lf 1269909) (lf 1269909)) (node (lf 1613893) (lf 1153012773199069192) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1153052360450097232) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 57728185999369) (lf 102266124582956) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601153092) (lf 11006345252) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 131407344877774) (lf 878307491057238046))))))
set_option maxRecDepth 524288 in
private def p21538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8425f40cd8a1e03321e6c3cd097d3b5e1a3813d05f13b5632886909da704d40af4ed18252061a1dfc433077d3b3e70c83609d9b1cbc1af4ecb8d4a1a8c2a347a18a021ae23a2c7a10e893b2673781449d8f175c76348f980d623e2763c5d10a8d3b16098808702b51ea63d587a90d7d3b0e3508e369c47388c760c499092e368a75fc673062a1a5a741c50b1d05120e23984828917122c1c685dc9d7b01a45cb43bf873a0efa75dc74d0dcd3ae608b848f89a2123a75bc65f14113ad634b857d097d3a8e3638ea28dbb00143b486dc9bab069c6ea4eb382520522758c1d918693abe0ff8b748e7712ec0ad46eb8e761baa756c30912a11d363d5874c91f70a7c14e88fa9bcf01940348956829f069c6f34145829e12640a2445f8d9a117a247c475091d1e4e3ca87929d5719c42c9868e9d530e342454ea7850a0d82751c6bb1d461a4a247c65f091d3a9639783609d47175c2e88e6c8e331cec38c4ea1837e0b6274fc7b10e2f1e5438b4e9d8dda052274dc50f027a05e40cc42f789da1afa17ac2f5097a0bda6d1cda3030d3a66091813509a6057271ac50f1c69386e0c38e1b06c13a5e0438db89d2b142c36c8e829d2701f403880229d231b3c15a83729bbb11d46ee47258f4e1c92747c47307021202746c031016d1c763d5871c9d170264011475f8f561d7c2504e899c8e0d8228ec4ed1c6d117e285845f09aa147239cc73b0e713a1e3d887518f2a1d42742ce3f0a2d3a0e23285229c9305b47244513898e112c2894e8180e239fe0548e2e9cfb1a8c35a4e7b88ba109273cc6730d2539de2ce8e590a8d39d603381469cb3174435286b28ee7143c3b94d97898e113428a47738686365a37ac72f0e6e1eac3ba86f50ee639640c34e4b9c9638ca739c777030e1bfe39d86fe9ce3140435a471f8f421c7a737c76f0de31e843784e6d8ce219bc2a34e6b8d4e1ad2734c72f0e6e1eac3ba86f50ee6061c27285169c6338c471b4e199c321ea23ccc6530e521e7c3cc4e4b8ed61eac0948e4a9c9b393437a4e45899205ac6d4cda9030d17e620c85f88dfb1bf4722835e9ccf11d42474e6598a20d5c61c4e63822e0522730c4750915397e3ba87729cbb04441634da99b5205223acc1290eb102561d284be8127024c00380949cb70c141b04e598932145a72bc7810b21395603383bc9ca70a341b04e5189be0572727c5e50d8139363d5876a9c971bd40c34e498a1e0d1409e81929c47145c3b587ab0dea1ea47134dcd89be388a0bbc13b1b9903360bb80cd0321391e3b98e458eea1cda721c4db0b421a5a720c50b09ae1b5a71fc76b1c7b1eac3d44e3b8ed6364a71cc123030138de33586be9c6b0d1c09e8d969c67132428b4e318f521eac397835c9c5f048408e80229c3b142c70e45218a161482716c3a107d11d660b581868daf1b5c290474387821d643d387429c5711cc26084851b6e364a714c7590f4e1bba713cdb1030d387626b8e1c9c4b04c40ae4e23826a0572710c6590cba151a70fc7750df9387636485209c371bd470cc7ab0e5d06be01781ae8b0b133c24645838b0a160c25f4e178b7e17da3cec1a50b0a1e7270ac55d0bb937ee2dc809d04ae08e2052c0a50a051c166fd87049c27136c25f4e118b7208d26f6c1a91bd9025e2d88273012e08b23c6c57f041637c2395c78d0e55383e04b826f045938363398e0b89b6169c34a4e098352192c1654e078352193416541b3833606ca3c3c6030f0d38161d280229c070ddc23f838a9c0306a400982ca9bff066c2ac81ac9b87133c25f479d80ba074a36fc0411b851a6636f879c8d231a44254869882f705f40bd80229bfb14f42fb4dfb8f3e1ca26fcc5c10a05361e0d18d868de70534370c6e10de51e1e2d685730f0d06ee0d181ba8f0f173c29487870f461de20ddc563037537de2b48df5834606ea1ccc379073137ce02e84be8f371e343cd4df180ae07426f7c56d036f068c0db4ded8222376a386c7a30e1937ae0d180430ade06ea6f4c5b50b6e140a6f3c5b9046d37960b98332837b068c0de4de386f2010c2b783969bc3068c2b181b68e2b1e8c38a4ddf8ce60bec25586949bbb133c247473f8f3e1cfa6edc64b0599376610981b5834606d26ebc1a3008615bc0dc4dd58b7e08da6e9c19f009609bc0e047618dce1be63d586f481c7128437c87a10ec10386070801101c5374602485750381373e053850288c3142c26a84610a3d37360688dae9b9718ec15f4dc983ca07645b846d38a16135c36985209b5f05b40c843d58a1a36ba1e2c3d5078a12fa6e3c5c1046d371635586a90a8d0fae0bb802287cb0fac25383e49b870de4244856b073137060d1856f037936fe2de85bb0a0536f61f885030b76109a6ddc16f02e2008a6dcc4dd02c136de3b68db58f4e1d626d9c3f3084d36c624f86be9b5f0e842124dad8d4e1ae22fec5bf047517ee2fe85350bf536ae0a68da98dea1eac3764da7862a369626f81609b471afc6d0c6fd0eea1eca198c233046e058e0b985c10b86140a0acc16309560562197c3310a020cba6cfc5730b6217ba6cec13702ea06626cdc0b30bb936662ea85db0a8d365e0bc81929b2b022c1f34d938982141428b4d9182da064a6c7c12d030d36362288d8b8992146a6c4c507088e027e26485128137026c04f85029b0f00fc0de4d8582220b2a6c1c19b035d) (ReplayFast.packedGroup 6 0xfbc2074fd98bb21ada7ebc12b025226a2780c13b1e013f5629e85dc8e43387c3904fd382de06027e8c16d03011006284838108012f260748bc89dcb001c7724fcf807e3f362b681bc9f97291c537822b14193f260048019024d3f1e2ec82609b5304a46d44fc588ae190a7e1c4e30a2d38fe3618e3f0a293f061ed83c9097d15f62be857b097d3efe28284848e8711043a14fbd8e920ff27c8c50509823eda2afc55f1f211c16122824b19f90cfe382833e9f77141422887a89f73176405b4fb78cd61ea63d485149f6b15a412f81bc9f6704ac0a44fb18702120a7d7c64b1b093eb61998dc7065d3eae00482369f531a9c35b8fa7066d116e22d85229f4f095c0a74fa589ca138c6d14fa38072049a7d0c4d50a4131de1db8c769f3f114428c4f9d81160c4409a8db88b0b0e3c09285849f37177c31f4f99861e19cc7be47a98f521daa726ce4d1ef523e64e2806511f13e5e26d85a107c13e56004808e9cf30c3c73c4f93851e179430c4f918aba1aea7c7c6a10d7d3e167c286ba9f1b027411b4f8b9b263e2628e876a9f0f1c743764f858c621a427c1c2cb0032002c05b4f8186fa140a7bfce5f1b253df636a8e429ef7141428a4f799c9a364a7bbc28f017e03d27bac5890c313dce05f818a9ee3170c05382369edf05ac3508e229edb00ec0de4f6b8b4e1a5a078c0c101e13b8e0328ee29ed3019404f47418e821c2a7b3c5a30d213cf62b38ef4875b0eb425f474b825a3bda200c4810e9610020c2cf3d03093d962b583929ec7397c28b4f618742107a7afce5f0a313d7625484bd02b53d6e01e839482bb12f40ae4f59818206227abc39d1b813d5626f85a306361a5a7a9c505098210fc1c08f049ea3034c0114f4f9b7606027a6ce4d0a293d2e18d808502b13d2609880cd02ee38ba162c2c50c9d167e2cf85469e8f169423182b307ca08a40208f458ade0e627a1cc79182a077c6014f418ea21dc279fc13102c13cf624e840c9e7710b46e04f3982663bc279bc3a108d93cd62d985dc9e6713f435c4f318ea21ec43614743870214243a184829e5f00f477a4f2d8c9a361278acf150f613cae2058f299d0e1af2793c0d91b5d3c9604c80b69e47135428f4e0f9c1e1212790c49d0299161e0e486770b0d3aa62678ea89e3f169c2cf8ef49e3705cc3538f1a9e3b1d4437d409580aa025278dc6b70d6a140c2b285b70bb93c6627486bc9e2f026c05b451d8df238f428e8d8e9e2b1d442074f13893a0ef2788c031016e0044047441d9b7e10741fa4f0f81862fb2755ceab1d961ad2786c58d0ec61e02785c4e908193c2601b83948f4704fc3d14db79b6e12023adc6f903091d2e3a5875a9e0705dc07e80a9015e3c0a783c4111d0e1b02782c4831b6a1db428a4f039b5e3c0609b80228973136c2d384b907cd3bfe2b58ef49dfb135c28f4efb87de103277cc54f1b053a860b981809cf714546db84849cef04dc08a4e2b8b020752714c5c70d751d9636e87649c23158477a4e0f9c52051a6e8c6f90ed6146a6e4c6a7066537061f7840a897312e434a4dbd8bca1b0a47dc56107251eae33986948f4f0e841f0409f860e027a3d2c053097d1e8e09c80228f3f164c73b448b88ea122a198c1a706611e563358ea08f1f1414715478b8a1a36f23c2c03b1b811df614888fa8ef7143473d41af8ab606ba3bcc1a71c211dd60ce8e0e8583078c6e4422d83d637420d0c1a1058107060ce81c0838b06740e2419f833e08b21c4c37707110e2e1bb838a835b066c0d6448588e61212240c473090106c60cd81b08357066c0d544a18eea1282002c79f00091c8e3cf87228ec71e943b1473d8f4a1cf2393c7a50e4d1c0e3d287028e971e543a546e98f2a1ba236dc7a70db51d263d3874889df1eac277472d8e5a1e3a3b4c72d0f091d0639687408dc71da437145298f4614a23b3c7a30f1514a63bc85288ecb1df429447638ef614a2277c76509dd1b6e3b384ee89431d8c25040058db6001277bc6a102d6368a0e1c575033a070a089c64b02260b7c165419382da04c40c94ebf89be3afa741c6cd1d053b1626e8ec49b9b0c546e64e5d835239722c2c4750b091b5e28586d6812f067c04b4e0d862638326f8c1a51be105de28781769b5f143c6d74ddb8352376a6e3c1a71b8d36ce2868db28bfb069c2fe439386f20e4a327c4790c9d045623d81148373068c0dc41d3834a074a0eac1a503a908ce0d382328a47142c291451f8a16147a0e8c1a503a1073e0d281ce839b06940e6449188ea1242246c47509190fd61be83f4872b0de41ca4ef586f20e5a210c50d08410eb61bd83ac8477069c11d4235834e08d211cc1a7047108de0d3823688471434211441f8a1a107a212c50d0849109e2868426859b06a416642cb83520b2a163c1a9058d0b260d482c89b0b06a46c24da7826a369a0cbc50f032d064628781908327143c0c941958a1e065274dc3471d3537ee0d38dfa8f1b06943c64d9d8a1e3672779c0af01523bc60118e2f025e056a777c4db0b421a520ccc50f03313bb6268865f0d2536462878d909dd70e8c25f4ee98a1e05dc05480f9004604dc6d74ee789d61032772c013024d027e09584c9029a39bc04f4ee38992364c379c6f30eed39160948e449dc3136c36385a10d1d3b7e018808c9d5311d43308ea89dbb0604092811f1db702a40114ed98a1a)) (q (ReplayFast.packedGroup 6 0x1fe43fd8022a13b04cc03c815aa137048c733509989fe06427d8c5091f6104ee09d810f00453dee0d28f7a8e87130c3a14ab5955a2ad221ac4390869413e0fa904ea12f19ac6de4e7b8a0a39ea814c12d1ee506be01a90288337066c0d74f0589821414782477382621dca84ac4d90dad40462f190110d8140262128423075240226e1c4751b85424e281841d81461072649c1790321102e350840a96fb3a442a2800f0042324c3658b7d0d76197c093432386461ae283fc4c9098a23222a2ce910a8a1a9c64986cb0d6d1516748853f0a86151429c853109be1b2c5be837306de41fc082816102620d4a848c0d5084d423e2688e609fd30fbc2054d9b899a39826bcc50d211133866bb8d3f0c0e35e264dc5f7084d324e29f85311b352df629f85310646366c35b4b658a0a1ea2160cb6519c20b0464981ef16f914061bc837b09ba0f9a277cfe91b710c9e24f8186864714040c042d78e3a13bc16c82d706460c9c0ee8c9a880b0fbc37686ef1c7a1d7c3a486c5080a0ff2846c2b106e50cae19585028803110c200508b8d4e1ada6cac4dd06f20dec2d28d94a1130df423b88bf82e61a9c28148b988523e5c45bc8b7085a10fc45c48b7917e10cc45b503789a640da843c37d08ee05b42814fbd8a0e10b41f78fbd139142161bc837b010e13741f14ce196ca2e5465581dd19c13e5e1bc837b1f2d420e10b8de0891b1344246507f89be0c64339907f068204d475f8da71bda0bec1088f7aa103137c23b837b0ce604d425f507f861e1a4a726ce4d030d41f61168336a0f722b41c088b0a0f3033c1f984208f4f115c3d350778cbe39aa2cfc5990b3d392e27184ed1c9541d60038011016d41ce01e90718ace0e62835cb071636091459950678a1a142c2364fa780c203da595c1a9034e0cda116c09d1f4d06760ce822c958f2b1c5954ae18a5a06e256ecae115b92c7e04e823295c32b9411f8ae095ef2b7457b824d15c92c262bf81ce96030d4419946998d321c2a57fc57f05c6073a565c81b10323a4a384c21120d501b603686e30e112b2629a85dc958f2b1c56581ef16112b1e0f8906695872b245618aff03e62b1a561c1f903da2b0a564cb1f160207bc564506f87be0242595caff158e07dc595506d81822b42835c57f20d301440e9506783fa2b0a589c581039d2bee02b81cc934f14342878905134e030452842d585aa2bec5898b1f03b607cc8334afb85aa075c57f8b0103c207e457d8ae915852c4e0eb81d903da07bc5898ae91591419e0eb82d516222ba45634b3980a20742592c05103992ba602889918afe07424c4c9890a1a143c06180bf13211d2e335874a95ab2ce456a8b24954f131c553435795da2b941ab8ae89ef7074400b85468397072c17d4b318a0a3dba58ac0491ef52b56136826b15aa2cc458a506584120144831c58103a14186287834ea0b71434287905aa0bf039c070505d8c1615cc2c7404b809609d47bd505b81f203827bdc577038127262608f7a9313143428789890182272282cc58f20af1da438950558c0217ea598c50d0a1e028402b80e485ab0b545988b1f03e22c02829c4d90a41414626f869685ab0b5459581f515fd0b560f681fb16110b4e16a849f05a5413e0f881f7171d41360138d828bf316cc2c0861f0bf1412e2f686c0a0930e74219840c956b2ad4558843315752ab62228aac886b10bc21a8aae955b10e42258aac956b10b421f8ab4a08f134432f8e60a08b17cc1d3841e81e310c4078440189861002821c4c708661452820c4c70a351e1e2a48786a07f1a847274e73892a12747398514881710e42f1903d0d7a125c24d85151e82102a81ec7b10f661d4472f840b092a145281dc12309a61234733856b015e02a477a80871e72056a81cc09d04750f6601b856107b23bd2642cc8b1886184464250378246123281ac7930ee140ce15a83709923159c2b586ba96cb32440f881e503fa2d92648cc9103ee077c5bb4c9199222da267cccf91a1632ec11f8d3299f333e4120824b194533e6655824519f140c607d8109084134561908d14918f233445e8435118d39ee2608e7aa05f1bac3bb4e4d89823932816c03b0369325e1158c96a05729141158a6c992307ac6484c9784fa325a814c2150369361e2b48d86930b15a40db48db899a148246bc8d7088e11444c248d791b6111446b5027881e40962708514a047141c28a50218a0e111428a501f8ed638f4761501d82da05dc76e501b81b2035c011501981d22f2a322c645083218fa80bc1a503460892248c03f0921405601f804309193e267c4851682cb05940c04fbd9f7a1db2809c1a9034e0cbc4304e8b9fc636440b6812502763a2c0ca501189d2102a807cd990d6d40362c181d4a01712ec09d842120130fcc0115007881e0fbc545500588622a2a801c5b707e9400608b8ea09fff133c1f4426584ca09b46164ffd84d230627fdc039007a1232795c5ed073a0fbc7954f2d866a3cb41974ff99b763b721f5cfe3032e065409d83ea80ff01fc03980229f6b00ec7da4ff78132037a7fac52f05913fce06a810b1dd302bc7744ff188721ea27f7c6a10f513fb66198c371fd70c8460e4fe9895612ec1f34f799ef2363a7f3c3a901a6108276dc0af1db539de0ba8e769fcb04dc3b94fe3826e36427f0c58f00da1b8c3c14fdf883211b27eec42d1fb7) (q (ReplayFast.packedGroup 6 0x19ac16c51598b8208d27f2c507088e14627a6c44d22b13ca62238f4d20513c660b683431fca3a84745ce8b1f45139e208840f09363c6224fc4bb032112761868e9681c713b427380e30319062e0c58189093a127c27584ed1e52104a850c76b21413d7e7af9096a11b0c5c84650518632414210fc31909be04d46d38dcd0ce63afc73c8ded043e2ba417d516b826a455e3398315214d3b060b586a11d82146a8aace3d0df2466a877c6c71c8542860c581890932455a84ec6fb22aa1d4424a84109f7f10ec78ed16b0ed63c726e8cdd10eb1107627f841c8ceb13047df448189821202162c67505893ec62618fb0a04b03e48504acb89ba42722e1c5c321dd1e7e363879e810b02145654f2b88563caa7fcc0af1ff1402e09b900a9c1f13147074e7382d6030421d8e729eb3165c3474e739eb239cc812519f898e467a8d3c49b0d89467e22680c1233d469626886cb0cbe39e28cbc16b1c7a1be43508e26a327178c193517586020d82872c12d22e93e962288f9f1f4a146a858c6f92162464a78ec0c10876465c28d84e509c212540c48f1d21c942c605f90b0a347048c24751a18a3a463a8cfc39d20493e9624c84971f49467621d916aa33706240c584ed1b6146662269040a32f10ec28c916b0ed50c9e37c8e3d0d821b0c27683269f871cbc39b8e691c7a397c7e18db0a32b0c4c34a51939c7a1be46d88f72a32319c434b518f8ed614628c6c021001e049a8c5c6cb20ed46262cb8696a30f39bc0a351859f9e361c35c51838b4608a28c0c47b08f20b2a8bfc30306c145f6064818aa2ef1bb437886f90ede45da3cac3070f291d6e37384e50eb545c60329170a2f7179472586c10f6645e672f8e1f22ef38cc2728ed09b471324094866b1f12392c2728da2a2eb19ac6d151738b420f927afcf5f0f65027e035809e80c7018c08d8146a2e30c1c0a6516f802e00741bd80db084145b62ce8690a2d71d3437c80c11dcf062c0c4849d1dcd45a6094818aa22b10b488a51678a0a2a22062c0c50bd61d9288bc0bf222d2f6e14580bf17b5459619c91649f0311dc7c0516584fe0d7a8b1c3a71d954586228851a89031414240515f852e0a744e2515d8e4e1c3a8adc16b22a5456603380f4a04b1bec37c87510ed6409420641858876141c28a876b0df21d340c2515789ca14520c2c3ef018206128aac6fb0df21d443b59026a2a702fc0c45151874e1dea194c3290f59453e1d384bea1b336840c647258a0e4362194c725065145360b98b2aa297091c61051499812076460d4e09822238226d4c44b0a351e266d48eb309ca42ca396c33d0e561e22389c72d0e253d6e7ad8b58a28f0e74820876b0e9a3cea7b1cf630e6d451601f81b4a2872d8c60481dd1835450605c8072a27f04b40c5513da06a186258ac1e3162944ee2e58ddc9ccb399462d51398352069c197513799220e6285cce05217144d6026802295c300ec04e825515c208da3b0c76101e944ce14580f4a15b14c401150ab889a03da3bec77d215a42ac478513182d63d62897c55b036544b604d83f48dfb015c06d41878dfa061a7abc42b1ead44ae0b98e38a2530a341458916a24f311c5b181ef18113bee2168efaa24b0e0453851238cee3baa890c23d1e2d447e81b8379207544761d084592145446e02b82249d3f3a7c13b4d6f869e35ba1f6c3ed0db544662e183f4a22f0a2c07942df85be12fa88ac49b1b8138161bd8e04a2231bc488851138dce03d2888c73306c1443e05687a2a21b08fc65f4dcf9b9e0cc24e5c9cb04fe271202fc05f0045034e05480af0f4501ce22c83d480bf1e8c0e3807301a60ea402f510b80764332884c58303a5326e29c837b0a7e0df464d510786a60dba313c4270c4e1082882c04d01b5440e17e82f50cea0b32880c317055e44027a2c0431e890e4e6488392a2031b441b950ed8d4e05cc1a090ed1f4543fe04c80daa1fb044416650fb8cee19d46cc50f98a6615042ee50f7839a073c02d8582a1eb05fc28150f39cd61ae41b28257066943c61b18c72a1df029c11d4fd58a5e3f5266ac24b19a938461e88e10a1db044419950eb817e0a3c07950e9882e140a80ccb632032311a873c2ab06e54396060840ca1c7013404650e184a63d4286fc56b21bb00f41cc42ed85de0bb425f50db894a140a86cc3ef085a17b481e86c2a1af0e941f450d5885a408a7a3c0891e8d434e2b481bc9ea3027405b40cf819e3d42868c22f0669433e2958df4a19b15b46fa50338d9e40ca652cd0f19fa092c65250cb8a0e145a1b6c6cf06d93b167a48ec4a18f05b48638d90a19303546d750c7832a026409d50c59c92298279bc3e71e6e0f926dbc43f070236dc28a50c38846109c1d08470a18338f47c750bf888e408a85ec43f1251426e269909aa1770e9485150b980ea0fa2245c4cf091542de72586bea16b141c7194e099b0a3824297853d0bba1ae2859ce6f1c6542c62768188a15f04a477b50ad8efa0a5c4e250ab853e0a644e2476382d6386a2e5c11f024a008a2e4c5cb0b921d8a7d1cfa303013ce61bd8477097d3bfe81b84d31dfe426a254c4ab1e710456097811482bb12a40ae50a98266017a853c1a9034a0bea852c2cd05f51cee253873aa1470fa41f18561073142860268031012124c62248445085e24c2743c5e30d863a1c7ed4311826a02141888160a13f) (ReplayFast.packedGroup 6 0x21b643b80d1087640447e881231c921dcc436887d15023e4452b487d81a2039c43281311b5e0c648e98ff690db13a43508a3914a619ac21d85ed0d7a1b0c271903c81a31694808813101a21efc433886d06323a5a068d0111fa203444378f49121903462d280d11fa204c474b8f49063221a2068c5a501a221f428284c110ee242c7248773120e242433586a10e4a1ea42148db881a33f4408e8121026236bc0688f4911f9034600e80d10f81169643b90110b4a10a4216843b218221cc6dccdb9210a1f026dccfd11e92243a52dc4e91e55169643b9011026236bc05c85a510fa27243b591b30bda23f441f88411d8a28f243ecfd1024621f443d8f491225169643b90111fa2048c0988daf017216945408a430bda0a2c52d87532389169643b90111fa2045c0988daf0172130428289c91e0a1dac3bb837f0e9a46cc2f185ed147a169414e8a5a8b4b137452389c71f3a16940458a3707ce3edc1cd8f0a94b71bac39c83611b7203d243bd0111fa2048c43281311b5e02e443c887714fe2a3c7a48a411222455c52d8a75051642aa6dcc30100c236e252dd15710ca3f440918a8f0a0a130452d515790ca3f4443c88771e9224442238a86a15727243bb87390dd644cc03091751b71412618d8160a02321948088fd110f221dc7a48911089a04c46d78a4102462a3c28284c7017242ac53a8a5b9c921dcc52d8a69208719ac7f7501188663f4409181311b5e02e480890431392138c27090490ea2290c3d8904aa02304c46d780b90ed61d3471e904909d2412c0988daf1fa2045c09180b90ed61d3482484e9073a10cc3b68db51c7a20fc4208a431c6e404433a8a37148e194426f83151d4543062168a7c90cb38740988daf1e4e035c432888511024802432d1570262064c4328e51063247f276ac28b053a271a432c4df22ae04c46d780d501ae3c9c0c981170246481c904886510f63b54902834a9dab14142608773063221843508f8f0f521eb4228844d1b6a222443686750daa168476a48659e4e04c46d780d71c5e048c43e84df241248146c9886521821daa904d157026236bc06b8f270a1e198c3358f3910b238ba903c7c10f7e38ba902c1311b5e035c793816d0a1e422471786a71655455e098915709be064c0988daf01ae3c9c0b6850f240a38940ad82db05ce045479c8031004548168408e2ea157113414590aaa40736bc00b801d01bd48067178fd0a3ff19cc17d51fd9d420d2a03ac0751db547ee0bc8502a3f3169c17a45238da2148a8fbc5ed0d8944462be85a8a15746a428c45bd80ce42aa1fac5bd07e905168888144a3eb04a41848daa9db3136c76c51d98a0e10b48ec51e1983a0d9c6184e9382da0d0c8f04d1789be02a4057877500e23a4c717812f1ca11dd625481608b6317b435086c485eb136c1f442718352069417a40038aee16c413880028a4b1c3438a8dd30a4a1dd22c6c1c120ae16325c3cd17076e2e1a661c3b7198547ce60e8c37048a2fea8f8c5d90d8e422a8f7c08b1b7109e614382789e4f04cc7934ec99d92145a4f2c9af070226d2491c479059923ae1fc860307751df60988dae852b1df4500829513ca0a6c475429585260a5449140a38146037a8f6c1330f4944b68968502a3d704d40988348a3d318ec15e50e9831e43a28f3c173065a373a8f2c36101d20532709c5a90ce6384a8e4c0fb03214346268857a9e2b47247504dab80ca13146d5875882f7008c0bd90d08d7b17b40618f150d79478e3a68e3d234e37028f0c18123bf00e486351dd826a0be2876d0ed1d41476e2228518a3931b2c353908b239239aa6edc66f1b09004e0098ddaa3b317b41f7903d20950d7e7b1835e9e57126c20940e3873a03240718f2a9f8701740e846f5a3661daa17bc72f1f861bd471e849705ed475e1a38192a3ab0d2c0c9457b8d6a1a44349857b1d95474e09980791b7138c61828e30a3a338647614ec19d82465c3b551cf8aba1a428e6c57f1be10e261fb83b50711472e11e85dc9ffb0b740e744538c0a10242294bbd8642308a481c57f0f3a074c02d84be836303b42048902833f067c6218ffd178d067e0cf826d04ea30320cfcbc104d62ef2015c559005606c2001c1c10006067a819c6cf211639ac35390331d420d048e4cfaf20f93ece1828fb288b71b6422d51c78ed638f481f417582ea06427adc47d07023d6a366c6cd08b547163da84e69d4b42c41458ea49d0f10bc7434f37920a3cdc23851c397520edc6af51c1803a003c05b51bf8036003405b51bd8ad63cba482c4db09ae11c2480c901053a0a845274901920a0a7c48051bb8026006406f51b984c21ae46d686a5047546b62238fe5235340bc07949fba35246b24e5c9cb050a0a444fd40d181a2210441f8022a15b068c8568df4a36f06fc4ec51b58c960b22745c16b025a063239ec19302da3f447f18e8a8b8315340ce83890e7a1c3a257cbff047e308211cc5c10471057618c837305560dbc0ae908b095d421e5798af50a0541f60b9907c896b143c84344af843e0d4a0aec31906e63e1474886af0c62414425784b502ba048478b51b38e9a38f427351b1861a3a6213cc1bf04f145b6338866f0a8e38848b651159c7a1d342f691150d7946be26f8692a35b2fec5fe81fb180946ae0b68194a35346a40f881ed18a946a661f81f518690eb62c183aca337)))) (q (q (ReplayFast.packedGroup 6 0x8dc29e82ca872f0e5c2068a011c3a40447248fd1015e02a4277866b0ac612ec0988413027620dc415882f0fa21a84283844509921ea2209c6011c3a14e429f837d107217dc84884128ac719ac70e8daf219202e42b181410e321ec474388311e091ec641b882f0e4a20722b1ce1d082628147438a3089df387450b882710523c1478090c9082512561828e52881b10341cd4413a02212542098a0e892b1a845028507092a3fa44ad4495888a1a8426484ef204628543b585e323c5103624a901106aa0d2c8d580b901aa1034502439b9c3a282a1cbc39b072e104c70e8a0b09de1c642b1882f10623c144ac4719906620d4782895a8ac7141c76187b31cbe10b428c44ef9d861ecc72f84c9140e43545024413a022387450f8a1b143a19ac39289f6872f0e6c8088177219204dc1cb882d10563b6a1cbce1d1416432425e84130a0e1414517883114561b1c1cb44139d861ecc72f90c9026238cc4a8439ba02238741cd8a171052209c5308a13141e3c144a984c921961dac2098a1508ba03547f991ab056a0d2a209c6a1222a27d21cdd0110a1e387409e8e491b5e432450080b9092a28d45168a1f13e628c436386a10bda19cc2b1904b0f621d442778fdb08262894214839b09b6168443e84bf07d2272c07f8b2e892b04f486480cd202205dc24a8a1b105e20c44fc8a290d421c648258a2b1efe1eca24ac13d1b5e02e48649011081b281c216840d0e9a1d443b587b12046125c39286bf0d4227da206c3ef085a141c7ed840d0bda125424d8fef13ed40460bb816d0a1e1a9c8448ea1229a00e476d90c708f604448f38336a00f450c4e24f9d8cd61c927b9c3271c75136626c86d90a4139561c08e549d9b465c7664f6989a2399a273c5e309ce03040c54e75899639d26f9d0151f990eb66f983ac9eaf0f7c2384f2985f63aee1088ae89d5704d417d83411bd939be060919f233a4282701c6710b261a5a5c7c12b0f292de65c78b7903b22daa6f7c5370cee0b3616682f8886f141c79440f580ce0e74061843701ea3aec20842b7856e0b026eccbf703e2305a66eccd919be0c8466e4dd388f611d427d8fa2985f0b8c589439789a2411c32f848f0d1e15847708125072d30962648c1f825645c25f8d0470cbe3244755472182561e543908f728f073a847e8835287d7073c57d81cd0a72001c1f546e388ae3d822e0c4471ed1158e1f78a2c89df3d5c516449189920194143843b018603d437386e90e9a1dc4813426f9cde3eca10bc5b30c42177201fcf9d007e171c7db41438ac23cba01fc143007e092411e878518b9085625f82eb221108062ba858f20ae374a0e1c23d2021050e01f824304923e742e3823d1f6e30dc01d814303ae085410b820116aa318460881c304de2f0c04c80fb016d070e2ba83b70052154c2e0819d0b9a41620a1c5c71f3a12e47db406f847a06d201fcf9d047a2fe401f8c1f184200ec1278dd9183900fe0e1806f1f3a2fe411e8301092206d40db803f006a158c5f88b4d09de30a40ff8143129512e611e902c89233e745fc8fd91f3a2fe4610824f183a070c10a806f060212e2016c02d1c05070e7ce8bf9035f08f43c2406f9f3a2fe411e806f0f0a3092037cf9d17f206bc803849103ae084c10b8c290a9208046058575169a0edc0148049183e3f642c886910efe1e0c365870d0dc629c40e1830500dd12468038f9d17f208f42489083185112467ce8bf9047a45140d78b4d1f3a2fe411e8dd7184a0edc5f881b51bde30bc23f8491150140462b18f6c835f06bc803cc1d049e30820d7cf9d17f208f40d75005809e054c0464ff782120af27ecc23d0adb15b47b64fb797f2301c1248bfe96b30e045ac4ddd807a3bd46ee83989f233e447cec25122953e46615824518c538563188e148b1b15d42c64f6b806e3cf2795cf2b095f3dac8f98241095d3dde571823f15b53dae7958c1d17f23cc61258c209e573ed4783cf071e5630ac1208c629e57093c1218c209e1719341664f07983a31041248c369e0b3d247e84eff853a45fa773c1771db53b1677f839489cf1bfc3da86fb0ea203042f184e69b73454c6d08e4e8e9f1d3c37b8ee690fb136c33983131ed50e2e2ad838b0e82066a436c4970299219632f84d11d451d4e018808e8e33172c24744918086124238bc6cf1fb1169678084be86b742c43738f7684f3137c8244277826236bc05c8e1d10ca3f44068888511022a447a48a45122a09dc53c8e490ee6297c536866b0d4217b436287b10ea21c5c13c89d9062e47bc5418325873a10dc208427781a238747e8888511023d2448a8865152240140688e1d026236bc43282770936291454880b90bda1b0c3d88751200d09de0688e1d1fa222144408f49122a04c46d78a450516219454880b910da21f420887530ea21ce438c87b104ee034470e8885026236bc7e8888114da16945418f49122a291414588651fee474c180835b064a1b0243ece1d01a2219454885ed148916960688e1d1fa222144408f49122a04c46d78a4510ca2a4405c839d086e21b42d248778bda3c1a436ce3514be17b43358f310821169670e886501a22a447e8888511023d2448a8437073a04c46d78a45017229b42d287510f6217b435086c08b4b29142f6841081a321dc7e88123026236bc05c85a501a210ec4368a77147617b437ac6f51391) (q (ReplayFast.packedGroup 6 0x21dc423415f82020dd407287db0c7e099445940e581ca0b340af87f31c92210a0afc0e5059a057c27387bd0cd6132435088790a02150c09d91ab10aa02e421c85e30dea10144264543901a3fc428286fa8a0319ac3508501100a10b4298c5070f51140615a86d502760dc2273c0e50c7e2142237c5090f610b360af80e50c7e2144132c16b09923b4437c86ff0ed61ed443c882f0a99057e07281010fa9039608087c101ca1f620a8cbe917ae05445e8836304c62f72072c5390a7e17fc00e8879002e057c07285ed02be14fc18f801d047630b45e3822b019209943f882a91885057e2f682cd02be04ac42e42cd868a31c20afcb7d062e217433585b10f5e1c7c3ca881282a32f7c5f182d117a1040608088790c7e1514166846f02a2480c0af446f820221e431f85450632137c79f815e859b0c6426f8e2502bf22143e08fbf0fed04c6365836e820304042a2863f06ea21e41bc88b30f8a10ec350866b206e22c42608b648203151426f837510f2007400b81010f8a224c84085970ffe037483641018a8a137c31f831f10f214fc00e8539002e04041668131210219cc2cb815f01ba08ec2ff850108de139c4638433087610e449445018116169c28044e7967e2b5c58d85e304e6269a098c31910f2003c29f8021003a14e400b889d0f8610ec2498a611e3a427c098813b0bea47bc06f85e31065124e36a908c859b04042a2863f063e21e40078021003a005c166889d0f8610ec2988d9509ce124a298c8790c7e0c7c2a28101059a22743e1843b0632003c29f8021003a14e400b8a611e3a427c09885f523de178c2378c7c859b0c642a180210599057e36a8f5482030c642a2831f0a86008408084e702be0b3609a86730599057e29c8017102a074c0af44e7803a005c09886d882bf1f0c31f889d10f2003c010801d002e037484f80c108762f845e7919d03ce0784889410189ce1b5418c85450c7e21e40078021003a005c0af889d0f8610ec08084bd0262390c249d09f1cde2252080c54509ce057c3e1863f113a0c6426f8879001e008400e80170d4214c40488f97112e124c84f816d0201124e28383ef087605ac060874f030a124c36d4531863236920afc6d50632137c0078539002e04d43398f991cf202440e88eab02bd139e2a284df0c7e21e429888cd0f92227421e859709ce202a298c3190a8a137c18f8879001e008400e80170ea214c453088150f8610f41508f1d213e04c479f819700c202e42f191b3222514c618c853f0a8614e429881350ce63dec17e475190f2003c29f8021003a14e400b875114c21f0c21e8f1d213e04ec2fa80df0bc6030c5e347518632150c0108539002e04d433981d1214915161ba854510d11bee1bc9047100d040600e801702623cfc0c8810101bd18fe1ba8e4110d1104637f87b50df61d442f191a708210dd670e888506ea1fdc43c8ec11ede10e445c85050c7d0dd61ba887906f2411c3db87e10d421ee44e4876b1c7a412c3ea47b990f210e445c87e88f6f143c1aa831f2102475231fc379208e232a2f5c379208e231446088b91c990efe2318f9686eb20a43fb8379208e1a8443c8e1d20fe0dd43da877720963b0c41783bf0a9a227445e84db0b2d15361bc904710390efe1bc90471c3a41fc43c83bf0866146a1dfce1d10a10dd6370887906f2411c350883510720dd445d8d930ed638f4825884886eb0de482388791c3a41fc25a86a106ea10cc28d876b0ede38f43a286c120961afc4178db10bbe17ac2f386650a9a1edc42a86c7077e01ac033880f0f7a0c4c15985a31ece1abc31f43bf873a10cc1df454d8d420de48238e1d20fe10cc28d876b1c7a1afc33286c10bce17ac6d8882f1d861dbc3a2839d06ea20dc3dc86c710a60efe1df814d077a15341848f0c90a70de403588150b4631dc64448399c3a221241ac6e106f2411c70e907f09b6165c4428379208e1a8443c8835106e1ecc72f8d930a3610e446548379d8620bc530483589b60de41bd86c71172168428d83e70ed6018471e86bf1b62198c0a683011c8520ce2378f0e905321e43ac86ff0f6a20a4417c6a10bc61b02414c7590df21dac2028e1d20fe221440ecd930a3622e446547b186f2411c46447198d4e05e236cc0df032d05e628781791f011a3e7c88fb68b2f19cc287813d1e71151618c854489df13e427984be877f131c1df44d9a352145216bd02f1e9900b62a583b70059086610c90cc827704ec36584d10cbe123c823837900821ad464886bb107e3b2c338868f0b2e3cf209dc4d905ae04ec1a18345147228dc52188fd0d4219ac2608fba89b3291c277845b02da13bc36c84d9032212ac29044d9827646ec27786d909b2236c7d14563969a2d441908b5489df291413b895f027623f41a286d5211a28dc2778c25138d13be378876f1b1228fa209c4ef080b0de4823413b82760b5e7208a44827709dc4af82d70686132451c8ec3080a04ec3d98317147e397c7488413204513be2688bf082770abc154813a882710a4810842d10a621547f98a50880b02cc09d42d7868a28da0a5cff51be904ee420883f04ee02bc1a18a391fa205b40bb8edd036a1a8433582cf039a0d0c08b8fc9027608cc86489c712be290c51f8a41060e04ac2398509098a0fbc77491c902960b5c74e414b85822de40a583650d0e38a4202440d9f5a) (ReplayFast.packedGroup 6 0x1a9c19b470986fa228210dc6cf056a1c2410d83728e131c2474848c59a1208fc6984709856a22e436787090e0b3294382910d1a6d1c16382824119591c263678897056a0c5c4e288950e12449a20fc37b06fa107c06048c1856a1b3c18b83728437086c6f048b981661b3c81988b68f2b14243ca48b78ef2456435b48b5916a32c467f823f1a4d22d645a8cf10496326245ac2450482329a32dc6a30cb61ad2454c8a919b608fc66f48a98496091466c48a186f62244060489f89fa41147654897856a1b3c1878372912b4524623489188ba108243cc4df1c0638848b691ae90bb17946894855807e217442a8c4090bb00fc6154855847e301a429c3f70dad0ca6350822b06523e3a3c2c9ff0e96265a34cc7851be6398232bc6990cad21462c98e20909705cc19a450180ce263a168c451235236320cbc2d1032e0d9c42542d185a20aa415582a513b6239c4e38501139d213606b8db285a3065c09d834506860d9c42682ab054a276c2f289cd18b2323c5898c1b05a2313c16485371bf9065e0cb881d82e61a9c129833488d30cbc703833487d70fac478844511d90fae228844713dd065e42682a905560a944ed88e7138e20444e78197139a21444c583eb18a220742344851817e3a2c37f87b5212d065e4e789c713b6065c280c98b02d61a846dc41979fc604f40cb85011bde37c2426c36921e1212e12e908a909321240f981f91955212669481ef1965211e0618876908b107c21085df0172436436248438ed63f9241cc6050c1a310241bc2371ee208d40be8502906b132c3a286f11e420ef2075c0eb01da03bc5a240eb969e03ac5e048338a9e07dc6c1482f8a562b22327c6590c9d20a626884be85cb0b9425f481d85a2304a40ac95f138e0c1c51b481383920bf2407c3170ca23d9a24ec1350939203689488fd0546291a3f9c05720191fa623d89228fc30f4c78447d5840a2ce23e5c4b1094605823e4c21b03751f0e01b90708b1f153c0ef85750b1d09ae1358b148e270b8c59245ef8206372a2bbc63308e111de018847708f6026489a43f78946436a1c4c0eb07ee0e22025c57700961c4c2f747bd8a5614b42fb47b9889a114455847b788ea140a3d4c017003a036a3cac4c31d1d1d568aa876a8e7f1cfc2248445124d1cfe4928451155d106e28684ad0836140a229c3611c321b020d5c02703550cb6339835086570cb4195438987120ed439f875508a51e2633f86b88ea31b34060474f876e2eca392cd7901810cfe19f88b5108e0a3c3e2433f867e215414587ca867f0a3415187bc83670cfc0d9471f8c563f7a0d8c26d036117063638f8488271b1c20945538a0e17021c5c02f07150e262a98388830b141c0c2446f8a0e11ba107c20f15fd1aa61be86a88e33326c060441d89ee107210cc03504311bd612c90828db7097c4c240a7814e44622f3c28b05022802062c5e70189018e26280628db313243c446a9a2de030231fc4c71b5117d62648eb28bd7397c7cf42c58d520b122aac03d20e63ffc79e454d885a24ca2a2c8d711b2261c22489828a8715548264531990a14c4303860b190514c66208603187d140609e9102892b125460c8267181512561358263185911a67f182c718910dd62f686c28183030441c418b89921254723902081830dd406040e58bda0394392415fa366463a072c42d0a0e125c24d85151e823702060c0c101ca057c4258879118a10e40c5415f818221e421680e502be062c42a415f90f2039421685070a32464c3b540e5901a21e4402842d0bc61bec4e4876b0e9a3cec24d87250fe503761878341026103060608879077e22dc07280dd10f203041df88b702bd0e7628391a0859b07ec0fa8b6882bf062c42040e582be0b348a380e4859b0efc0c5884882bf0efc4029147100103c682083270ed503061ba80c081cb062c42540dd8bda1fca060c15f002e007406e87c10a22039443c837906f6030423484db0b420f9c030839d01e20b343fe40f186f2411c07882cd8d8e2b6484440f18876228445189c90eee1bac07840c186f2411c21d8f97059a03045f58ad7211222844518381113d0b361bc88050ffa1bec4008381167642220afc8790f8210ec288837906f611b40af85010182201440687ff0df60a8c16689c910021dc42f184db07c21e4c7ba45018a2211b400b801d01ba21e43e0843b01ca14fc29c8ad70a0217d42f18bec8a034224454415f8d9614442368017003a037443c87c108761404060815f1019140621d8bee86eb1c641ba44e789b60f821bac379208e003c010837501ca22842878879210222447ce88448867136c1f3418b819217b484e818a873b03041ce418981920622208c1291b55103e1158bbe873b030c3f94375824e3f42166c43913921dbc3a2876d0e921414263839d07de0e04475914684cb030c2074185898236da0afc8790a7e14e430085e30bea11b46bf410198b62ef462440e58c7e221443c80e502020de40078021208e049c0af87e1098214147398fd10f9d057e26480e5020200840078379208e049c43c843b0d42057c7e8880702d644c409480c1030a10442f5415f899214147398fd10fed0396080863f06ea21e435080e511661f6c3e284c902be1ffc13288930cd622cc43c88ad0a0e3fc445a83bf116e14c2132c8b30d4204f42cb84db11560e742198daf0172))) (q (ReplayFast.packedGroup 6 0x2ab2174c2e905d524d62a68934956b095c5c1442b956a2adc55e842b157d2ece0b78502955b35845d083b71ab510d6556843482eb04dc0ba442186f60df42104ba580223e525cfc00b058d2e0e04e8e8c833b098c0ce4b798aca473a559c0331565150e2a18b088b7f16fc6548b9103ee34ca2a1c57f132201745bc4237847a08da036c543009201b2381c703186d2e061d784708f4b013c3d24b7d836e06d42968faa96f3016c7094b69860a25ba2ddc5bb0bed1cfe227873e96cb0ae405982be96a332f41238d0c968b2d146ae83b9173d2d161d983b517452cae5958d66967f2db45d2824717052cee83a809921fe02dc01c8fd095ff2bfc6b14b2f9a0a32dc1238d56965732ec1238d0a962b06fc44d482988ea20a257fcd09048e32e22bcc5791c2d15b6059856c846b08f411a45a58a1e169256ccf011b5d066678081988e071c0c5e14ad7a2161aea564c7a305f52ace772808c925f129c21347818122024c26f91ec8eff16b4025474181de317a001c71500051c0e0748b54842b01440188107042916fe2df8b6d03fa32ea2dfc1f103de2e8a201c403075e11aa2c7c3af1de915d607380da87bb16fc1e5c2531f1908460288211125d00060f882630a9e15d42c7877f0f021c3438181c10002360a016c62f1ead00ae015874100590bae17584be842b401404883cb07ba0852497c031020e41ba225c44b0f73111c3dc454d8a9a24ba492c1d71bed149629287010335112e22584452179112e497844b12492ac62b38f2e955f075c8e6428586aa0a124a1c975060a297a3cac795150524de11e80b68883470c6b44435886a2acc2208ab88a030c2447340698a02250c03489368a030194280418782d6061a2e1c5c31bf1163630885490b1928d603384cb0e8a1bc451a4239847a36b435c823910a900fe01f8c628bbb159c2ee42bd847a0af210fc367043d0b5616a898e86530ca45224a5ba24a29ca2eecde90bb909ce13986c094a314bc2d449f1851e0a1c4f84a359e2639d2480c901148e178c52049018bca17b4549481386ca0d9c69346778cee204a463c5d91b5920ce06080d50e121c623b9c5e3118d0a16142890081471dcc051471f883e40221c4c0290711040e081871e8c9f009c419441d8cde193a063c4f10839031606380c49463197c8684a2f875e3d6a204c50d21d109d6353907c82bb1b1c0ae404b881209d402543258bda0c92466c50d0cee453a216c5ed08591ace1bd837d1199086e32f848f0d8e3964353821b0d6528b6060845d083d277e4ef9154945746ec6ce4a1f80ca0c240a6442d885a287c7ee4a25a12e3864729407fa0f201fa04fc43f013d287e7a08518942f10e4543442188420302505c17500fd072e118822f0a8e008c33b81ca93f319440c249ef8b421e9a4f5c3091d4d27a62d084db0f4d279e1898f6686eb17b41ba8a5b2095277e1368326939719cc8ee49c7920e1d2c46e49a793ca26c2462c3051189263e25f85831f85261e80f8d9283930724111430385220c0a4c1c56707c925365f98c5d08fe319a499cc0d187e07ac5a74765837609821d6d10b04c10e0e1c1876486b33f041d6430386060d62494c4fb0321249e8db8a5e864b030c19245c587e21712043c4dd010e44720b0c13302c1248e3088c7891e3430c23648ed8de2307a475c4fd0d6921160b586a110891a4e62d8c6906ce30da24cc135061a137c6d386731b9a1b2c82886931bda3ca224bd1970ed6458424c84971ded236618a8673235d0ca6335832891af08b438248cd884e03023cfc6c70f3e1a42463c43923652316264835d0e8e38c245cd1c71b1922462648e37060a188409587af0f661bc472f814d01de146a43bc5e5064d1d1e2718f628c4338dc1828ece8837029c19540c9819221da051cf19068644e202cc059095a140c20d80a2893f143c16582c7230219348fd42ad8be645420ddc03b037501fe06a845d093e17cc3a38007001a22e403f82ad0c4218a46ea81d100762242460ce210d752246018868f200d1d1e06a870908ba1d1c86484bb027a224427e84ff032a2cac07c834a917300c4085407f8e120acc03f810a91530c244b3489789923b2224fc0d508ba108c3bd84ff093d1d1e06a8023201642647f340f981f2190e18c8e9088cb02bc04384dd1de6447c85d40f9816603e210dc5d7208e39b40208ee11e7903e636780f9007608068698fcd0d7503e610080f9056a2fea100c201117203e45fc42018d9e086c44b88c1118e03e41208bfe81f3086c45c86cf112e230446380f9047e3cc207cc21b056a22e436788971182231c67c854f10aa175c2e3860101ce233407c88cb004e190c214846508c611747978373060222a41db82010e8d22a6697824519ed1d1e4f589e9129a279c4ef83ef0a0e04ac1fe87470e3a466a321c2b511721b3c44b821b1182231c07c88cb004e33e4466854f10aa175c30080e70c8623141008b13115123161d783b9076e3cbc69d4201809215d47f040f98d9e225c45c82b519f2233442a85d70c02041c07c837306e2190c61788a9183a153c1228bd9118a08041d783b31e5e34ba466c2b503be07dc4548b2511972e441228b80918f0ad44e288cb119a35240ef81f719c6231c5cb48cd856a07c40f781d91772231c67648cb856a334465681fd03ca2dd464a88c7820e014471586429143) (q (ReplayFast.packedGroup 6 0x65e2918fa108d50596765900e8227138c8724045808a059470e86cb06de044c0cb8345136d065e02286cb06e638741b78113148a0c2c15281970f06097412c86bb0cbe3b9455981cd124e0f32089c30b008a1b2c1b982a506de065c70e8bdd0676143c724878302da374c12e86bb0d6e197c352918d1dca2acc7d181cd003e043c46082ab17ae112c238868502262ed219dc165134201145ee816506160cec06e893b11ba26e445c89aa86770114365836f0c4e0d4a185c165061609dc70e89b68617034402286cb0c4e441c06e849883cf1c940514165808a060c70e86cb032e0dbc2e1857d015a189c1a982cf02ca291405f8c5917961bf48828c1b03ce2d8a0b2c04506e609ec0cb823d06aa0e743498c591ede0cec3948723061604a426491771c9601940a38e23022e05922bec183008a1b2c1b785c31c3a2f744898627122a14142be8f6f124115f62be8e3a8c4f037478a45c3a31646941a9457da32e23fa2a2c7b90a89154e3b091688a8b1cfc55b84431579125605a910e800b046c08c800486cb0d9471c4197808a065c1b9441193f23d9a1e6cce516fe07cc64a43ad8b8608ea1b8c5992321058603d90d680ef01dc0b0431786f60df406087a90c4d0b1e26d88fa855719c426d918884eb33446aa81f3177107a63de8426838b0f34888417b83d23032022c0b302f602b405a83190d96374c1d686bb0bb20c5c0bd8e490d9602b405a83191ba60eb435d825d06e209d409d80451bf6176c35a82c7083a2f6472082ab122a27c44ec8975038a11f426890470f623bd44528487162a33721d6c31902da3f4432f86890cf219747d1918d003e2b642d291bb22c60162155c04502f63924163841d0d960c5c05a80ad0d76176c2ea825d1bf60dc409d827505560eb4268904706f23bd4243853b0bee31a424a88d310c10eb618b8e490d960dc413a813b0d6a2f6418c8dd302da3f447d1918d038a007c09b83eb1cda3b2c56c91bb074e13bc4828c3d051e276a155c31702f6392436586bb04ba09d42ed86b5008a0b1c20e8bd90632374c05a88e7038a134482383791dea1efc24341c5862e0c640b68fd10a1e3e8c8c68ab3003e04dc76582c10d1a15f20bdc31702f61c5c36785d90d761a94155804503890e76283916682f70c64022830f062e3904365839d02f611f4268865f208e123c32d86fb0d7632440208ef5090e20243e687eb0f76200c2a987f882f726dc20883ad11ba26a42648bbd02f614144c944118e1e23821d6c93f128a15144a489470de6141c2609042873b0c5c3658e41061e0c640228301075a134432f9047091e196c35d83791922010477a8117090e0e7440c87e311361f1c390884e873b10441ce84971c8a1f9a243c5d51b3239b47ac439d873a17d4378876f1b12278454d84871549104646a8e4511a10eb647483ad14da25d454a841113b10eb61d6849714c22a344bb855313b50eb61ce8da307590e762a28979073a25fa474c915138e235649088d511d2121c48c470f931a1c3c49f48d39fd630ca452c91f153e22940328287037e2b648718b768e4f16847e2470f938226ec2a989be86cb048c2c28364890f04ac2438da311c11bce4be893d11a6125c4bc4487899201943798d8c875b25e448c89dd153a26ec0948ee286cb2b2c6dd42c79cba3f4c163433398be18546304275839a2bec02d819112521a24738414b973e052a0e2d039075906c668a8d5082f73b0c47687ae808b02cc022411399d607ac6bd40e197822fcc5a481fd1809011635381731832038419a8253008903861a083650f06422c7d78274808b0dc439286a7229a30640b983330e7a044c325833504621c5c18f823d06aa1b4475081111b0a02d4167830d21da0b8416e817b1ba6198424380450a8e15c446683ab01c217ec23684bf15aa06c40e2870f0e4e0cec57641b1962e2c4458c81b115a530660b986a721e5121626284848a6f073c0e685371c01302e85985f4908742c44214b4b83ca2d2a5f9cbc103e207bc5ae4bf18f521c625f7cc79182a079461e417ba27205ea5f6c4c90252461c7194a35946a1dba5f5d13d0a2d2fa67c489fc97c717b471f48139026354a47fc87711fd2f8618d8878819b14e429f85f7083d030e06180cc97bf11d432f9047078a1a521e6c67b07992f7636790e697b33ed456b4a0b8c06350a494c50f15f624a487b48fb8ce23baa0afc8b70e09033621d85ed02bd01fe22e80cd097604dc03f40cd81aa033450544698cd647da206c40d08d1124622388fa886b40bc2de423f8bda124210ac20d0429000611f8000885710d4215473f81ce1cfa5d9c47b1765272e18a89ca883b1a8c20e41cb834e072a216c50708591196842846490f31b1c43c4bd78ce23ad202cc4b300b10aa6154839697a3283c81f89f481eb17b407a4bbd9d0a3b0a17bc72f05ee1be471e84e509c6389a5c7cdaf177a46aa553c4c1154d263e23a84d1131d23ee28384d886bf0a5c1af469183f6078460b427d845609f464b8cf103b63362183cf6511f61a42035c30700d62e3c7c3814c979f0a7475e4ba583be2dfa3a9ce3514c117862f080170ea517863a98ba5000e00540268ad88a5317842944bc79e0236425e0cb4f187e07dc5fd4bbf862a3b4a5dec13d06952d1642685a485cb0b9c1724aad969e30ec1db8c3e813f141c04f42eb968a) (ReplayFast.packedGroup 6 0x49405d91b112a102ee09280bb010e28244a889fd22561e12092c30f0736368c02f8087141246944fe405f810e3adc5008125061e0e6c17b805f027e23cc1dd8da313fa021c50484d1211e399c706837f022e09ac501413f92a2049604391a31411017e02f8087091e2822069c6a70cbe411c35c8e0d1e79017e05d89971042021c504812300be04941cd8da3027e141c509883101a504fe02f813f104a034a09fc39b010e2824091805f024a13245f44125897602ec0438a09073624e43e987d11ff204fc027895312b2141c7c491a1098e10a4222895712ba168417a405f810e28240918951061e05e415b80871412047c0928123022e0e6c2648da302521b64725917922ee051c18087b300c21b042ef86b31ff200444fe84d10d320aa45008ead138a071c02f822112010aa61cd8e9105510c3e05d8996856f02e40438a09023e0494091839b02f20adc3e9894f019e256c2168958856f0c3c08b839b056e1b62187c0871412049408f80b901760e6c3f88995019e2674216899a856f0c041cd84c9010e2824092811f017245a472591790df21ecc3b586c10a36177c214841f019e21944804179810e2824091811701760e6c3e887ef1b4645dc2fa8827060219cc85340bb872e05e40c180ba82f305b415b8e49061e3a841a180a31e5a00746e38178861f27fc15b8e49104a20841cd84c902821a8418788f513ea22e486283a91422178403386d516c50ea60438a0908ea133c2c283a90ed638f482586bf0d82285433185df07422d121d4c39b217e284a187c39b09922ef42838a04856f0adc0438a0913fe197c823816d0a1e11d483b8dad0d8e177215bc0871412134434c86a11402143c23a839b208e197c247837f022e23cc448826b13fa280c339813d1c1a1a4c1e289c5131e0ada135c44d146a466205dc6fb12a1021e1878951010e02ec71a826a810f021c187c27701770c3c4cb4087810e0c3c4cb839b0982141428b876b1c7a3b0c350839b0982141428b876b1c7a27f409e80bb1b5e27cc06a904b140d021e1cd84c10a0a145c3b58e3d0e9a0c3c0438a01133205b41d48955017a283c09e819113ee02e41ba8a1d01aa02ea1d4c30f04ee2662187c39b0a0a3dbc4ff839b0982141428b876d1b6a3dcc187869f0d3a3a8408b878f090619441bb85571cd61b1c40f8653141a14a43cb430f877a19441e688210736130428285170ed638f435f86631b623dcc2ef915501721acc37c818313e6112c727917d141a281c777845d0ef60c3c21184bb075225441f98e2f1ca10f360438a010736130428285170ed60bdc180836113be27ca1dec39b0707130428285170eda36d4800867484d70e6c0438a0113fa02f626085050a2e1ddc39c876f0de21dac71e871d0cd609ac36140638982018a05dc9510736130428285170eee1bac39c876f0de21d143b58e3d010e2804411881f11e627fc35086c11b621afc24d86690cca0eec4f985e7117217a450683cd1406018e7a68067089a018c73a80bb017a0ef408c8382879b1b1c43e43bb938a457c7568360861f0e6c7b984c10a0a145c3b787450eda1d243b58e3d0df242dc7688a031046207c502849b0cca13ac21f838107761e1c1fc418d9ee645542ef9140810f0f345018087031a1274724839b0982141428b844b0ed506360438673061e3df44a8839b031a0aa6506917b13e5063637e808793fa0e6c26085051f12265c0f38407010e27f4154866b07361304282847313fe3b0c3d98fef031a0e5c4cb42a9879a0e6c2608505055214543b58e3d1d86288450c82b508c6144a154c3cd07361414239842901f220ec41e8a27144228cc76183a10f5a0fb44cf82a91fe50fb6350866b07d9144e1cd882d1056286450e8ff31332368c2328954880f021c1e6839b0a2619ac2038a21143223dc31e8a1d08ae1c3c2238a1a8e1f0e6c26085051c7e177c59d83d48c7b19ac1cd84c10a0a10ec5f189f6880f18f4289418d9c3e04b40b5818d080e12821f6c12d02d60fb4422463d930e0e6a289c087073629845078d930d420f34508847d0ed638f44fa904b0d8228542ef84570daa136c2d089ef0c7a1f0c716408793fa27fc33583cd073613042828ec30f663fbc72f8451088a10e44798a290736141423e8a231c6625640578086879b189c387839b0a0a0f34289876b1c7a2f4484b8ec313ed1c3e37e839b0a0a0f34289876b10ee27ca37ece49132d0f361d78a0d079a1bf436a8493138a024c38788cf1bce2d8a387c8f916c51bf607c8a0c879b283407c86fb073614144798d97079a1daa37dc277132d1bce1a8840c8d7b0de43658c91146109ae264812b060a23148cd8ec306c2053419e915d04d5138621d80c309c61384423849b0d790c6618c8d168afb09ec2be85b08d270f1c1eb84be80bb0174174468597720774676460d961e2d0c0fb8ace8c1305540c045c38b8634fc6a286051a8d170e2e1860f0c12352a2e1ca0b1a8116c6670860d0c2636022bec60b0c2a35f22a2c339139d0886159822089330a0c2f2822b1d3e40fa235c46b04960944620446b97f6093c603444b91e6265c1e6d0b113e50d1658f885486772c7c67c406b825601aa117c7f50fee008a0bec17d045e2282022c0b300890c2e005802102222b2212dc25b15ad0b268da8e7d05910a962a2844b122906262d88da10311))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc72d8a610236245c375876f0de21d143b58e3d1116221c444836106020c244ed86730d423e3c3608db1093619a433285df0bd2018c54283a11c16169c2c38e2082371ddc39c80a314f6034c13b90c912ee04f472d8a608233028c53d880d148e09fc00b40fd948e028c53d852b0f7a00844dc811904f62034864817701aa04f407e4119801e028c53d8021137209dc4bb852f1b261ddc37587390a22222472d836114c20c04184813d13b64324339859f122e04645378e9b1dae02e41618f4d20362a141c880830742136c79b83e08233291c0518a7b004226e413b89771b261ddc39c8e5b14c20d84339830913b60c04375876f0de21d143b58e3d1116221c3508f8f0d8236c424d86690cca17a4031865d1c162a1207ec1d5033d028e07e80d3001e22240518fd10152291c53780391e022a3435090c923b22a4a07ec00f008a017c4448917004226e439e80a302763f2c58f828123c1037613b80d3937200860028a6f1ede141c5464005800a189c53d4005800a04644bb400580422a5c6c9876d0e921dac37c888711160c7c06e800514c2245c2828a8d1da213ac069865102361b647a9830901fa2a1208dc6511b5a171c23f83fe81a7364c3b586f91da2059c71e90b70cca45547b9876d1b6a222c443878f030a120408d8a85070a06340628a92804300841828eb90db100865309047091e010408b80d30db20c244ed4005860a13240948d93004239a41b086d91ef21dac0b486f9000a44fa08cc00f01ba245c444903b152e13042828ea11d023e246d38a6081fb38344ed40dd8232037407e8a6081bb0d5406e40fd9b4603f208cc13f02322a5a09fca7b02e638e4823865f12ee36b409484c91b462ac48bb8a611c1a287c4ed41198232364a06ec0dd14f504663b590b1148d03f64bb827713723e2c8d18a9681e3387454c40cb9bda43f432686b88183003c70e88810632387453c80c11d4237347a580b314da297c4ec80cb00bd03360078d1681833874440827709be047406080cd026a0c4418a8e97069e003c33982f91bde37b487e8ea314a21a52066c0170182387453c827714be26dc536816b06720ca2065c33923a20c0a060c00f1c3a0474440827702e602cc74080a91b4e1bca048c277136d023e022805f196a204c1228d02810b003c35d8b7909ae15ea010c4c902520c148bb814c803b04a418291e5227d005e059805e801f005c007871901fa033200bc0c10d9a005c047801c802f005c00780210fca190c4594021803a005c060800f1066117428683790042420481b864306a222b483d843f1ad90086007801701f21f6a00ec017001e0efc07c88aa802f003c51685df10660efc1bc8017117a20040d08f730fba40dc45d4017811e0d540078017004228b42ef8833003900861aa808f0182003c00b84c7145a177c419850d08de10fc0788e3f0f9e19ac84087fa803b0de43ef8805206e3dcc54440178182003c4208a2d0bbe20cc22e850d06f2008400e8539002e1f944059081206e024444e80cb03aa0d4446488c3025a1b14239838109861ecc6748d6d094206fc1d880851755023e0078709017228b42ef88330996023c40591690dfe1ed436080918d421c94453408f801e28b42ef88330342201423785170ed638f436086a10e4a1ff2007c00f110a1d4409f400f880a1f0443a811902f213241ce85170eee1bac3b58e3d038202440078017027e071c047853f003a111c11088bb100e1c9403386c7096a08ec4208b8d0d3609cc899422182f202440078017027e071c04783790442019c5ac4221827e21bc0e3c0c106f227a208cc1c102f2132409f811901220de429f801d0f8a1ffc8238841116222b43928447217e12d411d876b0ede1a6c71e8745038e177c362849b0cd6224c2cb84db1caa22aa0e3c7c5099242fc3bb86eb01820de4007837d002e1acc37180b9011e22ac03383811e9a2e141338bb0838305e40d0c4c922f2392c3d986c10bbe107c359842901721d5428d413f827e05e604887d8827f38744468119067e1f04442813f098a45843bb86eb08a203dc3e0888508a204fc26285050342177c5f5858922c21ddc375837900c23cdc0bc842083431f04442813f098a45843bb86eb08a21acc0bcc0b901e504fe442813f0f8213248b0876b1c7a1be41bc90470e4a228c3ac88070b2e12d444c869b1c6d04fe3e0811910d2223426d886f09a2136c151813f0122003c00b808f06f2019c2278905175a0e0443a413f9176232421a8d8c824b09446564119808a4702065c66b113902ee1ce85188123024413b831717e1024605d809104ee1aa205dc0c109be0de400e800f016e02ec4f79053206e01142869081004214e400b81d510820c6c2d182a704463ed48f8864506961df406587c117b608ba065c7c511661ffc44988ad154e10da048c0c109be0de400e800f017627bc8298539002e143484081d5004242b413b8017001e024421480c106fa0dec00e80db084e177c31586230582206c3f680f1102d02ee13b8bf0808f133c287813d08ea448c74d867310523aa46e28058804b09bc6c94005808e0464012871d08e604ac00286dd0dca1c6c065826901760b62065c711008e1c74065813f0ebe0b641cf8124827f1c6c38886670cda0684169812583c6070205dc2d30cce0682043c46322e5017e02f80871412) (q (ReplayFast.packedGroup 6 0x12a611e882e894708f441b44a1847a2c7a14ac23d0529127611e8e14893308f479a4217847a085a24ad1f100bd123611e9082891708f48f34487847a3db2240c23d23d111fe11e915888f346e402f4473847a3dc2237c23d237d11ae11e918488c708f4704444b847a373a21ec23d1b0d10de11e8778886308f487c4421847a3d4213ac27500bd107e11e8de0881f08f46ea4407847a2612202c23d1f9d0ffe11e8f8287e708f478843ed847a3c6a1e6c23d1bad0f1611e8dc68343068402f43bf8baa017a12fc25f00bd06f611e81bc84ab095402f425984b2017a12ec25d00bd095e12b805e816b02d402f425384a6017a118c23100bd06de11e81b6837308f40dc42b9847a0ae215dc23d057508ce11e8232877b174c02f42a7854e017a1a1c5db00bd0cc611e8330815702ac02f40b18162017a020c4cd091e197c823865b077a1ad435d80410d4a3cf41a1848a82cb059402f43bd992219846cd40cf819e1c7a1ddc8b7211639ac4178fd50b7215940cf4187852e0ce40c343b1847a2c7c67943a9862a45ac066435da13640dc1ae91bc866b05cc75086a7066a37241168faf1b590e7e17a869487370ce476643979eee2b7a1c2c379186e2fec6fd824518390df601c8f1686f7092467a436f808a40b21b5c04506de0dac36782ba80071c340014179808a40b40bc437988d6318c5ff824d186d0dd62ce819e801f003c7734365801e40721aec00f06c90d1e007849482cb003c0b24343801e121a19fc00f20350ca60078be08633003c2d24317801e2b620ccc00f0331086e007821a8397003c0e54311801e2302187c00f10a10c0e007889e85f7003c3cf42f9801e21e217ac00f1cd90b660078ec685a7003c43242c3801e1dd2067c00f019d0ade0078e9280eb003c03a42a9801e3c02144c00f22750a0e007873c84eb003c87d4273801e477a137c00f095109ae00785ca84d3003c3d14261801e3fe211dc00f1e0508be0078f488447003c7a74221801e3bc20e3c00f1d9507060078e2e837f003c71041b5801e36ea0d0c00f1b31067e00785468047003c011415f9d2a011428586d10dae128c78d91010a46017c0578109036a057a0cbc00f1cfd06560ca8ccd048a34820cac2510492328a0c6c275031a07d40fb8b9c831b3abc65a4179808a0d1402f4177875e16a20b4c58305f5054626f86948293003c5e3406d804e0774036413f808a017c08dcc69023330241228c30816f1fa405b8f1700323c2a07ec20b0a8503c65828b070a05037607880dd01fa10c421d8abc81fb24d4078c93101e210e421e892c81e324c449584511571037655f854d088e2aea06dc521125e065a059c00f058e3882056c6730695018e2ec805e801b003443380b300c6006c43080ad0fea3dbc3a582f70a0a216443d80db0602037474c87d681bb02cc00d886100c602b43fa82f701b60c047b7850510f642bc33186c71dd902b613b87d7015a018c264801b10c21a8405980db0e5e1ccc39b8e3d0de2397c6d881491b26045c247887a81b7069c0d1835d06c20ce413d8fc700bd02ce05180b300c600143fa8ec1088a21ca059c0a3000a1a8406d80b310b1036e13b87d70d42018c46288910672005c3df40b3815a04f433990a70626204441f82890bca114a056c2770fae06940d48301060a216409e91fe8147006c430408f84560ce468740639c3a2202023c26110aa017a00dc6a722990036022805f001a006c80980050a82069c29d883f0bee08ac42e401b8d96006c0068005008a017c2a081a70346069429d870504f60abc1b1883f0bee204404785e519ae076c677401b907e006c02388610686404a023c01b001a011a00dc00d008a017c3df801b002a1fd406d80bf00c6069c809822b17a9018e3df87f5017e005400d80db008a017c0d38063081e2182031c0050a82069c0d2853b03520d042fb88590bca0542006c0f9008a017c0d381a3001a006c7dc868e808f20fc022805f045615040d3853b02da001414185f7008e179467d8d2506ce0652023c0b909310086056805e800b03c40518a7b0166203406e89770992011c53786a1000a0d84397873301fa38f437881171b620522002c0dd12ee028c53d8005004226e4059880d01a6298409e891700c62a4c2868a97060213442478673208e2f7c08b837f04d62a12023c00f004226e40518a7b0166203406e897701a629840b680631526001454b88891d36036406b85cb09a2123402391bd1ccd03f6002848f152d034e26480c39cb61d1c31040b381a6003c0028a9711124072031c00f000a2a5c4448063004240744dc4063948e138448b4005948e14140028a9300c6030c48b4063948e028c53d8d930eee1ce40318a6f22ca005a031c0a314f6291c03180a314f6034c13b89771b261ddc39c8e5b0ea500160698277000a0fc40b6850f08fa1a945d98fa2800b028c53d8a47000a018e13f805f01662032002c0051526364c3bb87390ed638f43a68a47014629ec069827712ee396c530813d1b5e02e41ba40059b261dac37c8a470232046c48b8063137200148ad8a6e80c7364c08c811b122e03f43bb86eb0e72028c53d827712ee396c530813d00c629bc1a38e9b01723d34542800f074214340518a7b111219cc26d84bf08f2151c1b08b23060219dc15f4063801e291c0518a7b0232364c3bb873904ee) (ReplayFast.packedGroup 6 0xa61af857b0706045c0608673005224ec4da85051b261db46da848306fe269c77780870602018444b402982760b14339835f0af60e0c08b839b0a2e1dac3b686f91c7a0c9c8aa8db501921e3c2418557005225bc7a98ee112d900a61bb80b90bbe19cc00686d917da3b4485b83010052059c3328eef07da1174156877b0846129c1f883750f550fb61f68f5310d6031453f43ed90e2031454340c986be15ec09d839b0a2e1dac8aa80b9064e177c71e86730706045c54489731c961b6485b83010612126c77789d71502168c21f801d0f560324253877b151d0ec610d89b4875317cc2f881be8737003410d839c87073a8409d40a7814e400c023416b818205aa1afc0c102760ea41aa835106690ade8008f5284f70034209416b8da626da09dc35501820d3c3638c72818304ec03f80c102d6299c00b833904871b1c634416b801a02a400b80af062e02e407d801d02d610b4534416b84fe0ce411583b0827703043698a6d001a0d940b68277002e3e8c19c813723920074815827f0761030613b8dd3001a0d940b6850f002e3a843538fa30896044445040b785160072039c3051d110076006801d11fa01cc4af8277223e268452180b7148a0fec2828f6f147102de039895f003a23f428880c080e701cc70e8a4480e728fc1c184c9003a23f41fe8507063e1a8428b8f6f0ed626843a68e3d171e1afc05c80d509363bec520401d9c3a29140398a3f02d636243b58e3d0df213242238507004202d4006801d14721d644d083170172136403980451476039c13d401d9c3a29140398045147e05ac6c4876f0de2132451d80e71d42125408b880d1f6646b451b80b91d360072039c24313420adc51c80730a161094073800d0da63f44002827300720a6c09d80b7057a3fb2121c073048628ec368807301ce28fc8298fa111b6257c51e83f30b4a290a121c073052e0e6c51c83550a16109407386d3057a090c36483ec84870e5c7da824280e729141c18a3b052e0d7c4d08073073628e21afca45147e0e0c13b895f099228ec15b8a390672141c1af448b845a027411b83310a5a161c2438afc884b039c250817307f3060401c842080e70e0c03942b78a1e039c006827707f229143698fd1056e0af41398dd309163caa1fcc38314760a5c13b895f147e3f948d6877701721ce474d83f9146d0ff6283838314720fec26485170ede1bc41fe85cd13410ff651d8e35146e40047d943fb8706257c13b89a100e628fc2e5816b92be09dc0b589a084f723f413d8ed5101a018c35086c10b461b1c7cd416b92be0e0c51d85071fca1dac37c85c302d6363c51b8f6f084a28e20b5c4eb1fca1db43a484470a0e05ac1bf83fa82d705ac51c84eb1fca1db43a484470a0e40dc5218e7b07fa19442e38dac8b87045c2838f6f0b85173685a876b0df21d6451c818313420e0c039801d0b97005c47e401d93420e0c51d8a3f216a1ddc39c876f0de21dac37c84c9003a109451b43f99cb628ea1c1c00d0706268409d82828707189c51c874b1ede28dc28291a514850dae073836a80e701cc002800d0d8e104c7358a430ca20e0a039c5cb11fa28fc28384450b6217348d0876b0eda28dc37c915523260c9c3a483a9017229042ef895f00e63b4451e84eb07f20dfc1c090471485172e51d8425146e0a5c2e58361060a257c8d18f8b1485172e09687371cd245e4260895f2256290a212c6a70b963efc52082f701ce1ad435c86c70b8e001440684511f4a0d843b587710602455419387930172177c30d85890f56129c48284248b97194432f8a430a0a1e3c7b781170b873a8451c408f80c610dc04745b18a0e476a2ccc5131dbd163609483611c361cbc39984ed1c7a1bc443686be88f307942c6439f801a0e7a042c6c901090c2e35e904680330064185418982d60622035c4cb00d50bee00682fa882b40e402341c98b32072210fc341043d065e017912e80fb069420a407180fa01c40da819703010b560eb82d4847308e423c45a98cb219742a943a78be60e9a2a9c2d9038e1ada221c4430aa516960338a2e84872b7c121824104922cb2121cb2104862cd22cfc3b307722e141228b6e8b2b161c57e8b0b049e2c0a2c3c587049609445964587966a093459040eb81d630f45e280e916b50e9e1d385950b0d105604c805700450546339815087eb10541fa41c9862607222cec1ed1729165e26f81268a6f0b7429b4135909204d40fb8ca68b0b04840e091ed058512de001870085fb129425b815a826b07f44244013826a19cc4e5831505fa19cc36388d91d7e3d540098990887713246e84265887617b413242d785ae365a2c1c4bd015a36422bec6a1222a28ea2bdc4c1099225ca2a6c01711c9151e353884a86f7151c1bd8d39048234421bdc24f06f5151e6ab8d05048634b229fc61b206a146a0c8c2a9032114ee2e1857d0c2216c229cc2f51051118e71a816d0a1e005c3538ea1066a374c231848b114114a633786710777071c0d086b880831b24020423d847a0eea1bec23d06f905f611e8ff6816f08f405b405f82fa017a291c81d00bd0d1611e8344868f0d1c02f433b847a0cea12dc25b00bd0116022805e8a4308f4792440d847a103228cc23d16f9144e11e9074899b08f45c144c3918e017a0e5c1cb00bd053e11e814e89771d9402f4201847a080225ac23d116d))) (q (ReplayFast.packedGroup 6 0x1242019c013008a009453e8a8b006625ba014c013005239044db4029802601a4186802880d300a4009806b043e01a2014c029127501a6009806906d60092035c013004a0114034898b05260db44c58045068226ac0bc84b9003a08ac21b8cf1192e09f40f981f511963aec19d40698926004a014c0131c923e6401489ae806704a414080bf05ae1d6c7a640298026009402291990eee1bac014801c80271b1c0094029850216f2009c01300661dbc37886d314f200a44b584c9003a0094006807f14e2019c0348a5500d604ac20989d1029a29dc5398301082101a6009802912d6009403f8a7100ce1b4c53c844d00d229d4019876f003a039c00684130726059c53b8a7314b627440498185106a0a1c32883010b822e4a03fc01300d229d400689e90b42115c26d8e2d006e104c89b406980661dac71e874d002600a44b586d314f200740128325047e099453889d109d221f42348a548067004c3698a79005225ac2648025217e29ca014c01314e6004c3698a7904ee26b400e8843004b00cc01480250026003474186a714f229cc20986c71d42125453b86b52116045c23586590dbe17447a988d705b20c3c53886370746139a019c029004a004c0198e8314f100ce014801304f629dc014801314c600cc59889ac806700a40128013001a0d9413b807f0af629cc53a90d50afa1daa014c0f9004b009446e801312160114014800b0a4205d2014c02511ba05b413b827b1f450096009890b004a241c096866b0052245484a845f121e234448684cb08b60074071891080530094483801312161b3c006890f00d223442098913013e243401980131216003448786cf008a00a417a8f7d1dc202cc795865907fe0d8c3138101121102ce009890b001a1b3c01482f5079602ca04fc0131216027c0c2880f11cd02ce009890b001a104c48986cf1dc202cc2e38fbd12220ea439340b3808a422c25a40698306004c0ae890a805314d40594025921e004c4858183004a057446840258026242c0128f991219009601289150992141c009890b008a10fc28a876b0df21d6448486a702e60d041fc884a804b004c720890a802700a400680c5004a01a44878069004a0304488801301ca007209dc1f716190306009802500d2003420989131b261ddc39c88d10052059c00e89eb11cd01a60348013003a3a9442190b106021dac6c9814680d304ec009801d09c226cc0b58297005200344d884471fca1ddc39c86eb06c203dc180867302ce0304877806882d704ec009801d051626c47f287770e720d8418089b100520d54006867308261b1c24a90ef13ca0c1c6b7413b816e04ec18082770052004c006816b0ce60b4c877857b003a138453f8971089a10d428d416b827605ac1d7813b060209dc0148025001a1b1c0b38093030e1a8c20e864b0d69061e363800d05a6004c17d86510cba154c2c98187031a2f3c0db825a830f27540c289d682cf1b1c0b3416b860209dc014800d0ce61b1c877896d0612274c0b3c9e7074e16a20a3c00d05a62a2209dc01304ee0074145800d082615ec1ce8e890a2d04361b0872f0e6e38f472f851709c638da07ad0b1003903266348c8d04a23022047c09d046d00a600686c7005200ce295852d0bae0c42014c6c706aa00a424a834b18e500a6363800d00520b2420e85530a6a023c363802506aa003413b8329069a356419c8545135624240198a52811f1b1c014801306aa00741a5827f1ab20ce452980d312d100a6363802502e6422c735865907fe08b44504013804a0d543698915005226dc009808f14be04b40c38a6d0d8e05cc3538e6b0cb20ffc580408f801a023c062c3150183137c36382f91c0614b4059c53d0aa5023e3698025122a004c01489b712ea04a46e9818714da1b1c75086a715f20df2009c6d3011e297c0128915003a0a2c01489b706aa00342098495152a29b41a7801312ea47d461c82a713b1023e00e86d3005226dc0128915001a40a433586f71b6a104c363849500c62a5453686bb0d6e0624328865d15220c0c54584570f2900ce28e872f1dfd00a601286d3122a0074145827712ea143c00686c7005229b4350862114be04f404786b70d7613e435186a50cba154c18780b3150603d454888cd074e1a2404989d915ae0632014c6d304ee25d40068413152a1b1c01289150516422c7358a8b0b8e175c2e886510cb21424200819f15060aac18083610e6236d48008484804b0094369813b001a00a410d8a94805300943698a8b0706045c0b5835f12ea11f4262803300521d5c3ae86f9064e1b848b48eb306020c244ec82b31e8e2a0c8c18a8b070211f47a2801d04da1b1c69e40298a12120c7d8837f005100ce284802506be1b4c4ba84c508fa0e0c08b816b0252220c43f80610066051c70781270dda1bbc08686f91c7a0c9c6da91691da2120c7d884ed06fe155c1c38a830d7e136c2d087a70cca03145484029810e2a0a012c13b0706045c01286510f1e0d7c0068029043625ca014c13b00520e6c1c1811717da0184605830906020094328878f0182275c15985a30ada08a2060c13b001a086a014c0250ca20e0c08b813b018200343c783b0804b04ec006821b0706045c1af813b018215ec01480250736145c7c4876b12ce296452e8e3d0db23d4c85b830114ae198c77740258af624ec4d480251369) (q (ReplayFast.packedGroup 6 0x29fa06bc77d1e4e3f4406b81c0845f10141bc421f816a03720e9c0450579060e316862f0305066616e8e0103a5060e6af8ba9076a3592094c16d033103360228a788027004c0668fd1001a08ba066c0cd1351004e022831d002604a41204013802e01144e682410522004c00582b88027349c7328357163a004c45a8407043d033670e80cd14bd04a645489cc819b27341208183019a04a412182f711520d82121c29f05221254530412992f20c2426481291cd23a9c52440cd801a005c14880cd060208fa0c1c00d04823dbc2828183223e29720c1c183139a05d44b38fd7053e0c243b14241808a295211fc2f706c108f615185e506c2114c39b84e30bd508ae022831c8023133c008420182da06048498039062d049602283488193235c09240458d96011410080c8824b08f4092822b197d04960928cd4847b34dc0928d4c846b002c15d42338db63c1a115c24d18c5080636580450076080210fc21f049209046954125849e049210fccf1049e340210ecd611a3a0914664421b8436346c1228cc6843709441248c9e842f18a42fd41bd860a2892050c0a1031e0cac1d641b9883e09520b5c03502d6081429581b8827f12cc2868b3323f210aa098cadd072e0df206dc6b1080a235a014c3bf019e00a42e882bd0b723cac1df40cf8b720efc03a810901b501d677e85b7077e16cc2dc85d10a5a033c7b08487027e0efc29684870b7212bc2db80cf0a8204c40b78075015e16d405481bd23f217440148b64826317441df80cf0a5a121c2a084651ba600a42dc8de915ba041409885a716c9033e7da85410ba216cc2da85b70a5a0efc2dc82171766030406780af0549033e21580cf0549085e285850d08ce10ac243906a837b12cc5d98e04811f00ec0de852d011e3caa008c261023e004485c418988ea3d7439d82fd09a609bc25f4135826a06220aec2a919250136018809900990216364831302ba157c042415d862605720f5c02104d6059a064c0290191079e6618b5a80930d246368c391846304c637804916ad06de1898dde832b047c7b441899736413c5b541878ce6411c26891951bd5054618a815082274684272811282f30a340bac00b000905961a88faf1bc9021626b8371010a19640b241719b5a032a0b5c20520d1059e0c08ffb0369057e01d8520813f2cfc04f8251048a2e2a0aec67309ae1a5a035cdad0d720d34352823500d500ce5a88032829b111c07b86e90ee23f92096ccd1192a07ac5ba41198d96120207cc285051a0a8c2a6404d809a008a024c263009211e2078c4751e890376010802280d310bc5454029808a01a47da80dd06d203c407c82b5021203ec2188029047a057c0968423018210ac08c813187ca41cc2aa83a504c1046624e86870b6a1ad207cc0f900d203741b48c69007243847da81190089046e5b88245171103e603480dd06d201147508dfb1f6a046a078c06901ba0114082821d0062144c2378599036a182206ec22d01b9038e16e906881bb011406dcfb5095d01a67da8069045a1b2c382804480d304c41168069008a002c254800d06ce00a435a81c70ad215742b380db020a042407d815f025a0f9421180f081b70114098800b00d20d9c73881810072148400684a90d6a071c2b48029045a04b406d40698d620dcc2b28045029a01a40c084ff09f63f4406e86b1045a159402282170d5e174407c8513224243fc01d80db81b623c407180c081f31744034818102de05c427f800d045a15940228217055e041408480fb015e057c1b7842301e2136c702830b214501a606e86b1045a159402282170d5e00e40bf84050dbe01a42db85d11bd2214c1fb84ad166e2b7c12280f9020a042481883e308562c1207cc52101c623c45824069808a101401c80dd0d6208b43578565239603e48908069166d03763578565008a13d40c0846b0dbe03740a6c00b2395037628684b30a16129411680450ba20374082810907c603c621580c081bb143427a84f10a1603748338b3301e2091458d414783fe0b3209fc0dd018101de0e084df00ed04b63de849881cb2edc5d182491711038e21480dd07aa0a92062c3eb000a27b422488ee8183309c62f8245180502fe6018c7b04a2317a059c3df0cf61e02035c06b165d029657f80a50492094465040a59a3e0914665409f96ce09245b9407f81ba421a034cadf048a2b6a019cd231ad6091466940298b6e23ac2b291ca802711cc1958012804b0654595401388e611fc052823280170094121800b002601147838029049609047da8bf8805330741228fb517f50096012800b00660cbc014864d109500a6012800b00660cbc014809e8067004c15880450972004c1b3800b027d009600980450016009400e828100663ed4034406b80d609241228cc080d732741288d1080d3004c022800b00d20dec15884b9004a0074140803280d301a401483528017004c022807f05621464116806b00260274022807f094200a401280e721c2002c0b9840c813f3614750407f8026011403f809f037a14b4047409f807601fe0098045004a0074140822d15ee122c022406b86ce0322034c01303ce0114012801d05021284019836f05623c1c21e8fd080671a3c1c28635023500a60098e49005200940098e41003a02fc02282811f3200348d280c5006601a44ba8a8300ce110a034c0250af6) (ReplayFast.packedGroup 6 0x240008c6908c206bc08480db015204fc5ff83311f21021e00581d3000100262b3800b01dd000608680090ace03bc5589073099e11d40068fb511ae18b400086330d5a1ac42aa81610966026c144402b87ce004a004c10d001200ac06c856900b308b4257402b8012043402c8087002500260768005021a023c06a8d2f0192043407c8d3319522e442df80292396159469a8009126e00e40158bf480130434590800901a634da07cc55d0c5e03be01491ca819318cc06440ed800a317c5aa80ef186d035614d8281052e002c13040c9800a34dc5d480c901d2057c5f340d3a0ce1ab489040c596f62e9c5d0877f168d02f631c8c68816705d404ac2a1012902be5aa8b4d0ac62d745b08b5f0b5e1844169409585460a2a013c9cd102a05d414589d51296062c4ec400180de034c36d8005186e2ffc000870301f22d543a080270c660a5412b8c21012a31842a78ef90e021c2c38687670ed2067460885f918ca182c133905d0806367a04ac06f01a630dc002800116aa1d043198295016a03e438186db17fe384462e80bd075e0f6c1e4838b15da2bac33f867b129a003404a84bf014f043c10f400180de034c61b8aed15d600140188001014e2f0c07680b318bd029e316803101aa438a000c0af00de000400980a7017b38742bb40af80de000462e86db17fe31842a780d3186e02f41d780af00420e2c0cd870b0ed2417463280c50d622532062c61d15da2bac03780c507ea1ab487a40c598be3c8c06240af81a613340ae400198c200c436d8bff01a630dc0028ab10f862ad41d783d31842317c199800101da30445e181a506ba438a037c0db002e0574037822d06f101be00b80af00dd057611984ae829312ac13489028263341c1c48bd281f31b6c2df868b01f204c45c881f3195104c60fc81ed16d903e65cc8cb103de349a06dc0a9002e0aec5768aeb0c6a0cc401f40d9802e033c8e540d58aba409426e905b038a0034097804c81a708d412e40758ace005c03a91ca817b2ffc0f88c60814f317c62e83b318c101660c180d2805b0f941758012801f02a401680af02920c5c00780fb01aa08ec00b80591f6a053c257405980b2121c0e1852b0a5a17fc050c53b02e9016623d850f014e0284023402d82da069c0d181a9002e228425780fb0579006e1208334800b387405e80db02e6060400d80591b5a130c1df834304ae097412f88a10a8e044410f80d9068e0b1416d82ef033e09f41ab83ab039220a47d184df000a05446d291d305da03e401682a5164d036606d80bd00b236b412b80d90482151a06cc0db017a006c0b9818100b236b412b88a10222087c01080391c6a057406c9003093d016606d8021017a05cc0c080390d4e006c09888a11f5208c4129827d0cb2197417a86830d0206fc1ab816902ca057402c83191ba611dc3e54169868e05a423d81ca826302f40b981811f5e04c413e82db0036036c1a38111043e008432f84951f46137c00280771b4a474c15780f900a611c41528357164e0bb2098c0bd01b6151c2918257211609f43418e6481b7002c0e980bd02e604c40c080db045d04c605e8173030200e43538e6b1b5a0a7c31a8421087a04c214fc0bd1b5a02f40148173030200e435391cb084215a40e98130847f1a9c251412b876e004a05ec9091c3a09f4350823f02ea0a7c4688915120e132471b80bd02560c143d789130de2398c247429f847e38748d1819312260bf414f423f82ea08fc18183070026383432f891305f6364a183c3030c7e0bee3b58e3d05f502f626080bc8607387448a42fd8e96261c471429f9c3a237c48c8b311239064e07a8192847f387413e891502ea242447386a1053e08fc46e827711a2140422985e5003908fe11f8b310612244c8d188d085f740fc00e42f980f6004a17bc3a100250b6676c801285af135400942d38aa21cb42e742cd806a433c3ea42c9820a011a022c04520c10126022804880d701140354165808a059215fc0450b050a56022829482fb01140be40ad808a02b215ec045171d0aee0228b64857301142f742b5808a0cb2159c04523d50ac602289e2855f011415f42ad808a29ca155c04515510a660228aa0852701145554291808a22ba145c04513a10a1e0228980850b01144bd427f808a298a13ec045121509ee022896a84db01141a74265808a2932130c045149d096e0228960849f01144de424d808a270a125c0451359090e0228940848301141a84129813e02941dc8024821b023c1bc408b8116004a069c4410c660baa061c021016a0b44039c0b9025101c60398d8a8027004c70e8a82802701c40ba80131b1a24340ba80710026362c21c8a7f0852132428b800d073a197c82382611fce13f455886b88027004c532876b1c7a05d481f8a3c80e301c44b68277135d01c64b68013234601c45988a6480e3004c551839d1edd004e0388e1d002625b406189af02ea3874541917b0039030e0388e1d002625b40ba800d1d4200e4353850f0282374c04d83170172002c2318e35147a01c470e8a83051a034c168891a817b030c14c80bc81eb01141a54071808a29c2009c01323462a02009ca830036002c0028d930ed603d4260801300e103d63be80d7048101c66c9876b135e03d44864013800a006c00b80af015201c414c826f1b4e369413c801306020432120c0b90ee6)))) (q (q (ReplayFast.packedGroup 6 0x179436089eb0d3a36f430c86170cd215242e48e56817b02f470e8a6c817b25a407b80bc8237131c0c283810ca20f042c4815081ef03dc006835d14d503de006811b1b261ddc375806104fe04140c08031036a01e422680b701ed046e08b80a714ce07047a98078817b25a453380bd1b261ddc375827f020a111c08d91170039046e13b89aa817b029c0068a6b09a63fec05e410b8c760362084c17504da17ec63885e30bca292a083c4df177d0416000801681e303c48d1810501e203445364105935629b47c58a6a81e303c44b440ff8c0605d207dc7350dd203da078c175037a0072073c1750546114403840c38002030a072c0e717010236073808c81bf039c23640dd81ce037a06cc0e7055d00160858004811302240024017802e0012067c107000902ae0558004816302c400240c581fe0012007c00f000902f6091818880ef0c6c03b405f80be3ea200fc2050599006600f8018815b080c29b40438002010a022c04515e101062098040815300040d040a78002008202fc00100bd02961d7839480270fa4009409f87c2004a04dc38f0025024e1e88012811f0f4c009408988b2004a043c3c30025020e0418012810b166c0094081871a004a03fc391002501ee1e7801280f301e400940758102004a035c4cf002501a61d2801280c70e8c009405389b6004a026c00d0585012e096868503ee2e92024c5a70025010e0068084806f004400081a3008615bc0788f451bc600dc6f587c90cbe123c0c3804b1cba1074029825504061f2432f81870346084c000804d058e097c01082a90091014e00083ba809b0004279825f0d71012e0008f450cbe097c6d64037806e010c78f8dea806f3d146f1856f0346133c000865f0a521a52008c011006e000476280790096047400680dc8097004401b8ec500f200341114011802200dc02683990ad60e541e383d70a5a14ac3f0804b07b2018c35c80531f92049c0878ab309de36b4034867302ea04946378c6b0c1e31b2034c6b909fa36b400080690bee02b47b08a2a80d30a9c32085fd008d014e0088037009a0e642b58322809b197c24780110d721a9427980010042018c006826b009e014c02680931d5214e2026c01100020084006826b00a200dc08f804d062e05c46d686bb00c60f6403d86c7008206dc1528471024a31aa031c001002d016617082de80233dac1e383d3006e1f0c1ec865f00d201642678e67001a004202cc00d000201ac13a806300b2370c010826880d7133c733800d0002018c1a183bf0456022403d8059014e14e2034c0010686133c1df80688097000412f804a80d3197c1cf40598a1613c427984f50a1a01fa025cde3009637ac03d86df1e8a133c0d181668097378c2b78f4501e2068c00086b909e6071c33884cf03461e940f540018096000402c8069009600042ca804715ee058c0258001008e2bdc2ca823f00d3012c0008345009600046fd84ae80970004047402594b22da4156400180d60424000809d078a012c35c8fd9004a02fa025c001013a053a000c025009601ac005810500d200a424e80d900ea15a4000406980d604140258025014a01a404d80868003000410e83e500262e1c12281e6813704fc0098de3018a0002043cd1d1aee09246b040698dea0292012c00b03a6009403485b9015208da034c087004a01a4009809b0aba159c0828001013e02f41da8cc5048a346205ec11b0001027e2cf80008137002c06c8024810f3ed4012c069002602f40128de3091a0414043402580260b24000809f076a0ee401281430435021e000808701ca026c1da82491a3102f605e80a9078a3f6435c40bd80d2004c08280fb013a0f7400083c50d7246f405e83c50cfe1ada034c429026a0014005810500d2033c0944069885204d40028105027e03ec054846100d20f54207868e827f1bd40d783e48253472c24e898280d304fc0ba812900d104fe0948a90826b039c035412b87ca04aa098c455002504a60ba8445142d0466544829305320aac7ce826481f3044407c86950f56376a074cbfb169203a45dd410d96c22f2462240f989a2165a077c22d02b903b626e801281b7083438940d5826a051c424859d16e1034e63d8c7d0c0e30f2064c173066d03165c382490e9e35ca05ec0bd07720ecc5b78251175d02f604d8251198a333c5b883891799026e5db83b51ae9021e1dc83b3175e09245c2406f8866004a01fc0cd04f610ec12540338cbe36b2016c2630039002661b8b5503fa3182000c009000200b437a806e805b000401983dd005a189401f855d093100b60008033001200b4084862b03a500ce0008009006601be016804b821201aa019c001006602f40e94033800203ec084803300de075c105822d18c6012c0628ba70c0a2e82025c0330002042403783cb0b5608b4631820b03ae03ec0048c65010e356c5f28ce70c0a012a037c06f18d1021e63180fb0212317c1c48bc2806700cc04380010136074c004802d0aba021c06c409b8066021c0be800080672ffc0008c630066091c687809b0212046204dcc63048e0004004809f1a1e00b46848639026203ec0e940878012000431b863100590026004808680d7002c0e94009801600f4004800101360e547a283990ad6003c0358c691c1a036a04dc0090002026c00980a9237a06bc35c83c50212050c094409b88ea) (q (ReplayFast.packedGroup 6 0x1abc7334047844a025467e8d49172e32b46718d4f096e193a00ac0170082023c043856701be18dc319803d20e2406482f850f077a026406e801500aa14e201dc03b0206187c023404b802e0104049808f006e075c02580170082024c043808f00f600dc03580370082023c0498ac701aa075c00b808700f605d4150806316522bf40fb8ac480970b04085804a80d7075c06c863b031a18340318b4102762b32031c2e921ed010600b800b01ca010401e80a480830034020401f803e03e201dc41901bd00d601a81a704e500d614181a9020100c60d880f0805f250c066402d851e0072014c0550ae9007e02c82ca802301d403c8022800b04cc002400781ca037c02982f706310016097821e8007320400f802d01822bcc57a800303ae001c0028c53002200c47a14011800a1a2c629400580221c0438a80070006001400f802d0182300c61381f503b631e460a90650f1a31f404b8bc4802300b4601801118ea007c0608196800f000c0168c0300222d6c01d81dd03e63054629820f18d5000e0148c3d0016004463a801f005a03046018c2715e6317c57a8c6b000631f43de802f182a14945e280c7117e09b4021818f000e09740658180805f002c0088af315ea419407e803a800700b4601801118ea007c060819b0e021c540058c270006025c60a8bc50f1a00ec10480d9018900a6014802d003e300c0088c750ab600bc06081b318bd00a6016801f018205d41518016802300442b0801f005a03046018af315ea0f645ad8029008e31ec01e858f190218e401a854301b201b201ac011007a3c7a014c01f005a030412e801107b22d6c2b0801f005a03046018c5f000a30f40d58035007a41cc383858f08fa1cac3cd808519021ac419e8c7f000e156432a81a90c8e02a2008c01f005a03046018c790a9e02240028c3d008e00d48398567007a163c0d687070f36004480b8c8100d611f40168c0318f2153c01486b1013e31fc03186550c8e067a044c00b003e00b4060825d18f605d463c860318fa32043de803d01120e64035821705ee027a044c02d1806153c00f80c10b1600f42c780a50ad611f463f80518cae37fa016c00104b200b201dcc7916b604ac63a402d987a00ec12f8c7b006a007c6138051040e00b2028cc3d00a205d2016c02d182901b60368c14803f05d40448c3d0076095c63d8601003e15e4028408987ba31f4129822d18f602fc37a80ff18f1017600580d880a3184c491403b807608b4795403b9e0e02740ba840f003d00d60ba80950209002616b851e800f309c1908c4a800b001c0eb800902ba001425d401f81a620e46218613191500160eb86db000a001c345803a800b007c002805d181d00260048007006a0144345805d803e3ac45fe4051801200ee0028894806b002400288950012007c0028c0f0d16001a00fc005003e30340f68bf6803f07840ed8bfa8013001c0eb81b8800b075c00381bb000e15fc0eb800517f6002461a81f316722d3a004c00515c62b94003857f03ae2c240e8868d00b90016003857f03ae002400f8b390009007e55780068013001c00480470aba075c0ae857f034a0844317817502ee0a840448053015602c4893867b0d162b0c00f814906b1007e56081f915cd001607580048013075c00480ef06f1002600481d7000e47342bf8017167203a40f781ed16a500260eb80070afe3ff4003820f001205cc6e440098012001c10781d7239a37ec1bc801701d207bc5ab400983ae2ba4003c01f000e002407080351bb2036c05e4031806201440d28017043e06d40468155022a055c0a982dd221100d60f281d9180900260eb86db006a033c00f81d7015a00242988c2f04aa0402004c0ad006a033c00f800904aa036c0804009815a033c003800903ae00ec12a90cd015e07f46418c87189a042461440ad83ae12e201ac007006a038c0eb80ac82130c842d782d2806b038c01a8924819f001c00f81d70a6e038c01a8df703ae007c003803b1bea14ac067810901c7038c0fe8b4a821314bc295819881c7305c0f18b5c819f001c00f81d701c602b60598175019e2fbc30986151905001e00f8c3f000e24cc60681df17f600d40eb8df703ae077c5fd8ae102ba0864622854b186e02b46198fed0c921e6419e40ad83ae08646d6814b05b630e2003cae315ca007c0eb80ad000e0b8c0808ae101c20144831822d042a0282003c0ad186e075c59281cd162603840038c4302121b6c57090cd188214c47f68c450b5a0b4a056c01f03ae0b740568b2501c104263ce816b079a2ab4037401f8246042461f8c3503fe007c5a7410993f6075c36d81088247048c3488c5503ca303a091cc3f02f630d200fc01f13f504260eb8109024618440ba412398aa07e40f08b5d182e01440e885810a6205d2084cc5703f6320a080c10101e30cbc02140bd98da30040f88c388087010c0824067888a05d2021c0bd0086019c03289ce80cf010c4e780bd04fe0c2414e80670b1a26aa033cfd1022e0512021ca6704fe019c0218175017a29b426490bf0ee21e4c3bb87390ed638f422380bd003a217c43180f68087019c024805301e2010c44786d302ea112452480f5050626ec084835b02620bdc091406782ea019c078804314a5019e13f80bd14da0a8c033814c81e309fc70e80f0813f027c00880128247018400940f7851a) (ReplayFast.packedGroup 6 0xc0401d4015800200b405a802100b201840264013803a004c00f80b30ed5004e70e8025003a00040158429020a005403a90b1015603b43c88061002500960828e1d12ca002404f4007800e030c0124059829a009202bc0e7000d014e036802480a302a400340498a0e0092023c309000d010e18280068083019c012403f82f2001a01dc361000d00d601289750a0e024c3b58e3d012e0072015c07d020900a63c98086804f01d4024806e803f02fc012401580ea014a003c00704f6468c01281050112005400f80a7004e02bc4e4876b0ede38f43a28ec3001a00a4031824e805300946d38dcd00c2047408d8010804f3874066401f9c3a00541498291015e007c12680d70555007e012850707de027200bc07505b200a200ac0251c3a028c00a835d014e01040e08117003a023400f8293002e006c03b8da70562018403c80850129005e0128001002e022405180d7011e00a459e8042803f009470e80a3002a0d7402080a70382000408b8017003a210c00f824d01ae014408c401f804a02244e48f530ee203b403c80690f26004e03d8012802b009470e800704b60a1c2838067017e02943b582850166002c12140138026001401540079c3a033401281411c3a001c00a801900ce00fa00cc001016a005c0518041007a00ec0538dd31f460444087841d00be016415a802704a6095412b8241008e08e4340865d0d0606fc00c806b0392233416a801e800f029c00081410a1e05b40c080b5006a001c01e800b014606446e9804300e60804204804700b2094c12b87890141001e0128001016a003c0448e1d014e05040068dd300b6001c0014015804a00040828089002a411a021c16d0302000405a80a7001a0644141850f007a002c02b8073008500961568001004a005a03dc589013101be03a806e80e700340888d85067e01ea037c029000a0bdc037405385ee00a201cc16d0012029c0c0803900a603ca038c009016a008403980f280a702e40c840258176014c0128009022626c2012c0b7001201c406882cf12c60094060405380a602ea04fd0b10dce027a05dce1d1515014e52c8053016e00244b780c5007a468c54480bb09821ddc3758315017a19443c781171f4e041a062c277015e26c205ec6b90b8e137c3d585890179014e03e8e1d00ea014c01482f70a1a2964339800d000205046e98347097d030e07b8174805b00b40ba4007800e05d203ac07502e9030611e8174817f16c40ba40bd8a7e05d2059c87702e902c645c8174815f125c0ba40ad85a205d2055c35b02e902a67298174814b3d7c0ba409fa1d605d204ec40b02e9026e84b817481333e4c0ba4097a07e05d204ac74302e9024e7cf8174811f41540ba408d8bca05d2044c44902e9021e30b8174810b162c0ba40818c3605d203fc00d018605d203ec003001305d42148451089e11240048a8a80f714f4326912c800f180400340758c020392021c0c9008500ce01980428037006c021406d856e010a035c1690085018e18f8192808b0c7c022405f9bca010a02dc31f057d0166450804280af106c0214055863e0aca028d1d70085012e8458042808f017c02140419d42010a01ec6a7008500ee0b98042806f0c7c1364031863e03d2013c2310085005600180059c3a0012005ce3500850016002800d06ba0054002804108ea012c00b808700f6002c0ba80df01b202542868031006e009c61a4037801a0d1c33984be80630034115806300b20b94339834705fd007e287898920be2b4200ac03b008200140408313002a05cc0bf816d024a37743418c72802b0014006803b0626008401b804100f6023c0438093002e0054040809b08ea007c014850d0f1614e415481eb0302016c1128253048200cc72e81008053002c06f401f8042007c06f80dd054e446a00fc021001a00a418984750a1a105c281803d044a094c41485390cfa19e433786ab18d2399c0ca801f01ea00c2014c2a9005100f602b807d0fe604dc2ba403b80420014020809b08ea005400b8093010e023c03d8037044e08a412982a701be143401d803d0a6a1e2c6df805700fa17142ba81d5026e011c277403d800a0104040809300f60e7c2448180807705fc2474005a1ba14cc01d80050a5e14ac010803d21be005c0208093010e023c03d815100aa073c0ad82211b0a42a4028806b057202cc61f405580aa00ee86e852b0042437c01d8015002e0104043803700d61ae43d08f33030208e431d80df0b76109c772857480d7324486e4055a1ba14cc010803d0082023c137827880a300ec00a80511b5a09b2028c051002a00dc35c8dad0d4a010c20a8cb7195e0c841298c9c80a3002c01d8015009601042a786b91b5a09b40d687070e161e6c3b485910ae2149c2b985bb0ca635c201dc00b002e037c86e803b1921011e028822705e60bc4023405185c20b9c023c0351ced00ee020850f002a005c0498087011e01ec01b90dd0a6615ac03f803b008e014418c82a90cfa1ef47998239084e03643f9822680a31ef442640478a6611ec27b833f03d100ee339813d09de1ae200ac03b0082005428685670096005c047803721ba097423e8475008e1b7c35690f5082e03a4086855900a1011e01d85670d62377201dd07304ba010404d801502ea143402580170126023c03d803704ae406420b803b008e01f40b7811f0f6e))) (q (ReplayFast.packedGroup 4 0x1d6400289a4800f0004082802d001200f4009804b0f12001c01d80fb00c2003a003c0110016041400980330012000c021802f14ba216c42b801d003e014c3b587770ee238f439c8793000d004e0088105005a002400185c7002600bc00e801f011a00a43b8401380020414016800900761cd407d879300c202042c4800f80de00aa002c03f00761cbc71e809680070014001813d1b5e002c007802d017202b2001c00313b2002c002800f005a0024023806501f600ea001c001000a04f40068673001e000c0158075002e0be423d821e800700040078009004e000a002c1050002004403e80050026411c00c40138002029c03e8075005a00dc61c8aef0ce6017400b8313004e013c09c82710106008a008c1410017004c00580111275002e70e800b002200544b2801112fa026c3da8739005e014200ac00f001a00b402480930eee1bac01c400b9c3a002c00780350023004c70e80910092041404987770dd600b400880a300720054008801a802b041426f831500290046024810501261ddc39c802d008238740538003008a01d40768011096212f402a8c3900760174180808b001a16140ac4011820a3874020800300ea03b4016801102b6018402c4011820a3874020800300ea03b4053804901261ddc39c802d023a04840068011009a) (q (ReplayFast.packedGroup 1 0x2c0828003000e00b4000803100fd00060088003005e0004001800700620414016803b0e6a1ba4002800d00e100160058007020a00b401d872f0df2) (ReplayFast.packedGroup 0 0x1c3a002c00181050012001c00080570876001405889a2800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21538 : (runProg 6 (evenMask 217) (s21538,get4 s21538 0) p21538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h31 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s21538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4220,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R (R Z5433 u26 26) u90 90),Z1016,Z1016⟩,⟨(R Z1969 u6 6),(R (R (R Z7299 u16 16) u31 31) u80 80),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2840⟩,⟨⟨Z182,(R (R Z4450 u26 26) u90 90),Z182,Z182⟩,⟨Z1204,(R (R Z5619 u26 26) u90 90),Z1204,Z1204⟩,⟨Z2176,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2176,Z2176⟩,(R u124 Z3090 124)⟩,⟨⟨Z386,(R Z4816 u87 87),Z386,Z386⟩,⟨Z1413,Z6312,Z1413,Z1413⟩,⟨(R u109 Z2327 109),Z7593,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3488⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z5016,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1742,Z6806,Z1742,Z1742⟩,⟨(R u113 Z2614 113),Z7843,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4318 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,Z5460,Z1036,Z1036⟩,⟨Z2044,(R (R (R Z7323 u16 16) u80 80) u94 94),Z2044,Z2044⟩,Z2870⟩,⟨⟨(R u65 Z232 65),(R Z4524 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1220,Z5666,Z1220,Z1220⟩,⟨(R (R u43 Z2225 43) u47 47),Z7417,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R u78 Z496 78),Z4855,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1471,(R Z6458 u94 94),Z1471,Z1471⟩,⟨(R (R Z2484 u80 80) u110 110),Z7623,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5222 u26 26) u87 87) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z6850 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2671 124),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4372 u26 26) u87 87) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1097,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1097,Z1097⟩,⟨Z2061,(R (R Z7339 u16 16) u80 80),Z2061,Z2061⟩,Z2889⟩,⟨⟨Z309,(R Z4628 u102 102),Z309,Z309⟩,⟨(R Z1279 u26 26),(R (R Z5966 u16 16) u80 80),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2243 43),(R Z7464 u31 31),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u63 (R (R Z3235 u31 31) u47 47) 63) u64 64)⟩,⟨⟨Z565,Z4927,Z565,Z565⟩,⟨Z1599,(R Z6686 u64 64),Z1599,Z1599⟩,⟨(R u113 Z2517 113),Z7674,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩,⟨⟨Z959,Z5263,Z959,Z959⟩,⟨Z1863,(R (R Z7056 u16 16) u80 80),Z1863,Z1863⟩,(R u113 Z2725 113),(R (R Z4000 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4426 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1143 u94 94),(R (R Z5594 u26 26) u90 90),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2093,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2093,Z2093⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z350 u87 87),Z4773,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1390,(R (R Z6244 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z7507,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨(R Z616 u80 80),(R Z4969 u87 87),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z6777 u16 16) u80 80),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2551 113),(R Z7782 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩,⟨⟨Z994,(R Z5365 u102 102),Z994,Z994⟩,⟨Z1884,(R Z7129 u31 31),Z1884,Z1884⟩,(R u63 Z2792 63),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4234,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R (R Z5437 u26 26) u90 90),Z1021,Z1021⟩,⟨Z2006,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2006,Z2006⟩,Z2846⟩,⟨⟨Z186,(R (R Z4454 u26 26) u90 90),Z186,Z186⟩,⟨Z1208,(R (R (R Z5626 u26 26) u90 90) u102 102),Z1208,Z1208⟩,⟨Z2201,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2201,Z2201⟩,(R u124 Z3094 124)⟩,⟨⟨(R u70 Z395 70),(R (R Z4827 u26 26) u90 90),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1430,Z6332,Z1430,Z1430⟩,⟨(R u45 Z2334 45),(R Z7599 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3495⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R Z5194 u87 87),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1754,Z6813,Z1754,Z1754⟩,Z2628,Z3814⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,(R Z5481 u102 102),Z1041,Z1041⟩,⟨Z2049,(R (R Z7327 u16 16) u80 80),Z2049,Z2049⟩,Z2875⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4540,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1241,Z5768,Z1241,Z1241⟩,⟨(R u107 Z2229 107),(R Z7425 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z519 43),Z4872,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1490 u31 31),Z6474,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u49 Z2505 49),Z7647,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3601⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5235 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z6855 u64 64) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2677,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4388 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1104,(R Z5521 u87 87),Z1104,Z1104⟩,⟨Z2065,(R (R (R Z7345 u16 16) u31 31) u80 80),Z2065,Z2065⟩,(R u49 Z2902 49)⟩,⟨⟨Z320,Z4676,Z320,Z320⟩,⟨(R Z1302 u90 90),Z5992,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2249 43),Z7474,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R u124 Z3302 124) 126)⟩,⟨⟨(R Z588 u16 16),Z4933,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z6764 u16 16) u80 80),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2523 49),(R Z7681 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3672⟩,⟨⟨Z971,(R Z5333 u87 87),Z971,Z971⟩,⟨Z1869,(R (R Z7066 u16 16) u80 80),Z1869,Z1869⟩,Z2737,Z4032⟩⟩,⟨⟨⟨Z160,(R (R Z4432 u26 26) u90 90),Z160,Z160⟩,⟨Z1154,(R (R Z5601 u26 26) u90 90),Z1154,Z1154⟩,⟨(R Z2097 u102 102),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨Z359,Z4788,Z359,Z359⟩,⟨Z1394,(R (R Z6256 u16 16) u80 80),Z1394,Z1394⟩,⟨(R u45 Z2309 45),(R Z7539 u31 31),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3395⟩,⟨⟨(R u45 Z633 45),(R (R Z4980 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1669,Z6781,Z1669,Z1669⟩,⟨(R u113 Z2555 113),(R (R Z7790 u64 64) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩,⟨⟨Z998,Z5383,Z998,Z998⟩,⟨Z1888,(R Z7149 u31 31),Z1888,Z1888⟩,(R u63 Z2802 63),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4262 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5445,Z1025,Z1025⟩,⟨(R Z2021 u47 47),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2853⟩,⟨⟨Z190,Z4472,Z190,Z190⟩,⟨Z1212,(R (R Z5633 u26 26) u90 90),Z1212,Z1212⟩,⟨(R Z2206 u110 110),Z7399,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4831 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6356,Z1447,Z1447⟩,⟨Z2435,(R Z7608 u31 31),Z2435,Z2435⟩,Z3505⟩,⟨⟨(R Z772 u80 80),Z5201,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1773,(R Z6820 u94 94),Z1773,Z1773⟩,(R Z2652 u60 60),Z3826⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4340 u102 102),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1077,Z5489,Z1077,Z1077⟩,⟨Z2053,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2053,Z2053⟩,Z2879⟩,⟨⟨(R u70 Z285 70),Z4568,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1245,(R Z5792 u102 102),Z1245,Z1245⟩,⟨(R u107 Z2234 107),(R Z7444 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u107 Z545 107),Z4884,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1514 u94 94),Z6552,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7654 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3615⟩,⟨⟨(R Z907 u26 26),(R (R (R Z5239 u26 26) u90 90) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1844,Z6866,Z1844,Z1844⟩,(R u49 Z2694 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4404 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1113,(R Z5568 u87 87),Z1113,Z1113⟩,⟨Z2069,(R (R (R Z7354 u16 16) u31 31) u80 80),Z2069,Z2069⟩,Z2946⟩,⟨⟨Z331,(R (R Z4738 u26 26) u90 90),Z331,Z331⟩,⟨Z1362,(R (R Z6108 u16 16) u80 80),Z1362,Z1362⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7482 u64 64),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u126 Z3306 126)⟩,⟨⟨Z593,(R (R Z4953 u26 26) u90 90),Z593,Z593⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z6768 u16 16) u80 80),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2527 49),(R (R Z7711 u31 31) u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3684⟩,⟨⟨(R Z985 u87 87),(R (R Z5342 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z7092,Z1875,Z1875⟩,(R u126 Z2762 126),Z4062⟩⟩,⟨⟨⟨Z172,(R (R (R Z4437 u26 26) u90 90) u102 102),Z172,Z172⟩,⟨Z1161,(R (R Z5608 u26 26) u90 90),Z1161,Z1161⟩,⟨(R Z2101 u102 102),(R (R (R Z7374 u16 16) u31 31) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4795,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1401,(R (R (R Z6264 u16 16) u31 31) u80 80),Z1401,Z1401⟩,⟨(R u109 Z2319 109),Z7568,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3434⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4984 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6788,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2575,(R Z7815 u31 31),Z2575,Z2575⟩,Z3761⟩,⟨⟨Z1002,Z5408,Z1002,Z1002⟩,⟨(R u109 Z1930 109),(R (R Z7175 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2816,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z5455,Z1029,Z1029⟩,⟨Z2032,(R (R Z7317 u16 16) u80 80),Z2032,Z2032⟩,(R Z2865 u64 64)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4492,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1216,(R (R Z5643 u26 26) u90 90),Z1216,Z1216⟩,⟨(R u43 Z2214 43),Z7413,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 Z3104 124)⟩,⟨⟨Z463,Z4838,Z463,Z463⟩,⟨(R u124 Z1458 124),Z6392,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7613,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3543⟩,⟨⟨Z776,Z5211,Z776,Z776⟩,⟨(R Z1782 u102 102),(R Z6839 u94 94),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u124 Z2663 124),Z3845⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4352,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1093,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1093,Z1093⟩,⟨Z2057,(R (R (R Z7335 u16 16) u31 31) u80 80),Z2057,Z2057⟩,Z2884⟩,⟨⟨Z300,Z4596,Z300,Z300⟩,⟨(R Z1249 u87 87),(R Z5818 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2238 107),(R Z7455 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z554 107),Z4922,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1521,(R Z6620 u31 31),Z1521,Z1521⟩,⟨(R u113 Z2513 113),(R Z7663 u31 31),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3619⟩,⟨⟨Z932,(R (R Z5243 u26 26) u90 90),Z932,Z932⟩,⟨Z1856,(R Z6877 u64 64),Z1856,Z1856⟩,(R u113 Z2714 113),Z3926⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4422 u26 26) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1133 70),(R (R (R Z5590 u26 26) u90 90) u102 102),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2082,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2082,Z2082⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z344,Z4746,Z344,Z344⟩,⟨(R Z1385 u31 31),(R Z6168 u64 64),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2275 107),Z7489,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3310⟩,⟨⟨(R Z612 u80 80),(R Z4958 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1646 u16 16) u31 31),(R (R Z6772 u16 16) u80 80),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u49 Z2531 49),(R (R (R Z7775 u31 31) u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨Z990,(R (R Z5347 u26 26) u90 90),Z990,Z990⟩,⟨Z1879,(R Z7109 u94 94),Z1879,Z1879⟩,(R u126 Z2775 126),(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z4444 u26 26) u90 90),Z176,Z176⟩,⟨(R Z1173 u31 31),(R (R Z5612 u26 26) u90 90),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7383 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u70 Z380 70),Z4804,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1409,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z7573,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3463⟩,⟨⟨(R u109 Z660 109),Z4991,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6796,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),Z7834,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3765⟩,⟨⟨Z1006,(R (R Z5423 u87 87) u102 102),Z1006,Z1006⟩,⟨Z1964,(R (R Z7294 u16 16) u80 80),Z1964,Z1964⟩,(R Z2836 u87 87),Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4222 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,(R (R Z5434 u26 26) u90 90),Z1017,Z1017⟩,⟨Z1996,(R (R Z7301 u16 16) u80 80),Z1996,Z1996⟩,Z2841⟩,⟨⟨Z183,(R (R Z4451 u26 26) u90 90),Z183,Z183⟩,⟨Z1205,(R (R Z5620 u26 26) u90 90),Z1205,Z1205⟩,⟨Z2177,(R (R Z7388 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3091 124)⟩,⟨⟨Z389,(R Z4819 u87 87),Z389,Z389⟩,⟨Z1418,(R Z6314 u94 94),Z1418,Z1418⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7596 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3489⟩,⟨⟨Z724,(R Z5031 u102 102),Z724,Z724⟩,⟨Z1745,(R Z6809 u94 94),Z1745,Z1745⟩,(R u113 Z2616 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4319 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1037,(R Z5473 u102 102),Z1037,Z1037⟩,⟨Z2046,(R (R (R Z7324 u16 16) u31 31) u80 80),Z2046,Z2046⟩,Z2872⟩,⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1221,Z5719,Z1221,Z1221⟩,⟨(R u107 Z2226 107),Z7418,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u78 Z498 78),Z4864,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1472,(R Z6462 u31 31),Z1472,Z1472⟩,⟨(R (R Z2485 u80 80) u110 110),Z7627,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3583⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5223 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6851 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z2672 124),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4376 u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1099,Z1099⟩,⟨Z2062,(R (R Z7340 u16 16) u80 80),Z2062,Z2062⟩,Z2891⟩,⟨⟨Z310,(R Z4632 u102 102),Z310,Z310⟩,⟨Z1292,Z5972,Z1292,Z1292⟩,⟨(R u43 Z2244 43),Z7468,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u63 (R (R Z3236 u31 31) u47 47) 63) u64 64)⟩,⟨⟨Z579,Z4928,Z579,Z579⟩,⟨Z1601,(R Z6688 u64 64),Z1601,Z1601⟩,⟨(R u113 Z2518 113),Z7675,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3653⟩,⟨⟨Z960,Z5271,Z960,Z960⟩,⟨Z1864,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1864,Z1864⟩,(R u113 Z2726 113),Z4004⟩⟩,⟨⟨⟨Z156,(R (R Z4427 u26 26) u90 90),Z156,Z156⟩,⟨Z1149,(R (R Z5598 u26 26) u90 90),Z1149,Z1149⟩,⟨Z2094,(R (R (R Z7366 u16 16) u80 80) u94 94),Z2094,Z2094⟩,Z2999⟩,⟨⟨(R Z351 u87 87),Z4779,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1391,(R (R Z6246 u16 16) u80 80),Z1391,Z1391⟩,⟨(R u45 Z2300 45),(R Z7511 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3357⟩,⟨⟨(R Z617 u80 80),(R (R Z4971 u87 87) u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1656,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1656,Z1656⟩,⟨(R u113 Z2552 113),(R Z7783 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩,⟨⟨Z995,Z5377,Z995,Z995⟩,⟨Z1885,Z7134,Z1885,Z1885⟩,(R u63 Z2795 63),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R (R Z5438 u26 26) u90 90),Z1022,Z1022⟩,⟨(R Z2017 u47 47),(R (R Z7307 u16 16) u80 80),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2847⟩,⟨⟨Z187,(R (R Z4455 u26 26) u90 90),Z187,Z187⟩,⟨Z1209,(R (R (R Z5627 u26 26) u90 90) u102 102),Z1209,Z1209⟩,⟨(R Z2202 u110 110),(R (R Z7392 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z404 u80 80),(R (R Z4828 u26 26) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R (R Z1436 u26 26) u60 60),Z6334,(R (R Z1436 u26 26) u60 60),(R (R Z1436 u26 26) u60 60)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7600 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3496⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z5195 u26 26) u90 90),(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1755,Z6814,Z1755,Z1755⟩,Z2647,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4326,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1044,(R Z5482 u102 102),Z1044,Z1044⟩,⟨Z2050,(R (R Z7328 u16 16) u80 80),Z2050,Z2050⟩,Z2876⟩,⟨⟨(R u70 Z276 70),Z4556,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1242,Z5774,Z1242,Z1242⟩,⟨(R u107 Z2230 107),Z7429,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z522 43),(R Z4876 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1506,Z6476,Z1506,Z1506⟩,⟨(R u113 Z2506 113),Z7648,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3602⟩,⟨⟨(R Z904 u26 26),(R (R Z5236 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u107 Z1830 107),(R Z6856 u31 31),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2681,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4392 u87 87) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1106,(R Z5535 u87 87),Z1106,Z1106⟩,⟨Z2066,(R (R Z7347 u16 16) u80 80),Z2066,Z2066⟩,(R u113 Z2928 113)⟩,⟨⟨Z323,Z4680,Z323,Z323⟩,⟨(R Z1304 u90 90),Z6012,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2251 43),Z7475,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R u124 Z3303 124) 126)⟩,⟨⟨Z589,(R (R Z4939 u26 26) u90 90),Z589,Z589⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z6765 u16 16) u80 80),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2524 49),Z7682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩,⟨⟨Z982,(R Z5335 u87 87),Z982,Z982⟩,⟨Z1870,(R (R (R Z7067 u16 16) u64 64) u80 80),Z1870,Z1870⟩,Z2746,Z4036⟩⟩,⟨⟨⟨Z161,(R (R Z4433 u26 26) u90 90),Z161,Z161⟩,⟨Z1155,(R (R Z5602 u26 26) u90 90),Z1155,Z1155⟩,⟨(R Z2098 u102 102),(R (R (R Z7371 u16 16) u31 31) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨Z360,Z4789,Z360,Z360⟩,⟨Z1395,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1395,Z1395⟩,⟨(R u45 Z2310 45),(R Z7556 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3399⟩,⟨⟨(R u45 Z634 45),(R (R Z4981 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6783,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R Z7791 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩,⟨⟨Z999,Z5385,Z999,Z999⟩,⟨Z1889,Z7152,Z1889,Z1889⟩,(R u63 Z2804 63),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4264 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R Z5446 u102 102),Z1026,Z1026⟩,⟨(R Z2022 u47 47),(R (R (R Z7312 u16 16) u31 31) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2856⟩,⟨⟨Z192,Z4476,Z192,Z192⟩,⟨Z1213,(R (R Z5634 u26 26) u90 90),Z1213,Z1213⟩,⟨(R u43 Z2210 43),Z7406,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z4832 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1448 124),Z6364,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7609 u31 31),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3506⟩,⟨⟨(R Z773 u80 80),Z5202,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1778 u102 102),Z6822,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u124 Z2659 124),Z3829⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1089 u87 87),Z5490,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2054,(R (R Z7332 u16 16) u80 80),Z2054,Z2054⟩,Z2880⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4572,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1246,Z5797,Z1246,Z1246⟩,⟨(R u107 Z2235 107),Z7448,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u107 Z547 107),Z4885,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1515 u94 94),(R Z6580 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u113 Z2510 113),(R Z7655 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3616⟩,⟨⟨(R Z908 u26 26),(R (R Z5240 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1849,Z6870,Z1849,Z1849⟩,(R u113 Z2708 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4406 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1124 70),(R (R Z5587 u26 26) u90 90),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2072,(R (R Z7356 u16 16) u80 80),Z2072,Z2072⟩,(R (R (R Z2968 u26 26) u60 60) u62 62)⟩,⟨⟨Z333,Z4739,Z333,Z333⟩,⟨(R Z1381 u31 31),Z6116,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u107 Z2272 107),Z7483,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u124 Z3307 124)⟩,⟨⟨Z599,Z4954,Z599,Z599⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z6769 u16 16) u80 80),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2528 49),(R (R Z7740 u64 64) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3688⟩,⟨⟨Z986,(R (R Z5343 u26 26) u90 90),Z986,Z986⟩,⟨Z1876,(R Z7098 u94 94),Z1876,Z1876⟩,Z2764,Z4064⟩⟩,⟨⟨⟨Z173,(R (R (R Z4438 u26 26) u90 90) u102 102),Z173,Z173⟩,⟨Z1164,(R (R (R Z5609 u26 26) u90 90) u102 102),Z1164,Z1164⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4800 u26 26) u90 90),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1404,(R (R Z6270 u16 16) u80 80),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z7569 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3439⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4985 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1677 u80 80) u94 94),Z6789,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u49 Z2576 49),Z7819,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨Z1003,(R (R (R Z5418 u26 26) u87 87) u90 90),Z1003,Z1003⟩,⟨(R u109 Z1931 109),(R (R (R Z7179 u16 16) u80 80) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2819,(R Z4200 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4296,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R Z5456 u102 102),Z1030,Z1030⟩,⟨Z2035,(R (R (R Z7319 u16 16) u64 64) u80 80),Z2035,Z2035⟩,(R Z2866 u64 64)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4494,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1217,(R Z5655 u102 102),Z1217,Z1217⟩,⟨(R u43 Z2222 43),(R Z7414 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105⟩,⟨⟨Z474,Z4840,Z474,Z474⟩,⟨(R u124 Z1459 124),Z6428,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7614,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5214 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,Z6843,Z1784,Z1784⟩,Z2664,Z3847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4354,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1094 u87 87),(R (R (R Z5511 u26 26) u87 87) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2058,(R (R Z7336 u16 16) u80 80),Z2058,Z2058⟩,Z2886⟩,⟨⟨Z303,Z4600,Z303,Z303⟩,⟨(R Z1250 u87 87),(R Z5819 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2239 107),(R Z7456 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z556 107),(R (R Z4924 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1543 u14 14) u62 62),Z6632,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u113 Z2514 113),Z7667,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3620⟩,⟨⟨(R Z933 u90 90),Z5247,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,(R (R Z7053 u16 16) u80 80),Z1858,Z1858⟩,(R u113 Z2718 113),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4423 u26 26) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1134,(R (R Z5591 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2083,(R (R (R (R Z7362 u16 16) u31 31) u80 80) u94 94),Z2083,Z2083⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z347 u87 87),Z4747,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1387,(R (R Z6234 u16 16) u80 80),Z1387,Z1387⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7492 u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3321⟩,⟨⟨(R Z613 u80 80),Z4959,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z6773 u16 16) u80 80),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u49 Z2532 49),(R Z7776 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3712⟩,⟨⟨Z991,(R (R Z5348 u26 26) u90 90),Z991,Z991⟩,⟨Z1880,(R Z7110 u31 31),Z1880,Z1880⟩,(R u126 Z2778 126),Z4084⟩⟩,⟨⟨⟨Z177,(R (R Z4446 u26 26) u90 90),Z177,Z177⟩,⟨Z1201,(R (R Z5613 u26 26) u90 90),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7384 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u70 Z382 70),Z4809,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1410,Z6296,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z7575,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩,⟨⟨(R u109 Z663 109),Z4992,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6797 u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z7836 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3767⟩,⟨⟨Z1007,(R Z5426 u87 87),Z1007,Z1007⟩,⟨(R Z1965 u6 6),(R (R Z7295 u16 16) u80 80),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R (R Z2837 u87 87) u127 127),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4224 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R (R (R Z5435 u26 26) u90 90) u102 102),Z1018,Z1018⟩,⟨Z2002,(R (R Z7302 u16 16) u80 80),Z2002,Z2002⟩,Z2843⟩,⟨⟨Z184,(R (R Z4452 u26 26) u90 90),Z184,Z184⟩,⟨Z1206,(R (R Z5621 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2178,(R (R Z7389 u16 16) u80 80),Z2178,Z2178⟩,(R u124 Z3092 124)⟩,⟨⟨(R u70 Z391 70),(R Z4822 u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1419,Z6326,Z1419,Z1419⟩,⟨(R u45 Z2330 45),(R (R Z7597 u31 31) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3491⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5032 u102 102),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1748,Z6811,Z1748,Z1748⟩,(R u113 Z2617 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4320 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5476,Z1038,Z1038⟩,⟨Z2047,(R (R Z7325 u16 16) u80 80),Z2047,Z2047⟩,Z2873⟩,⟨⟨(R u65 Z237 65),Z4534,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1238,(R Z5728 u102 102),Z1238,Z1238⟩,⟨(R u107 Z2227 107),(R Z7422 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u78 Z503 78),(R Z4868 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1475,(R Z6464 u31 31),Z1475,Z1475⟩,⟨(R u49 Z2495 49),(R Z7631 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5230 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6852 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2673,Z3868⟩⟩,⟨⟨⟨Z88,(R Z4380 u87 87),Z88,Z88⟩,⟨Z1100,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1100,Z1100⟩,⟨Z2063,(R (R Z7341 u16 16) u80 80),Z2063,Z2063⟩,Z2892⟩,⟨⟨Z315,(R Z4636 u102 102),Z315,Z315⟩,⟨Z1293,Z5982,Z1293,Z1293⟩,⟨(R u43 Z2246 43),Z7469,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u63 (R (R Z3237 u31 31) u47 47) 63)⟩,⟨⟨(R Z586 u16 16),(R Z4929 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1604,(R (R Z6732 u16 16) u80 80),Z1604,Z1604⟩,⟨(R u113 Z2520 113),Z7678,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3654⟩,⟨⟨Z962,(R (R Z5314 u26 26) u90 90),Z962,Z962⟩,⟨Z1866,(R (R Z7062 u16 16) u80 80),Z1866,Z1866⟩,Z2731,Z4012⟩⟩,⟨⟨⟨Z158,(R (R Z4428 u26 26) u90 90),Z158,Z158⟩,⟨Z1151,(R (R Z5599 u26 26) u90 90),Z1151,Z1151⟩,⟨Z2095,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2095,Z2095⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R Z352 u87 87),(R Z4785 u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1392,(R (R Z6248 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u45 Z2301 45),(R Z7530 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3385⟩,⟨⟨Z618,(R Z4974 u87 87),Z618,Z618⟩,⟨Z1658,Z6779,Z1658,Z1658⟩,⟨(R u113 Z2553 113),(R (R Z7786 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨Z996,Z5378,Z996,Z996⟩,⟨Z1886,(R Z7138 u94 94),Z1886,Z1886⟩,(R u63 Z2796 63),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4240,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5439 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z2018 u47 47),(R (R Z7308 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2850⟩,⟨⟨Z188,(R (R Z4456 u26 26) u90 90),Z188,Z188⟩,⟨Z1210,(R (R (R Z5628 u26 26) u90 90) u102 102),Z1210,Z1210⟩,⟨(R Z2203 u110 110),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R u124 Z3098 124)⟩,⟨⟨Z406,(R (R Z4829 u26 26) u90 90),Z406,Z406⟩,⟨Z1445,(R Z6346 u64 64),Z1445,Z1445⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7602 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3498⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z5197,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨Z1771,(R Z6817 u64 64),Z1771,Z1771⟩,(R Z2650 u60 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4328,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5483 u102 102),Z1065,Z1065⟩,⟨Z2051,(R (R Z7329 u16 16) u80 80),Z2051,Z2051⟩,Z2877⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4560 u102 102),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1243,(R Z5789 u102 102),Z1243,Z1243⟩,⟨(R u107 Z2232 107),(R Z7433 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u43 Z531 43),(R Z4878 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,Z6478,Z1507,Z1507⟩,⟨(R u113 Z2507 113),(R (R Z7652 u31 31) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R Z905 u26 26),(R (R Z5237 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1833,Z6863,Z1833,Z1833⟩,(R u49 Z2682 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4400 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z5545 u87 87),Z1108,Z1108⟩,⟨Z2067,(R (R Z7348 u16 16) u80 80),Z2067,Z2067⟩,(R u113 Z2937 113)⟩,⟨⟨Z328,Z4696,Z328,Z328⟩,⟨(R Z1305 u90 90),(R Z6026 u64 64),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2269 107),Z7479,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z590 u16 16),Z4943,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1621 u127 127),(R (R Z6766 u16 16) u80 80),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2525 49),(R Z7684 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3680⟩,⟨⟨(R Z983 u87 87),(R (R Z5340 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,Z7077,Z1873,Z1873⟩,Z2750,Z4054⟩⟩,⟨⟨⟨Z164,(R (R Z4434 u26 26) u90 90),Z164,Z164⟩,⟨Z1158,(R (R Z5603 u26 26) u90 90),Z1158,Z1158⟩,⟨(R Z2099 u102 102),(R (R (R Z7372 u16 16) u31 31) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u43 Z3019 43)⟩,⟨⟨Z363,(R Z4791 u102 102),Z363,Z363⟩,⟨Z1398,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1398,Z1398⟩,⟨(R u45 Z2311 45),(R Z7560 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3432⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4982 u26 26) u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1673 u94 94),(R Z6784 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),(R Z7797 u31 31),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩,⟨⟨Z1000,(R Z5392 u102 102),Z1000,Z1000⟩,⟨Z1890,Z7160,Z1890,Z1890⟩,(R u63 Z2807 63),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4268,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,Z5447,Z1027,Z1027⟩,⟨Z2025,(R (R Z7314 u16 16) u80 80),Z2025,Z2025⟩,Z2859⟩,⟨⟨Z193,Z4480,Z193,Z193⟩,⟨Z1214,(R (R Z5638 u26 26) u90 90),Z1214,Z1214⟩,⟨(R u43 Z2212 43),(R Z7410 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 Z3102 124)⟩,⟨⟨Z455,(R (R Z4833 u26 26) u90 90),Z455,Z455⟩,⟨(R u124 Z1449 124),(R Z6372 u31 31),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7611 u31 31) u64 64),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3517⟩,⟨⟨(R Z774 u80 80),(R Z5208 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1779 u102 102),Z6824,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2661,Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4344,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1090 u87 87),Z5499,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2055,(R (R Z7333 u16 16) u80 80),Z2055,Z2055⟩,Z2881⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4576,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1247,Z5798,Z1247,Z1247⟩,⟨(R u107 Z2236 107),(R Z7452 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z548 107),Z4894,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1516 u94 94),(R Z6586 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2511 113),(R Z7658 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩,⟨⟨(R Z930 u90 90),(R (R Z5241 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1850,(R Z6873 u64 64),Z1850,Z1850⟩,(R u113 Z2712 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4408 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),(R (R Z5588 u26 26) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2080,(R (R Z7357 u16 16) u80 80),Z2080,Z2080⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z335,Z4740,Z335,Z335⟩,⟨(R Z1382 u31 31),(R Z6140 u31 31),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u107 Z2273 107),(R Z7485 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u124 Z3308 124)⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨Z1625,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z7762 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3691⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5344 u26 26) u90 90) u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1877,(R Z7099 u31 31),Z1877,Z1877⟩,(R u126 Z2769 126),(R Z4068 u87 87)⟩⟩,⟨⟨⟨Z174,(R (R (R Z4440 u26 26) u90 90) u102 102),Z174,Z174⟩,⟨Z1167,(R (R Z5610 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7377 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z378 u16 16),Z4801,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1407,(R (R Z6272 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u109 Z2321 109),(R Z7570 u31 31),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3460⟩,⟨⟨(R u109 Z657 109),(R (R Z4986 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1678,(R Z6792 u64 64),Z1678,Z1678⟩,⟨(R u49 Z2579 49),Z7823,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3763⟩,⟨⟨Z1004,(R Z5419 u87 87),Z1004,Z1004⟩,⟨(R Z1939 u102 102),(R Z7229 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2834 u127 127),(R (R Z4202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4314 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5457,Z1032,Z1032⟩,⟨Z2038,(R (R Z7320 u16 16) u80 80),Z2038,Z2038⟩,Z2868⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4496,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1218,Z5657,Z1218,Z1218⟩,⟨(R u43 Z2223 43),(R Z7415 u31 31),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R u78 Z486 78),Z4844,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1460 u90 90),Z6454,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2482 u110 110),Z7618,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5215,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z6847 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z2665 124),Z3849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4356,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1095,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1095,Z1095⟩,⟨Z2059,(R (R Z7337 u16 16) u80 80),Z2059,Z2059⟩,Z2887⟩,⟨⟨Z306,Z4604,Z306,Z306⟩,⟨(R Z1251 u87 87),(R Z5828 u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2240 107),(R Z7458 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩,⟨⟨(R u107 Z557 107),Z4925,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1544 u14 14) u26 26) u62 62),Z6662,(R (R (R Z1544 u14 14) u26 26) u62 62),(R (R (R Z1544 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2515 113),(R Z7672 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R Z934 u90 90),Z5248,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,(R (R Z7054 u16 16) u80 80),Z1859,Z1859⟩,(R u113 Z2719 113),(R Z3996 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4424 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1137 70),(R (R Z5592 u26 26) u90 90),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2085,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2085,Z2085⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z348,(R (R Z4771 u26 26) u90 90),Z348,Z348⟩,⟨Z1388,(R (R Z6236 u16 16) u80 80),Z1388,Z1388⟩,⟨(R u107 Z2277 107),Z7501,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩,⟨⟨(R Z614 u80 80),Z4962,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R Z6774 u16 16) u80 80),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2549 113),(R Z7777 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3715⟩,⟨⟨Z992,Z5352,Z992,Z992⟩,⟨Z1881,Z7115,Z1881,Z1881⟩,(R Z2783 u102 102),Z4088⟩⟩,⟨⟨⟨Z178,(R (R Z4448 u26 26) u90 90),Z178,Z178⟩,⟨Z1202,(R (R (R Z5617 u26 26) u90 90) u102 102),Z1202,Z1202⟩,⟨Z2155,(R (R Z7385 u16 16) u80 80),Z2155,Z2155⟩,(R u124 Z3085 124)⟩,⟨⟨(R u70 Z383 70),(R (R (R Z4813 u26 26) u87 87) u90 90),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1411,Z6302,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z7577 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3465⟩,⟨⟨(R u109 Z664 109),Z4997,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6801,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),Z7837,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3773⟩,⟨⟨Z1008,(R (R Z5431 u26 26) u90 90),Z1008,Z1008⟩,⟨(R Z1967 u6 6),(R (R Z7297 u16 16) u80 80),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R (R Z2838 u87 87) u127 127),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,(R (R Z5436 u26 26) u90 90),Z1019,Z1019⟩,⟨Z2003,(R (R Z7303 u16 16) u80 80),Z2003,Z2003⟩,Z2844⟩,⟨⟨Z185,(R (R Z4453 u26 26) u90 90),Z185,Z185⟩,⟨Z1207,(R (R (R Z5625 u26 26) u90 90) u102 102),Z1207,Z1207⟩,⟨Z2197,(R (R Z7390 u16 16) u80 80),Z2197,Z2197⟩,(R u124 Z3093 124)⟩,⟨⟨(R u70 Z392 70),(R (R Z4826 u26 26) u90 90),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1421,Z6328,Z1421,Z1421⟩,⟨(R u45 Z2331 45),(R Z7598 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3493⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z5047,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1749,Z6812,Z1749,Z1749⟩,Z2626,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,Z5477,Z1039,Z1039⟩,⟨Z2048,(R (R Z7326 u16 16) u80 80),Z2048,Z2048⟩,Z2874⟩,⟨⟨(R u65 Z239 65),Z4536,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1240,Z5755,Z1240,Z1240⟩,⟨(R u107 Z2228 107),Z7424,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z509 u90 90),Z4871,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1483,Z6470,Z1483,Z1483⟩,⟨(R u49 Z2496 49),(R Z7643 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3599⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5231 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R Z6853 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2674 124),Z3875⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4384 u87 87),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1102,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1102,Z1102⟩,⟨Z2064,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2064,Z2064⟩,Z2893⟩,⟨⟨Z318,Z4656,Z318,Z318⟩,⟨(R Z1301 u90 90),Z5984,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2247 43),Z7470,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R u124 Z3301 124) 126)⟩,⟨⟨(R Z587 u16 16),Z4931,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1610,(R Z6739 u94 94),Z1610,Z1610⟩,⟨(R u113 Z2521 113),Z7679,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3671⟩,⟨⟨Z970,(R (R (R Z5327 u26 26) u87 87) u90 90),Z970,Z970⟩,⟨Z1867,(R (R Z7065 u16 16) u80 80),Z1867,Z1867⟩,Z2734,Z4030⟩⟩,⟨⟨⟨Z159,(R (R Z4430 u26 26) u90 90),Z159,Z159⟩,⟨Z1152,(R (R (R Z5600 u26 26) u90 90) u102 102),Z1152,Z1152⟩,⟨(R Z2096 u102 102),(R (R (R Z7368 u16 16) u80 80) u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u43 Z3015 43)⟩,⟨⟨Z353,(R (R Z4786 u26 26) u90 90),Z353,Z353⟩,⟨Z1393,(R (R Z6254 u16 16) u80 80),Z1393,Z1393⟩,⟨(R u45 Z2307 45),(R Z7532 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3392⟩,⟨⟨(R u45 Z631 45),(R (R Z4979 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1660,Z6780,Z1660,Z1660⟩,⟨(R u113 Z2554 113),(R Z7787 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩,⟨⟨Z997,(R Z5382 u102 102),Z997,Z997⟩,⟨Z1887,(R (R Z7144 u64 64) u94 94),Z1887,Z1887⟩,(R u63 Z2801 63),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4260 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,Z5443,Z1024,Z1024⟩,⟨(R Z2020 u47 47),(R (R Z7310 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2852⟩,⟨⟨Z189,Z4470,Z189,Z189⟩,⟨Z1211,(R (R Z5632 u26 26) u90 90),Z1211,Z1211⟩,⟨(R Z2204 u110 110),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4830 u26 26) u90 90) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),(R Z6348 u64 64),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7604 u64 64) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩,⟨⟨Z764,Z5199,Z764,Z764⟩,⟨Z1772,Z6819,Z1772,Z1772⟩,Z2651,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4338 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5484 u102 102),Z1076,Z1076⟩,⟨Z2052,(R (R Z7330 u16 16) u80 80),Z2052,Z2052⟩,Z2878⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4566,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1244,(R Z5791 u102 102),Z1244,Z1244⟩,⟨(R u107 Z2233 107),(R Z7436 u31 31),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u107 Z542 107),(R Z4879 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1513 u94 94),(R Z6490 u64 64),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u113 Z2508 113),(R Z7653 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3614⟩,⟨⟨Z906,(R (R Z5238 u26 26) u90 90),Z906,Z906⟩,⟨Z1837,Z6865,Z1837,Z1837⟩,(R u49 Z2688 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4402 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1110,(R Z5547 u87 87),Z1110,Z1110⟩,⟨Z2068,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2068,Z2068⟩,Z2942⟩,⟨⟨Z330,Z4736,Z330,Z330⟩,⟨Z1360,(R Z6028 u64 64),Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z7480,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z591 u16 16),(R Z4952 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z6767 u16 16) u80 80),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2526 49),(R Z7686 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3682⟩,⟨⟨(R Z984 u87 87),(R (R Z5341 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1874,(R Z7087 u31 31),Z1874,Z1874⟩,(R Z2756 u62 62),Z4056⟩⟩,⟨⟨⟨Z165,(R (R Z4436 u26 26) u90 90),Z165,Z165⟩,⟨Z1160,(R (R Z5604 u26 26) u90 90),Z1160,Z1160⟩,⟨Z2100,(R (R (R Z7373 u16 16) u31 31) u80 80),Z2100,Z2100⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z372,Z4794,Z372,Z372⟩,⟨Z1399,(R (R (R Z6262 u16 16) u31 31) u80 80),Z1399,Z1399⟩,⟨(R (R u45 Z2312 45) u47 47),(R Z7565 u64 64),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3433⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6786,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),(R (R Z7802 u31 31) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩,⟨⟨Z1001,(R Z5393 u102 102),Z1001,Z1001⟩,⟨(R u45 Z1892 45),(R Z7162 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2810,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4280,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,Z5449,Z1028,Z1028⟩,⟨Z2026,(R (R Z7315 u16 16) u80 80),Z2026,Z2026⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z4484 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1215,(R (R Z5639 u26 26) u90 90),Z1215,Z1215⟩,⟨(R u43 Z2213 43),Z7411,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 Z3103 124)⟩,⟨⟨Z459,(R (R Z4834 u26 26) u90 90),Z459,Z459⟩,⟨(R u124 Z1457 124),Z6380,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7612,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3540⟩,⟨⟨(R Z775 u80 80),(R (R Z5209 u26 26) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1780 u102 102),(R Z6828 u64 64),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u124 Z2662 124),Z3842⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4350,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5509 u26 26) u87 87) u90 90),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2056,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2056,Z2056⟩,Z2882⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4592 u102 102),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R Z1248 u87 87),Z5807,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2237 107),(R (R Z7453 u31 31) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩,⟨⟨(R u107 Z551 107),Z4921,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1517 u94 94),(R (R Z6598 u64 64) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2512 113),(R (R Z7659 u64 64) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩,⟨⟨(R Z931 u90 90),(R (R Z5242 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,Z6874,Z1853,Z1853⟩,(R u113 Z2713 113),(R Z3918 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4421 u26 26) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1131 70),(R (R Z5589 u26 26) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2081,(R (R Z7358 u16 16) u80 80),Z2081,Z2081⟩,(R (R (R Z2972 u26 26) u60 60) u62 62)⟩,⟨⟨Z341,(R Z4743 u102 102),Z341,Z341⟩,⟨(R Z1383 u31 31),Z6148,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7487 u64 64),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 Z3309 124)⟩,⟨⟨Z611,Z4957,Z611,Z611⟩,⟨Z1636,(R (R (R Z6771 u16 16) u31 31) u80 80),Z1636,Z1636⟩,⟨(R u49 Z2530 49),(R (R Z7772 u31 31) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3707⟩,⟨⟨Z989,(R (R Z5346 u26 26) u90 90),Z989,Z989⟩,⟨Z1878,Z7104,Z1878,Z1878⟩,(R u126 Z2771 126),(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨Z175,(R (R Z4442 u26 26) u90 90),Z175,Z175⟩,⟨(R Z1172 u31 31),(R (R Z5611 u26 26) u90 90),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4802,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1408,(R (R Z6280 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 Z2322 109),Z7571,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3462⟩,⟨⟨(R u109 Z659 109),(R (R Z4987 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6794,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2588 49),Z7833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3764⟩,⟨⟨Z1005,(R Z5420 u87 87),Z1005,Z1005⟩,⟨Z1955,(R (R Z7293 u16 16) u80 80),Z1955,Z1955⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4317 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1034,Z5459,Z1034,Z1034⟩,⟨Z2043,(R (R Z7322 u16 16) u80 80),Z2043,Z2043⟩,Z2869⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4520,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1219,Z5658,Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z7416,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u63 (R u45 Z3119 45) 63)⟩,⟨⟨(R u78 Z492 78),Z4854,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1466,Z6456,Z1466,Z1466⟩,⟨(R (R Z2483 u80 80) u110 110),Z7619,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5218,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1801 43),(R Z6849 u94 94),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u124 Z2669 124),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4370 u26 26) u87 87) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1096,Z1096⟩,⟨Z2060,(R (R Z7338 u16 16) u80 80),Z2060,Z2060⟩,Z2888⟩,⟨⟨Z308,(R Z4624 u102 102),Z308,Z308⟩,⟨(R Z1252 u87 87),Z5843,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2241 107),(R (R Z7460 u64 64) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R u63 (R (R Z3234 u31 31) u47 47) 63) u64 64)⟩,⟨⟨(R u107 Z558 107),Z4926,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1545 u14 14) u26 26) u62 62),Z6664,(R (R (R Z1545 u14 14) u26 26) u62 62),(R (R (R Z1545 u14 14) u26 26) u62 62)⟩,⟨(R u113 Z2516 113),Z7673,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3635⟩,⟨⟨Z941,(R Z5260 u102 102),Z941,Z941⟩,⟨Z1862,(R (R Z7055 u16 16) u80 80),Z1862,Z1862⟩,(R u113 Z2720 113),(R (R Z3998 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,(R (R Z4425 u26 26) u90 90),Z139,Z139⟩,⟨(R u70 Z1140 70),(R (R Z5593 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2092,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2092,Z2092⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R Z349 u87 87),Z4772,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1389,(R (R Z6242 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7503 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3328⟩,⟨⟨Z615,(R (R (R Z4966 u26 26) u87 87) u90 90),Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R Z6775 u16 16) u80 80),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩,⟨⟨Z993,Z5354,Z993,Z993⟩,⟨Z1882,Z7125,Z1882,Z1882⟩,Z2787,(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z179,(R (R Z4449 u26 26) u90 90),Z179,Z179⟩,⟨Z1203,(R (R Z5618 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2175,(R (R Z7386 u16 16) u80 80),Z2175,Z2175⟩,(R u124 Z3089 124)⟩,⟨⟨Z385,(R Z4815 u87 87),Z385,Z385⟩,⟨Z1412,Z6304,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R Z7588 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3467⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5004 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1731,(R Z6805 u64 64),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z7841 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨Z1009,(R (R Z5432 u26 26) u90 90),Z1009,Z1009⟩,⟨(R Z1968 u6 6),(R (R (R Z7298 u16 16) u80 80) u94 94),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R (R Z2839 u87 87) u127 127),Z4216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21538 ok21538)
