import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s24599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 927825091356999704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100949364644900102929432590) (lf 765699906710355976) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856913457)) (node (node (lf 79791760605869320014209028) (lf 900827138461597726) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 97318390243469) (lf 1080973869248479260) (lf 97318390243469) (lf 97318390243469)) (node (lf 974871) (lf 8560036929110215540756) (lf 974871) (lf 974871)) (lf 135256306680024)) (node (node (lf 79724190736521) (lf 954876383787122766) (lf 79724190736521) (lf 79724190736521)) (node (lf 1387137825643986964) (lf 810740295796162600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 778271) (lf 15839002732) (lf 778271) (lf 778271)) (lf 3227925)) (node (node (lf 84122774184073) (lf 810727101656629264) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565910645915652) (lf 8855446060660679245876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1908841) (lf 3342661))) (node (node (node (lf 1335443) (lf 1008913528579162128) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 9371954879332323426328) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750363153) (lf 8560081958509419560968) (lf 53331750363153) (lf 53331750363153)) (lf 132506789224625)) (node (node (lf 5033287691) (lf 1008913530189774888) (lf 5033287691) (lf 5033287691)) (node (lf 12819243175) (lf 6641584558137745408030) (lf 12819243175) (lf 12819243175)) (node (lf 6510288969) (lf 747687708834709540) (lf 6510288969) (lf 6510288969)) (lf 1711436585663037532)) (node (node (lf 7674638256168252833928) (lf 1144046259834699888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702322458773) (lf 810742494819418156) (lf 134702322458773) (lf 134702322458773)) (node (lf 876647) (lf 9002866882067200196644) (lf 876647) (lf 876647)) (lf 3473695)) (node (node (lf 2080595987) (lf 9371900831738748370960) (lf 2080595987) (lf 2080595987)) (node (lf 44535120437257) (lf 1080980466318344250) (lf 44535120437257) (lf 44535120437257)) (lf 16175145129) (lf 3424599))) (node (node (node (lf 13221568645) (lf 1135014318682636312) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 954855485616750620) (lf 128104447385737) (lf 128104447385737)) (node (lf 16175079633) (lf 765699906978791436) (lf 16175079633) (lf 16175079633)) (lf 68727329300565)) (node (node (lf 95117487743109) (lf 954862087988478004) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176731369638) (lf 9297969747952281223198) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 680011) (lf 792727003643379754) (lf 680011) (lf 680011)) (lf 1148555360443678942)) (node (node (lf 83418980840614172431630340) (lf 810727101253779472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685050028) (lf 9298059827641410191404) (lf 12685050028) (lf 12685050028)) (node (lf 7315726437) (lf 97868346441776) (lf 7315726437) (lf 7315726437)) (lf 3244331)) (node (node (lf 105014166282391) (lf 1080947480969052184) (lf 105014166282391) (lf 105014166282391)) (node (lf 128107132035209) (lf 9298113889528636407886) (lf 128107132035209) (lf 128107132035209)) (lf 13429734148749317144620) (lf 3178857))) (node (node (node (lf 11208302727) (lf 123156241842204) (lf 11208302727) (lf 11208302727)) (node (lf 24741897609229) (lf 927840484519739420) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 765699907113009166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664461525)) (node (node (lf 10671480967) (lf 123158389325882) (lf 10671480967) (lf 10671480967)) (node (lf 132503030833297) (lf 9298113863140357341214) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956932425629850) (lf 855781796473192498) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 204823) (lf 9371657637358869921808) (lf 204823) (lf 204823)) (node (lf 17114325151) (lf 954862082686664756) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 936853188714823742) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 123156108083344) (lf 8855193843688383250456) (lf 123156108083344) (lf 123156108083344)) (node (lf 15906611409) (lf 116011094638640) (lf 15906611409) (lf 15906611409)) (lf 16175194347) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 878285499884830736) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1134990677303050264) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 936836692550746120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129722499121)) (node (node (lf 110511187435657) (lf 954870333990141982) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577741) (lf 1144027563506122780) (lf 130304007577741) (lf 130304007577741)) (node (lf 2023641) (lf 96766955749396) (lf 2023641) (lf 2023641)) (lf 8523833451)) (node (node (lf 97316510998665) (lf 1008922875703066708) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148170917) (lf 9371756729744811786280) (lf 12148170917) (lf 12148170917)) (node (lf 1826975) (lf 846768000416923684) (lf 1826975) (lf 1826975)) (lf 3408153)) (node (node (lf 88520954912905) (lf 8855247882485865283600) (lf 88520954912905) (lf 88520954912905)) (node (lf 117111478853765) (lf 9372026952319524274228) (lf 117111478853765) (lf 117111478853765)) (lf 13282160193960349040680) (lf 3539273))) (node (node (node (lf 872488965) (lf 878288798956634136) (lf 872488965) (lf 872488965)) (node (lf 97318121824421) (lf 774706000279355420) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448521) (lf 1044938476770623496) (lf 14027448521) (lf 14027448521)) (lf 1085498367919390896)) (node (node (lf 1155085) (lf 927848737165393964) (lf 1155085) (lf 1155085)) (node (lf 16040583345) (lf 9297915704756752678942) (lf 16040583345) (lf 16040583345)) (node (lf 14564368585) (lf 103365100175396) (lf 14564368585) (lf 14564368585)) (lf 1139548161054703804)) (node (node (lf 10403094675) (lf 5829855753602429288464) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759832051750) (lf 9297969755648862617644) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1892581) (lf 846773498109362214) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 86871821664394) (lf 9298239956233342550032) (lf 86871821664394) (lf 86871821664394)) (node (lf 99135164195684672269221896) (lf 1135030259721961530) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7315742763) (lf 3318163))) (node (node (node (lf 11074183301) (lf 89620801110044) (lf 11074183301) (lf 11074183301)) (node (lf 15637749897) (lf 1144006672784883740) (lf 15637749897) (lf 15637749897)) (node (lf 123709085524113) (lf 882793497290637324) (lf 123709085524113) (lf 123709085524113)) (lf 112434676543674628493180980)) (node (node (lf 1171471) (lf 1080971125033140276) (lf 1171471) (lf 1171471)) (node (lf 3288702993) (lf 1080950779504181278) (lf 3288702993) (lf 3288702993)) (node (lf 1007643) (lf 1044928582776586282) (lf 1007643) (lf 1007643)) (lf 9408965512754617893054)) (node (node (lf 117110136316053) (lf 954842291477118992) (lf 117110136316053) (lf 117110136316053)) (node (lf 138551150149804) (lf 9298086849239174463532) (lf 138551150149804) (lf 138551150149804)) (node (lf 7315693637) (lf 8707718983484380266544) (lf 7315693637) (lf 7315693637)) (lf 3211569)) (node (node (lf 8191210140627843104910) (lf 6641539518842936737816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560226109437932765320) (lf 9298167936022699835476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16980517101) (lf 3342697))) (node (node (node (lf 11208417415) (lf 138549404860444) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 1135006070465789980) (lf 59926672416805) (lf 59926672416805)) (node (lf 134704470204565) (lf 12617629710) (lf 134704470204565) (lf 134704470204565)) (lf 974963)) (node (node (lf 26939175854093) (lf 138546787147834) (lf 26939175854093) (lf 26939175854093)) (node (lf 3959857203) (lf 9371954882630858309662) (lf 3959857203) (lf 3959857203)) (node (lf 8389369941) (lf 107764757299268) (lf 8389369941) (lf 8389369941)) (lf 3195149)) (node (node (lf 10671562903) (lf 7822176171160722800656) (lf 10671562903) (lf 10671562903)) (node (lf 2621502) (lf 1144013269854797876) (lf 2621502) (lf 2621502)) (node (lf 7449927719) (lf 15570796648) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 417827) (lf 7822194189957278826520) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 1827004) (lf 15906414733) (lf 15906414733)) (lf 140203907735759) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 878288798419763216) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (lf 13577312605488242360368)) (node (node (lf 7379454313395251101828) (lf 1080971123556745246) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8707709976289488486564) (lf 1144030862041055260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 2023623) (lf 855787293226024980) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 114910844559501) (lf 1135023667417153620) (lf 114910844559501) (lf 114910844559501)) (node (lf 12685058197) (lf 1144006672785031208) (lf 12685058197) (lf 12685058197)) (node (lf 1585320401457348696) (lf 8560081973902582349860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375389)) (node (node (lf 14563942553) (lf 954842291477364752) (lf 14563942553) (lf 14563942553)) (node (lf 5302198343) (lf 1135017065582231610) (lf 5302198343) (lf 5302198343)) (lf 13282160193960214593576) (lf 3539279))) (node (node (node (lf 2483134469) (lf 107212584730648) (lf 2483134469) (lf 2483134469)) (node (lf 97318121824393) (lf 954849988058529820) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595529) (lf 104462731952136) (lf 132505178595529) (lf 132505178595529)) (lf 7852679219)) (node (node (lf 80999653353768227677749252) (lf 1008913530458210348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040419495) (lf 9297933719155262193694) (lf 16040419495) (lf 16040419495)) (node (lf 1843417) (lf 1062939682751217700) (lf 1843417) (lf 1843417)) (lf 1139544861982818492)) (node (node (lf 1220629) (lf 7822104113566684741648) (lf 1220629) (lf 1220629)) (node (lf 1482921) (lf 1008900880973905964) (lf 1482921) (lf 1482921)) (node (lf 1892547) (lf 1044938478783889446) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 1279072873654419468) (lf 756688302966538264) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 128107132035271) (lf 1144052852273938490) (lf 128107132035271) (lf 128107132035271)) (lf 16846282987) (lf 3473761))) (node (node (node (lf 1006706695) (lf 98966985670684) (lf 1006706695) (lf 1006706695)) (node (lf 10994736873683535806474) (lf 927836086473162780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 696403) (lf 96766418878476) (lf 696403) (lf 696403)) (lf 16443662517)) (node (node (lf 9961593097067841052678) (lf 113262784528442) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 7583703057) (lf 7822320294045380313118) (lf 7583703057) (lf 7583703057)) (node (lf 2056413) (lf 103365905481776) (lf 2056413) (lf 2056413)) (lf 3252619)) (node (node (lf 954862087250813074) (lf 1143993478645252112) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341883) (lf 9298113870836938735660) (lf 8523341883) (lf 8523341883)) (node (lf 15906709733) (lf 134152230699056) (lf 15906709733) (lf 15906709733)) (lf 3391797)) (node (node (lf 123705863954585) (lf 8264852997332330070040) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 9372081013107238862932) (lf 1663051) (lf 1663051)) (lf 16980484269) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 756694358199435294) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511147) (lf 116553870163996) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 792721505279934484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089207)) (node (node (lf 44533509398543) (lf 139646432993338) (lf 44533509398543) (lf 44533509398543)) (node (lf 133052988022946) (lf 6641602578033813061672) (lf 133052988022946) (lf 133052988022946)) (node (lf 1843421) (lf 130854501482606) (lf 1843421) (lf 1843421)) (lf 3162383)) (node (node (lf 711652314142883974) (lf 774698304637599760) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 565315) (lf 9371846808334429126708) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 107764890763326) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1466531) (lf 9371720692151699734552) (lf 1466531) (lf 1466531)) (node (lf 1062970472298791052) (lf 76974940848136) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 17114718439) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 954842291477176336) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 9298113859841822457880) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192783) (lf 846767998537875464) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449)) (node (node (lf 1138699) (lf 1144021518340046878) (lf 1138699) (lf 1138699)) (node (lf 11879669927) (lf 1135039055815114780) (lf 11879669927) (lf 11879669927)) (node (lf 1777753) (lf 104463537258516) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 6493974569610265067656) (lf 1135030264486920288) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16443154581) (lf 9371954888128416448552) (lf 16443154581) (lf 16443154581)) (node (lf 8302034753247350751392) (lf 97867541135396) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522845)) (node (node (lf 2080612379) (lf 1143993478645497872) (lf 2080612379) (lf 2080612379)) (node (lf 8486430125394151096454) (lf 1080977167783411770) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175145189) (lf 3424597))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 1144001175226662940) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595473) (lf 7010429357724455305228) (lf 132505178595473) (lf 132505178595473)) (lf 9224480056519836713138)) (node (node (lf 9887652997285959254020) (lf 1144008874291871788) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12819161231) (lf 7600869293167915466782) (lf 12819161231) (lf 12819161231)) (node (lf 1777817) (lf 792724804620124198) (lf 1777817) (lf 1777817)) (lf 14093884496544365527102)) (node (node (lf 46731190542357) (lf 9371630615761105649680) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 7600959372857044434988) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990851) (lf 12617859114) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 900803493189877784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455598217) (lf 9371900862525073948744) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3162467))) (node (node (node (lf 4764852231) (lf 109964249595932) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 1135001672419213340) (lf 1417261) (lf 1417261)) (node (lf 1728659) (lf 9002866868873060663308) (lf 1728659) (lf 1728659)) (lf 16980549813)) (node (node (lf 10671497359) (lf 116561319460922) (lf 10671497359) (lf 10671497359)) (node (lf 16174686381) (lf 9298086841542593069086) (lf 16174686381) (lf 16174686381)) (node (lf 2056403) (lf 1062946279820984368) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 1237015) (lf 7822131135164449013776) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 9371954890327439704108) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 9002866889763781591090) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 1008894837821472912) (lf 6346436649659320827928) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1925323) (lf 9372081028500401651824) (lf 1925323) (lf 1925323)) (lf 69826572574799) (lf 3285391))) (node (node (node (lf 79790579942186610048679940) (lf 810734798842003486) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95119232770189) (lf 139646432919580) (lf 95119232770189) (lf 95119232770189)) (node (lf 729111) (lf 846766899831537684) (lf 729111) (lf 729111)) (lf 2023669)) (node (node (lf 44533509398537) (lf 1135017070347386952) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 8264916056523206393896) (lf 29140480991253) (lf 29140480991253)) (node (lf 2072797) (lf 1098982773421408318) (lf 2072797) (lf 2072797)) (lf 3375377)) (node (node (lf 1261056275853262868) (lf 8264916043329066860560) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1663171) (lf 8265096207105371308084) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 134153170223166) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 8855247886883911794712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 61028331806735) (lf 6124985639985762959368) (lf 61028331806735) (lf 61028331806735)) (lf 62129856946281) (lf 3539325))))) (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 954846689523875864) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912858267791) (lf 792721504474628104) (lf 114912858267791) (lf 114912858267791)) (lf 62129856716849)) (node (node (lf 84122371432583) (lf 927831144039825438) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577765) (lf 1144024264971190300) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038938879508502) (lf 93468420816916) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2056315)) (node (node (lf 97316511015053) (lf 1008919579315667022) (lf 97316511015053) (lf 97316511015053)) (node (lf 1387172460461703188) (lf 7822230227550390878248) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843423) (lf 15973220462) (lf 1843423) (lf 1843423)) (lf 3293461)) (node (node (lf 10268893333) (lf 7600869285471334072336) (lf 10268893333) (lf 10268893333)) (node (lf 14295834821) (lf 9298167918430513791028) (lf 14295834821) (lf 14295834821)) (lf 62129454227529) (lf 3375433))) (node (node (node (lf 1597587) (lf 1135014318145765392) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 9372026936926361485336) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843385361) (lf 96766150443016) (lf 62127843385361) (lf 62127843385361)) (lf 1085498367919587536)) (node (node (lf 9597722763) (lf 1144006675268616232) (lf 9597722763) (lf 9597722763)) (node (lf 11879637135) (lf 756691602709479454) (lf 11879637135) (lf 11879637135)) (node (lf 6510288921) (lf 765702107344224292) (lf 6510288921) (lf 6510288921)) (lf 139104664527037)) (node (node (lf 1204243) (lf 1144052854756982908) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 7822230229749414133804) (lf 4228276263) (lf 4228276263)) (node (lf 942183) (lf 104464611000356) (lf 942183) (lf 942183)) (lf 3490079)) (node (node (lf 3959676955) (lf 8855446040869469945872) (lf 3959676955) (lf 3959676955)) (node (lf 48933166948361) (lf 1135023662652096570) (lf 48933166948361) (lf 48933166948361)) (lf 15638012073) (lf 3473751))) (node (node (node (lf 10000375941) (lf 1143997876691820568) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 1008898681950502940) (lf 11879653513) (lf 11879653513)) (node (lf 15101206673) (lf 792721504743063564) (lf 15101206673) (lf 15101206673)) (lf 68727329169461)) (node (node (lf 9731940485) (lf 1008905283517022260) (lf 9731940485) (lf 9731940485)) (node (lf 1071953479747289230) (lf 9371756724247253647390) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1007699) (lf 801734202898137130) (lf 1007699) (lf 1007699)) (lf 1148555360443547838)) (node (node (lf 117108257235091) (lf 79168729743376) (lf 117108257235091) (lf 117108257235091)) (node (lf 138551150149804) (lf 9371846803936382615596) (lf 138551150149804) (lf 138551150149804)) (node (lf 7047258181) (lf 1044938479454978096) (lf 7047258181) (lf 7047258181)) (lf 3309867)) (node (node (lf 105014166282383) (lf 1134990677302804504) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107668906121) (lf 9298167932724164952142) (lf 128107668906121) (lf 128107668906121)) (lf 13429788191944845590572) (lf 3211625))) (node (node (node (lf 13355786375) (lf 123158389325852) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 954862082686615580) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762089264516544363790356) (lf 792721504877281294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664330421)) (node (node (lf 13892837519) (lf 131954482479162) (lf 13892837519) (lf 13892837519)) (node (lf 132503030800529) (lf 9371900839435329765406) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510321749) (lf 1044932980823097394) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 253975) (lf 6346436645261274316816) (lf 253975) (lf 253975)) (node (lf 17047216286) (lf 1008905279020417076) (lf 17047216286) (lf 17047216286)) (node (lf 15369543845) (lf 12752224318) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 303139) (lf 9371702677753190219800) (lf 303139) (lf 303139)) (node (lf 14832771213) (lf 1540179) (lf 14832771213) (lf 14832771213)) (lf 140203907735783) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 89619861569552) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1143997876692008984) (lf 6912548903) (lf 6912548903)) (node (lf 8781650092566125297806) (lf 10738532360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129454063665)) (node (node (lf 110512261177481) (lf 1008895937332641822) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 1008922871206674460) (lf 103915460010125) (lf 103915460010125)) (node (lf 1777815) (lf 846774596413046804) (lf 1777815) (lf 1777815)) (lf 8523833403)) (node (node (lf 114908697043081) (lf 1008922877850550356) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443154611) (lf 1008898681950650408) (lf 16443154611) (lf 16443154611)) (node (lf 1843297) (lf 8560036937906308562980) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 10805780629) (lf 9297969740255699828752) (lf 10805780629) (lf 10805780629)) (node (lf 15369674949) (lf 9372080995515052818484) (lf 15369674949) (lf 15369674949)) (lf 108807456308923179341512744) (lf 3342667))) (node (node (node (lf 2483101701) (lf 774708756306296856) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 810734797835190300) (lf 11342766245) (lf 11342766245)) (node (lf 15101206735) (lf 12617580552) (lf 15101206735) (lf 15101206735)) (lf 1085498367650955440)) (node (node (lf 15944059559947) (lf 954857689941966892) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040468623) (lf 774706001218994206) (lf 16040468623) (lf 16040468623)) (node (lf 1777877) (lf 855774099891798052) (lf 1777877) (lf 1777877)) (lf 1139548161054572732)) (node (node (lf 12013707411) (lf 6198790635077291409424) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759832051734) (lf 9371756731943835041836) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1925349) (lf 8560081975002093977638) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 1279038238836817932) (lf 9372026932528314974224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754491495030974873608) (lf 1144037459110920250) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7449960491) (lf 3375457))) (node (node (node (lf 13221666949) (lf 107212987154460) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 810742494416699420) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178546321) (lf 1044923083876270092) (lf 132505178546321) (lf 132505178546321)) (lf 13724936101521842143284)) (node (node (lf 43432789811215) (lf 1144013272338382900) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703085) (lf 1134993975837933598) (lf 7583703085) (lf 7583703085)) (node (lf 104576584825608356753915930) (lf 1062942981286101034) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 117110136283269) (lf 1008885487810871312) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 9371873825534146887724) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 8781505959779352690736) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 8191210140627843072142) (lf 711652307900809240) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262138234951729288) (lf 9371954912317672259668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091565) (lf 3178861))) (node (node (node (lf 13356032135) (lf 138551552344092) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416781) (lf 1144013269854748700) (lf 59926672416781) (lf 59926672416781)) (node (lf 9003002018649834406084) (lf 104463134605326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040503)) (node (node (lf 44531361898509) (lf 138551552344122) (lf 44531361898509) (lf 44531361898509)) (node (lf 3959840787) (lf 9298239963929923944478) (lf 3959840787) (lf 3959840787)) (node (lf 6241820701) (lf 114361827065936) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 10268893319) (lf 8855193839290336739344) (lf 10268893319) (lf 10268893319)) (node (lf 21475344432) (lf 7822320306140008218676) (lf 21475344432) (lf 21475344432)) (node (lf 7986798631) (lf 15839232108) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 1351843) (lf 8264916047727113371672) (lf 1351843) (lf 1351843)) (node (lf 1062970472298791108) (lf 14161526846) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 17114734831) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 810737552788455440) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 9371873814539030609944) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 90169080578056) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107241)) (node (node (lf 7379454317793297612932) (lf 1134996726899245086) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707655931444491223180) (lf 1080987063388209180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1630359) (lf 1098981673104474132) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 114909770817673) (lf 1144030866671910996) (lf 114909770817673) (lf 114909770817673)) (node (lf 16443220149) (lf 9371873823335123632168) (lf 16443220149) (lf 16443220149)) (node (lf 1585320401457348688) (lf 96768029491236) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)) (node (node (lf 14563877001) (lf 1008885487811117072) (lf 14563877001) (lf 14563877001)) (node (lf 13893181639) (lf 1144024264971190330) (lf 13893181639) (lf 13893181639)) (lf 16175145191) (lf 3244369))) (node (node (node (lf 4630618117) (lf 900827138058944536) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 1008893184392282140) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858284177) (lf 114358336749576) (lf 114912858284177) (lf 114912858284177)) (lf 16846332147)) (node (node (lf 9887580933094851559428) (lf 1080958479508570156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819193999) (lf 9371720695450234617886) (lf 12819193999) (lf 12819193999)) (node (lf 15101272217) (lf 1071946882005975076) (lf 15101272217) (lf 15101272217)) (lf 2089087)) (node (node (lf 46732801122323) (lf 8264825971336519286800) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482905) (lf 1080958476085575724) (lf 1482905) (lf 1482905)) (node (lf 1892515) (lf 12617826342) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 1302559) (lf 774702701744455704) (lf 1302559) (lf 1302559)) (node (lf 114912455614601) (lf 8855365006862502707272) (lf 114912455614601) (lf 114912455614601)) (lf 16040943819) (lf 3490145))) (node (node (node (lf 2617319431) (lf 107214463729692) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 954857684640038940) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1745107) (lf 7010564465713276665868) (lf 1745107) (lf 1745107)) (lf 139104664576213)) (node (node (lf 87420906365067) (lf 116553870164003) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124826914660876304) (lf 9298059819944828796958) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1810587) (lf 855780696961564720) (lf 1810587) (lf 1810587)) (lf 3285391)) (node (node (lf 7822230218758660702340) (lf 6346391609265000529936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516127) (lf 9371900847131911159852) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 855787295239290930) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 123705863954577) (lf 8855148807692109463576) (lf 123705863954577) (lf 123705863954577)) (node (lf 7181295691) (lf 9298240000213807661152) (lf 7181295691) (lf 7181295691)) (lf 9298240007368016167084) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 774708756708950046) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 123151745237020) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 103364831641620) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023655)) (node (node (lf 26939175837705) (lf 139651063988282) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089970077883973778) (lf 774711498777133096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16980386013) (lf 134153036365940) (lf 16980386013) (lf 16980386013)) (lf 3211535)) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 8265069185507607035956) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127556100358206) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 88253503491431971867082756) (lf 810731499703140376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1062970471896088716) (lf 720654014831771656) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17114718415) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 954852740864573456) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 9371900836136794882072) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412305) (lf 8560036922513145774088) (lf 53331750412305) (lf 53331750412305)) (lf 132507192074417)) (node (node (lf 1006739467) (lf 774711505823563816) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 1144046255204073500) (lf 12819243179) (lf 12819243179)) (node (lf 6510288981) (lf 127553281785876) (lf 6510288981) (lf 6510288981)) (lf 1711436586065756268)) (node (node (lf 7674638247921714299016) (lf 1144037461594194016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103915996881045) (lf 9298239969427482083368) (lf 103915996881045) (lf 103915996881045)) (node (lf 1013431976714764448) (lf 1044938478649671716) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359007)) (node (node (lf 1946378259) (lf 8265096187314162008080) (lf 1946378259) (lf 1946378259)) (node (lf 1646665) (lf 1135020364117164090) (lf 1646665) (lf 1646665)) (lf 132506789388489) (lf 3490133))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 774711497837576220) (lf 128104984289445) (lf 128104984289445)) (node (lf 15101206729) (lf 81373255860236) (lf 15101206729) (lf 15101206729)) (lf 2007157)) (node (node (lf 9887652997286160605188) (lf 1144021519279570988) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040583335) (lf 7822230222052832739358) (lf 16040583335) (lf 16040583335)) (node (lf 761931) (lf 801732003874881574) (lf 761931) (lf 761931)) (lf 14093884494345342271550)) (node (node (lf 46732801155093) (lf 711647907975233552) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 7822320301741961707564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 104465013653546) (lf 1597603) (lf 1597603)) (lf 3424553)) (node (node (lf 10551960982613777367054) (lf 927825091356753944) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107668906181) (lf 9371954905720602493000) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930667) (lf 3195235))) (node (node (node (lf 4765048839) (lf 113262784528412) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131685) (lf 1144008871808172060) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 104463000387596) (lf 1744981) (lf 1744981)) (lf 16443547861)) (node (node (lf 113810124972175) (lf 123151745237027) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 9371873817837565493278) (lf 16174686353) (lf 16174686353)) (node (lf 2056395) (lf 1098975076840013872) (lf 2056395) (lf 2056395)) (lf 3547567)) (node (node (lf 1677910035) (lf 8264852992934283558928) (lf 1677910035) (lf 1677910035)) (node (lf 8523341883) (lf 9298239971626505338924) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 104465550524466) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 123156108132504) (lf 756688304174596120) (lf 123156108132504) (lf 123156108132504)) (node (lf 1663115) (lf 116009483894820) (lf 1663115) (lf 1663115)) (lf 13503584177088541573222) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 878300893987373086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125925) (lf 927851479636181020) (lf 130303739125925) (lf 130303739125925)) (node (lf 778263) (lf 7010501419716539875348) (lf 778263) (lf 778263)) (lf 2023657)) (node (node (lf 10035389090457605750796) (lf 1144024267454660680) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 8855211866882985787432) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 12751994942) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 1261056275853262856) (lf 8855211853688846254096) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1613893) (lf 8855392017465150701620) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 130857722298476) (lf 16577781927) (lf 16577781927)) (lf 3227973)) (node (node (lf 99517413531813) (lf 9297969744653746339864) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644900102929465414) (lf 7010429355525432049672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856946257) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 1008889885857628184) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405666967695) (lf 103364831543304) (lf 131405666967695) (lf 131405666967695)) (lf 62129722695761)) (node (node (lf 84122371432581) (lf 927848736225869854) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511117) (lf 1080977167783411740) (lf 103915728511117) (lf 103915728511117)) (node (lf 1827033) (lf 846773496901402644) (lf 1827033) (lf 1827033)) (lf 8523849851)) (node (node (lf 114908697059465) (lf 1135020368882270286) (lf 114908697059465) (lf 114908697059465)) (node (lf 1387172460461588500) (lf 8264952085320225423400) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1827023) (lf 16375873652) (lf 1827023) (lf 1827023)) (lf 3326229)) (node (node (lf 10805780631) (lf 7822230214356251344912) (lf 10805780631) (lf 10805780631)) (node (lf 15369576645) (lf 9371954894725486215220) (lf 15369576645) (lf 15369576645)) (lf 62129453998121) (lf 3424585))) (node (node (node (lf 7158066364012550996100) (lf 1144021517400522768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 9372080980121890029592) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192721) (lf 7010564463514253410312) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367919587504)) (node (node (lf 11476770955) (lf 94568939208748) (lf 11476770955) (lf 11476770955)) (node (lf 16040468647) (lf 8264898036627138740254) (lf 16040468647) (lf 16040468647)) (node (lf 5973286937) (lf 792723705108496420) (lf 5973286937) (lf 5973286937)) (lf 139104664395965)) (node (node (lf 3422724115) (lf 1144052856904466556) (lf 3422724115) (lf 3422724115)) (node (lf 4228177943) (lf 8264952087519248678956) (lf 4228177943) (lf 4228177943)) (node (lf 843843) (lf 127554355527716) (lf 843843) (lf 843843)) (lf 3522847)) (node (node (lf 10671579283) (lf 9298167898639304491024) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 1144030862041055290) (lf 57729259970569) (lf 57729259970569)) (lf 8855486620552901755048) (lf 3539287))) (node (node (node (lf 11074117765) (lf 1143997876692082712) (lf 11074117765) (lf 11074117765)) (node (lf 15637815465) (lf 1080956277062172700) (lf 15637815465) (lf 15637815465)) (node (lf 16174948497) (lf 103364831576076) (lf 16174948497) (lf 16174948497)) (lf 13724936101522781798452)) (node (node (lf 11611021453) (lf 1008913530995081268) (lf 11611021453) (lf 11611021453)) (node (lf 1450033) (lf 954849988058759198) (lf 1450033) (lf 1450033)) (node (lf 1007691) (lf 103365502828586) (lf 1007691) (lf 1007691)) (lf 1148555359906676926)) (node (node (lf 117110136283283) (lf 900799095143366672) (lf 117110136283283) (lf 117110136283283)) (node (lf 16912982196) (lf 7822347323339725979692) (lf 16912982196) (lf 16912982196)) (node (lf 7047258149) (lf 12617908272) (lf 7047258149) (lf 7047258149)) (lf 3326251)) (node (node (lf 8191075032088930599054) (lf 1143997876691763224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443769540) (lf 9372081009808703979598) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 139104396091627) (lf 3228009))) (node (node (node (lf 11208351879) (lf 131952334995484) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 1008905279020367900) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632852) (lf 103364831592462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298262528114529304756)) (node (node (lf 1187857) (lf 138546787074083) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 8855446048566051340318) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8389402717) (lf 11946688562) (lf 8389402717) (lf 8389402717)) (lf 3326217)) (node (node (lf 188423) (lf 6641584550441164013584) (lf 188423) (lf 188423)) (node (lf 21475344432) (lf 1080962874132086836) (lf 21475344432) (lf 21475344432)) (node (lf 7449944167) (lf 13154877508) (lf 7449944167) (lf 7449944167)) (lf 3522875)) (node (node (lf 319523) (lf 6641602569237720039448) (lf 319523) (lf 319523)) (node (lf 15906513037) (lf 1728700) (lf 15906513037) (lf 15906513037)) (lf 132507192058063) (lf 3309941)))) (node (node (node (node (lf 1204357) (lf 107212047613968) (lf 1204357) (lf 1204357)) (node (lf 10847144904496058220550) (lf 7822320290746845429784) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 6125057697579801018376) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 111225344864161882050265136)) (node (node (lf 6198790635083801870468) (lf 1008913529518686238) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 1080980466318344220) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728711) (lf 7010564470111323176980) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 97317584773261) (lf 1080980469741125716) (lf 97317584773261) (lf 97317584773261)) (node (lf 99517816152213) (lf 1080956277062320168) (lf 99517816152213) (lf 99517816152213)) (node (lf 12986944728738600517712) (lf 91270471270436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473689)) (node (node (lf 10268876937) (lf 9371756716550672252944) (lf 10268876937) (lf 10268876937)) (node (lf 14295801989) (lf 954873077803057210) (lf 14295801989) (lf 14295801989)) (lf 13282128667113555558440) (lf 3359055))) (node (node (node (lf 4630585349) (lf 878296495538143256) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 86865311154204) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948559) (lf 7231979435594699227144) (lf 16174948559) (lf 16174948559)) (lf 1085497268139327664)) (node (node (lf 15944059559941) (lf 954870334929666092) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 8264916051025648255006) (lf 12819194023) (lf 12819194023)) (node (lf 14564368537) (lf 882795697656070180) (lf 14564368537) (lf 14564368537)) (lf 1139548160517701820)) (node (node (lf 12013723795) (lf 684626312090026000) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759831953430) (lf 900814488306401324) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 1990885) (lf 96768163708966) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 1279072873654468628) (lf 9372080975723843518480) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527527676485877768) (lf 1135039055815114810) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040960235) (lf 3408225))) (node (node (node (lf 13221798021) (lf 94568939094044) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 94561892663324) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 1062937482385784844) (lf 132506252353681) (lf 132506252353681)) (lf 16980549875)) (node (node (lf 9961376916589078724614) (lf 1144021519816441908) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3288670225) (lf 1144001175226892318) (lf 3288670225) (lf 3288670225)) (node (lf 1827037) (lf 1098971778305130538) (lf 1827037) (lf 1827037)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 1080943082922541072) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516155) (lf 8265096202707324796972) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9002866888664269963312) (lf 7852564549) (lf 7852564549)) (lf 3326257)) (node (node (lf 8191210140077751713934) (lf 7379409281792660979736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 9298239993616737894484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175177901) (lf 3195245))) (node (node (node (lf 1122313) (lf 139648916504604) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 109955995090972) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117540287063797563540) (lf 738678309751390228) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 974951)) (node (node (lf 26939175854089) (lf 139646432919587) (lf 26939175854089) (lf 26939175854089)) (node (lf 7718002739) (lf 9372026940224896368670) (lf 7718002739) (lf 7718002739)) (node (lf 8389369885) (lf 127555966599272) (lf 8389369885) (lf 8389369885)) (lf 3293453)) (node (node (lf 10671546515) (lf 9297915697060171284496) (lf 10671546515) (lf 10671546515)) (node (lf 21475344432) (lf 8855337974269622157364) (lf 21475344432) (lf 21475344432)) (node (lf 6912794663) (lf 15973449838) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 1368227) (lf 8855211858086892765208) (lf 1368227) (lf 1368227)) (node (lf 990906280788394124) (lf 14966833214) (lf 990906280788394124) (lf 990906280788394124)) (lf 16175194319) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 89619861815312) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 8265096191712208519192) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434569) (lf 6494001586253917896712) (lf 62127843434569) (lf 62127843434569)) (lf 132507192107217)) (node (node (lf 7379454317793767399558) (lf 1135014319085289502) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709976289488486540) (lf 1135030259721961500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2023575) (lf 12617678868) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 114910844559497) (lf 1080987066810892384) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148056213) (lf 8265096200508301541416) (lf 12148056213) (lf 12148056213)) (node (lf 1585320401457315920) (lf 846774597486788644) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440925)) (node (node (lf 7969714099905612644488) (lf 1080943082922786832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490512007) (lf 954876376337989690) (lf 13490512007) (lf 13490512007)) (lf 132506789404873) (lf 3293521))) (node (node (node (lf 2483200005) (lf 927848735823216664) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 1080950779503951900) (lf 128104447402121) (lf 128104447402121)) (node (lf 132506252353743) (lf 78074720927756) (lf 132506252353743) (lf 132506252353743)) (lf 16443662515)) (node (node (lf 9887652990688889487364) (lf 1080971124496269356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040583339) (lf 810734798238023710) (lf 16040583339) (lf 16040583339)) (node (lf 1777865) (lf 11007164452) (lf 1777865) (lf 1777865)) (lf 14093884496544902529118)) (node (node (lf 15944596496389) (lf 8855121781696298680336) (lf 15944596496389) (lf 15944596496389)) (node (lf 1384601) (lf 1135001672419328044) (lf 1384601) (lf 1384601)) (node (lf 1925315) (lf 104464745218086) (lf 1925315) (lf 1925315)) (lf 3227943)) (node (node (lf 10551960965571011592206) (lf 810731499300290584) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128106595147913) (lf 8855392028460266979400) (lf 128106595147913) (lf 128106595147913)) (lf 16846250155) (lf 3514795))) (node (node (node (lf 4764803079) (lf 10939219996) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 1008900880973791260) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 97865930522636) (lf 1728707) (lf 1728707)) (lf 16980549861)) (node (node (lf 9731956875) (lf 116559171977274) (lf 9731956875) (lf 9731956875)) (node (lf 11879686313) (lf 9371846796239801221150) (lf 11879686313) (lf 11879686313)) (node (lf 2056415) (lf 882802294725836848) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 954862087049461892) (lf 6641539514444890226704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1040447) (lf 8855446056262632734764) (lf 1040447) (lf 1040447)) (node (lf 15638241477) (lf 1098981675117740082) (lf 15638241477) (lf 15638241477)) (lf 3522869)) (node (node (lf 123705863905425) (lf 9297870665461944008728) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175328513094792527882) (lf 9372026976508780085344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1957999) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 878296495940796446) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577771) (lf 131948912001052) (lf 130304007577771) (lf 130304007577771)) (node (lf 729159) (lf 855771900063236116) (lf 729159) (lf 729159)) (lf 17114783987)) (node (node (lf 44531361882121) (lf 954873083104755784) (lf 44531361882121) (lf 44531361882121)) (node (lf 133052920774802) (lf 7379472340983537303592) (lf 133052920774802) (lf 133052920774802)) (node (lf 1810645) (lf 1540256) (lf 1810645) (lf 1810645)) (lf 3293455)) (node (node (lf 1261021641035644936) (lf 7600833256674315042832) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1614019) (lf 8855364995867386429492) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 129755123646526) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 88255274378863047984037892) (lf 7822230218754297856024) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472298741900) (lf 78074452492296) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 9372026984762366017742) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 954842291477438480) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 8855446045267516456984) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 91268592222216) (lf 62127843434513) (lf 62127843434513)) (lf 132507057856721)) (node (node (lf 2885787659) (lf 878296496611885096) (lf 2885787659) (lf 2885787659)) (node (lf 11879669903) (lf 1144052852273938460) (lf 11879669903) (lf 11879669903)) (node (lf 5973385289) (lf 129752305074196) (lf 5973385289) (lf 5973385289)) (lf 1711436586065756252)) (node (node (lf 7674638256168252850316) (lf 1144037463741677664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460773) (lf 9372026945722454507560) (lf 134702859460773) (lf 134702859460773)) (node (lf 843877) (lf 1098981674178215972) (lf 843877) (lf 843877)) (lf 3408159)) (node (node (lf 1946378251) (lf 8855391997673941401616) (lf 1946378251) (lf 1946378251)) (node (lf 40136939708425) (lf 1144027563506122810) (lf 40136939708425) (lf 40136939708425)) (lf 15638241449) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1080953530968047640) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 92362869375004) (lf 11342749833) (lf 11342749833)) (node (lf 16174948553) (lf 738678309214519308) (lf 16174948553) (lf 16174948553)) (lf 68727329415253)) (node (node (lf 95117487743115) (lf 927840490224205876) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 8264952079822667284510) (lf 16040386703) (lf 16040386703)) (node (lf 1007709) (lf 103365234393126) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 46731190509573) (lf 756683904920027152) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 8265042159511796252716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 134151828045866) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162411)) (node (node (lf 86441664369572064459407374) (lf 954846689523630104) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595131529) (lf 9372081006510169096264) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930661) (lf 3228003))) (node (node (node (lf 9597689991) (lf 116559171977244) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131661) (lf 98959939239964) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076821) (lf 134149814779916) (lf 51133264076821) (lf 51133264076821)) (lf 16443547829)) (node (node (lf 13892722831) (lf 123156241842234) (lf 13892722831) (lf 13892722831)) (node (lf 97318390276241) (lf 8265096195010743402526) (lf 97318390276241) (lf 97318390276241)) (node (lf 1663131) (lf 11812470832) (lf 1663131) (lf 1663131)) (lf 3178761)) (node (node (lf 2080579607) (lf 8855148803294062952464) (lf 2080579607) (lf 2080579607)) (node (lf 69823216705567) (lf 9372026947921477763116) (lf 69823216705567) (lf 69823216705567)) (node (lf 15906676901) (lf 129754318340146) (lf 15906676901) (lf 15906676901)) (lf 3522871)) (node (node (lf 123156108132496) (lf 7822176175558769311768) (lf 123156108132496) (lf 123156108132496)) (node (lf 15906513093) (lf 122606553661476) (lf 15906513093) (lf 15906513093)) (lf 13503521126143666995278) (lf 3457393))) (node (node (node (lf 79791760605869319544422404) (lf 89620801339422) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739125901) (lf 954873077803057180) (lf 130303739125901) (lf 130303739125901)) (node (lf 974919) (lf 90169885884436) (lf 974919) (lf 974919)) (lf 2007273)) (node (node (lf 10035389090457605750792) (lf 1144024269602144328) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987412501) (lf 9297933724652820332584) (lf 64324987412501) (lf 64324987412501)) (node (lf 778319) (lf 13154648132) (lf 778319) (lf 778319)) (lf 3457297)) (node (node (lf 1261056275853246472) (lf 9297933711458680799248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11953940559313576148996) (lf 9298113875234985246772) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 134156257230956) (lf 15503777959) (lf 15503777959)) (lf 3260741)) (node (node (lf 125905424130181) (lf 9371756720948718764056) (lf 125905424130181) (lf 125905424130181)) (node (lf 100948774286038799349235726) (lf 738678308946083848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856946225) (lf 3383707))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1080947480969297944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125297862) (lf 855771899257929736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722695729)) (node (node (lf 92919001391241) (lf 954852741804097566) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304812916909) (lf 1135020364117164060) (lf 130304812916909) (lf 130304812916909)) (node (lf 1777863) (lf 7010555462912068419604) (lf 1777863) (lf 1777863)) (lf 8389615675)) (node (node (lf 114909770817679) (lf 1144027568137027662) (lf 114909770817679) (lf 114909770817679)) (node (lf 12685058227) (lf 8855247895680004816936) (lf 12685058227) (lf 12685058227)) (node (lf 2089183) (lf 6494001601647080685604) (lf 2089183) (lf 2089183)) (lf 3375385)) (node (node (lf 10268893321) (lf 8264952072126085890064) (lf 10268893321) (lf 10268893321)) (node (lf 13490495621) (lf 9298239976024551850036) (lf 13490495621) (lf 13490495621)) (lf 13282160193960349040712) (lf 3457353))) (node (node (node (lf 1089541) (lf 107212584484888) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 756691601501437980) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12396716465226540187664) (lf 8560090965708674318344) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8892402629997261095088)) (node (node (lf 11476787339) (lf 107213926907948) (lf 11476787339) (lf 11476787339)) (node (lf 12819243151) (lf 8855193846986918133790) (lf 12819243151) (lf 12819243151)) (node (lf 15101272277) (lf 801730904363253796) (lf 15101272277) (lf 15101272277)) (lf 1139548161054703836)) (node (node (lf 10134659219) (lf 684626310076760080) (lf 10134659219) (lf 10134659219)) (node (lf 1396149972701069334) (lf 8855247897879028072492) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 106994141370981130044981282) (lf 134151425392676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 10671579275) (lf 9371954874934276915216) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 1080987063388209210) (lf 57729796874249) (lf 57729796874249)) (lf 7449976939) (lf 3359067))) (node (node (node (lf 13221601413) (lf 1144021517937393688) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 1134999473395925020) (lf 128104984289417) (lf 128104984289417)) (node (lf 132506252353737) (lf 855771899526365196) (lf 132506252353737) (lf 132506252353737)) (lf 13724904574675183108148)) (node (node (lf 774698310208405636) (lf 1080962877555081268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703017) (lf 1008893184392511518) (lf 3288703017) (lf 3288703017)) (node (lf 614427) (lf 882798996190953514) (lf 614427) (lf 614427)) (lf 1148553160883421374)) (node (node (lf 117108257235077) (lf 927820693310242832) (lf 117108257235077) (lf 117108257235077)) (node (lf 16912982188) (lf 8855364991469339918380) (lf 16912982188) (lf 16912982188)) (node (lf 7852630117) (lf 8560145030894435418160) (lf 7852630117) (lf 7852630117)) (lf 3178801)) (node (node (lf 8191210140627843104918) (lf 6198817661073102192664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7969930299079227113608) (lf 8855446078252865290324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 139104396091621) (lf 3309929))) (node (node (node (lf 13355835527) (lf 131954482479132) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 1080962874132037660) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 96766553096206) (lf 121510330671253) (lf 121510330671253)) (lf 2023543)) (node (node (lf 9346855575561) (lf 138549404860474) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 6510321693) (lf 104466222415934) (lf 6510321693) (lf 6510321693)) (lf 3178765)) (node (node (lf 10268893331) (lf 756683906128085008) (lf 10268893331) (lf 10268893331)) (node (lf 21475344432) (lf 1135006070465839156) (lf 21475344432) (lf 21475344432)) (node (lf 7047274535) (lf 13960183888) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 352291) (lf 774702702684110872) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 1540191) (lf 14832672909) (lf 14832672909)) (lf 16175194343) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 734173610343907344) (lf 1335429) (lf 1335429)) (node (lf 1035920284480454790) (lf 9371846792941266337816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092016033906830) (lf 6493992579054663139336) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13577312605488510795824)) (node (node (lf 7379382255801213173892) (lf 1080953531370700830) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 1135023662652096540) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827015) (lf 97866467393556) (lf 1827015) (lf 1827015)) (lf 16980599027)) (node (node (lf 114909770817677) (lf 1080980471888609364) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685058213) (lf 1134999473396072488) (lf 12685058213) (lf 12685058213)) (node (lf 12986944728738600517712) (lf 846773497975144484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 10805780617) (lf 927820693310488592) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 1008916274136809530) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282160193960348811304) (lf 3457359))) (node (node (node (lf 1409392645) (lf 89620398686232) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 927828389891653660) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448465) (lf 9002866866674037407752) (lf 14027448465) (lf 14027448465)) (lf 1990771)) (node (node (lf 24740957921293) (lf 1008900885470511148) (lf 24740957921293) (lf 24740957921293)) (node (lf 11476983951) (lf 8855211861385427648542) (lf 11476983951) (lf 11476983951)) (node (lf 15101272265) (lf 936838893184614436) (lf 15101272265) (lf 15101272265)) (lf 9335178535360133824700)) (node (node (lf 7748434236364146507923) (lf 7600743184681767469072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148088985) (lf 954857684640153644) (lf 12148088985) (lf 12148088985)) (node (lf 1876163) (lf 8560090982201348735014) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 1279072873654468620) (lf 711652306021744664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595147973) (lf 1144046255204073530) (lf 128106595147973) (lf 128106595147973)) (lf 15906726059) (lf 3440993))) (node (node (node (lf 7231862348606289805445) (lf 107213926793244) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380184383522) (lf 900814488306286620) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8855446076609906933904) (lf 1098966279404814348) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16443662549)) (node (node (lf 9961593089371192508422) (lf 109964249595962) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7583703081) (lf 7600959365160463040542) (lf 7583703081) (lf 7583703081)) (node (lf 1810635) (lf 11409817642) (lf 1810635) (lf 1810635)) (lf 3227907)) (node (node (lf 954846693886673028) (lf 1134986279256293392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228341791) (lf 8855392013067104190508) (lf 4228341791) (lf 4228341791)) (node (lf 6778560549) (lf 104465416306736) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 88521357598865) (lf 7822131139562495524888) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262142083443753096) (lf 9372026969911710318676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16980484325) (lf 3244397))) (node (node (node (lf 22541129293831) (lf 139651063988252) (lf 22541129293831) (lf 22541129293831)) (node (lf 97318390292645) (lf 113254932627484) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 765699907515662356) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023667)) (node (node (lf 44531361898505) (lf 139648916504634) (lf 44531361898505) (lf 44531361898505)) (node (lf 98968060313746) (lf 9372080983420424912926) (lf 98968060313746) (lf 98968060313746)) (node (lf 15101305045) (lf 129754989854828) (lf 15101305045) (lf 15101305045)) (lf 3326221)) (node (node (lf 10671546503) (lf 9371702673355143708688) (lf 10671546503) (lf 10671546503)) (node (lf 2621488) (lf 9298059832039456702516) (lf 2621488) (lf 2621488)) (node (lf 16040927463) (lf 16376103028) (lf 16040927463) (lf 16040927463)) (lf 3473729)) (node (node (lf 1400995) (lf 9297933715856727310360) (lf 1400995) (lf 1400995)) (node (lf 1062963874826322060) (lf 720652915320127496) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 17114718443) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 107212047859728) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 8855392002071987912728) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523123217) (lf 6567788562548890320904) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107185)) (node (node (lf 7379454317793767399556) (lf 1144003926154002462) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709976289488437388) (lf 1144037459110920220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798002143725928598) (lf 9002866873271107174420) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1144052860663513322)) (node (node (lf 114910844690577) (lf 1135030262339436640) (lf 114910844690577) (lf 114910844690577)) (node (lf 16443154597) (lf 9298113868637915480104) (lf 16443154597) (lf 16443154597)) (node (lf 1013431976714764496) (lf 7010564478907416199204) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490077)) (node (node (lf 1269787) (lf 1134986279256539152) (lf 1269787) (lf 1269787)) (node (lf 15503843527) (lf 1008919572671742010) (lf 15503843527) (lf 15503843527)) (lf 15638257833) (lf 3391829))) (node (node (node (lf 4630683653) (lf 954870333587488792) (lf 4630683653) (lf 4630683653)) (node (lf 11879653541) (lf 1134993975837704220) (lf 11879653541) (lf 11879653541)) (node (lf 123709085573265) (lf 720657313635139596) (lf 123709085573265) (lf 123709085573265)) (lf 16846315699)) (node (node (lf 9887652997286160605194) (lf 1135001675037114412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16040419471) (lf 7379508364282998194206) (lf 16040419471) (lf 16040419471)) (node (lf 14564270233) (lf 765703206855852070) (lf 14564270233) (lf 14564270233)) (lf 14093884496544902398014)) (node (node (lf 29139004497941) (lf 9297843639466133225488) (lf 29139004497941) (lf 29139004497941)) (node (lf 12080971928) (lf 1144008871808286764) (lf 12080971928) (lf 12080971928)) (node (lf 1925283) (lf 97867943788586) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 10551960982613777399830) (lf 83566776254488) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 9298113886230101524552) (lf 128107132035269) (lf 128107132035269)) (lf 9224444023324234301610) (lf 3539297))) (node (node (node (lf 2617368583) (lf 13086703644) (lf 2617368583) (lf 2617368583)) (node (lf 1053936882281627786) (lf 1080958476085461020) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1990867) (lf 12617613324) (lf 1990867) (lf 1990867)) (lf 16980549845)) (node (node (lf 9731956871) (lf 116553870237754) (lf 9731956871) (lf 9731956871)) (node (lf 11879686289) (lf 7822347315643144585246) (lf 11879686289) (lf 11879686289)) (node (lf 1728715) (lf 1044931881311469616) (lf 1728715) (lf 1728715)) (lf 3318163)) (node (node (lf 954862087250813060) (lf 711647909854298128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 15638241445) (lf 12617924658) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 88521290481808) (lf 9371657641756916432920) (lf 88521290481808) (lf 88521290481808)) (node (lf 1695947) (lf 9372081019704308629600) (lf 1695947) (lf 1695947)) (lf 69826572574827) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 810737553727979550) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915460059301) (lf 138546787074076) (lf 103915460059301) (lf 103915460059301)) (node (lf 974937) (lf 10738630676) (lf 974937) (lf 974937)) (lf 17114783975)) (node (node (lf 44533509398541) (lf 1080973874818842696) (lf 44533509398541) (lf 44533509398541)) (node (lf 1482805) (lf 7822194198753371848744) (lf 1482805) (lf 1482805)) (node (lf 16980353237) (lf 936853186835775550) (lf 16980353237) (lf 16980353237)) (lf 3326223)) (node (node (lf 10330573011789929414664) (lf 7822194185559232315408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630403) (lf 9371873829932193398836) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 130854635290686) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 8264952076524132401176) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 720657313366704136) (lf 1695823) (lf 1695823)) (lf 1974385) (lf 3506557)))) (node (node (node (node (lf 1597579) (lf 954870333050617872) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 9298167903037351002136) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 846773496096096264) (lf 62128917192777) (lf 62128917192777)) (lf 132507057856689)) (node (node (lf 2885804043) (lf 107213658472488) (lf 2885804043) (lf 2885804043)) (node (lf 16040468651) (lf 6346436652957855711262) (lf 16040468651) (lf 16040468651)) (node (lf 5973385241) (lf 134150351650836) (lf 5973385241) (lf 5973385241)) (lf 1711436586065690716)) (node (node (lf 7674638256168252850312) (lf 1135039060579942512) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 134702859460757) (lf 9372080988917983051816) (lf 134702859460757) (lf 134702859460757)) (node (lf 876645) (lf 12617809956) (lf 876645) (lf 876645)) (lf 3440927)) (node (node (lf 3959660571) (lf 9298113855443775946768) (lf 3959660571) (lf 3959660571)) (node (lf 57729796874309) (lf 1008922871206674490) (lf 57729796874309) (lf 57729796874309)) (lf 16175145161) (lf 3359063))) (node (node (node (lf 11074084997) (lf 1080971123154092056) (lf 11074084997) (lf 11074084997)) (node (lf 15637749925) (lf 900812289282998300) (lf 15637749925) (lf 15637749925)) (node (lf 14027399313) (lf 747685508469276684) (lf 14027399313) (lf 14027399313)) (lf 64329148440629)) (node (node (lf 9731940491) (lf 927848737702264884) (lf 9731940491) (lf 9731940491)) (node (lf 16040583311) (lf 8855247890182446678046) (lf 16040583311) (lf 16040583311)) (node (lf 761883) (lf 11141382182) (lf 761883) (lf 761883)) (lf 140204578824383)) (node (node (lf 46732801187861) (lf 774698303697944592) (lf 46732801187861) (lf 46732801187861)) (node (lf 139100905971885) (lf 8855337969871575646252) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 7010564485504485965872) (lf 1876069) (lf 1876069)) (lf 3195179)) (node (node (lf 88521357615247) (lf 1008889885857382424) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668971721) (lf 8855392031758801862734) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930605) (lf 3309923))) (node (node (node (lf 10134560903) (lf 116561319460892) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416811) (lf 900818886352863260) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 738678309348737038) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757)) (node (node (lf 10671480971) (lf 123151745310778) (lf 10671480971) (lf 10671480971)) (node (lf 132503030833321) (lf 8855392005370522796062) (lf 132503030833321) (lf 132503030833321)) (node (lf 2056347) (lf 103366039699506) (lf 2056347) (lf 2056347)) (lf 3211529)) (node (node (lf 1677910023) (lf 9297870661063897497616) (lf 1677910023) (lf 1677910023)) (node (lf 8523341855) (lf 9372080991117006307372) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 134152364916786) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 1008894837821472912) (lf 8264898033328603856920) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14027366541) (lf 1826976) (lf 14027366541) (lf 14027366541)) (lf 140203907735787) (lf 3482023))) (node (node (node (lf 79791760605869320014209030) (lf 107212987383838) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 103915728511141) (lf 1008916274136809500) (lf 103915728511141) (lf 103915728511141)) (node (lf 581655) (lf 846767999343181844) (lf 581655) (lf 581655)) (lf 2007257)) (node (node (lf 10035389090457605734408) (lf 954876381639639118) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64324987297813) (lf 9371720700947792756776) (lf 64324987297813) (lf 64324987297813)) (node (lf 1040479) (lf 15570567272) (lf 1040479) (lf 1040479)) (lf 3522833)) (node (node (lf 88520954929301) (lf 9371720687753653223440) (lf 88520954929301) (lf 88520954929301)) (node (lf 97926681115941660810297348) (lf 9371900851529957670964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9076870068535266164902) (lf 3293509)) (node (node (lf 6641602578041397330052) (lf 900803493190123544) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465358) (lf 747685508200841224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856913489) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p24599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3512328c4b90ce2141c319889b113a1a042cc8e190d2639da319caf5153e39fc7008aff0ca21a3457e879b12c60b443198afb1c2a110457c479b95ea2a7c2808e0115fe19443468afd15e61e6c4ec8e670c76075451d8af91c4a39d43f887f30e3a1eb43fa8e7388f21442319caf5153e39fc16286510c66380457f889b113a0b4457d85eb1ce52bd67008aff0ca21a3457e8af309b21e6c4ec84b91cce18ec0e881cf14762be44b18e25033e13ec73a87f10fee1fcc3da87ad0e2e144c6c381ad08422bdc098873115e939fe5798e618a020d3c0d18e1f86d639843b446518f3627647338e0115fe19c42838e1f0d8239fc57b8a3b1d061944578813f03163252741ce0115fe387c44d889d0bde17c45798e7905e22bc4740c2e91aad39fe7008aff1136227473dc64f0cb639662f785f10a791e6e0b9879b15ee197c19b479b893e39fc57e84e908a218ec3cd8e5908c91e6e73f8afd0f361ed43fb8e7a9cff05cc73ec659066d39ee31d8e6d15e539e6328865d0a7939de2f586c09ceb1a0c34e4e658ce2141c32686550d1a3992739c62b0aa6386270ec4511c3939c62a986649cdf0ba43918d970f6a1d8a736c6870d3939ae1748d529cd30ba466f4e679c3e33d2732c6c10bbe178c29e4e6389f6361c3d58e618ffa1c6c6c24e5f8b5a17c47094e2389fe388a72ec7fd0f55388e28887ab0ffa1c6c3fd8e229c7313fc71c4e0194763804712c4eb09da2bdc32b8afc9c0328ec71289d915e6067c31d8e0115fa195c32c8af715e2114409f849f1c39380657983510c7638043f887f31c5b1dac1b44e2594762bcc31d84b906662bc41a88e5d15ee1144275813f1c4a38b454f8af90a1207447068afd1c0238a43fb84770f6a1e6c2324e5d8c76195c57e8e3f89da38d20d3c5031c7d034e0d380d30389396e1748d969cb304e451d4e27893e1144713475d8eea1d7272bcd871cab0da4729c7b31ca31ed43b84e4589c63912727c7ab1c9b1ff43fd4e4b89f217243564e498d0a391e27f866b06aa1ada722c13b1c55390e27f866b06be1ada720c4a30a2138fe25584ef0a3538f635b8e3b8ff61ff43b483689c7313947008e290fe211dc3f987ad0a2138de0d186870a02058c174835906761d843f9871d036d38d633583551c5138862818e209c671fcc3f847f58a020d3c0d181b68f331fd43cc84649c6313c428d4e2f8d3a36b46c347998fd21e62712c3571c4938b62758e2b88a2126c2328db11b0d38a627f86851c021adc3f887f30ffd389e23281790f2f1e5c3f987089c4b13fc27584510c7606647128afd0cb22bc409f81ad0e261c543f987e90e3a1e640db847908c9389627f86851c021fc43f9871d0ffe388e0db84810d6d387e70f8afd0cb20d02710c4b11c19387e34c83469c3b11943cc87e90e2a06b270dc56f0d8136b66d687f09c3319c428385930a7a1a542ef86c09c2f114c32d85b10a793856272863b06a60da428087690ed61ff43f9871b0fe23624264869c9c27193432a853c9c231ed43914e0f8fe61c4a706c4f30a35382e1a98d911c130da4703c71b1c0b1ff43b44e038a0e19c43614e018d0a1a726ffc1991b2237f60d68dfb8e361ff43884dbf8a0636fa6fcc1a7038d07d601c81f48e6313d41c1846c8afb01ec39887eb0db915ee2be857b092d01ae0f6857d00d537de08180c69beb16bc052827d04ad37ce2d58df1813e09426f7c4ef08dd0e061b883809bdb0fd4393477f8f521dfa6f5cdd90e4d170e2d485c2872b0e540124de9813a02e21bfc37108be0dfa6c0c1f11b01379e04d80e901613796025846902a9378e30985a480d701ac10747c58fce1f12374c7ed0dd137863a086d11b791b2e36580068d9b1b340034ddf8aba174a6eec7e70f9d1f961b8854d08be0e023f1c1eb00920c6c10347d9895211ba387c17b0db71b6c38746d789b60fc2358c6d70fc91aa635484d10d611df63be87d90fc537066e087cc8da71df436987e30c8d0a2e0f58045051607fa6edc6e91b831fb43a447d383d6370236cc6d90fa537663f587308e6b07ac026856304091b4636887348e8f1cc43f587469baf1ccc39fc7ed0e7d37561fa86e68e7b0dd40268563071d1c0e25584708daf1b5c38143f58fd61cf21f7c3f5099e0fba6e9c3db07e1374605c8dcf8fa21bb63d486ec9b9b1bac6e5c7e70ef537260f5804d0ac6080a6e3c7cf0e571f9c39540358a9600d40fc47bd8da21ef42934dc58b82370e39e87eb0f95370617782f1001a14b41034dbf89de129c28c4dbd83ce015c1064dbb8ffa1c6a6dcc0530ace08323c3c7df0f0d304610d8213182136de28184b10a3536d6281842b07ae10226d9c50508190eee0528273018d0ebe1dd83af092d16ce2d885f4879f069c01243c9879e121c1e445b18b6616c42704db18f5a16463f987968b1f164428e858e9b5f1c4c6d6c7f30f5936ae656823719a936a661e82371885369e339866f0d2214f26d2c361174911ee240847b0d6d368e282839307ae10a4204440d872610326d0c503087613c428b4d9f87ae0faa6cec71b0ffa1c1a6cdc6b71b331c8c3da88049b2f067c19d4d958aca16ac2ee4d9382da06940e64d918a0206646c44d8f869a3636174832a9b170ba41814d8986a636126c3c4fb0936138c2884d8582c606da6c1c4fb084a128c28a4d8182560bca6bfc1e303e9) (q (ReplayFast.packedGroup 6 0x3d44797835109fe067c55687231b120b1457e4723955a0d4434584ff06c619ac6c481630e3a1c7c39187f30fd21ed43b0875b100a0cf419686bd049a08242ea82c09ea318cc4528f2306a23cdc45788b11ea625e416683650ed21ff43af8333010a2c92791cf2f16612296452834d09ce13ec7a888a716862acc2508f7712fe0b6c7ba8f231ea93dd625084e709f617b45a584131eab3c6c2874f519eea139c2508f51117622e47aa8f7789f60b347218ea69eeb2d0c453c68b1ea211dc71e48a589ce13ec59b8b2d094214443d987b50ee2229c452836906de0d5c1668aab1ea625c27b9cf2d06c93dc63db8e190e331dd438c4f6f93e22d0c5a98f6d80ee3dae27581391ed305f47338e18888f13cc2234d9d894a01dc0ae817b1b3a1fd27b3c4f31e693d9638d87fd059a2bea7b1c44b05b618ac314859b0b8a14f27b0c169039e02240ca4f5f83323612206c5ed08193d763468f569e7b1a3479e4f5b86220d023fdc7fd09fe1fec35b4f598a06383279ec5070bd63cf27abc5071ced3d564bf8f53888a020a7a8c4e71e9f13ec34585111d421eaa7a6c4b11e5d3d2e3468f498a0e19c473b4f478d563d1619983409e871eac3fe87fb1e7f1a2c27f835b1e7d388e7118f4188f211dc6cd4f3f8cd61ada042c68b06b6396a041c1cf02d2142416d80d9023e07140418085034a0f3a237c4ad08dd3cf61b086c49e7714242698361038d1036284840c9e73030c012440d81c61032231c45108c53cde28484f30966074428d4ef79dee1c2a79ac5030a36145c226c44d03ad3cce09c8e269e630d4c57b4f2f89e6140c7594af795ee2bea76dc5011db53cb6707876a9e570e441d64f2989563a92793c2cf06d93c9609f81ac9c3b04fc70e4f238822172431446d5800e1ea436a4f2183ba33ea74ec5011d3911be331846e9e3f0d5c1b44f1d8112112c08f4f1b95ee1eaa6c2c50106be361278cc7ad0fe61c4c0d74ef78fd23bda37fc7750dfd1e363fe878c9e2f0b3c166897a82fb05f423c81749e2b1a047418de29e270cb43ab87689e23132425e81ac9e1f04c409f8ea516993c360bc8f0b9d261db2752c4531d493c2623c8477065911ae229846a8e63114c3984f078fbe1f72782c4f91e0717243534f018ce6164c3404eff8b32171c3124efd892e1a042cf83989df7058474b4ef989f21a9a77bc76d06dd1f6622984f70cc61f6277ac63b0cb2195c5958b53026e389a779c4530cae13dc2354ea58cae3a9275fc49f1d7d11be22984f708dd3bc67218e409ddf171c29e4eed8f661ed43b8836e9dd70b341b74e8b8a023a2a774c45308dd3b9e1a7815d1c013b96719876a9dc7399c0bc4ee18d163b7e1ae8d9b89fe366a71ec4ff1c7905160a5814500493b760cf8eae8ca7194c29e4ebd89f613943428ebc8fef1c5c3da87f69b37366c0db4edb95fa06da76cce0506d53b5e09881ac9dab021404180249da70cac19d8ed18eb23b3e3f987608eaf1ff43ab4ecd8bde3b2a3cfc7fd0f3e120a765c6750cee14f2764c3531c13382451d4e439ca60db2257c4c91c85111e2818447095e145a3b9c7750ee51e3e3ef878e9d8f172422283f09d8b01cc0bd4ec38cc613dc3554ec185a20dba75fc13902f12bce280835f15e53af635b8e4f0a213aee1a6836888df0524237450d8942107c2864eb981b6368a75bc5750b493ad62788eb38882145a758c5991d5614f2757c13703593ab628184b11c613aae2e286910d4d3aa62ab820095e71a145798d849d4f1284210850e9d4b13dc2374ea381ba368a750c7fd0ff6391a720c4e71c813a7e06c81e09ce71da43b887fd0f6a1c6c3d98e73036d37be2298dee9d3b39040ae87b7036e1c963ba87249d3713c422185189d331fa43ad4e9789ce128c72081791d2b1ebc749c7e90e152bfe339866f0a792bce6cc8e428c6718cc57f8e8f15e53a463428e889d1f1a2c7444e8d8ed21dc43fe87b50e361ecc0db84bf0a213a2e70481b69d130d5471d8e469c0b38143fd489d86aa13fc273889c9cbb397438d4e87894613ec0d18e25036d3a1634a86930a793a0e22b86930c711c0e229870295ef1ff438d8d9095eb114c27a846e95e3114c237446b870611aa54fc34d06d528ee0b187f493b3139427d87690f561fbc1b585130c121a7a44dc45308d519463da87b28c6728ec3198e0b153d18ce51d865115ea276419981cf15e218cc57b813f15e2226c579834105d231cc66f8af982560bba57aca3b15ea18cc57b489d894639542884633913a226c319867115f21a041b084530a0e1b0c36384d10d2a1a4c2b7846b0aaa14f257ac49f02722bd473fc7130fe61c2473ac16102f12bd62758af49c33067c0d64af9897212ac25889d915ee386457c4e679c1e1c226fec19902ba37f40db4e259b3a05e270cc4e31b0e1eb43f9871315ea28ea70ac15d0fe92bd609c81ad033e2bca4b1c34b06d519463288a9f0ce2258c04bc50706c217ac3634095812a002404b496385ca19c44b18651153e2bd46a28e150d1a0d1a70ac50706c21b0a57ac50715ea0d8436346518ca227640ae8af3069e380670487f49bc7166470c4afd8e361ff457dc76906d51e6e2b785511bc519464b186710a0e194457e868d0d861b041a581630f361c6c3fe876906ca2bd616885eb15f51e6e3fa8af28ca3258c3288afb05ca0b4434c83330686) (ReplayFast.packedGroup 6 0x1fb43d046cd8fda1b323bcc7ed0ef11ca63f687288ecf1fb43e646fd8fbe1bf2367c7e90d9d1cee3f4873a8ea71fa43a947518fe61d42265c7fd09951d7e3fe875e87ab1d9c1ea47a98ece1f6a3d3c7670f911e063b387808f2b1ea43ca46f58f521bd2371c7a90dc5149e3f585268d971fac36547a58fd61f52378c7eb0de1149e3dc85268f471efc29347a18f76149a265c7a70995120e3d184828f171e9424146cf8f42120a1eac78b07a9001e367800696bb1a2c0d18ede8a1b13ec28641b78a0206da287c4fb0a1d11ae25484f508d52d660b481c68d7713fc35d4b558a02362233bc5070ced2d362818e9a967b12dc7b0440d8862103259bc5091bf12be60f88af89667141c70647e5806e1f92596c1e71be5081e0f58206840b07ac102438f86ea0e3a31cc4570c7104be22c812e840307ac100420383d6080a0ffc1eb03fd083e0f6820e8a37140c28d45198a06146228bc5030a2d11ce229847288db114c236447188a611c2204c50508110e661bb839884af07bc12b440b8a0a102a203c505080d103e282840e8d93141c36446c18a0e1b02362c5070d890bd60f882f485e707c417942ef83e20bba178c1f105e1072e28481ca838b14240e241c78a12071a0e4c50903911b0e28386c28d8f141c3634b278d1a380a33ac6751d052abe0f78df4955b14246c941cd8a1207324f8c1b5098e0ff2219c39308660f324f6c3d707e1279e25a897f8b3e1a024bdc03b011919de33b8e1a91773b3c38e40d38a12034a2e2c6430b8922e625a8da0916b04e4459c4fb1df522c62e0877b9bba1dea457c4ed1c3112163218484914b066457945c588a213b42e247f18a0638c23eec5031d691e660cc81ac8e37155c2d2470b8d0a13b434e45c58d3a04fc3cc451189f63902242c4ed1c39112627d8510888f1fcc3f8869c82eb18cc242871b02ea12ac25884b50b8905d60ba84470d1a380c33885070d8217541a5871b090a18cc22482cf06ca1dbc3ef87dd0e1613cc28b84111cfa1832389c44303ad183634086a70b0216e4306470b8c66111c242868d1c060d2c0ba871b08920b3c283870b06ca1dac3f9871313d61d845a6865709ee3a94355878586220cda385c9e716622294279851706ca1db43f4870b0f0911265aa844916651ece280815d036d1d8627581391c311c6e24284470d1a05d43198e0306961d8424c84ab096a1c6c27384fb0f660b3c1b28e530a211ece4f68b4f1eda2cfa3b0c68d1c060d2c27384fb0e361d841b2876b0ee21fcc3da87130f6638640988ea51c82361c4f447618d1a380c1a582cf13da0d84557815d1d0e04c409c8ea5169d1c6e27d8b3313ce0b3c77844858972111c346850702ea18cc3388e031e8a1b0415484850e360b3c6688f4517c20ccc0c78185183e125c0358d29043a08546a18d0f0eb307ac754471b8d1a141c33886c11e8a2d5445a88b309e63d1c72f86ac890b111c3468e030a0e19c436082a90c663d1424282cf1a8912160ba84470d1a12145a784e70d1a380c1b08aaf1bfe04fc1998b26890b195c27b8f46888f18cc242871b095612c425a84470b891c6e242863302ea22bc3b08e8f16ba27c45ac82cf153e3d643b4876d0ffa1fa438d870b1b222acc0e9897f00e23dac3ac817c889313cc28185171eb227b42248f1712f60d94038876d1ed61fa45a7870b1d4a04c40be444983a611245578d9d167d22be3b08b3313ce2cc4167850309e6145c1b7876d0fd21c2c452878582fa01c403b897108922cb23b0c78509f6229c5ae876113e11e1627d8b3313ce1d861678eed1c811d6e0988af0890b12e40ba84850eb6067c319876116ba2d641678f37156614041a78e1e8ec305d42428e8f0eb718cc5998b3716620b3c2818e0d1e6e075455582e506ae0d8c6a7448589721212244c6910d1e14f2242c4e702ea18cc2428489114e2d74167836f0ed61dc43f987b50e261ecc70c8d870eb304c4556448996660b3c1b787710f6a1ecc6c38ef3165d121627384fb02ea18cc24488a716ba12145a1448989ce13ec5998b2d090b0b3c776850c82eb18cc0ba8485091212e425584b1096a1714223868d1ced1c8e3f487848b8b2cf45988b4d1eda27aa223c4fb088e279c5968b2f00ee04e47208e9502f9111e4538f6e82eb3d2c3198723088e1d643ad8b5913d62cc41a88447116222bc0b085c512f20b3403883651ed61db45a687e91d4a1c2c09881748b8b167c22582db0c5a18ac2e385c50bce14f4709866f0d011d6e273875b114e27c4251834d117222ec2cf81611dea3c04340866f0ec225fc1668071113b0d94785817a8ec3112c16d8f630c5a1784777475b966e22744f347598e46111c31983330eb63c8c5ac8b2506a23c3c335808505d21d843af87f30ffa1dac3ac874f06ca0ca4590c21306011d6e19983410eb6139c4538b2b16420d346ff8e1915661c5c72888b911763d4c1b282cd12fd2c86098813f155b3a945a9475b964233d40c58ea5192a04fc59747238c661c8c5568f2f0eb618cc7a88f6709e614247594f5186a22cf44f580771ed62d34752813102fa1c2c3f4876d06d13cbe39186331e462ab655684e7114e2d0c4f88f6f00ee3a940988f68914f0d444534aad89f6279c59680771c821ebc3f4870b02fa229609881391d4a2cba391c633114a1c8c3adcf2f16b11c8e31988a51e46))) (q (ReplayFast.packedGroup 6 0x942194c4b30a350c9e1948481064d3fe6019837d1b9a02ca7fbc02b1afd371e2a58ff51b8e17027f9c09d1fe53fd60188d7e9fe716ac1698faf04a13fc602b85670e8f0b4c3a3820c9fdf147429085c09fdb02741284feb896607545a64ea58722104c1fe4cbb80be060465d45e5895613dc75243978bca0e5c2034041877a1554020838e8ab315442ac86809a5f1284209850e9a0f128428a4ce389ce305672a8448981f128420f87fa8abf09ec0aa401d801e0074063455b8ab6157c3544c0d981e088410d82251819303e6078223042e3052613cc271a89303e6838c0e984f347c1338c56982f309c1118217182d309e6978215184d32ee01e8092994f329c65d821719c53fa60048015029d3f9e2ae82029b63126c6d84339867234e27f2c6ff0f6d1d5624d87549fc710ac28b4fe18ac2080264fc2fb193d3f7e19c8cce9a0f08746834edd847207fa598c16109463b720aac55d0401010e02181548cc33eec6bf41b1966202bc4c941ab835612fc0d845c789ee171c33086a69fbb12ec2874fdb809211ca367c049009a11b2280c7210f1e1c7c28080cb07221b3c26083fc9fb313141fd4fd791363f5c578412b95e2226c0958fd7809605327bcc35f1ef23d7a398c44f095312a43984ecb8086011c23643cf9f9a072c0e4816f079d035e76586c681ab035406b80249fab3a14766c6c31d9a1b127e9c4a308913f4629682f09ef7058c0cc835f1ef606da7e7c66b1d793f360d2816d038d1f3632187cc9f973d8c1be4df3834a37ca7e4c58b00f61b8c3e34ee382c23e9a76ec13709ce3b8c76e4fc7826e32527e2c4db0d893f0e2ec86ba9c2f05bc70b4e258272127c0cc8e249f83021476787ff1e7d3efe06c81ca9e6713ac0b08f329f7b1a1c34f4e278276389a770c66b1dc13eee39586ea9f7315841034fb785d23382712c15d1c4a1eca727c4bd08910efe35d8e4f0a1d0ec61df83b1092d15ce2b98571092d3ed62fa82c29f67079c12d81f49f633ec467947fb8ff6143a713c4e91c4d3ec666f82fb19511d763ae88069da30584174835b0cd60214768832a9f5f1cfc3a44fad833e13b40d74fab884a144a3ccc4e70f313ea61a981630fbe0da27d3c1370fcd3e9636c85c09f47067c0d740978ce2025a72ec3f504a105e609b81789b3f17246cf47fb8ff61eaa3cec7170ec51d5672e8f7e82af13e42e483ea82a3055c0068150860711943ce875506053e8609c87e69f3f038c6d143c5896a167c1e24e2782c2190c7134f8f89d63e3c6c34f9d888a046a7cdcdf11c661c727ccc63b088d3e5e071840e9f2b1d141284f938d0a171275ac0e31d693e4629387769bbf16bc6ef4f8f8f5a383c3cc4f8d89621f727c5c42d0c513e266c38f87895e1eaa4bdc06112f53e161bc84e09f0717ac3634f8180ea03f27bfc4e30a1d3df62f484069ef739746c34f799b321aea7bbc6431cd93dd62b78e849edf3cfc5264e2383460d743458e229edb01141034f6b8f461dfc1be4f699b9a0df2758c0cb1d620ffa7b3c2030aea00241074f638f021cba392c6c10d8617541a5872508013d860cc81b69eb30e6424b47f189661fc25aec13f19291e460b18b5c8e4b1e4439281b89d671b3c40041b59d6606d27aac18b15e11d9619d87650ff13d466d784489e8f19442244f458146031a1c9c393080d3cbe19a81749e4712243534f178f5a37f67078e331bf93c3e32885129df71724222862c9deb13741f840e18abe0e3a06fc0df01c2009270ec42d07ae3872779c3350c65367e2168d9e9de31a34777c6710d813b7e3358e0c8d6b176435a459d8b3a14f275ac3d7081d3ace23f83fc9d63131c0da4eaf8baa1b22754c5f10bde384a753c491081d1e5e3cb84649d4b195c44d4e9b88fe05ea74bc0a907e5397e72f8ebe9d1b01740474e87900205843674e838f1e1c8273bc043018d361626486b6895f36ec72684af1b091d9e2d385410b1617043b387c29ce700f40474e5f8db6201a3adc63b0eb5394678084890d5539060b0817a87b70f6c1f64e3187220ff2715c4f31c5538be2588b4c9c5712c428b4e1f81ba047a70ec5ed0815022e04584b50b4610ca70dc4630b221eb42874e1782da0092706c6850d6d380e26e840e9bfb3c4434e4df986c22c9a6fac4c707f936c62878db108c937ce0b6812e9be313b473647978f2e05da6eec5e91b731a343604da19d263afa6cec4f10a2d364e39686ed017536261c983c493e312ac4f84d4382622bd2694c03d008211b2687c063092d30461c5889a97c304c423849f189de145a3fec5b90d3d1ad633586b48fe7164c758464f8c9e385a3f6c4fd13e11fae2758e1c8fd3139471747e789f63a5a3efc4fb1d191f6e2808dfc8fab13ec73947cd89c638aa3e4c4ed1d5d1efe1638f168f7713ec75341f58a9e07d23dcc1e51be11ed610c8c108eeb08746dc403583c600d20dcc5010371145627d8514841b0794106425183ce0942127c1e7049d094e0f3825286fb0dc41be41f983c607e21fec4fd07f91196228846488c31144230451389f6144a35bc4ff0d6d06f628081bc836b14040da41bb8a0206ea35cc4ff0d711ad627f86b48d7b13fc35e440189fa10021fdc4fd07f50ffe27e83fe83ef078c0fb41f383c607ca3b2c7750ec91d563ba87548e2f1ed438b40078fce001a380c7e70e011b863f386e08f43) (q (ReplayFast.packedGroup 6 0x11d620d847b1ffd06e6065841b21e6145425f84bb08ea06e474190748e43032c20d90f30a260d2c3d586c91b761e342ea872080eb01d4795447b883627720ddc1b90376132423d4d078842341a7d4c4a11f5143ce20d851313ba1eaa3f6c5cd087a0fc21fec41b019612843dd83910f560ff43c687ec8c1f10643074447888e1daa727c5d521c51f7e1ab87690ee21f7c72686511c9e11ea1c5cfb90716081a878c37906ea0fca877c45908ae0bca58dc5f321c5191658d864488fb1aec23e8fd8a1db168419b50eb89463ea27e9c07102f51ece3288e111fa612fc3d94d9b8cd6366a874c4ab15e937d6787880493bb1e346dd80cb037606e423f8df48b37109472985148b2b166c2ca853c85bb27a416e89dc9f0b11547c250e7884a1452872c3f307de0f5c22750e381ba10bc205c3d7081511862718460a1c31a1c86fc5bf0d3d437616482cd0c6506d620d80cb0f1a36ec26484c5036941561c6846c9d630f5c82a492f883224ba390c7211d61436e1be90d98ef21f0a758c41b1d613f76758872188fe10021c9c3d708520e4a07ec07301f90ff63908dbb0f1e1eac7ee83fca1af032c0da4ec789f23b1a86ac68d1c95119609c8464a1a702a40d542dd8ba2031419f82dc8f17003c010814c89870e44261878aa1a338f485cd0b906d1433e1368cd8a19b1f541b550cb883e1452864c563071d431e15b8626a18b1ea439c50c382623862860cf470ee142fe1a7835714f1418627c80c50ba2418285ec04903fd42ee6058cb5042a32fa0a3c16306a606ea027c4b7028e013a76bced715e142e63b58e0f1e2142de3ea83689e373c6c6c350b59caa1452859c63b094d42c610c9012a15f29ac09d8a90a15b1a3478250ab89a21b0a14bc5cd05c20a5a854c7871e550196032820e85bb07ec16e8296a14f13447ab4e9d89ca3a7245dc8bb06793cb61b58f2d035d429625d81aea1470d4c82fc1631db52c6e29387e088e7417c58d82c716b50e2e1c58472a0c30f5c21783f092d70b441b547bf8f7e418482f896a9d970b241b546cf815e06ba1c4c2cb06dd013e1c48d291d961b3c02750a189d239b284fc68720c61a7284ec2d115fb032c57e45198856146284dc7350525426627284488c1f0b2c3075097868a33d284ac2cf06dd319e1668b0c98a3314461180e718cd419e5e5846f17090d9e8338366a1270d8c848cd5b19320be4691508f8da21baa5aacdbb16a937be126833c894f129c6f7439586ee0e52846c6e90dbd25b64b68b1aa1171db41b64dbf886e36fa844c25b1a3d15f63ba80530af9421e163836e8ecb1d9473650858af6083a299c1ed0a651a5e29c853506f21a5a841c239202d420630a86c0a0ff01cc605507d862a41ee0248204a0f316bc12b507786b20d7c5d5507581960ff2839c05d0119405e2b08281202d41c63438685175d0a562dc8294a0df1cd41e4506d8ac20812835c68d0d5936ce2b18f6c9b5b36b47364431819210c46d95055886241523fdc6850ff525b616782d112d941a630890679e0e1dba832c355069a2b32831cee506d524ae16782d1125541863df82c90c65417e16782cb0c6541761ab8e8b099238f27dac1a3069e3b6a29bc34f15f914ce29981ef0a6e3ed2060c37708aa125a05ec0bd0182009270fc2db0872387a82dc155040215843535059986235cc1118d22a0af017401d809090bb1ffc767833a8103217442f802480ff01fc0008080a0ab17b41c95053912622540124db38bda36ca828c2cb06cd413e21b8519090e122c20484dd0389371e1368dc69fe3086c7f8417982c205e23f4c6430fd140b608a902c9b6309747f643d589c636c21b9c37307a9412e283904a92f708c44bd4fe389e23f8a76ec03f1db907d60f181f49c37126c2718e1a8d43129c3504fd98bb23f6435c4f8f827e3e3a57ecafd03714136209839107f5121624284c90b89412e22a8377097219c424b50498cb21aa2823c4a3093e242a822c4a709de226a685c43f1a551a5e34b84e098431a2c34288ea983708e41014c0d89be1ab23dacc0d18421ed4685821f18350d761ae90438d6e12040db5041888a055a81fc42d02ad3df6208815786ea0de40ab4d2b86ea0ddc04484b7078d344621c837906ee3df2610cc0d1842344410a8d2a878b0dd41bb83c4a07b08ec819503b895611b23aac755036d40e609f84eb1bfd40de2188d888d4313bc236459d8b2e167234dc69b097a1a82307c5bf0c1d179e25e84c91d3917862f385e10a7916de2db853c8e8f015c3a3477583ca1dd24bdc10912f540d608580c69fcf01147f350338aae405e022820297bf405c5ef47018e021d02818c557048200fc1015025846a4092817c6e30e593fce12e8ff2a05b091c31082e4a057187c17250298af2083a813c3c1012140766ea8b2ca02f0ccc80e42c380c201741615015a02e4052812c57500c2083a811c5a904a140862d385c0a03f0fe46ca501d8a0614240ed501b81ce014403c4d999b321af23c8c66b0f2140666f59006a02f0d542838509069a0d4c566501597da141c2848362a027014c8015011813e0942807c5ab04a14036300900b8aca162a804c0f905a5401e02b9002a00b015c10650038ad20832800c0570ace08327ffc7ab1eff126c7bf46af8cb21aba78ccf190a253af6335849b1d793ff6106858b1ff71e9c39c4ded9bda) (ReplayFast.packedGroup 6 0x31166778c44a1df159c8774c1b807e306a8a3c4910d01451618b823702a9450e7fd858ca14b37643ba49a18ace2682677ccef04ca33122c7d0d90b1d3ee618e8fb89b87370c13582651981370e665825d19b131066218c4d04be31026c4c2cd06d91bee2a58dc30b8503ee0658199015e0b2407d86f90df6362470790a4a2830da43b68e931ce911fe3b687231d2611fc1e34f1989ce067c0578f189ec73d8c0fa4fdb809a3f6a89fc3531c491f6e2758139069e1f6a1aec35706ba2bea0dec1630cd60d7c0de4f158ce23c52231c13908c544f60988fe8a277167419b446589d611927e2cf0b02f93a9e7e28ea6a27302ac365877707013fa632f90e89867023c61943ed89e210ac1f64e739fd239ca854c581215144de32b9080a26b36ec7b046b78e22383c72687ad0d6e11dc224513183aa3882880c65f1dd1050e0b481cf01a6050c76a4fe59fca144a40fc16903a2207a703c3651c0e3852845ce9321153a760d18e9c879b12d41e643218ac20c82855c671215636da762c5432201123e2b485ab1d8912366ec83f51b7a14843dc43b5891e121c249848d0ae6091c1da85a4848b09142d250ef841a3fec2c450df86c2038c36484db09be103c24981cca103069c0c584a6a0df43bc6c0863709c13d1e72a85109e7711ac2274f259e620d541b687691c9a3cfc5554ded8262129a6a5cab11e6229626a4c5a9133602746f64d478062343e2d4809d017214066ea8250837b14040de4797957e0ba456447878c861d922b8cd471a9617e46a443b39b9a02e20b5c16b1a1d018e1d98063073113f61c884fd094a114409c84eb0f2e05dc31d87070e1a1e7c3c386671e561604340438f8ae215cc1d784ab071d3c4e08681030389149e30d85269dbf08ec3ac47b58896167c83787b49ccb13ac7924d9789ce37fa4d0d0d90b19267e0c88185092d267613f8edc9337152c1368ff48ceb13cc33a451989e214624c8c4ed21bd2176174885d1e7d26163438d9692d3172c8244959a1820daa4a4c4771e8d24c61a8836885cf0b9c4ac8ec9132119d633a8e2a903f3cec194481d8856102a173c2e71321206e09b88198cd60d5486842e785ce3a3c4d042e7932237e4173899e8ceb1a3433890811cca1a9a293cde30d263bba173c34d05ce268476f90fb100d0b9e6dc899b129213b40cf867109620d34343881f1032207440d8ecf1c66396c6f8833d06761a7c4c2863b0b520b9c17685470d0219d432383330662378c3f0893112d2267429381611e4e082c3368f12933744c44cd8984a267139425190c11d7544c689789489337266c75d87710ca242642518333126144be1a686871d53396c7678db98ed63aea3b2c68705d21d926c2c6711d5236e23efc7690fbe1f5472684771b0938167028f3ea257098c69c4f419e820d743d550b5894642d236acb2d0daa1d0a80cc4a302f13a7e0e38e9f03993dae1b88f6a9bc337843dc45b78ce21b1a26bc45508ae135c26c85b68c97153432550118aaa0e3a6aac5a920211df61d0837c8c97117c1bf877d0c951b4e22f86d306fd109e2fd83f9084d34762e683ee80d301ac1078069092d00d617f803483ef40640fb4d1584c644aa009c01300160242649c27b206131e66498c791a3a0bf468a4c939aaa322c17d8c929aab0bfc17c8d54a25b004c005808ca257152c0fc872707ea16a43dc51298bfa4082893c5fb20410eee084803b077544960c983c3012940be09281409fbf00b4817807a84ab002c12a82029da71ce43a28ec5841a0014128443789be07321edc1d506510f1e2528ec4872b068c34582e91da5050e08281a50389036e21b80da809f022425b84f5070612a421f804f078e050c1ca80bf07b51ac667d8fdf19c9170e13185c28c93049422f863102821ac43244d2d842a087c696512398ee0be467251219a3e325417c8d56a23f30ac1d28d649af718043038d7a825b0bbc57c812d032940be81781f4a23b1cd4102855707953f967f280faa237353c69a821b0432084c6b98c311a46446601f907b8aae0812329c63505e1047e0b480d3038a047c0d28ed48b8f13dc2e386530d4d0c86190907aa22f014401480e700f544562a08567074e18142c551138a86440c3ba51118ef21cca887c18f0119443612d8cc4a217106c879447f88f211fc1d64ee9895a3ba22dac5b504ad2ece20d8bb2a16713b47078e33115e39b409890b2a21317a47784665a0761992883c31720d9435e1108ff4865b19ac196504f85b217843125049867e41226c4c78d1b76435a267c4291b11108627b868d0d4d03f621080fc817b036416b81cd02362ab40b780bc81b7036c82781d3099e134c2048493038944162f690e2a2071ccc3bc837ca2030e941be50ff86aa3b6472450fd83323b6a87dc7731d7543e61688eed1f5538a623b8e2883770d5c0dd50f78d1a17cc7774f959cca42b27a0c1a30d163d0428a437386e63e520ddce4d1b7606ea87ac43d0b3e17243114f81859a3e02879c4e50a253f760658dbb0f1a27741a586c70baa3f720dcc41b13ba1eac0dc507589ca4382608c65b09563042832c35320c9413e0e9904e88c3126c23050578202415a77ecf011df9140620b85008f2f127c3cb4bb3884a10845d94ea79d4e1b1a6d6c4e51b5a42627ffc65708d50d760d18e4d1b761a2c1ae4e8388220fc26cdc1631b35)))) (q (q (ReplayFast.packedGroup 6 0x11362588fe286ff113480943499d5a0744183c9ef069205cc1988307189e3a4c3b68ebb16690c1e1bf8d4b060e11ca1a4c34915623b9c59a4349869233d42588c4f03a63a4c4be876d1d821f745ad4c4f989e05f475681d312fa01cc45c8b40989f04c409b813916522d44625c65f094d11f6726878d0bb2107423e4c4996523e9c52c4c4582d203640e24c419db21ae2226cdeb1fed090e2268242987f032c0de437f86fe29623ccc9f1208a15541db84410b4906de0cc87991bf606da61bc0c32021302627c8d9e863b0c747f04c038eae363a600c45b0272090a5ffc16117fb1d847338ebe97df0064011817101812f760b08bdba1160f1a5b5c6710b6e3dd43614b238c9e1a02581c03d02a5173e45c84f31c563bc43468b030cfa186433b86a70b9e1692581c4b10ce239f4340499da06e2d22121c243149525ee25186f782c23f4a310c5e50cae13dc2ad8e508b67384451d4587803e008c0d48f84810b02140cf87630e2e3992226c13702722c8a1cac34d1cd50e2e335816306a60e521bfc9ef156244fc5a84307834e11344f8428b86ca394c7bf4243827604dc52942079d2a39d20c9c5510c26174a0c3c30705e1044602b8dbd019a1bd439b410389c21a342d94027804e081c132825f199e09640818ca919d2334411b8dc88207040c0888c491b523722088c30f1eda0a2c2b18daa82070dfc6528c3d195a040c1ef8cae8207040c0238bdd17b604445fe824300be061c650806112f6064c842418784862fcc02386050a8216a41c587c10b0e0e6c0c345878ace161a1c5cc5f013e0fd43d282530716407c659438b85520d3465541118c0a15041d3811118be0e2c1518ca10b1a0aac659458d8aca162c85287c087170874620411180da032404f805101de0e2a081c54101ca0424081811117fa317c657809f00a218141c5c58d19660fe46ca838b019d16365fe8c5f074e16341528ca08b1b159c10e858b1ff636f21bfc37f1969148e2fd856907f2033c2ee838b8f521bda1bfc30f06fe33546d98c42804f081c132825f199e096467a8027196a0c3c1bf8c4322a6335a1bfc30f046e3b7c1458c4a8637188408882e483031e942ee416b8cf605aa013ccf5040e099412f8ccf04b2009c1cd83a5073e0604187831b051607fc01f8bee863708dc11e8c028303329461e8bfd0302090c01d8186830304240888c08804f33d4103826504be333c12c858d004e3294621804505163ee417b831b19b6148c63840278b1a33d4013818105e70c3c1454181840e33d42c680270a9209942dc8259030233bc0ff899d0402313c004804917de14a461b837f0eee37643ba820f187d060617b831b063a30dc2918c4e804f333c2c6820704ca30f41798ca117ba2f6c2a482a519660e2c1be8027005a00dc5fe8c6d021201844bd8091030212dc842438b8aca17e43bf838a85e7333c17986d317f90bce5818567199e081c1328c3d0b1a160467a85490b520964084803b17e6317c063912d05e6063463642f380ae027c104837103ce3dac1be862f0eee37643658dbd02460494653830705e52c0e667820704ca30f42c68259004e00b401b8bfd18da0424063818d225916362a4820704ca333c12c82110b1a009c0168b6b17fe159c5818c3d17fa04247a28c0118bd2c0e5b58bff0ace08442a4826504be08e46008b0296d708442a4826504be3294601822d16d632e42b38c01a28636f22c6c20704be333c2c68567180232941158cb8980308dc667858d0ace15946004c41854632822c6c54921b608442a4858c980332841528cb297ff30045ff822917f93006118823919412fce01d81091e892dae12c8ca51886318c01f9150960709645fe8c0317de2fcc0228df68da70e9401691128a4700dc2a4837f0c961b4c3bf85bf0a460e2e3e38586840f33141038cc70a920e2c6678ca30b7209641878cef160608f411b823f180233046648c45229d2c0e666830f03fe0804004800d009200fc294852d0aae31bc6008cc908be330c581821d041e32da581c46b16050dfe01b837e840f333c651804d04b2158c62082068717333c651838b046e2daa622c7c30ef20f9a5b5c38b199e328c2dc825916d6332476f903322952dae6678ca304b22dac02481ff063633125b5cc611802333c65182591b92331c1d285b918de370c622914d001a0c3c7f08201199a14b422f8b6b19870bf41798cc296d72dac27a8fda9b8701140ff8c41861e33121c5cccf194616e412c8dc318820114662914d04b2333c6518cc1198a3184600821107161f8c2ab85631992331c1d286070b1f163c1f3c02d1d890e2e12c8ccf194616e46e18c41008a33146308c0118de452466390c907ce0c3c1c5514984b2333c65185b91b8631040228cc1198a3ee4666854722921dfc3e3914ea2a7155c7b6514f842208ac11f8cb71992159c1d286070b15452612c8ccf194616e46e18c41008a33147dc87e5199931866678ca30b72096401f9031199215048a48dc3198231043038cc5229e08441168cb70ace16243e08dd9200a31848a8c1011e89453e12c803f229b0c3c0ff5149999e328c12c803f0b723b7411c914922970c3c62251498212061e00980c680bf017c0c3808c9ffb085c2b380571ff93ade1198eb69bef028c6fb4ccf84c6333a677c2591fc215847b68cef046e370a677c2371881) (q (ReplayFast.packedGroup 6 0x3a44899891c8fc305cc41a8e8912251c0e3438bff1d1221ba0e0c1730ce20704773884b0fc2225438187ad0a2222344ce883502b22ff4444470386ea383c7198761115e37c438188888fc3212c283817306ea0044011868d0bca161c444814f09e604e40ed8c768f9324642f2890a8e2f0dd40088023003e006404085e510d51c0e098863b0e051c2e0d18e6288db194438b87611b0e218a0e0c46d02c22ff40e0885b08da05845fe8df910d5117e4b4884e838311b4338899d02b222140e08bfd10d50706338899d08da0dd41a6849f1d761dac3b68e331d26428473a845f19fa07046b8446d88da19c4385899d10be067c1a68ebb0ed21dac3af8e0f1c662214488868709da26147d687c91be20cf434f82ed013a09942d485470c8f191c72e87e0910b2c9c0e08e208e1711b44859047110a2444593870b10bd2216899890a90b744cc431446d8ce212ac28380c106ea17940b98011004622140a6834510b611b2442c4ab0ce2197c198889b08e21e1442dc4d119ea0704361483586ea004401186a1208a110632f814c860b0dd41828835110a234442d89731d761dac70784410ec22792442c305106a240c2518885120e22a44f4890491530c1441a890310b614443d68e0f1152234245bc1391ce922a6182883506ea1d8445b47e789561f9a442c90311a20c1441a888522662412442c305106a128c593885b0e170d2c6714441915e23420abc44102ad0c1618289771206074438581a712011c2e442890706aa25dc48181d1096605a42818e21120a03043338e0d0ffe38cc385864314951c2e44289070e16216a442c3050ea305a4825430592ee240c42d8375110a06646c883530e3a383c3a88b29120213bc35090450262052431d88bf1bfe417c0d5830509da02a41338905115217448784b2990b6221481c8a4b866622fa4f4c3551f9d25de4f4888502d2412c4838a4b120225dc6c34a4b86ea1794748890493d3382c42d44ad8cbe12b24f2c905116f179448044ad895a22da4cec503096203024bec241223125de3d58e4d1e7e23424b9c375026204e435089009263136426a8496915b134c606431d84fe0c72291c5a70a4522ae37686f5016a0004066485d89621a02416c511026e3c5a415c26f1835200611e91068fb316a46d846db9cb604fc78846218c420dd42f24675a13211dc70645a18b421892310c4ab0c41165e7e8820485c7296c1aa82e309fa0c1c52a8a4d1e7e20044028e930ca2165c4d984a30686361c73a90cb1496294c09887d9149d165e526816901b207140cb85970666292a2cbc68b10b90b8e1838a5714b6165c22285c9109a213c27c82e30cb23c1426d84df0d1e3b1c3f985cf9e263bea171c2e3109a213c04183368b2f05a44d98597149a0d6e1ad834285c70b8c2d0862c8b2f21344278a4b092a122c27c86591e0a1a0434787f2868719ac1a18f3e89fb0c1c4988243086b074c7104243860e24c445c8e2103a2090c416882b136605d421a89e9066227940a8813f06823252261ced91e7d10d62588e2b09e6165a121ce2103a20584121843502ea24fc52790dd17b6173c1aa8a5a886b0cc42f28f2906ea12c471584f30f16165a121ce211c5607444ce897d02ea10d4198824302a2322221ace211c5607440b0899d12fa13f44bb88ad11562cec16884a5078e2d3c38386db0cea10d47268b53168a13fc33584c31c8d13f60b081391d7e1c24707876109fa25c407981aa89fb0584715841109622ca44b984fd1fc625d2594c1611c560b445948411096213f43ee8fe3168d25f649f897d05a2110452b497d927e293c0398a53184625f404a8331180126760b082c5133a24fc5278bdb06960d545938a5a933b05844ce82e7027213ac75f87091c1e38644b8499d858a38ac20884b10fba3f8c6fc899d167e2d0c52c8b38933b05840398bdb06aa2d4c27e8b4a92fb32247398c228b2f179432b8c1112fa0f742cb8f2292fb179432b8c1107ba1a046d386a692632674498830712fa03940eb816306a62d0416890fd096613cc28b841105a20d4c5a48a5115f612bc87b8a5a96930b441a989dd15f52d0625987dd1c16295a4bec99d126225f47058b359366075449f497d860e24c40b9897d03ad27c622189f0965322e47a68b3e95633c2c1e3499d92620c1c4ce81d71e5e28a252cc2d113df0d5423e8afa933b0c1c4bec4431c5524c671083068ebb0d8c8328cfa8c8b038c70e446588ca118c2a6864488e71a2c62043438eba1f4a183ca5908e627bc1838b57068614423f3c65f08e11cc60a287308fa705846c6447388e60c1c5ab8d8706870d0c3e98b5e8a6f16e474b447396a2296459a830716ae139c3f38b4109520e0c0988f71060e2d5c29b897d09ce1f9c5a084ad0a263eac20d847316b51f9e29b897d060e2d5c68387e71de522de0a484708fcf14dc4be87b70ee60d0c6c4835516bd14de52c834316be0c1c5ab84e70a6e1f4e3db877312622cd229bc30716ae22dc6c3844916a212840278b4088e7167c4ce434982923fa21a1c34913de141c338833506662cd43198b29068633d45f2818f133e30ac03582e91a66355c10a87d31a3d0d261a4830716ae058452c8fa10fce44f45a84349860e2d5c0b08c48860f3ab452c834912fa0754183434994b20d245588199096211345a480cb0fba2d6c16885371669) (ReplayFast.packedGroup 6 0x7062748786836b0d7c3358d991ebd053e0a7810311c2040c23e8ead03a220d40da8103060a0ff40e085d914b20b9c404880d06aa19ac0b08e5f0d750ff641a8671133a205c42b883111b2056416883fd06dd070641a882510de244c42382d10382127c2d1cef71ce914de1b090aa88fb3e344714441829e040c47041b5829e040c0da43fd9b421db20dac7e711c105de0e98db6829f22840818305102e106c0a783fd119e11043d78e93036a20c425184b506ea0ddc0b0897b113e168c1e5806d02ee04c444a88d90272215a0dac3050206228440b814f11c6106c22087ab036a13e429b88f306aa11f229bc50b02ae1acc28386710ea21a343908828836b215c2858157083611043d58e4d036a14dc26886b511e619c43a8872110fd14de20d84410f5606d429b87ac836b30840da88cd11e514de47584550a6e065c0cc9015119a1a5a220c3751efe23642f290f311d50ff6285810311c60c1440b839b089e110441883fd0f56341a1fec39108361e3444c84011d4a176425d88f307fa233244cce4d0f1a032c43f8751113223ca220c39b102e106c008801902e601cc619414f9142040c1e288cf029e215a1fec4410f56032c1fe81bb02b2412c479444188360dd488588be878b10f41e2414f902e142c008802300320e6c46888310882023c0f08073029e236409c8bf691a3139c3dd87b70ee61eac6dd8335113e3644166887f06ca1d441aa88f2919b1d4443f48bf9efe23ac2f288d89143040c42b8103114220c40b084411f422362450c50b02060c1468588cf07221284209885702ae143c3d58dbb0f1a39346c8887f0ea223cc724889911d64104471489986aa3f622c2c5851e5511061ba8011004612ac27a889b0882225627a903a838304dc0e088cc90b70b44798453789da0dd41bc8e0f1c6606bc29b869e905320a444c483b839e05a441d484f869a3cb2385c34d0e15210627688af0e321fe4736483b86c23efa41bc1cf1f7d198e1ba801100461a848228663029920a634685868fcf074c71747c986c233ea238cd391a8a097c6b5445f888a031468e43438cbe11aa0e0c375026204e43f38912837b37d479f415782ae218c27684eb0f91055e27288f68293137c353410388e2117c0a4810303820c14414816302ae068c1a78feb1f1a3b6c41182d1123d055e0b1850303460d3c27991310b0e3b84346882502ae4274065885f12420d0c24e81bc905312c42818bef0ce21e44423447188be12c428181490206068c0e0847117de19c4579884688e3117c0a48103060a058c34381a3069e3e34238909d10523d8487e871d0596383c76788339c661fc419e48299fd620323f8c68709da3eb4457869f005e027405a87659baa408a238ce370666232222fc45f0292040c70588628293117c0e0834d029211c43a88765123a218c7e0833311891e1e3218e348ecb07443f8447190763e3441f414988be07041828149107612c423888090bef074c5a64471904e20d441b84eb033e0b441b58f2d0ed21dac054847d1c66211c278884f21e221042dc8fbc829317dc22f83050a6a14c43a885f50292247479f88070ee63c9c19a88a0829307447108751029224944378687033e13b42388131115e1d9468144719c4224941ba86a112260ccc23888cc8ecb383c38c876b0ff20dac0d4c5fd0d3d05260e885d91a05040e22f830506f21154011801f0a622234281834d1f1a22440a484f30352161c081868d0eca22620a4c45f038220a40a4884a8ecb0d8c381c5d91aed052600c801f0022008c829888d069a0524444819f08e20ccc43d447189d21e1a0a4c3750d42411442581490c76067c276876510f5117e18284711066216c1ba845f112a17944448d870f563934381889108da2264442cb270feb0d2c72b446d86a211b2381cf4b1e7e226222fc30508e220cc42d8375110a117c338904b02b21fd46dd87ab1b0e22fc46885130bca3d7438148bf89ce1c5a442c34f060a11c4419885b1e82388c20c888509c6217a22fc1a3069e142c1ba89250bca117a42dcec9069a39542728d2f0a26442c44084111a562042419c47103820c1441481a310b613944198b550f5520ce69788330a25216e0e084711052068c1a78375108222fc2f2883702c61d52238c1c108e21d441a6885b19c6209a419c833082210641e2883e90b7126c41b84a11066004401184a9088211aa238c1c1060a0dd442d84e508e2211c1a888271c7218ec79f8fcf0ffe126424d8e0f106e2f8470c447189ca1a1c25c89010f561eb47268e0f1c661a7479f863b08e2244c7bb8333119911c61ba8471218621ba480c4b909ca34bc28481690182199c34385132216104448083511c7924064128d2b11f923e6748886e91ef139c271871691a30c1469788f90a26104420d8419110a34ac4d448bf860a1064442883e90b7216c6c388a9a1f61eda442c305082610447be83c511f1217e1ba890f0bca247a427c671110a26721a1cf8d117223da0e0c1c106860c12381c419121d11b634585d90d71117e48e8e6312250d0e7738703109e217c435871710de0d4479f8805100e11b43b98e2103a620341a18a591d96214c22f886690bf1c0c5ff885b9d1e0dd448985e512491f261ba87c8909f1c0c1ba80110046007c00c884b1132414c1a885e511121d843f0ce0f1c591c0e38186870fc2))) (q (q (ReplayFast.packedGroup 6 0x5320e3c18b0d260bc40e3868d09a20cd43329120838f12e433886930d2a13642838681030a412c15c4191915e1e744c241599daa0652031c34b0d1a0d1434982f1072a0d4c1a5869309a2064403181591b6e16dc0e3865b039a074443f887d1cb10736268834b0322018c0ac81c70d260bc43468345106a07340f5878b224107361a581fc838f2bc444d885d06ea1554840878b16d50566031819106961a341a28159038e16cc26884df039a05a45568fd70d1a0d1432d86930d2a16dc69981ed0af214f41af81028b671a4c17885b2838f1a4c178868d068a071c2d9c3231aad071e1a5868d068a19c435f415980c606441a9868d068a21fc43e8cf5069613440ed86710d8e39ec7aa406383220d4c031868302b228b456281c70fd22b1a0e3c64309da1a0c0e38e27139607544ab84470fba2b220e3c4d11b6d05661a584df09a21d6c0e3815902d236dc2d98a71173e3e9c501475b80c61a0c3ad876309d2190c3f485b3039e264c2238097174d111e2238ec08ec7137c5388b9f09da025c5d090f905ce073c74f8a0302b23e9a3adc68d068a07440a885b314e23f1c50145b382a2018c34683451c4e2d744db41918696137c24585b3038e06442588e9e8d7f1b1c34ec2bd1a6516ce0318353095612643418a2d0b8a2b12249c6930d2a44ec42e41fd9cf616da060c4ed0d0613447078e33035a1d6c34e40638182018c0fe83ca829b076c25884d102990f2e346909683fb13440ed81d709620536221851681830534060834b06a6124a0a6c69305e103062d980630d1a1a0c060833515520f2c58740c1842212e4338868d068a1a4c34a84d909a2141c0a6818b030a063c4cf80c100d60ae40fe8d311832088c34086651a1107f62d9868d068a1afc10e821b183e2bdc0fe46bf842219c4349868d09a230a410a86811a36199639a85610cc90ae633e857318f207ac4bd414d842219c426c8ce70d7e33c415c8cd1054232f43b18ced0cfa05347d887a9809241ea3b1c581043a085c3408c05100232a215cc2110a0e1acc1638763197a0ae4156806918ca33142ba809f0f5233b23b1c2190436084c6028ced12fa32a2249c68d00c62b2c1a2869305e20e521e5ce6f1b21092e35f8d6283fb16cc346806315960b1434183650ed205e63af8e5a829b337c63982fd19e5018e1b08062825f05e423b87d280c71a4c178868d068a0e540a685b30d1a018c0e881cf1752265c34684e721f2025c5d6406387961a3447388eb0d260bc434a84df066e19c42ce8063025e054425589310d8e12ac33884df09a2141c2bb8b2280c70cdc34688e711d61a54349859d0ce2137c0e684d107fa3a7c06f84b10d8e24c428b82bd1cb20aac2f8806303fa092a1e5c3370b661a3450481370d260bc41a283cb02a22e8c6488c8b1e660c8c31d8c7f045631e21e5c16d092a122c2688fd70d1a239c47586930cb63964363414d8b661a341a286930d2a137c268876311d6239c1b081c71f9a122c2498169141204dc639833702a205342ce8d29009633b46028ce907960e945c847638d260bc434683451cd116ce34683450d2629dc178834d05d2354c2d98361146d16ce3468a7705d20d3434181a3067616cc3b145279fd6149c31d8ead09fa0744439893f12e2211c4a9487390e629347648a2890e713b44398f3115560d3484f4873866a4372293c5271d5a05cc0ea81d1166a382c4a94527866a13f434c80e521ba2c0c75681d110ea21cc5148f25156621741a38d450a4e0b92581c33521ba3b247988a4c94971a2c1a8894986d238f44a4877093d303cc05d49e59bb60b4a365c21b2001149602b81e51bb21b2c2929004933b086c847900092f7155c29e45898f8a16223d4c5ab201e18042b287450f52176a4bbc03f047a443a4b9c77f0fa21f1c7f7858a924343642c5491f847e41ea489c545042e159c2c549118c060b4a30ec5510c3a1692487c18d1605242e02880ed00f506267f7858882a706240a9477d81de1df2291c0eb0a45241e2b49007218a1772482c7370dea033a0ddc1bb0f55240e2d590131bae09423c9c02901ea01ea291c0570a451df63be83a11b961e4c21345238136148a480c39f0d691f7e1ab87de8c9700dc32548f7869e3d0235ac0390d6909de014901a84af09dc12b4463893e118a479c8991f291df62a4877c8b87152c2e148e384ce435a1c0c54f0701238612f8d5491a309ec6ef485d8ce221720c9c5ad0325233e1249124900300fc40048cd850240f245fc28f1fcd228627a8c10913f34440814899a07e040a44ac1031df90a5e06282968c4f13a47bb45958942432a1c0c03907010e162ca843d0c4e0fac1c285e0908f3e6c51d459b85a23b6c1b584790b3520de0d184e5219920c616890a306da12fc3b886511f5520a601d8f448f0f27f409c8a6a8e4300ec05290348e0708fc88346b58a9e3f2c0fa431580920c540ff46978a9635fa29ac26904d630f2298c2f905fa349a187c4f520a9095e18782568a57327c63e4257840207fc295800b04ad11f62a58ff6888335fc28e900487fb17cc86f435f86c217cc0718ea6860b17cc0b4836101c6437c0e684911c05053e0b488368207053c081887f0882053c081835306be0d8c7c6810311e60c1429a853111c617d4381435f8962140c3388bef10ae36446dd876908fa0d4c7938335113d) (ReplayFast.packedGroup 6 0x106450682e71d4628420afc50b02be280c2518ba314e2234c46b84e502c2144474887ab0f5a1ebc3db8e0b1e8e2e947078e331d261dcc562834b02f60dbc03682c502de2e841c490f9165e0b9c06c8b1b018a046c5ca8411087e2e341c285d50bfa1a7c34186c4870b0e443c684e509f6100482684c7098a130405083d3035e1a7c3cf88ab0b7a19b433487a282df0b140368a7102de3a7c0cb81af015203cc17380d91f3905be2f588d911aa12540b7816d0d9211fc268868309b61a5434982e70d3e0f1c2dc8385171911fe06c8f9d017e3ce21d4cd9115c10e564de8e0b139d057e1ca8a71140614443db877309f2057c5d08389165e174419f83a920d62e921d4c7ab1c9a391c34186ae82bf056c0af42dd89ce36441a981991b761f543d58f2720a23eac16e82e682b70d54251836902b63a221caca7114063b8c5b0415f91aa23cc5d2415b897a430209ac5d5072903fe760876f0dfa1db474982d100e611fc1e3817d01fe0ea42c1815b02be04d489c49b5869a338c75d847908ee300c3b4499f81ee0daa4bfc2d11dd910ce2cf8089086525ee72a909888ff01cc23f836e8b0b129403b858492e33d8c1c049539856347c1118d6883df07bc0f58341068a0b842e582929263341417f8c7692070bc43478f0491d7228424448e780a6159c7e4443986f210e2464c25d1a890196117806484bb097469c40658aea0192356cd3921123512203c37706f2101c08145b5847e40ca052c0a5155e16d435648bb890e451a44dcb15154a290c71289de90ff21ec312443986ee10e4081487b8bda040c2f0425d84ba315a1cbc4db072e122243cc1510f1621e221cc439081121e624485c68a6b17542ec90e316e5009e01380a504cd096e06f83ce804f009c29a825b19b114d60138cca84b7096c658426790f214d46588267189921e665290cf1885006e00d800d018d21d62c98e1290e7068c45d8a3a899b133426a86a68a5b17242964847808e4042296c5ed1f1508160248d810a5a08123cec1a90f3920d633880630d851fb627a84ab11351fa62e884f921c906a60d48aa51546289c89989c70d0e1f8c1998aa0836f1eb43db8e0f1c661dcc83a81b706d51f8e1a68ea8835306cc0d443598d0e06641ac8d910e3a3b3c19e8e331c1e3cc40dbc2d10fe105060b18359036e28ec38e8ecf130a04947078fad005e1a1c0cc833d1b7638cc276913313b2398c736869f0282151c2d487058b821b6438241a98352382c51e8a4322660ccc4d841a983522c1458084e514761a1c1ac8e231b762c244ec867100c63d5c58341a99c1606a451e479d948e382c5544433896e10ca3b3cf110d3d19d61b587690ee2393432886748ec73dcc367432383460c8a3adc4b50ce225fa389c4ed1bf90ea625287231d263a6c1d446d58bf2408235fc54900660df2332c5f90ecd193e2a282231afd18e604e821504c2240a2fac64d0c7115f6014857c8b6712ac24b459b8aae08ec2d24553842a3f7a24cc1031faa17d2146c55d051a1f8a12fc25f01da23847d782d289273f5c0a840d78d261a5472c80d68673358c19c8d5687971c4423c913486531a0c72d429ba0ea1fc20bfc4ab02fe196c34041a99c6e289a0bfc5550aa6226a0bbc375209605fc81d414d801a0242031c68d00c605345b38a69033e06a44c581771706139c14d8ac106470d3c85b429b8d1a2d9c1b0814f13f6092e25181fd869a338a0bbc063029a1a340d4898b09a205dc031814d0d1a06a44c58b6714d21344560834f07b627ec71289f116f906a63468063029a2d9c534819f09b613440d4834b06c22b046c8871d1b76383c3d5824b03fa2e0a125c4e70b361eec36781af170e2dbc18380a90fd907f60a6868d00c629a40d48361158236446dd876906963e344b58b8683531a34031814d16ce0d140f4414d89a2018c0a681a90d1a0d140e6824b09ca0a6c1b08d63029e07f41a690f916c90a6e04b81a884972d8c1b081e9869a358a0e6c1d1065106a60d480630d1a0d1470581cc83531a341a2869305e2018c0e383cb1aae07a41258d6d029a13445158ab510f213b40cf82eb035212cc1ed89550fba2afc1688d451e5a0a8414d82a7015a02bc0558d331a7231a402b86d48353018c51584ed10f621dc3468345038e092c6b6814d0d261a0c55e8cf503ba06a455f83351bc60b6c5508d69031e35141128c2a83530c8c2898d670f5a045c71981a91a890f2e34683451ac50c8e2fd860320c61a7a0a6c063029a134434184df06460f2c24989b513ee067c6718ebb1cae12643b580c113e9124e031814d09a21a0c26f8323079644cc0b08ee714ca2af45fe819f06c23a7c5bc8ebb091603043b543cb94ba27cc7a38b6286470d2c1a9834d14ba2ad44f98b6309da058474f85111f42122c0b687ad16c23e647eb414d80c61a341a2814d039b29741a68ec91ac60d84515414d89a236dc34982f100c61a341a2814d1aae07340e983610b6e358c0fe82d11a8a0a941918d32872b0d842db42b9853e34e20fec34d1301073626884b10a2e1c4c6db41c7869a0d4c55a414d8962018c268814d13f2025c79a414d896213446db8063029a025c26f84d10a0e231c4648b6506c205842db849317fa17c43278b7a829b1c4c28b40638d1a0d140318d630d1a0d141e581c7029a0d840eb414d8d1a0d141e581c706c2)) (q (ReplayFast.packedGroup 6 0x117a307cd91125114de49989d110b62872231c1c900b2118c24d84eb08921edc3b9860f08c6126c2758df908921edc3b987ad1c66383c3d5875f0a6e0d34336905107fe24da29bc4eb21f224b2231c1e1140a0d343e442f59ee639920e4c059116a072417a8ae50fb62e9a17ac139093e118c3ed8532839319c40f083610d861b1c7e684df0d26072417a82b703c21ac429b45bd82c22ff47d08ba68a6f14dc45a8ba68b0b22d45d445378272127c2c284639326074e16885a280b316f402c81d30a6d081e2e88ef880b316f42758059040e126c22487b70ee6118c307cebb140d118e24d84eb08921edc3b9867106c237e41fe84631d762822231c4eb0ce2126c22487ad1c661ec47838463090a1edc3b98e0f0f561d7c072909507fe27cc2758671093611243d68e330f623c1c231849b09d611243d68e331c1e1eac3af833107fe276a231d0e1132228043418eaf0c1d0ffe0cf834d0fe21a1c19e42078b7a016450e82071bf2287a103ca05069a13ac10390e11dca4142103c4eb140a067c1038687069a03941ff89df1e4e1da43b5875f1c1e20ca1ffc13f066227da103c687069a067c3f18e1913ee1c4470787190ebe1dac3fc833d1e4e41441b5869f049a277c4f582c50b7207ec062829280b3127c09c858500b1067609c849f040d016602c8bff174d016602c8df903372ffc5d4405981ca19c41fe8139093e13ac0b08e750b9a2ff438387091d2616fc46d88df172e1e3470785910eda06b40d5846306de131c0cd819d006602d42fe860907f60ffc3758059000d19d609c849f09d639d42e687090b7216441f7837b08c5173609c849f09d639d43848e0f1c661d9a2dec5cd0cd22c9c1a584eb1c1616f44e8849b1829173633485cd01ca13ac33a89d513a6274424d84490f561eb43af8e0f1c66272c14dc19f0d0e0d3414d4675833219d450e86af86a6398a33acf1b143e3cc4165835914090a6e14d833c8b9b1734334c4b10c8f110c6ce45cda27e16f609c849f0a66161610385108ab72bac2428abe8a672ffc563450d9b2222dc4e544c182c20d5444e447f86aa2f7222fc2d11db5103e0d2804287e3067c4274389a0461c0481742ed89da067c343834d07123aec3f187690ed61d7c7078e33130a0cf47d68df10d3e0bb42d4809d0b7a191a07fc42301fd0e2627690e11dca0e221cbc58500ee1c3c3c4433b9e7e2a4214bc0cb0722105c392416f885a30242ad839682bf17540da41418c5a0fac42383f0824313b44c887f70d9d047e2e6862c823b111417080c5039e04840c682968117022c0b7815f09ce047c08e834d028220ec173866d169e0c142608f18823b047c0af808b02de05cc0cf84e704b20d344da811d081e0b9c6fc866d179a1a1c18284c10676144a207c08b107605ba08ec34d09ce047417382dd0cda2f3a16ec34d03df1a2c1ca411d82d203140e780d301b20b5c08e81c5023210bc0d281030a663b5208fc15f011605bc16e81ef068e025c1a6819f09ce1e8c08f82e7072a2d4c057c0af05923cb208fc445039e33ac32280d905b6040c78e811f11ea104c47f433b8f561eb43af8e0f1c6638640d7869f1be200bc2a3833a83df07bc04b808a86770cf419d85a90e0a40ba14bc5cd088a0b8422f81cf167a0a5a0f7c15f02de022c16e833303dd0e560cf84e71c8e06f435b8807035e1dcc4cf41ef936a1e8c1a6819f09ce2dfc5be81ef037a1adc33a82e701ee06ba16ecf3d028326d41998e8f16fd022e0af816f081e0b74045834d1c162b7c57090510d0e3b944c8408b872a0bdc1a6808b09ce2b7c57086af0d0e067c4ec875f067a139c072847f0f5a383c719829a81170d340a0808a872b26d455d814116f90b761ca850709f21a342c3850d0a0e1a342c3833306820b74355450d89f2174434683330d4e0b766c289b511810a5e14b82dc881f17841cac4e70646292c57142978242047402090c683df07bc1a28335052d07be4b481ee85bb1cf414941b79b5e14320b7c16f0496057a0b7c15f081e285c0cf84e70cd20d340b78a1b0ce20b7450c8687072a27641fe875f14220cf420c81b70a250b766fc82dd139d05be345866b037a303c0b7440f82be229c50d809707290f660cf86ce83df22641e9840f09b60f647258f05068221d406281ee881f0f4c2cf840e8f471a2c3438bd08cd326d44fa44fb8836143a206c6592159057e538815f081a2e8427384fb0cd243e41734669974a139c58d8b950832144c3d58dbb1b222b146d2814e89f7139c1aa84fb0cd21abe173866d85a2390c7d544fb8cd6139c7bc86bb158a201427d8f0e8cd317542ec90e3172910360af840d174a17862f583330b07018c777440d91b223547058ac51ea60b9c2068583174510361aa8e491f9e20142508651171a442c2068b948b07235446c8e0b158a3d4c17385c909f20d5446c88d51d120da434187710d4e194432a864d1a0e178487a8b8c89f7109420f841905ce2e3475c8b948983109420d8bbe88ff14342898ad108323a8c56b43a98ed21dc43ab86511e1211221c2c4450709022e0cc84e70faa06cc5e683a91e4e36ec58b87ab0a263eac286841905ce2edc0458bc0881f172427c84451d8e30dc1f5429788be1cd414b4401881e040a14ace0f1c6606bc34f80a905290f4e16d8efa870b1724763862d1e0a0f6443a416f884a) (ReplayFast.packedGroup 6 0x36e2c284431d222eb41aa866b227e17342df870701b639347e18b9a888701642218bb117fe2892221c58500b2110c38ccbaf0e032ffc511444389620164275870114160d6422147018962016489f84438bee110a2c2c7011d2206460c88d870f561eb47268e0f0b0a3cfc50445858ec21612382c3551cad15562aa85a48e0301643878705176206445128b310e011c3e2de8a228e0b039427587050d0e0d342c3860f14420b2c6c389d90f5a0ffe3af8e0f1c660ffa382cbab116a282a344c4eb0c8638a47c94675827e20622e6c49f116d16fe1aa858713a9110e57689d70b9a16fc5598443018a19d2232c68908c91c065c58bd70936361c3d78e93116e0ccc51246f39c9a383c7888e468d8f066435783571cc62bcc5c146af8d5e2e12362cae515da178457546b182720c4463b45e186aa3af22c3c139093e45022adce8917a915660b481cf01a6071426981a50d561a9c76a8287023114ce27c820706821aaa08ece4b023a0d0222bc34d0cd910de32187128797108c7c043599b221c7471990e106b10d9e21589ec83970d840e58fcd0206096a0e5c36107fa038c24a81ca82231b1c3628495086d016602c85e10221066e08184b90ce2141c2cf867d1bc63c5422b819b05dd09460c78cf4833700540b38f588223016408884b10ce2025c8538f34822301640e38111033601643388331227e3e0c1a58e5713be3d946c841c780c63d220cdc059022219c47ae8f5703361a4c3388f830696389472b85eb107224cc6f182db038d04460888058838f1114315419b913e205c4118821226620220c8c19b143d04463388f830696025c72b853313a1016602c81c7022209441998191033219c403186c10be640e45ba829711722db20c8c33300c6207c55f813f1122223c41a834b030a2b243cb819115d5094640f83331fd61c92088c059038e0ccc0888251103e141c03184f30b0e0b4441a834b0ce21b042f981850ab20664168883506960d9c31d83cb15fa22f22acc8770d6221f2128c333068a0b4441a867100c61b041548d44822301640e3833300c6207c283811104a213cc2c38558879706641e54559a262018c0c290391025094602c81c70666044433880630d8220d415483451a8a425c16581d50e020d6481c898082230ccc031881f022244c4408880f030b19c425c855909e638ac71086c10a0e361472c885d0d4e115c19a818507621e6a088c6710666018c3608835068a0ad415f82bb055235146998c691a720b2c1678057013e044406685210de61cfc12845598ab2156a1e5ce6507961faa380d0391315156e27986550d4d12162f981031cb1071e02c81c70e1e1c6424287010ab62c9c778834b0be61c9439e83350e091cf681c847516e91c964ae90391311156e2ad848586661c9424d84eb1bf211243db8773066a0dbc166896d090a2c1a392c989027a37e44d447198e1e071c02c872506661c6427590f88e33126c27584490f6e1dcc38c8b2706960da238cc49b09d611243d58dbb0e7a28ec38c473d92be12144aa47258e1e071c38084eb1bf243e424d84eb08921edc3b987ad1c66383c3d5875f0e3226d41a6898b20a20ffa38cc981027a265a387c0590e1e0ccc5c0871920722b9238ccb81027e37e45e9864310822e9a387c1c70e021c3c38c82d10e4a2c9c1a583650ed21dac6dd875f1c1e364455e86db158d1c9638c82d11e62072238cc95b2072261a387c36110691b3e0cf834d05e9071e02c81c70d9e1c0441d870f164e0d2c77884eb0be60aa415f83350e0a06646c8816320721c743aa8b6516ea383c20884131f462db4054808902351c162758ac9157e1e5c553819f027e1c1470c470f9076156e24d8f1b0ab51c1617a87110e2a1d5c3a98b21064d1c0619980588d9f071c02c883b15ca0ccc81c8b8086070ba46c583030e9e11e623c84771805071e02c84eb038e1b3c24d84490f6e1dcc199896310691b3e798883b066620d41a58ac7157a1ac60cf82f48c1f1a1c0cf836b0ed21dac3af8e0f1c660cf487087f08bdf04fc321836f0e261daa0e3c059038e3c6c0e382cf06660cd481c8b04838f0b3c2f788851076071c199850c8bdf20ec19a8aa48a1b395c0e4cae7158e44bc55e41a983522aa20e3c83b0666071c09f8353069a2b1c3e68aca827b04fc3e6405980b20724286813d126a17bc306c1d71d5917be503834d033e20fc41e84b10ce213ac1b088350d86035c26884db066219742ac89e110ba0b342aa8e971e5904f6286813d03ae36dc2688eef215612c459982a919ba0b2c1688929126e0d6449643679c56104477885d5164e0d2c279868d096219c41b3860c827b14341b0867107fa040c6fc88350ce21b1c2f885ef0c1e1b3c17b86b1069a04f46b18d4f068e0a7c15582a5050e09fc69d8c6b1a6a35d468a8d228d9f0cc449546b18c1e0d3464c83111ac5183e25886710d86134428b84110d8e1754417892d1cf20b4442e836f0b0241a2286c50d03ae04e422d8c7702a20c4467a450d86c2143229bcbff132d143641a8139093e14340b08e7517fa3a4c4ca876d06de0cc4633450d8a1a074e09c849f03a5143641a8139093e143473f87608a1b39d474983310eda118e84a8966839301640e4846309d614dc24d84490f561ebc3db8dbb1d261dcc3078d910a1a0b444e9450d953e143222fc16306a6))))) (q (q (q (ReplayFast.packedGroup 6 0x64602a8f8d032109c626f868f038a1fcc24584950d01090e7b98e1883a713ac796828b01523a0a09cc4f90b923c1426d90d307e502d633e83d280ab015409c80b500b2074c79b8333048619d455f879116c9090e57690391711074e05a80590e320d542c38e8f140d04e605a805903a604e419984eb0486126c1aa8c14848719d45c041d3816a016409c85bd143a021c503413997aa1c3c6c387ad1c1e13ac1998b89027e38645d740b5816a015434c80590272074c79b833304860b441b1906505ea353c6b18259050a09fc143827118b6348c6ba82dd1a75090e168906504860dac3b4876b1b761d7c70786db08850bd616880e509d61432121cf311585074e05a805903a60bd41ac824285eb090c16881fd0415090e16884eb21f2090a175c34d16d1090e5d586cf1709074e1998139816a0b4402a80590322074c09c824285bb02ac37d90228487090c1aa867506d638144f9424393fa1b3c505413988b605441688139191210dc64a8341050a09fc143825904e230ec63e8c9d1a92320a0e9c2d109d6074c121865905ab13cc07286990a1a0d5419f836b0d561da43418ea08487039434c8a0b069a067c12181a58ba2412208bc5d908e5043e27589a7170a04fc13b8bab170a247448d84b908b605a40e780d9038a034c26984df034a3b5418181950c76010c3558559068102d602a8059016a043c1998f37226238ac089867512aa19ac7bc85d90856260a089c98d20722582087c0b500b2045c0898d870f561eb47268e0f021e089e113819f1cca3cfc4c64227930219d44cc410f80b2044c1138d870f5a383c3d58dbb021e110c0cf8e650d5e2b0a087cf1b021d089e3fa814e8227044c4c98987010a269a089c22704ee044c0874277970a40e4574422782d2053c0e780d9069607140cb820b06d21da43b58e4d1c1e399479f8b8484172d8c33a8baa822f0ccc05a4113a07219ac29a8f78821f041c6c387ab1c9a19ac1aa86751f861aec7278ab8820f19d455e40b580aa01640c8820b1c56388411381d7021e045c089810706c641946a78c3118b631ac16782cb0052026c13b86df0dd202d2113c43512723a3c496420b80aa064402c820b20ca161a105c43517fe0cbc4cc419180b2064410587051b0e1edc3b98ebb1415082e5028e8f1441064602c81610b0e2ff47d083551755059632381d680df0d548a0405580de015402c8bad1d1e2f6202ac06f00b241c402a81651d1206420cec3511c7639220c8c191135606740cf834d05ea0ccc5c4419d859a0cd458e4191975e07041998b6482cb016403781651d221c020b2ce91175d01be037805500b213ac228819102ca0b440ce819f044e067c168834d05ea0ccc5c5419d80b20154037819117620ccc03f4165935a265c1a88f3f1f82201c3b98f2702c9064602c84eb08a20644168819d033e082c113c4ff06a21a2c2398f2d06d602bc2eb85d901561da43af84cb06e60cf2105c1d31449067602c8a0917622394474832a832314dc49b416586660cd44b2406f9d2211940b2805900de0b74168906506d61dac0ce8f3106662b0a037c06f024307442df406f80de0d140c881210416210432189fd086e2c22090c19108b605441688227033e1a1c0908c8505aa21043218b2a844f074c505420b9416082c588406f866201ba105c139086d01be16884eb03a6282c422884313c6067c34383f1069a3c9c09080ad0156427c3b4876b0eda18f4320875f1c1e38cc39d833d130a386434f82eb0b76408c3a0872b0f7a001c01a820b00de089a232c05500b226645ff89390d0e0ccc4c686270b8a11e43f743cb8cd60d545548f2714b21da43b78ad91c9a1bf435d85d5103a0e4c06483cb15a5090e0578242865713fc2288161093e19ac2e687070f3e0d543ab832d0ada3ccc19586310e12164472684eb0cea1194723450d86aa090c1b580af0ed21324750443780e23f14760432f86aa161a16ec05905a23cc40e989d6833b04fc21b416582ca016402a819d065e2eb45ec8bd305ba26a2197c05909d60cbc2868d870f56393427583551e7e19b44cb450d9762115c4d6432f934a2f5c5d4829b85a207f61aa84c2833b067414d849b1b0e1eac7268e4903fa2eba14dd0710ab506760ce8d870f5639347248d870f5a38cc70787ab0ebe13ac87c829b13310676199832f03390d6627583550cd90cbe0f985e10382261a0f9c2d121fd06a614e8d38833b269c5c282d10bdd064609f878682cb015402c819d032205920cec05503c2016484b8e910e1e078467a84eb0d62282c5108457127105965128bd717b226b40ce8d8281b73814793407f8cea2d9a02ac0db1fd6036c19780550bee01fc3c88ae7010f3d0c6c3407f8bee2ea47bd8aca80ab0cbc02c80db0bee015445286c480ab05cc1ac84eb01ca0d4430782cf114a0b2c34484ff00b211441b181a90a1a358c0438347186207ec691802b03e61cb4371807900fe3924335816500aa12747594359914a1784563432f80b2036c1ac8bb117ae2f646c385f70f6e2bbc3b9834f1f1e0dac5c582cf065e2c7a1acc05901b616142fb835917aa1c2c576435981ca0164275835915d2361c3d587ad0ebe383c719829a8bef073c2dfc333212d16165d5813d06662da2221cd911599036e221858509623a4406d8a090bee1e444ea40db8886036c3b083510fc1) (q (ReplayFast.packedGroup 6 0x3cec67b824b125e24d2005c4ab125a205445981cb02620c3a004c09700160022041c671068a018c6b086c91cf63cea025c34d0d0e067c27682d107e202bc3f1836b015602b43b4876b0ebe383c7198985067a22bc1c4869e80170d841a48834801303540f0828b0ce20d841fe810300962ea45e9891717860d340e5841d19ce00240058cf70e620d12025c36101aa0784041834d19ce0d1432f8107122a3fa43f6804b0395020e33883fd02060d8425588dd039600240058083061e1b240a28062851703544d2828b012e268a145c0d5020e264a105c055016a01540458055173e01545e48055020e025c5e340c188a6131c1e880c109c103563f380d48363197c6f6413d9d223a3c5d140d581aa015409e820b048606c2143c35109ce1a2c35b8e1884ef1da4379876a84873ca40988818836309dc0d8824284ef0ccc121c24309ce3a445258a0884873a4450f419789a6065c76b41d386aa074a113ce910655082e06a815b00aa035410582270279074e85c81d2844f19ac1aa8e9121a204c409b8f291705082e02a80d5027a19ac1aa913d21a1074e71e8369090211dc786413d8116074c50a8b9f06661a2c09e41d386aa3d1c0e0ce8f173d06de0e78c44836b383c6dc41b1839e425a0d6c8b31c32282a0c8c7ad023105e628887af1d26092c80c8b6482eb102408140d58fce035209cc6911e52195c25584531fae1e2c093848915fe15cc34040d580aa035409c889902ea02d432b8f291ffe12ac4508f051e0204c426d84891d8e246c47d80a909ce12847a881aa82eb23cc09f808b121104e604b80b5220a04e40e78349212d04e609c8111828205d44598137022105d650589b513f905065d58bd7225e2e1209ccfe90cbe04c423581391166139c5058a13141e38646d78d2e827304e451040d580aa03542fb883b016a11bc0e78657188a137c299413d8fc62de206ac055027a035209fcf290cae13e434682071eb61aaa09ecdf9016a3ca47ff8131027a28845058a23141e139c0db8e18827b04c4459813982622eac5dd84a502430d348a0411989ce144422484a1141d044e7078e190e262ec206cc1310c7643a206ac05501aa02d406c8a2114162894511819f0d0e044c3f189fc8227139c7f4865f026211ac0d681b7141d036606a8055016a036425185110f5e3a4c73a8131026e3fa4088c24b16d103665d58bd7020e2f5206ac0d900aa022c5e380d5173e041e02a82ec81b3036445084ab06c219c408888350be2197c198868108d6169206ac08b179102d60458bca81070e3473d87ec80eb040c06a4059826237fa02ac0551f1a0bd4041807500b2041c0cc83571cc6041c81c810716c61a2c1ab83631b22058c0da88730e3e36ec2ea824d1d321da41b2832d058a02d2083d0651cae041a087c08908960f3205ac2090581020e0c8807500aa016417a8f8d0106048413b810f066a419408c8113016a167c1e9411989d611d409c8119027e090a09cc2c5059a14b458940b588b602d422285c909f214cc35484db06820b840a0408384ee043c83284eb159a2b0c09f8e190e221d7c1948082824340e45b44083827e225c041410f84ee043c577813d1585043e090810f04ed048681c8b8a821f04f436340859d222b9a03fc07702f901d602a805909d6064403f810f06660cd403a849b0242021208cc28b08362da45bb819f09f217241eb81d2810b13ac042813f02320b34322813902ea106c1218b9c82eb191409c841b069a2e7209cc49b09d6143c1ea8e1b0f5a18ec1bd8e0f0271046609f84eb1622228c1a68e1901061c443418178810b2c2417582cd0c8a0a2c20d8b7680eb0cd4199810f1e6e04641aa80e509d605d409f8085059a0d9412187690ed61db47268e0f0e4619ac0d58f1103621af42e582d90baa191431490f50c4a2e5c2088b8f0b02127403a417589fe13ac2288b0516c60b340cf868b06ca1d8c796876902ea02a43af84cb0b960b6419e83d109f2093484d83f28243361c3d58e4d0cea0d5409082cd12b1048679f8b00810b02145854119970a2eac58c82cd0d9d043e08c810f06663cdc0908d870f561eb47268e0f044d04864c380851325047643d83791f2e040a08cc33302d2073c22d80d9038a137c08e410f86663cdc087849b023226644c6819f027e399438887150eae1d4c1a686cf05d20c9c1808213066a25ba08cc169039e0cd406980d905b610e40e284d3032e137c08c834102ea416c4568cd1195241e488641198b961a9c31d86550c9a19f43f588cb209d020e2e48f050c761954326867d07aa21ec208862280ff0644090819100aa016417a83450106070408c807f093613ac5c58bb1027e386470786450f5a13ec5e24119893642643d58e4d1c92126c84c87ad1c1e04f42758b690d0e0f6459582d9069a04620e0c0830382082c03fcd870f56393479f807e841726b449189251ea5070624d90990f56393409e8e4905ba053c1a5828681070d1404181c117ae2ea40428b82838313ac19786850416067c1a880af0d122c9416c811902871ffc7244119833e3b3c6f782948107020c48c89171ea62692041c1690972116c19781c106a21a2446288c3130e020c0e780d905b6050c0e28119081e06520e0c1c116c50cbe2758b85175604fc321830286573a3c5d442f58666064216ec9ad027a2632143ce571709) (ReplayFast.packedGroup 6 0x36446dd876906662c9c1a58365059e0cc444d400f801e002402a80170126382c042808b038e02b427381c701aa2bbc1aa881906d204c43b884a90ca21eec56940d5838e03544da8e911599035656183551c723f3c31d84a108d62ada042c1c70109024e00b8009001e382c04940ad92c23a444af40938392024c27380ad21f204fa056d0f9157d024e0e48955136a255a025c3531061005e004800f00aa012c1998e0b002e1acc0978084802f382c0ee8093015a043c32f84ab08a62f7c338875b17de005c1988f01012a01a409c80fe815b197c25580851116223433880171e0203fa049c0ad15b9012e004800f00aa012c1a482e701263cc4168808b178d024e0458adc8097382c00480550156035409081190226272c02589d2801f382c00740178956196c2cc8680801f002404980af01b204440078017010901ae03587b4802f139c19a8137028605c45548369027a1dc4104865108920b6c250801715a505c627386851291050e1aa8136827b0ea41b44137958626d45664111801e382c0428111025f3a44097411193ae3b8c5614093815e0d24057800901b2024c705800f022204da097c15b13a904460078111001e4192088cf47025d043e08989d68127002405780d90222003e00781c68043167c087401781121ed2007c89f0ce2141c25584530cbe0cc4340875b1e020ccc2cc81db01fe005c0078021012605c470f8894827307ac85d887081ff3a147ab40d9801202bc07f80d90272382c09e814282972bb47488aea828b3a4456a4143868a05061b190651ac504f609e8abf027f26d4564413d89ce0cd43ce90950ee21944289859508322c6c5678883009d04e600480ff1c16072209bc9d502b62bba097ce9113ad04467058085810a2ba206cc00901fe02bc70580d9022227547718ac0822312ac273812f0a2204443d6863b1c6620b46f88ab4825f272c4da89c881b3382c55e89d1026e036456340ff815e0d2400480ff015e382c07281198242197c2358118824327541258aca8233139c08989cb13a627341a68687094216544ac89d90f5a0b2c1ff41138cbe12ac088cd43116503fe70580d580122b9c5728107158d02be0048055015502b65708ac5066644cc4e740ab8116382c56e400980aa035400480ab015e3cdc33184f30a1203fc32b88a1015903fe71585e51e52195c0d283dd1eb61aa2057cf8d1bf23cdc1738e2b015e03fc7478a0310362d8207fc2e70cb23a3c5d08e8905a212f416a40af979e286c5d282d1069a05841b2876d1d260f1c21d8bb88157002406a8055015607440d3881f05ce02bc5d18bd105363e345e640af85ce3e3440f8173015e06740f98ba0815f2f3c0258ba48157035400480ab01fe3e34057811102263a3c504881b03a606c45b34113976228945ec82d102c20d341b287690eda1d5c749812f078e2e2c1a18bbc822302bc4d68e8f132d03fe00480ab00aa04447c680af01fe044c08c90b3028504660f98a068227282c0258a2281ff02bc748811901fe42cc6dc40ff89da2ebc5b480ff05a204dc31d836f02261daa08cc65f094e04c407f81b5115d03fe4768baf11e203fc2358b92822300247c68009015e03547488999020e26aa057c361106a16dc32f83310be21e6442e40ab80aa035400482e7015628647c68bcd05a22e8c258813d02c20d345e883650ce20d843b686c31d2613441e3851708762eda055c0091f1a015406a82e7001202bc45c80aa815f285c0258a028157015406a82e700aa05840558ec10eda3a4c1e38107171902ae0b08ba1176a2ac475d400980aa002405582430116090c0e040ab8012035402a80af015604441aa8e9103de0d54273881906d204c43b884a90ca21eec5c8411182223a444cb89b51315044605583490156044432f835502b604640f78a088233056c1aa86851f9e0e54250846b13fd04460ad8e91126d02be11380088157022c7488bc880170d5413b836a8013035402a8009001604fc055811108de139c7948131023202bc70c89b51c1e1eb47ff87bb16e102be2f283750cae12ac47780af1e0222842448532823326644da898c8223002c09f80ab1756419c794813101b30d3485c87e2816b17242d040ab8156139c09f8f29026206b47078fff032102ae09f80ab175502b609c8532815728847948131024212947ff8bba801737e405a400981aa082c004800b015602b42738111069204644da8b8b0282383c7198e1901b239b20a0c7ad221619145bb41199762046419a8b1082333bac3b886510c8a442c5ce411189ce0d24057834d136a19b45c440afa1f22eba056c999136a0d244c640ab8416002400584e70222197c7f4846b026204646d781ac8017082c0048bd709da2eac0a08ebb0ed6383c89e8e188013035400580088107427c31d86808017002c1a4875109ce025c1828361015602b41a689b50cda231c5ba841b010502b600587510692025c18283610156139c05690f9175902b61828097015a2e6488587b70ee60cd47758b0c815b139c87c40ab81560d344da89891306204c20c8082815726544c78997083243cc3db8773066a118a005c1e10ce2025c1b083fd001602ac1a68ce7068a197c79d8cf708d62eca055c0970016139c05590f902f2281a055c1e11fd204c40a588b3105e072a005c67107fa0d8404b81e100160d3467383450cbe))) (q (ReplayFast.packedGroup 6 0x242c03d8c6900a60baa050cc2b1a8a347c10f802b1ad609a434b872d0dda02844f48c56814335146b58d1f04d230ac015821f0d2e1ca43a482ed1a8a35ac68f854b04d230ac015821f0d2e1cbc36c91291ada1cb43bf87270de20fd46ec8be317ce10441ef8d6506fa0e8c1ce824f18d203b402888e11a720ac469982b5200a358c2b5832506a6120c06680d10f1e02841fd424f9a3e35141348c2b043e00ac34b872707ea0adc69c85a9049e0afc0f4413d827a092a188c6eb0e5606d2128c6990476166c76f82031b920e6c17b8659009235946b7864b1929074e30081d28463094404a42058c3208120e5c1cb1a65004e2a28d6718d235b42ff83f90b5636543eb87c500260844128912c80271594483858b1a660e6c1188012861f3ecc3938dd907ea123c5968d3318d208d482b430d818231a2182c97719e900de1be803719290c0601d810b204d0bd62b3858b0f4e3b4a176cd670c124022175c2af1a650ba610a82991a650b7e2fc900a85bb00a4058908d12150b6e04e85a9192a17040178dd0853703dc019829b0176147c2a186e71ad20fd4649828b9fda34e213bc39b0a921afc13582770efe0a6c14a80e90fa2359c04e8c69051634e216ac55d0506306a160cd6d035a34e214dc03301ee3da405d429580660ecc1be428b87820adc6b481431ad90a1e029869d18d109de019826b0d7e373405d424b854631a2121c09b0d96015c4824227820a0242105c39f06f9082669c809d201d06d668f81f5022606d2102c56f04821c6a0f7cc57005235140798d1f184e087c2a78661017507561ab8d6283a708940798ff31a7200a41d28543201a239c3e38d330dc6445c0e5c2af18d107261558c68838302ec6e791268353027404d81a8836b084c6b490251a6506a60d48c6883630ee46b241af927a26c40398a3e835b0adc63441ab929a2a0403989c08163026c07380b0832f08e411d819680b715b402d820c834f3fc4699419f869a0d5453c419984b20b920cbd11f1ad106461ae8a88830b0a9469941838346117a0bfc2331a6505e653a8a350f222a6a0bbc2b31ac505c66ea900e82cb181c2a090ee814b09646b580a52255057e10c8d0c82b30d4c745414b9a820be46894145869e20da06dc5690bb902fe01b80da815b02fc05641438a821b5209fc02d0ef904f62ff901e8273087488a409386ee024a09bc30d040904be015864e824319bc2fa411d820220a208cc2832289044e2a288e28223178c2ef85e9020614f2087cef10bbe178c88481031c25041e294838e81ff08742c640fb8422446a06dc54d0c9103662a28ffc81af159433240d389520c7c23540c187f2241a05ac0e917e902be1b08016815737cc05540ad888a374a055c169039e034c0ac40938a5e14e408e405586ee0de4200401781ae3b32007c6571e05002e1aa80da8013003c7c6800f002e002402a8e0b0016024c89b814a812713bc8808891111e19c403190811cf61b02005c093001644dc577866b06aa0da43b48e4d1f862b6405580ad066a0f2a055c1d51b7d002e04984ef09621a64005863b1c7e02ac1ed80ac815713b42778ec1088e1da43b5876d099213143c68e0f1c661c4c39181af0d3604c405485b90d4212a41bd80ab15a9002e276869909de140c253904502620dec7f580ad05a2002c1c181451d821da43b5876d0f1a383c7198723032e06ac78880c101521a7c2dc80ab81560d9c56d40ab88460e4471883fb01ce17e41d54093a10219c4277910100c61b040428db702ee024c4498e7a8127420433884ef2202018c3608835069636dc0bb8e2d216621f473d40598ae235ec6b94055802e003c00484b102ca069a00bc00f002e002402a805922620b9c04980ab015e2f3c715841109623f8c5df80fb169e06945bd838b174102be486869910be022a055d13110b60b9a049d13105ce2b7c168809315c60d542618ac48127221c444808b8d1a061202cc009001e005c25881651c41005e705800900aa2b7c57081071589003e004800f002e02bc04584e700b23ca4098809308de021405580b51032225a05ac46f0bca195c19a873506ea12ac78084f71d563ca42e4818b0b8e133426d84df20de0d8c83280d481570214794813110322b0a049c1db1e961d72045cf290262022c237808501560d4c04980b481ab33e465582fb19c102d62f283750956195c78084f71d56246c2e488eb0b8d02ae045846f010a3ca42558abd15d20d540c5818d025a0d8c7db8ac6811717941ba84ab0cae3c0427b8eab1e52076c04580ab010a1e2c09583530c42172419b85c710f21a0c2b18363068233e46558ce105be0bec05a815f170902ae0ed8f291e9641dc1b1831119cd022e32b8f291116274431085c90622108455e8ae91da22b1a00bc009001e015400b80ab0116035406c405980b23ca206cc0851e5204c440c81368117021479481311c16022a049c1991bfe12f46cd408b90322ba2042c5e506ea3ca432b84f70956114c28386711de21a34210817f0d0216b433b8af90bea14f43c5833503060ebc3cd4017802e0214045809301ab3ca40988d9681273ca4098846f01263ca4098828708de22cc4e540939166275a042c68d010a022e0458017802e024c705846f1e5204c457481d313a1024e00b8add17961e445cf40178d1a005c042cf2906223b0a00bcbc715ba) (q (ReplayFast.packedGroup 6 0x1f3c6e5818d006d041e02d804d0aae09044be8189020e064c1f7804120fa3fa2083c18900b601344be82410aae00fc5f28be91ada06b431483ef00820ef42d2810719763fa20d6cd6b1a8a062462b804d00b640c412c8241007e0f040d08c69013603a405b86ef0db2200489485471add068602e82268313013402d903104b209042ab8d6b1a8a031413c8d390b5206240c98d670c12200483e88cf1ade2bd464a8547008217046b287cf1b961f920c9c3c1040906266a2805b009a40c413c8241018a35ac6b685fd031218a4066805d0609062602682c30601044e07b80311b26044a0accc69056e34e4068c5a91f4a3b4a02dcd6b1a8a016c6b386091a3e09a42a580d11a66084c0ac8d6d01e231a415b8d390b5217043e587cf07ea1cac81180030d2d03c630480f10e8e0b4c6e08fee82b3084c134854b224e1f2c3e78dd90e56400c000869681a335ac6a2805b1ace182468f82690a96034415e82b118d234e407cc5a91b8a2382068cd6b1a8a016c6b386091a3e09a431480cd055e0a4452b40cd9ada359c032cc6908160fe4542405b9ad6351468f805b18ae019469980a11ad2181c1108dc70b4e16a46b682b11a7101960188d4504d2152c10986970e4e1cb439783f50dda1b643ec80648143409402640659bce44a4160405b9ad6351468f82690a9601341ef8d650072016c6b4860704421a5c39786d90f4e062202dcd1f007235ac6a282690a9616040328d3304261a5c35a89710e4e1cbc24e8dd90db244a46b6805b05220266124863280b710440368be317ce0adc634900500b615ac1d687830f3e0c9415a8d6280cb018411a8300809b351461580a1009a019412c80991ace03e40688c5704ba03346b48225074e046c63482af0afa34ca08dc0290136445c84680b2819b30ac6a280a1009a019412c80991ace034462b802904ba03e40668d3300a608640ac8d6d0c26064c15b8c690236026c05986eb0dce1b843788793019e10542098e2b1345056610c805301a2315c85887370dc61e4c1d08d65047e3722068c3e9117e359410883a10b6a35a4305858e813309642ae81eb07ba0f946b28c5704ba00b407985af013235b430a82b718d2014404d80b30dd61b9c6e586f107ce35a42b780cf07ee0ad424c409987ca315c07983dd1aca00b40e98d69019a34cc85887330dd202cc04c9078819b1574117807984aa41e2032c04d014230ac6a280651ace03e403c8c57005202ec37586e70da21b841fa80cd01a235a411283a70f260b7414340d1814201346a28c2b00ca01e462b80291ace03e405d86eb0da21b9c1fa80cd01a234e47f6852102b234cc029821904190566309856f0b5a15740f582bd045e1e6c070cda305761262068c04d01423514615806500f2315c0148d6701f202ec37586d10dce0fd406686130de209ec15b88d118d2046c158869900a2026c69984fd043225e416e8413019d033662b8c2b1a8a35b48588d33041235b46a28c2b1ace03e413d82af18d2046c20583f912e901e661580651ace03e41f4828f117e35941d080790792293a03cc02d042208bc699805300f61b7436f8dd90ef20df428e820c80cb0f741f28d6518ae00b407980bb0dd61b9c3688dcb0dc20fd41f38d6900ca34cc0298219216235b403c8d391fda1484106406587ca315c1ee8d6503d615d4117861d073610a41be81030a3e15347f68d6f1a7216bc73c855e809b02846158d451ad6019462b802904d603cc05d86eb0dce1bbc36886e107ea1b643ec8d39019a0fbc02680d118ae09ac01480f301761bbc36c86e70dd61b4437083f50fb234e40668d670c123fbc1588d33043240140d640d19ace35ac6b691270286151c6b487031add033613580d11ada01e637880f300520adc634805101360ac469982190a4a01e4066816103420562068d1292162050c2a485471a6635a46b28d6f045e01341db906d0cbe0382032cd6b014230ac6a2806504b211c40df8d6701a20ac469985b51ad21dd47fd813881a330ac0df8d6701f235b40688dc9042216d46b48541074e0b7c3e087c71bb21e548588427039506fe61583df1aca03446b682b11a661b4c2da8d6881a335942a48c2b0b6a35a4112807da23e0f9c86c82de80cb35ac6a280651ace182403e8a570c5a16d4050407d9a8a30ac0328d6701f235ac30480a1018a09e44a68d390c5218b403e8c6900a2238404f825f0e86086437a85eb1a6603344a882bb03a901f60508c2b1a8a0af4699821901a101966b580a1185635141ef8d650a9201942da8d690c0e089488f897307cd01961ef8d650a9202846158d4504f234e42d480651ad2181c45883e680cb02840628d45185601946b683df1aca0f8c30c807d129a0b3c05080d1847e24f203ec56f0c3202842ab8c2b005a15240f58d4517ca2fa40768cf518d20af42028d3300a60864068839b11720df43c086e500fa05cc0ec81c3037e16c424c40d1814215bc30c8557047e1692032c3df1aca152489487cb0f9e37641fa8dcb21620f9c6998d69045e40cc13c8d3911c2019463440a19856351468f802b043e02840688c57184e07bc0798d6501760f7437586e70dda359c39586d107ea1d2c7fb851d0a3e093c6b6828b056e0ac463490051a65093e079891081a3351468f821f00560f941f48d671aca03e42a783a10d6a0df435687810dca) (ReplayFast.packedGroup 6 0x37641f38d6500b61dd4699405b800208a414c8dc91a720a0462b809d005202e2017cd6d02861f2c1fa8dd90002347c0178d39165a31a41518d33042e123a020c0311bd100be0a187cf0e56347c0978c2b0f96376400080031a66085c4cd900718ae31a4139811c800b35ac6b68001000a23342ab823b18ae016c615897d105634e404e900f0e861bb405c80b7005e00cc0728c951aca0c8402083bd09ea3ba404a405b8002233462b8d6d0052016c11d85570b4e0a641378d3304061d646e481e50ad201246b28c9506e2152418b83091ade00de6ab80358fca18c47c840059ad635b40008d1f000a30ac01b8c57006200d402dcd0f1a7101363b280b8806b347c0008d6d1ad60014615803718ae00c412382991a660a74634809b0a4602e46b386eb022a0f0439580950cfa06346b78035192900de1238d1f0a962f945f48109006e34e40268c69165a1d1436c88cf224e359c1e0830102d60252026c54b00ba415c180839b077a359c6b2912700721dec1be40379a3e152c2d38273053a0a646348d330ad200dc6b385fb224e0fe40c087ca806f091c18d40059a3e152c6b68001005600dc62b80051a660a8c0018c691a72407405840378a9635b4000804d1a7200dc015854b054631a459687410e8a1cac6e586d903f2449c2e18d6707be35941c086430cfa35ba026c54b000600de6998005842a0dfa001c299000301340018065007e157401b8d45000a359c0488d690c16019402d8003009a000462b80f7013234e404e80b70dda1d2c1698211043634cc03090288133157401f827b056e080c634822d034d00066a2860b07d222fc6b28211045a150c1cf8d330ace162c3e087c31bb21de4106800106f90246032805b000a359c001804d1a8a40c41208259051e1e6c62b839b077a0a6c6b2406580b600146b380031a8a347c0328d690c16024461386ad05620adc1f48d3318d235941cf80d88123347c6a280651ad208840028d670122000a032cd1f000601946a2804d0006016c0508d33042600146b380991a72028c62b803101ee02ec37586e70e560fd46bf851f1b61028e6a280a11a66084c1f48d650d6a0e6c124879a8143184c2b785510b5a07b411a879b057a038204cc05b000a359c0018d45155e315c01880f701761bac39586d1056e31a41588d330426110202dc0051ace000c0268d451ada180c02d825900ca00fc2ae8203042208b469980991a7223242d580a28133157401f8203045a34cc8188d69155e315c07b809918d20fe41214099814e41e2032cc27155e1ab202dc0051ace35146b686030006013402d80991ad2028469c85ab00ca0fa445f8d65042208b41cf854305ea34ca050c0051ada016c04c862b0006359c6a2860304f6295a04cc0051ace000c0268d45192640c469c828f00cb16ac62b8fed01ee0274032874280b700146b380031a8a347c02d8d69044202460898c5707d202364808d6480b7347c0028d671a8a35b43018003009a02846998213011a315c1f4805b1aca34e435a839b061d023601880f713ca02ea02dc27d0131005e803908f0165001602680050006157401f8017006f096402d4017800600142ae804d007e07ac1f28c5707ba359401983e11a8a00dc6b686150b5a064c6b48543011a34e404e80b9052a1bac1cd86d1012234cc3658c69020a10147468103089e07340a082bf002d024601f81eb00c208b42bc8091057610bc24c408d809a001401b8d6d032635a4001855d007e0f9462b83dd1aca00cc6a2827b056e080c634822d1bce26746994037800600142ae804d007e0f9462b83dd1aca00cc01b8d3904f6016e11e8202806f02740b880b8800b000c1f28c5707ba35940268d45184e0c440028d6d00060f946138c5707ba35940198d451bce02e4634809d0199001600183e5184e347c62b83dd1aca00cc0268d45036a1c9c3968dd90dda379c05c8c69000a027469c82af1a66084c80140039a8a35ac0838d690c0e150401b8d6700b6315c13580f7000635b40468d330436159c7f88158800715040a181c10fa2000c032c6ed016d016e01b8d671ad6041c6b485411a8a181c02d804d00ca0234699821b0ace034412c8471056e31a436587390f4e162c1cf8d65047a3722068c0f102b1033615b8d38811b35ac6a282bd18d20ac469c847101f1019608380370c5a359c6a28d6b1ad2181c0268d6d0b4e023412c847100ca34cc10d80a38182047463440659ada359c1578064811b35ac6b685a7006e101c083862d1ace35146b48607009a016c01f81eb019a050c051810100ba1f2c36c80250f4a1d340468d330436036c06b841705a5023602e803f17ca2fa4116809120e612dc0b39084806f35ac0838d690a823514303805b009a00dc62b826b021635b40468d330436159c0688d39056e31a40748ff0821735ac026805b020e00dc62b810b1a8a09ac6b486070b4e15940a187cb0fa237641fa87a50dda0624699821b0d96123c2ed8c691a720d540bb4189807e018411681a1012231a4072809b016d042e0268d4504ee06c201bcd6b1ad20f7c01b81890a823514303808d1a66086c2b380d11a7209e411e8632811b01841169028806f35946b58d691a8a35b401b8d330312086c2b285410c0e050c2c487ce806f042c01f8d6b00c208b4048808d073600dc0c4c2590e4211c201bc5410286)))) (q (q (ReplayFast.packedGroup 6 0xbc634809b01ce02cc37586d10ee900be00082ab0005004e0038d690006000468f8013042e0612009c001000635ac0038d69005a004c62b402d8a820a7c69c81e70b5200b468f804505020134108901703fe37246b78d6506e20a946998567005d01360168d1f053e34e42d4804d18560a946998567050208e46e48d65210635bc1528d33053e34e45f982a918d2027c6de87330e7e1de412987e5067204dc64a404d805a347c14082a51a6601346b381390f861de411b83e71b923592026c3df007b1b4c6b2402d854a34cc10b82a51a66159c14f8d3904c616a46f081c8800f35ac00180010c3615bc0028d33000e315c01e859b005a0004001829f1a72099404e8029009900f60008003000a34cc0038c571ad6347c13680351a8e34e201ac001053e000a016cc2b03260ef41f74017813a099405c401384da266c39686ed00820ae2003c56f0c3635ac4668d1f053e34e42d48263002e084410a8c2b055631a402b809f0f721d0400380131ac9001e01c8006802f233468f829f1a72098c2b7861b055631a4246872708fa07d46158d65048e004e1de8554800b000c1528000800700046b6800500060b5461580131ad2005c699821d005a315c0d480290da6404c6b2873307ba1ba46b380f5016500b62b28c2b07ca0fa46b38d65223e17fc2a1892107cd005e0098d690002001400182d518560a0c11488bf1b92315c6b2911f0352150c7fc80e70495004e0008005000615741418d6d04761d641018dc90092359464a8371002634e40f385ab002e34cc2b48119061235bc6ab854d0069005e001800500020a0c2ae823b1ecd004e001800500020a0c2ae823b00f1000e0028d6d0002347c00980171ad2000c699802d18d20a7469c826118ae0f941f480371ace35943bf85ff073e1f1c489402d9a3e005c6b480031a66085c2a281e3000a35b40008057200e1ccc3748779006e315c0d48031005a02cc0fb80eb05ee359c67a83dd1aca0dc41c086cd08b6048c0998c95007a054a01bc54507ca0fa46b38d650072082a001cd6d002e35a468f85450026001400080031a72098462b83e507d2359c6b28039073e0df43bb87a5027900b66b48c2b12a6039c08d83a7223e0f746b340178026347c01680051ada000430f80171a6600dc69c826118ae0f941f48d671aca0144615824700c901462a78039042a014c1d09103200500de00080051a3e00b400980171a6635b414e8c6900ae00dc62b81a90062018405986eb0dce1b443789007019e08541fc805080c3039c0758051985640b46b34037955e001200bc5510c3e35b41518eb718d20e6c14c8d3904c2027c62b83e507d2359c6b283f90072153c1be87770de2005c8128c2a802f014407780ce8027347c00280371ad215140308d39002634cc10b801718ae01047dd8ff4802f0f941f4808d1acd004e002805b185635b42d5802d0002005c1f282a30076042400980c680b704bc39686ed0efe01041f3805a80c3347c01b8d690a8a00146b68001053a31a40018d33042e401c399872903ea3fd402dcd6507d2315a01bcd1f005a00146b680010c3e00dc69c85ab00b608440308d33042a30ac032801798ae06a400b406582120b92030c0050aa2000430f8d6d05463adc634839b165a1d043a18dcb0dda010462b83e91aca00e42a7837c80b734e46b68633048e08cc6158d330c72404c62b873307d21ca40fa8d64806f00040028d1f1ada0a746348037053234cc02b83bb18ae06a401880b90dd61b9c37880071aca0f746b383f901d6033a003cdcb0e56078c1b8854f0702001c0fc845b024604cc17b890f192900de68f802d00020a746348d6d185600ac01b8c5701621bac36882e90c66401c0bf40378002001414e8c6900a20f941f480031ace359469980ef0742154a016c0051ada000412c828904ea315c69c81a90b56005e2808040800b35b40008d6b0b4e001412c8017005a34e40f3826504c6315c68f88cd210608e476e8c1b1ad235bc6e4853f0aca00dc6b2402d84b235ac2d3802d047240c476e8c1b053237246b4853f0ac234cc6b285651ade079401bc371005f0c541848037192900b66b58d1f04da0eec62b4017800a09646b68d6b0b4e0004615805b002e34e40f3826518ae01144668d690a8215942fc80611aca447c017802d1ed6084480b81ff1ade0c243188d5680c323346b48dc907be08a46b38d33074e03fa00bcc2b1ad6169c00082991a6601946b485410bf20874017807d18ae00a40308c6901ce026c00b406580020a64699805303ca23342ab823b0eb2315c1018dc9005201246b28c9506e20a7463480e7013602cc3758dcb000e1f940928d6f0616355a02dcc2b000a35b46b585a70002347c2a5826d04c6315c69c805b1a6608540328d690bf200bc03ec3df053a0c346b340659ada15a410a8d6b000a098c69c826d18ae00ac2a585a700c231a40fb90070e6601946b283df1ace17ec06040658ef20bdc6b5826d18ae152c0f185a706e204fc1c087a11ace116c31f862f07c635bc0528e7080c30a74000405b9ad6001468f8263000634e2017cc2b00fa3592002cd6d1ad600040028d6902861f2c3e783f51b9600bc02d8c2b00c234e4596900f18d2027462b82810239018611c882b04de15842b18d6f1aca1f9418a8c9480b700bc6b681430fa21bb43e78dcb0f96) (q (ReplayFast.packedGroup 6 0x5741a7886b10d219c40328f57151e1a4c1b287551bc60b14208811e80a3022c0329133001226bc38589bc808b0024038807b00fa28dc53b89c3129e0114028407d80fa022a03dc00900e201ec51b90eb138501ee03d808b801228b487589b680f72c6c03d4071866601c2041c4e30cd901f689984e50012249c22b89c080cb0cc403240718ce2002404b83fd00e229d453b8a6f083243cc3db8773212a0cc451e40718012025c33883fd00fa01444e180710832128c454851480fb19c41fe809700f700241a69133138226ec20c80739caa43ca032c7851fd1017e05e81e100c901360048a94807b09641a3403b82c6417201ac0b517e1004e0048035002612cc7f1810309e20f6c01d880b00f500ee039801309663f8c3ee803b14de060c542403b89e2004c2598517082200d4039803b05a219c47ee8769012900ee03980cb006a004c2598fe3020613c428b84110fba22e44328a8114ea19c40d18fdd052e1be4349869500c63e0401e859d148900d6039801309e20f6c01a89510f22250a01ac4f100260f6c0e684b30fba3f8c0398035117200ec04c88b9002613c40e684b30fba3f8c03983db006a00ec16890bf009900ee5409137151a127401d403580fa00d44a8805f129d01f685f809d01320b44026c04d15f501ce00984b31fc6040c27887dd039a0f6c03e884900e601ee045801306660d12039ca3505a228bc4f78a38802719a4009407180122a1a028c009153100f6189885c80772a1454d8a3500e629d2009c0130ce213c425885170a36075c2088fe31f1a22e4004803b1376249c4dc89c1136e0e44168834d026a00f46fc89c2807b0dac3b4876f0f1a3c1c1fd861109761604041403b801213c425885170a36075c0098fe308223e3445c803b00f6251c4a684a502c20e5c49e8df906620d1201dc01309e212c428b851b03ae10447f18f8d117237e41a2803b00a2002453681611d761db4749803d00e20cc40d7403d82f605f424f8131189629f201dc009150a2a040d584a502c202841e3865d0e1a42a442e4013802612c47f18f8d001226ec4e2892714b22702009c009002612c47f188b90076067c01e8941011a0d6c4a8403d85a200f201dcf8d11722a0454d81ab14ce12943358e4106aa1c1c3ab87d314e9004e2588fe31f1a004c0d2803b001226ec4e289c1033e26dc03081168077004c34c81a509fa12c47f18f8d117200240cf803b00c200f44a880579d1e023201ec03d17ba2a0a01ec47f014900ee01a8a81153606ac16484a50981004e7c680130012270c4e2892703e62702009c00909623f8c7c680a300263a444a840139f1a12c445c8fe3014600ec02b8fe902623a44009819f013500ee7c688b909623f8c051803d00f6251c4a882e7094a0e44228803a807b3e342588fe3014600f47488a90807b22e47c684b11fc6028c01e8e9100a22a0a01ec4b11fc63e3445c803c814b296453d403d893e11445428a81007a2a6a051c94f150e2a7452c8a988143040c43280ae813f05841a68bda80a30b44028409d801205e204dc00912a23f144b540998012251c1688009032229ba04ac35306d502460048a30811b00244a1407d801224ea03dc009128901e66698c4701e6301a039c1a3187d01967e6825a80c3002416582d1127d017e00490ff05a2250c3c8893a80b7002416782d11279015e7488a9a80a3058477b83c6809b10744ee404585a201060ae8fb4807b0e4401dc4ff0cd63a1c72440398012218201bc37706f205d2006c00d05dd001e003857e806b00244a64033807e41b2018c4d10dad00be2698ef4805b0024522402b80122a4a000c0090001000e29c8379090a000a014c4b9066d005e22985b2802727140398a82800f121c34040058386077a001c377080100060008003000e185c2d6800505aa0a0c2ae8c2b0ba6005c6b48013043a0612009c0010006001c30b8005050615742d685d3002e35a416a8c2b0026315c0d48029054a34cc029802b07ba359c07a83a70166423403d402b8002000c003800505060b5461586170aba16b42e980171ad20a9401e8d32802f15bc128401385aa30ac1f488cd117e35946b48229032e150c1f389a11a6500160018001000e185c5f28be91a3e0014108801318560a9469982171ad215441da879b07360f0c1de867b1aca125c01a80390a9e0df469c87810dde005c62b82610081005e01d810900bd004e68f82150309001668f8007000600040028c2b006a34e40098c570062098402086eb0e5635fc0fa85451aca35a412383bd0f35004e1528d331a3e0a2408482ab18d2004c6b48567006e44446de4013848e40aa002cd1f000600040038617000a34cc02980131ace00d469c801718ae0984020805b0dd635a437085510ade1e4c1cd8244802f014c01583e91aca153c1d0837d0f021b9403d80ef0391004e68f800707ba0f946b28c570a9e00d469c826100823eec7fb4007800600046b580071ad215040168c5700260114108802f1856005c6b383ef0c0a158c6e4882b20fa096416d8d38802f000c000802f185601141088d6b000e35a40168c57022a0aac14f8c691a72026c13290230e861bb400b8033036208c2022c001000635ac0038d69005a315c1528d330ace0a9469982ab18d20a7c69c85a904ca3782017c0071ad200146998001000635ac0168c570052) (ReplayFast.packedGroup 6 0x40c1ba807d03c2007c21287b70f621bfc78380710baa18442c084cf0103023c039d07f10b101c608180550726032407e885880c30024406401f80fa055c25184250a1d000e29c853b0a5e01c400f82f700122034435800302ae01f487c8e9110ce21bc0888582803f01c403084b90206002443588530a32008c00480190022007c1ba84ad010201f4039884b0e16215a038c00900c23884038807d0d32040c406884b0e2e0d4c7c4886f0ce23774041886680e30184710807d02ae1a643a88009011a21ba030c06100e1023638b849b1e9e215a039c0090ea223e2038c1dd0007000c081837506f20fb2001c4b90206000c04680618022008c29d8751003a074401b815700fa1044004886f037a215a001c0110972040c2828455004614ec1bb851902ae01f400181690ea2007475a8f9f0012125c01b85d510de21640cf8667082201ca001c4b9020614640ab8061015214e429d852f0eba1214001840701921044004805100e102367f181dc80e712841df4071901a3f944314061820610b42f6840680a320341688866809f01c478f4031a24632d2015c009013200ac52a84b10c8e0182015c061009e011c0188097149a0144514803100560254183402b909a00aa028c031109a01cc52b805100560c1a028c09b12f500c65268a51013a104c20c8a4f14ae167c04689b31dce28a40188fcf1b5a014452d40318822018418390d51c96172477d82e3021a00c2046ca510832295c2098a4f0b3e104403080930112008404683c90922361c1bd87ad0b22118431d89e6813b126c251808d012626ca04dc061094612844d98433149d025e52b841f1d46293a04ac4e5064501ce0308419083e294475c8a4e809f42d40278a5b012a01cc18380851cae023204ac9b3012a28a41a4808d0e16293204ac83b00c1013e3358061109a42d44d9809509361284027808c812b1acc0308095012e14547c38a28812f073c171409589ca1fea030c09d14aa018449f80971452026c52d84af0f56341c04a8a4f084a3ac452b409b812e28a404e8a5500c224fc2f98ef1149a0c1c1a781451d3a437419a89b2812f018404d8097013a2954030893f1a0e3e7c527409d889a018204dc35f14b5018604d80610a4e183204dc06109fa026c7488a5a81370184009836103d22932030ca51127e295420d806114b6025404bc7ab1c9a3dba04acf7f21e6341c04683071ffe293a030c93f14a2295404a8a29012e294449f8a5508360254514809914ae01841b687710ca237e4879830681330d34526409586a606e2049ca51109a106c209893f009f013c527408d8012294a045c00910a101d606e807480ff136426a8573091101de0048a6a806b314401a80ed01e630d2006c00d0b2d01b603b806d1a5a057a03bc06d1826084c60e406d984634b46894065802a0532001c52f000500be25c810f0ce24424017868080bf172c1708445018a00c41c2402b8056392a026c2fd017d011e00d8340808b006c1a240418a76024a01cc68f024100be2c9819a805722640b7400f89ee003a00ec0e30206037a00dc02f00561034199802f00260114004833f14aa00744a582c9005629cc4df81e10cb20cc45218065013e28cc53f843d003500760098045001229cc54b868b06a200ac01c807d003a3d4c51981a31b3500760098045001226fc0158013005e01140048a73067e295401c807d066200745218065146500ae199802f00260114004833f14aa00ac1658a73137e01040178df9005e004c0228009067e295401582cb14e607f454b4041808228ca022c02f008a1a347a48046808b0024017819f008a29e40ad89b71cae11bc5384045805e0cc419f83330012011402682c71366056c52d404d801226c40ad8a48808b0024026876900da393479481311e7e0112023c33300ee00bc5938df9008e0d2c045805f06d101de0048077136e056c53c4077801200bc19f819f06d21da40368e4d1e5204c479f8a5b15360b2c022406d8ed21dc472686511b0e0cea02fc0090ed21dc46dd86511b0e28c470a89bc809b00241b5835114b6421c5244047805e0cfc7ad8f28808b00244e284a30b45007632c84f90b9211140568f0509be00c434780c30fe6385c2e7401b89f2172444c8f0509b600c41f5801d0036011c06f8270805f004c022804d00be0114017806c80e30d5c038405f8666002402f8045805e004c0228e9100ed01f6004886280f743ac4e2404580f600bc748804480f70ccc0ce802f001244cc4e2407780122a5a038c7690fbe36ec72684bf097a410a036c0091539017e0ad89c2808b002453c402f808a00bc009804c805f0024022802f002629ca017c0450012004c19989bf00be025c036802f008a002400989bf068e00ac03880090026290c1678e61146501c60048013146600ac0fd8163069e1a1c00480131f6a28ec43982c505a21c74126894b1c660d240628a8b052613a43fe406d805e0114004801300bf3b9c519402f805e01140048013066626fa017c045068e004c015868700120cc452190950ed61db47198e9300e22a2c274869f0b72127c004801310c621840b981610dee05ec4a5806d00ee031453f843f07de00bc1c3836100bd01c60098fe901a604c403f8a7e80cb0d3c1638e0680a318ec3ad404586660d1c0048071008a01444e18a77146e38546dd87690346))) (q (q (ReplayFast.packedGroup 6 0x3400c803b004a024c008800f00fe007402f8363036e016a00ec01b002a0cd400680390972007c3388ef10d02155c242401985e6003c00d80950142019200ac047001e012c00d82f10c6e0272008c3350972006c00f800f1e0200bc008804700aa00ec00c850902d200fc0048025009a01640e2818b031e3ca400e808305de01b400a820e80230cd4179801b003e12e40178f01008e00ec008802b0032024c266802500ae05a402681c5031e00d202ac36320ca003c00d807715f2018a026c0590036007c15982bf0c4a3bfc314867b09ae019c24b40198036007c25c802f005600fc01d802516b2062c00c403f8012067a012c4d30291006619a86990036007c25c802f0022015c0158019001e240c035401982d205cc00d801f001e0bcc39a800d012601746f98019031e00fc59b802500a9006600c8079009a03cc048404d985a30bc0268c2480f3316417e8c5280332fec00c8c8680bb062c0c680788057006c00f84b9005e0cd40088057001e004c0ee906506c6017467c80d519c20bcc04982fd00f2063463a40118036007c015400b801200445168a3900160cd404340919a9a0bf469f408f801200444d7813b0121019e03383b108060e62044c16d02d2124a041c0131486395c520406581120192021c319008a195c0a88047000a142419a8321031a19f400f80510cfe1a8c31d81310012067c047809b00da416415680a70086020a04dc00f0026029451e8a4109c60c0a047c319008a195c0a88047000a1a8c0c586a5011e026c26e81291bca0fca054c05910fd029e00a8459024e4212029ccdd1a0233fc65f8053181502960048a42814701640cc409b82d207141538b5880b30164000408b9a4a343410e8c128113028c1328d7d1aba0bf464e40659a6e320c17e8d3c80bb12e409682ef05e2194c032866f13cd0166023808a80af015c0048950804b0174012405380a60162034c01f00a1016610d8164800f19cc003402f8d1a043c77786710d02184c354801b005e43b2002c4b900e2006c00f80450c9a195433e8679014a2c9c832809b000a022400d9059012603ea002c03b0036007c009806100be01640028f2080b301645f68beb0af201a204dc0450036007c0528b2720ca026a052c05106c5026e0c7818d003601c40198653001e338465582f918e90226004808680e30cd431d80710cae0112038c00f002600240088a33135e3914048402980521a02035c07100d5021e0088a26810b18d40c340818296322203dd0652125012e00e818b0045007600e8d190096357a03bd06506c635e469182fb1ab501c60388d2105fa345a038c2ff05f23562035cc8d18f60bec64b40639af2348c17f8c98809f24c465a404b85fe323a01dc08100890086018800e803303cc61c401180120064008804f0042292401d8335138900ee8758010804300440278019001200ec4a8802100f500ee008804f00320d4c004804b00be0b341b290a30ed21dc425f8dbb08f619443dd8147151210c45414021802200640278163001200847da8a788043004400c804f0012006c16282cf153600ec5418089042201ac010403b9f520046008801986a6058c70080450012006c009808514e6395c5384011802200240098a96802319ac01d400f801e004c00d8010801f011400d8009003e018c2718a630956195c450807100323c04020800e80e3006c004806309c6298c0428077097629741a880471ffe297c0388a61013625041688e431a0d01c623685d910061e3c826406380360024031807714962972031c0630366006c042808680c7006c004807114ba011c02280a50032029c53580630646138c53186570139029e00488f71c46107c2718a5f1ffe298a052c01b001201c40e3804f14d5021e038801b010e01dc6fc8044810f006c0048a5d010e298a038c01b001228aa00bc071002d028e62a8c3b05fa317203fcc891a820bf46a8405f801201fc7478a748057017c01540a184b242f204fc2591ced0276103802a8137418401540998fd200aa04bc2590f7d0186030802a812b09640aa409384fe00aa047c2850055023612c820081170b640154083852600aa023c259008d02062e8802a80ff002454d407d801224f2001c00300fd01d600180aa80bf000c02f4073800602ba038c00315fd0186001904e80ab000c1e7405180063612020c003091100960018024803f007c0048854803f022c00f81f1008a3a02011ccb519ca0bec682401f801221540118e8f003d00de4bf90e680472c9c1a58df9001221247048854803f0024436401d8a6214aa00cc00914cd00460048a64800b0b5c01540038006040c217853b0022008c03a80368007000c03e8f8d0039000e00e801f000a000c02880411021000e002850b0006004400c801d078a023c00f80510082077c83f8880800b0014412801d078a23f400f850b0006004400c808f00c241fa002c0710a16000c0088019003a0f14047801f0a7214ec297811100aa16dc0028081001201ca040d133102d01c600e810306ea0024604886a80c301040ef405189460d5c3d985e7100a1ae42ea840700aa104406481bb0a29007e001801e803b000c00e801f8012209a00ec003002200640308009003a12c425a81e10101007600f800302060044011853b06ee14646da801d03ad007e030800910ce006400880510006) (ReplayFast.packedGroup 4 0x13dc2f2812b0e6a008a006c049123d002e23484670256008a002c00b010a002c19a80110c76004c022865700320014052802d001a01f400490f9006e117452040058032002c19a8015064212e400d8033002200140b48195008a0c74179801f00a2017c02b803f059e00d40e18d4e8033002c19a867d002a0114326801b0ac2023401d801f00c1005600c8011001619f419a80210316063c02286570caa193400981dd0036007c0078073007e002400e909101060a84007808b182e005417c82171935008601080430015007601d801b003e00fc0048061001e017c04082cf01050066008800b0cfa0cd400d801f007a1a8c32a864d003a062c0548018803b002c01e86a3066a00440518267001600f435183350022028c0078027013e00c200cc0a3001e025c0404015982e0be4640822317f10046022800b066a12e400d801f00220c8403a8004802312e40058011002a003c0a7804300f5005600d801f06c6010c03a40118016006c034400d8012026a002c00b008e0012005c04500220074593805f00360cd400a8257001a006401d8025001600fc0078d791ab60bf464c400b83162d64005401d80360cd400a873505e6004425c801304ae003400c803b004a00740c687a9009200a445d911d0ce20d8c0db8098803b0cd400a82570036)) (q (ReplayFast.packedGroup 3 0xd840014005803620d4001c0050016011445084f50956114c284801b003e3ca432b80470112027434880410006005c2bd8577000d001600280130012003c0088015001a2a4200ac0090026127c00a806f152d0056004819f1cad003e00280090026003c008c9bf137a1c144e2400f803600240078013027642bc006c15b1515002e002800f0036004c0ed800b02a2023c63b400b8022002c006807121d1002e009800503b6003c0058071009d002e009800503b632d410884ab08b6003c00d800b19fa179401e8970801b004c00281db051a006c11b800d045608f40294011802600140ed804509560014007801b0cae) (ReplayFast.packedGroup 0 0x800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24599 : (runProg 6 (evenMask 217) (s24599,get4 s24599 0) p24599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h64 h78 h87 h91 h92 h93 h96 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R Z5005 u93 93),Z931,Z931⟩,⟨Z2021,(R Z6766 u16 16),Z2021,Z2021⟩,Z2847⟩,⟨⟨Z167,Z4220,Z167,Z167⟩,⟨Z1133,(R Z5161 u78 78),Z1133,Z1133⟩,⟨(R u43 Z2224 43),Z7210,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u124 Z3099 124) u128 128)⟩,⟨⟨Z380,Z4652,Z380,Z380⟩,⟨(R (R Z1328 u28 28) u30 30),(R Z5341 u93 93),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3415⟩,⟨⟨Z593,(R Z4827 u93 93),Z593,Z593⟩,⟨(R Z1756 u38 38),Z5643,(R Z1756 u38 38),(R Z1756 u38 38)⟩,Z2628,Z3641⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1002,Z5050,Z1002,Z1002⟩,⟨Z2067,Z6824,Z2067,Z2067⟩,Z2885⟩,⟨⟨(R u1 Z207 1),Z4296,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1179 87),Z5195,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u43 Z2247 43),(R Z7293 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z405,Z4720,Z405,Z405⟩,⟨Z1353,(R Z5432 u93 93),Z1353,Z1353⟩,⟨(R u49 Z2495 49),Z7466,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3464⟩,⟨⟨(R u45 Z631 45),Z4893,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1850,(R Z5739 u93 93),Z1850,Z1850⟩,(R u124 Z2672 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z5082 u78 78),Z1031,Z1031⟩,⟨(R u102 Z2089 102),(R Z6919 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2963⟩,⟨⟨Z285,Z4446,Z285,Z285⟩,⟨(R u87 Z1196 87),Z5245,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z2306 45),(R Z7320 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z483,(R Z4755 u78 78),Z483,Z483⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z5479,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2523 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3521⟩,⟨⟨Z756,(R Z4917 u78 78),Z756,Z756⟩,⟨Z1882,Z5841,Z1882,Z1882⟩,(R Z2757 u38 38),Z3793⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4170 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1101,(R Z5120 u78 78),Z1101,Z1101⟩,⟨Z2176,(R Z7055 u16 16),Z2176,Z2176⟩,Z2989⟩,⟨⟨(R u87 Z343 87),(R Z4536 u93 93),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1243,Z5301,Z1243,Z1243⟩,⟨(R u109 Z2328 109),(R Z7345 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4783,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u87 Z1618 87),(R Z5602 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2557 113),(R Z7770 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩,⟨⟨(R (R Z829 u78 78) u96 96),Z4948,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u102 Z1983 102),(R Z6458 u30 30),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u87 Z2817 87),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3976,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z5010 u93 93),Z936,Z936⟩,⟨Z2044,(R Z6773 u16 16),Z2044,Z2044⟩,Z2856⟩,⟨⟨Z185,Z4232,Z185,Z185⟩,⟨Z1137,(R Z5177 u78 78),Z1137,Z1137⟩,⟨(R u107 Z2229 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z391,Z4674,Z391,Z391⟩,⟨(R u92 Z1335 92),Z5351,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7402 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3433⟩,⟨⟨Z602,Z4834,Z602,Z602⟩,⟨Z1772,Z5649,Z1772,Z1772⟩,(R Z2650 u60 60),Z3660⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R Z5058 u78 78),Z1016,Z1016⟩,⟨(R u102 Z2076 102),(R Z6851 u30 30),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z2890 u128 128)⟩,⟨⟨Z247,Z4344,Z247,Z247⟩,⟨(R u87 Z1183 87),Z5206,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u107 Z2270 107),(R (R Z7298 u16 16) u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4734,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5441,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u113 Z2506 113),(R Z7503 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3489⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4899,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1859,(R Z5745 u93 93),Z1859,Z1859⟩,(R u49 Z2688 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1035 92),(R Z5087 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2093,(R Z6925 u16 16),Z2093,Z2093⟩,Z2971⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨(R u32 Z1215 32),(R Z5264 u93 93),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u45 Z2311 45),(R Z7327 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3263⟩,⟨⟨Z501,(R Z4762 u78 78),Z501,Z501⟩,⟨(R (R Z1571 u78 78) u96 96),Z5492,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2528 49),Z7663,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3546⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨Z1886,Z5855,Z1886,Z1886⟩,(R u102 Z2774 102),Z3800⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4182 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R Z5125 u78 78),Z1108,Z1108⟩,⟨Z2201,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2201,Z2201⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨Z356,(R Z4547 u93 93),Z356,Z356⟩,⟨(R u27 Z1255 27),Z5306,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u45 Z2335 45),(R (R Z7363 u16 16) u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3373⟩,⟨⟨(R u107 Z545 107),Z4793,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R Z5607 u93 93),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1648 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨(R u49 Z2588 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4960,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1988 102),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2821,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,(R Z2865 u64 64)⟩,⟨⟨Z190,Z4240,Z190,Z190⟩,⟨Z1143,(R Z5182 u78 78),Z1143,Z1143⟩,⟨(R u107 Z2238 107),(R Z7257 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z395,Z4688,Z395,Z395⟩,⟨(R u92 Z1345 92),(R Z5372 u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7429,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u92 Z610 92),(R Z4853 u93 93),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u43 Z1789 43),(R Z5723 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2654 u60 60),Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4080 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1021,(R Z5067 u78 78),Z1021,Z1021⟩,⟨Z2081,(R (R Z6862 u64 64) u128 128),Z2081,Z2081⟩,(R u49 Z2902 49)⟩,⟨⟨Z268,Z4352,Z268,Z268⟩,⟨(R u87 Z1187 87),Z5220,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7303 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R Z3210 u128 128)⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5459 u93 93),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u113 Z2513 113),(R Z7534 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4905 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1869,(R Z5752 u93 93),Z1869,Z1869⟩,(R u113 Z2718 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4138 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1065 u23 23),(R Z5095 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z325 u23 23),(R Z4528 u93 93),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u32 Z1221 32),Z5279,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u109 Z2316 109),(R (R Z7334 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3322⟩,⟨⟨(R Z508 u78 78),(R Z4767 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 Z1576 32),Z5497,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2549 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩,⟨⟨Z810,Z4932,Z810,Z810⟩,⟨Z1890,Z5862,Z1890,Z1890⟩,(R u102 Z2780 102),Z3816⟩⟩,⟨⟨⟨Z158,Z4190,Z158,Z158⟩,⟨Z1123,(R (R Z5142 u78 78) u93 93),Z1123,Z1123⟩,⟨Z2205,(R Z7176 u16 16),Z2205,Z2205⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z363,(R Z4551 u93 93),Z363,Z363⟩,⟨(R (R Z1302 u91 91) u93 93),Z5314,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7367 u16 16) u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3382⟩,⟨⟨(R Z559 u91 91),(R Z4802 u93 93),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5624,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4965,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1993 102),(R (R Z6730 u64 64) u128 128),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u87 Z2831 87),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4025,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z995,Z5045,Z995,Z995⟩,⟨Z2057,(R Z6797 u30 30),Z2057,Z2057⟩,Z2872⟩,⟨⟨Z194,Z4252,Z194,Z194⟩,⟨(R u87 Z1175 87),(R Z5188 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2242,(R (R Z7271 u64 64) u128 128),Z2242,Z2242⟩,Z3158⟩,⟨⟨Z400,Z4704,Z400,Z400⟩,⟨(R u92 Z1349 92),Z5411,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2483,(R (R Z7443 u64 64) u128 128),Z2483,Z2483⟩,Z3458⟩,⟨⟨(R u45 Z622 45),(R Z4858 u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1833,(R Z5734 u93 93),Z1833,Z1833⟩,(R u124 Z2665 124),Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R Z5072 u78 78),Z1027,Z1027⟩,⟨Z2085,Z6909,Z2085,Z2085⟩,Z2942⟩,⟨⟨(R Z272 u38 38),Z4366,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u87 Z1191 87),Z5240,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7308 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R Z3235 u64 64)⟩,⟨⟨Z472,Z4750,Z472,Z472⟩,⟨Z1477,Z5474,Z1477,Z1477⟩,⟨(R u113 Z2518 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨(R Z748 u16 16),(R Z4912 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1876,Z5806,Z1876,Z1876⟩,Z2734,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4156 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R Z5100 u78 78),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7014,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u87 Z334 87),(R Z4532 u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1231 87),Z5296,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2323 109),(R Z7339 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨(R u27 Z1584 27),Z5502,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2553 113),Z7710,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩,⟨⟨(R Z825 u78 78),Z4937,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5871,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2795,Z3823⟩⟩,⟨⟨⟨Z162,Z4203,Z162,Z162⟩,⟨Z1127,(R (R Z5147 u78 78) u93 93),Z1127,Z1127⟩,⟨(R u43 Z2214 43),(R Z7193 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨Z372,Z4616,Z372,Z372⟩,⟨Z1315,Z5322,Z1315,Z1315⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7375 u16 16),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3392⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4808,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5638,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩,⟨⟨Z908,Z4987,Z908,Z908⟩,⟨Z2006,Z6750,Z2006,Z2006⟩,Z2841,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R Z5006 u93 93),Z932,Z932⟩,⟨Z2029,(R Z6767 u16 16),Z2029,Z2029⟩,Z2850⟩,⟨⟨Z172,Z4226,Z172,Z172⟩,⟨Z1134,(R Z5164 u78 78),Z1134,Z1134⟩,⟨(R u43 Z2225 43),(R (R Z7226 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3105⟩,⟨⟨Z382,Z4656,Z382,Z382⟩,⟨(R (R Z1330 u28 28) u30 30),Z5346,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3418⟩,⟨⟨(R u92 Z594 92),Z4831,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u102 Z1768 102),Z5645,(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2640,Z3652⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z5053,Z1005,Z1005⟩,⟨Z2068,(R (R Z6828 u64 64) u128 128),Z2068,Z2068⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z221 65),Z4310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1180 87),(R Z5197 u93 93),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u43 Z2249 43),(R Z7294 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3202⟩,⟨⟨Z406,Z4730,Z406,Z406⟩,⟨(R u27 Z1371 27),Z5437,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u49 Z2496 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3465⟩,⟨⟨(R u45 Z634 45),Z4894,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1852,(R Z5741 u93 93),Z1852,Z1852⟩,(R u124 Z2674 124),Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1032 92),(R Z5083 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z2090 102),(R Z6920 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2965⟩,⟨⟨(R u102 Z286 102),Z4450,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u87 Z1197 87),Z5246,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z2307 45),(R Z7321 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z489,(R (R Z4757 u78 78) u93 93),Z489,Z489⟩,⟨(R (R Z1567 u93 93) u96 96),Z5480,(R (R Z1567 u93 93) u96 96),(R (R Z1567 u93 93) u96 96)⟩,⟨(R u49 Z2525 49),(R Z7655 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3524⟩,⟨⟨Z758,(R Z4919 u78 78),Z758,Z758⟩,⟨Z1883,Z5845,Z1883,Z1883⟩,(R Z2759 u38 38),Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4172 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R Z5121 u78 78),Z1102,Z1102⟩,⟨Z2177,(R Z7056 u16 16),Z2177,Z2177⟩,Z2991⟩,⟨⟨(R u87 Z346 87),(R Z4540 u93 93),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1246,Z5302,Z1246,Z1246⟩,⟨(R u45 Z2330 45),(R Z7348 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4784,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1621 u91 91) u93 93) u96 96),(R Z5603 u93 93),(R (R (R Z1621 u91 91) u93 93) u96 96),(R (R (R Z1621 u91 91) u93 93) u96 96)⟩,⟨(R u113 Z2558 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4951,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1984 102),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2818,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3978 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R Z5011 u93 93),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2046,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2046,Z2046⟩,Z2859⟩,⟨⟨Z186,Z4234,Z186,Z186⟩,⟨Z1138,(R Z5178 u78 78),Z1138,Z1138⟩,⟨(R u107 Z2230 107),(R Z7239 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z392,Z4676,Z392,Z392⟩,⟨(R u92 Z1337 92),(R Z5368 u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2435,Z7406,Z2435,Z2435⟩,Z3434⟩,⟨⟨(R u92 Z603 92),Z4836,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u102 Z1774 102),Z5652,(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2651,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4062,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1017 92),(R Z5060 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u102 Z2077 102),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z2891 u128 128)⟩,⟨⟨Z249,Z4346,Z249,Z249⟩,⟨(R u87 Z1184 87),(R Z5211 u93 93),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7299 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u65 Z440 65),Z4735,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 Z1383 27) u28 28),Z5442,(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R u113 Z2507 113),Z7507,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3491⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4900,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1860,(R Z5746 u93 93),Z1860,Z1860⟩,(R u49 Z2694 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R Z5089 u78 78),Z1038,Z1038⟩,⟨Z2094,(R Z6927 u16 16),Z2094,Z2094⟩,(R Z2972 u60 60)⟩,⟨⟨Z309,Z4466,Z309,Z309⟩,⟨(R u32 Z1216 32),(R Z5266 u93 93),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u45 Z2312 45),(R Z7328 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨Z505,(R Z4763 u78 78),Z505,Z505⟩,⟨Z1572,Z5493,Z1572,Z1572⟩,⟨(R u49 Z2529 49),Z7664,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩,⟨⟨Z775,(R Z4926 u93 93),Z775,Z775⟩,⟨Z1887,Z5856,Z1887,Z1887⟩,Z2775,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1111,(R Z5126 u78 78),Z1111,Z1111⟩,⟨Z2202,(R (R Z7151 u64 64) u128 128),Z2202,Z2202⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z357,(R Z4548 u93 93),Z357,Z357⟩,⟨(R u27 Z1266 27),Z5308,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u45 Z2336 45),(R (R Z7364 u16 16) u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨(R u107 Z547 107),Z4795,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),Z5619,(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩,⟨(R u49 Z2590 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4961,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1990 102),(R (R Z6626 u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u87 Z2822 87),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,Z5041,Z990,Z990⟩,⟨Z2054,(R (R Z6792 u64 64) u128 128),Z2054,Z2054⟩,Z2867⟩,⟨⟨Z191,Z4246,Z191,Z191⟩,⟨Z1144,(R Z5183 u78 78),Z1144,Z1144⟩,⟨(R u107 Z2239 107),(R Z7263 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z397,Z4692,Z397,Z397⟩,⟨(R u92 Z1346 92),Z5402,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7433 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u92 Z611 92),(R Z4854 u93 93),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u107 Z1815 107),(R Z5724 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z2659 124),Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,(R Z5068 u78 78),Z1022,Z1022⟩,⟨Z2082,(R (R Z6873 u64 64) u128 128),Z2082,Z2082⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z269 u38 38),Z4354,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u87 Z1188 87),Z5221,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u107 Z2275 107),(R Z7304 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3211⟩,⟨⟨Z469,Z4746,Z469,Z469⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5460 u93 93),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u113 Z2514 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z724,(R Z4906 u78 78),Z724,Z724⟩,⟨Z1870,Z5798,Z1870,Z1870⟩,(R u113 Z2719 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4140 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1068 u23 23),(R Z5096 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6984,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2978⟩,⟨⟨Z328,(R Z4529 u93 93),Z328,Z328⟩,⟨(R Z1224 u23 23),Z5283,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 Z2317 109),(R Z7335 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3324⟩,⟨⟨Z509,Z4769,Z509,Z509⟩,⟨(R u32 (R u27 Z1578 27) 32),Z5498,(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,⟨(R u113 Z2550 113),(R Z7697 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩,⟨⟨Z812,Z4933,Z812,Z812⟩,⟨(R u45 Z1904 45),Z5864,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2782,Z3817⟩⟩,⟨⟨⟨Z159,Z4194,Z159,Z159⟩,⟨Z1124,(R (R Z5143 u78 78) u93 93),Z1124,Z1124⟩,⟨Z2206,(R (R Z7179 u16 16) u30 30),Z2206,Z2206⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z365,(R Z4552 u93 93),Z365,Z365⟩,⟨(R Z1304 u91 91),(R Z5316 u93 93),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2358 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3384⟩,⟨⟨Z565,Z4804,Z565,Z565⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5633,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨Z904,(R Z4980 u93 93),Z904,Z904⟩,⟨(R u102 Z1994 102),(R Z6732 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u87 Z2833 87),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,Z5046,Z996,Z996⟩,⟨Z2058,Z6801,Z2058,Z2058⟩,Z2873⟩,⟨⟨(R u1 Z195 1),Z4254,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1176 87),(R Z5189 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2243 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z402,Z4706,Z402,Z402⟩,⟨Z1350,Z5413,Z1350,Z1350⟩,⟨(R Z2484 u128 128),(R Z7456 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3460⟩,⟨⟨(R u45 Z625 45),Z4889,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1837,(R Z5736 u93 93),Z1837,Z1837⟩,Z2666,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R Z5073 u78 78),Z1028,Z1028⟩,⟨(R u102 Z2086 102),(R (R Z6916 u64 64) u128 128),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2946⟩,⟨⟨(R Z273 u38 38),Z4368,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u87 Z1192 87),Z5241,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u45 Z2299 45),(R Z7309 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z475,(R Z4751 u78 78),Z475,Z475⟩,⟨(R Z1489 u30 30),Z5475,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2520 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3510⟩,⟨⟨(R Z749 u16 16),(R Z4914 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1877,Z5810,Z1877,Z1877⟩,Z2736,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4164 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R Z5101 u78 78),Z1096,Z1096⟩,⟨Z2155,(R (R Z7015 u64 64) u128 128),Z2155,Z2155⟩,(R u124 Z2986 124)⟩,⟨⟨Z335,(R Z4533 u93 93),Z335,Z335⟩,⟨(R u87 Z1237 87),Z5297,(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u109 Z2325 109),(R Z7341 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3339⟩,⟨⟨(R u43 Z516 43),Z4779,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u27 Z1585 27),Z5504,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2554 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4941 u93 93),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z6234 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R Z2809 u23 23),Z3825⟩⟩,⟨⟨⟨Z164,Z4204,Z164,Z164⟩,⟨Z1128,(R Z5158 u78 78),Z1128,Z1128⟩,⟨(R u43 Z2221 43),Z7194,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R Z377 u16 16),Z4618,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,Z5323,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3393⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4809,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1731,Z5639,Z1731,Z1731⟩,⟨(R u113 Z2616 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩,⟨⟨Z920,Z4989,Z920,Z920⟩,⟨Z2017,Z6756,Z2017,Z2017⟩,Z2843,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z933,(R Z5007 u93 93),Z933,Z933⟩,⟨Z2032,(R (R Z6770 u16 16) u30 30),Z2032,Z2032⟩,Z2852⟩,⟨⟨Z178,Z4228,Z178,Z178⟩,⟨Z1135,(R Z5174 u78 78),Z1135,Z1135⟩,⟨(R u107 Z2227 107),(R Z7229 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z386,Z4668,Z386,Z386⟩,⟨(R (R Z1333 u28 28) u30 30),Z5347,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3420⟩,⟨⟨(R u92 Z597 92),Z4832,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u102 Z1769 102),Z5646,(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2647,Z3654⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4048,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1008,Z5056,Z1008,Z1008⟩,⟨Z2069,Z6831,Z2069,Z2069⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z226 65),(R Z4326 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1181 87),Z5203,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u43 Z2251 43),(R Z7295 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3203⟩,⟨⟨(R u1 Z414 1),Z4732,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1377 27),Z5438,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u49 Z2497 49),(R (R Z7482 u64 64) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3467⟩,⟨⟨(R u109 Z657 109),Z4896,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,(R Z5742 u93 93),Z1853,Z1853⟩,Z2677,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1033 92),(R Z5084 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z2091 102),(R (R Z6923 u16 16) u30 30),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u102 Z289 102),Z4452,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1201,(R Z5262 u93 93),Z1201,Z1201⟩,⟨(R u45 Z2309 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z495,(R Z4759 u78 78),Z495,Z495⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z5488,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2526 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3525⟩,⟨⟨Z772,(R Z4920 u78 78),Z772,Z772⟩,⟨Z1884,Z5852,Z1884,Z1884⟩,Z2762,Z3795⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4174 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,(R Z5122 u78 78),Z1105,Z1105⟩,⟨Z2178,(R (R Z7059 u16 16) u30 30),Z2178,Z2178⟩,Z2997⟩,⟨⟨Z353,(R Z4545 u93 93),Z353,Z353⟩,⟨(R Z1253 u96 96),Z5303,(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R u45 Z2332 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4786,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),(R Z5604 u93 93),(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u28 28) u30 30) 32)⟩,⟨(R u49 Z2576 49),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4953,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1985 102),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2819,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3980 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z959 u23 23),Z5023,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2047,Z6779,Z2047,Z2047⟩,Z2863⟩,⟨⟨Z188,Z4236,Z188,Z188⟩,⟨Z1139,(R Z5179 u78 78),Z1139,Z1139⟩,⟨(R u107 Z2232 107),Z7240,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z393,Z4678,Z393,Z393⟩,⟨Z1341,(R Z5369 u93 93),Z1341,Z1341⟩,⟨(R Z2456 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3436⟩,⟨⟨(R u92 Z605 92),Z4837,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u102 Z1775 102),(R Z5719 u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R Z2652 u60 60),Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R (R Z5062 u78 78) u93 93),Z1018,Z1018⟩,⟨(R u102 Z2078 102),Z6856,(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z2892 u128 128)⟩,⟨⟨Z258,Z4348,Z258,Z258⟩,⟨(R u87 Z1185 87),Z5217,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u107 Z2272 107),(R Z7300 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4740 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u27 Z1385 27) u28 28),(R Z5455 u93 93),(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u113 Z2508 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3495⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4903,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1862,(R Z5748 u93 93),Z1862,Z1862⟩,(R u113 Z2708 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z5091 u78 78) u93 93),Z1042,Z1042⟩,⟨Z2095,(R Z6928 u16 16),Z2095,Z2095⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z321 u23 23),Z4468,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u32 Z1218 32),(R Z5267 u93 93),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u109 Z2313 109),(R Z7330 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3319⟩,⟨⟨(R Z506 u78 78),(R Z4764 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 (R u27 Z1573 27) 32),Z5494,(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,⟨(R u49 Z2530 49),Z7665,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3551⟩,⟨⟨Z776,Z4928,Z776,Z776⟩,⟨Z1888,Z5858,Z1888,Z1888⟩,(R u102 Z2776 102),Z3811⟩⟩,⟨⟨⟨Z141,(R Z4186 u78 78),Z141,Z141⟩,⟨Z1114,(R (R Z5139 u78 78) u93 93),Z1114,Z1114⟩,⟨Z2203,(R Z7173 u16 16),Z2203,Z2203⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z359,(R Z4549 u93 93),Z359,Z359⟩,⟨(R u27 Z1267 27),Z5309,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2339 45),(R (R Z7365 u16 16) u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3378⟩,⟨⟨(R u107 Z551 107),Z4797,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),Z5621,(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4962,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1991 102),(R (R Z6628 u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u87 Z2823 87),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z5042,Z992,Z992⟩,⟨Z2055,Z6794,Z2055,Z2055⟩,Z2869⟩,⟨⟨Z192,Z4248,Z192,Z192⟩,⟨Z1145,(R Z5185 u78 78),Z1145,Z1145⟩,⟨(R u107 Z2240 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z398,Z4694,Z398,Z398⟩,⟨(R u92 Z1347 92),Z5403,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7435 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z613,(R Z4855 u93 93),Z613,Z613⟩,⟨(R u107 Z1819 107),(R Z5732 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2660,Z3694⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5069 u78 78),Z1025,Z1025⟩,⟨Z2083,(R (R Z6900 u64 64) u128 128),Z2083,Z2083⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z270 u38 38),Z4356,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u87 Z1189 87),(R Z5236 u93 93),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R Z3232 u64 64)⟩,⟨⟨Z470,Z4747,Z470,Z470⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5462 u93 93),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u113 Z2516 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3501⟩,⟨⟨(R Z746 u16 16),(R Z4908 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1873,Z5803,Z1873,Z1873⟩,(R u113 Z2725 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4146 u78 78) u93 93),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1071 87),(R Z5097 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u87 Z329 87),(R Z4530 u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1228 87),Z5284,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 Z2320 109),(R Z7336 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨(R Z510 u78 78),Z4771,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u32 (R u27 Z1579 27) 32),Z5499,(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,⟨(R u113 Z2551 113),(R Z7703 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3570⟩,⟨⟨Z821,Z4935,Z821,Z821⟩,⟨(R Z1913 u38 38),Z5865,(R Z1913 u38 38),(R Z1913 u38 38)⟩,Z2787,Z3818⟩⟩,⟨⟨⟨Z160,Z4196,Z160,Z160⟩,⟨Z1125,(R (R Z5144 u78 78) u93 93),Z1125,Z1125⟩,⟨(R u43 Z2212 43),(R Z7180 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z366,Z4598,Z366,Z366⟩,⟨(R (R Z1306 u91 91) u93 93),Z5318,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3388⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4806,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5634,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨Z906,Z4985,Z906,Z906⟩,⟨(R u102 Z1995 102),(R (R Z6747 u64 64) u128 128),(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2834,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨Z2059,(R (R Z6805 u64 64) u128 128),Z2059,Z2059⟩,Z2878⟩,⟨⟨(R u1 Z200 1),Z4256,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1177 87),(R Z5192 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z2244 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z403,Z4708,Z403,Z403⟩,⟨Z1351,Z5414,Z1351,Z1351⟩,⟨(R u49 Z2490 49),(R Z7459 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3462⟩,⟨⟨(R u45 Z627 45),Z4890,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1841,(R Z5737 u93 93),Z1841,Z1841⟩,(R u124 Z2669 124),Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4106,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1029 92),(R (R Z5077 u78 78) u93 93),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u102 Z2087 102),(R Z6917 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2952⟩,⟨⟨Z276,Z4442,Z276,Z276⟩,⟨(R u87 Z1193 87),Z5242,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 Z2300 45),(R (R Z7311 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨Z477,(R Z4752 u78 78),Z477,Z477⟩,⟨(R Z1490 u30 30),Z5476,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2521 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3517⟩,⟨⟨Z750,(R Z4915 u78 78),Z750,Z750⟩,⟨Z1879,Z5816,Z1879,Z1879⟩,Z2745,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4166 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1098,(R (R Z5116 u78 78) u93 93),Z1098,Z1098⟩,⟨Z2168,(R (R Z7036 u64 64) u128 128),Z2168,Z2168⟩,(R u124 Z2987 124)⟩,⟨⟨(R u87 Z336 87),(R Z4534 u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1239,Z5298,Z1239,Z1239⟩,⟨(R u109 Z2326 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3351⟩,⟨⟨(R u43 Z519 43),Z4780,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1588,Z5505,Z1588,Z1588⟩,⟨(R u113 Z2555 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3579⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z4946,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u102 Z1981 102),(R Z6236 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R Z2810 u23 23),Z3829⟩⟩,⟨⟨⟨Z165,(R Z4210 u93 93),Z165,Z165⟩,⟨Z1131,(R Z5159 u78 78),Z1131,Z1131⟩,⟨(R u43 Z2222 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R Z378 u16 16),Z4620,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1317,Z5325,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3395⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4811,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1754 u38 38),Z5641,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2617 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩,⟨⟨Z925,Z4990,Z925,Z925⟩,⟨Z2018,(R Z6764 u16 16),Z2018,Z2018⟩,Z2844,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R Z5008 u93 93),Z934,Z934⟩,⟨Z2043,(R Z6771 u16 16),Z2043,Z2043⟩,Z2853⟩,⟨⟨Z184,Z4230,Z184,Z184⟩,⟨Z1136,(R Z5176 u78 78),Z1136,Z1136⟩,⟨(R u107 Z2228 107),Z7230,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3115 45)⟩,⟨⟨Z388,Z4672,Z388,Z388⟩,⟨(R u92 Z1334 92),Z5348,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7399,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3432⟩,⟨⟨(R u92 Z599 92),Z4833,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u102 Z1770 102),Z5648,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R Z2649 u60 60),Z3656⟩⟩,⟨⟨⟨Z35,(R Z4052 u78 78),Z35,Z35⟩,⟨(R Z1010 u28 28),(R Z5057 u78 78),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R Z2072 u38 38),Z6834,(R Z2072 u38 38),(R Z2072 u38 38)⟩,Z2889⟩,⟨⟨(R u65 Z232 65),(R Z4328 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1182 87),Z5204,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u107 Z2269 107),(R Z7296 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4733 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 Z1381 27) u28 28),Z5439,(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R u49 Z2505 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3488⟩,⟨⟨(R u109 Z659 109),Z4897,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,(R Z5743 u93 93),Z1856,Z1856⟩,(R u49 Z2682 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R Z5086 u78 78),Z1034,Z1034⟩,⟨Z2092,(R Z6924 u16 16),Z2092,Z2092⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z294 u78 78),Z4454,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u32 Z1212 32),(R Z5263 u93 93),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u45 Z2310 45),(R Z7325 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z500,(R Z4761 u78 78),Z500,Z500⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z5490,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u49 Z2527 49),Z7662,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3545⟩,⟨⟨Z773,Z4921,Z773,Z773⟩,⟨Z1885,Z5853,Z1885,Z1885⟩,Z2771,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4176 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5123 u78 78),Z1107,Z1107⟩,⟨Z2199,(R (R Z7117 u64 64) u128 128),Z2199,Z2199⟩,Z2999⟩,⟨⟨Z354,(R Z4546 u93 93),Z354,Z354⟩,⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R u45 Z2333 45),(R (R Z7362 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3372⟩,⟨⟨(R u107 Z542 107),(R Z4788 u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64),(R Z5606 u93 93),(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1647 u28 28) u30 30) 32) u64 64)⟩,⟨(R u49 Z2579 49),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4955 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1987 102),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u87 Z2820 87),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3982,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z986 u91 91),Z5028,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2048,Z6781,Z2048,Z2048⟩,(R Z2864 u64 64)⟩,⟨⟨Z189,Z4238,Z189,Z189⟩,⟨Z1140,(R Z5181 u78 78),Z1140,Z1140⟩,⟨(R u107 Z2235 107),(R (R Z7247 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z394,Z4680,Z394,Z394⟩,⟨(R u92 Z1344 92),(R Z5371 u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2457 u16 16),(R Z7425 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3439⟩,⟨⟨(R u92 Z608 92),(R Z4852 u93 93),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1781,(R Z5720 u93 93),Z1781,Z1781⟩,(R Z2653 u60 60),Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4078 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R Z5066 u78 78),Z1019,Z1019⟩,⟨(R u102 Z2079 102),Z6861,(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2893⟩,⟨⟨Z261,Z4350,Z261,Z261⟩,⟨(R u87 Z1186 87),Z5218,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u107 Z2273 107),(R Z7301 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3209⟩,⟨⟨Z455,Z4744,Z455,Z455⟩,⟨(R u92 Z1453 92),(R Z5458 u93 93),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u113 Z2509 113),Z7517,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3496⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4904 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1866,(R Z5749 u93 93),Z1866,Z1866⟩,(R u113 Z2714 113),Z3760⟩⟩,⟨⟨⟨Z87,(R Z4132 u78 78),Z87,Z87⟩,⟨(R Z1064 u23 23),(R Z5093 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2100,(R Z6930 u16 16),Z2100,Z2100⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z323 u23 23),(R Z4520 u93 93),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u32 Z1219 32),Z5278,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u109 Z2315 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3321⟩,⟨⟨(R Z507 u78 78),(R Z4766 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1575 32),Z5495,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u49 Z2532 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩,⟨⟨Z808,Z4931,Z808,Z808⟩,⟨Z1889,Z5859,Z1889,Z1889⟩,(R u102 Z2777 102),Z3813⟩⟩,⟨⟨⟨Z147,(R Z4188 u78 78),Z147,Z147⟩,⟨Z1122,(R (R Z5141 u78 78) u93 93),Z1122,Z1122⟩,⟨Z2204,(R Z7175 u16 16),Z2204,Z2204⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z360,(R Z4550 u93 93),Z360,Z360⟩,⟨(R (R Z1301 u91 91) u93 93),Z5312,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 Z2356 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3380⟩,⟨⟨(R u107 Z556 107),Z4798,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),Z5623,(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64)⟩,⟨(R u113 Z2602 113),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4964,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1992 102),(R Z6715 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R u87 Z2828 87),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4008 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z5043,Z993,Z993⟩,⟨Z2056,Z6795,Z2056,Z2056⟩,Z2870⟩,⟨⟨Z193,Z4250,Z193,Z193⟩,⟨Z1147,(R Z5186 u78 78),Z1147,Z1147⟩,⟨(R u107 Z2241 107),Z7270,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3153 u93 93)⟩,⟨⟨Z399,Z4702,Z399,Z399⟩,⟨(R u92 Z1348 92),Z5406,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2482 u128 128),Z7436,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3456⟩,⟨⟨Z618,(R Z4857 u93 93),Z618,Z618⟩,⟨(R u107 Z1827 107),(R Z5733 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u124 Z2663 124),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1026 92),(R Z5071 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2084,(R Z6901 u16 16),Z2084,Z2084⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z271 u38 38),Z4362,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u87 Z1190 87),Z5238,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2277 107),(R Z7307 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z471,Z4749,Z471,Z471⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),(R Z5463 u93 93),(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,⟨(R u113 Z2517 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩,⟨⟨(R Z747 u16 16),(R (R Z4910 u78 78) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1875,Z5805,Z1875,Z1875⟩,Z2731,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4148 u78 78) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1093 u93 93),(R Z5098 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u87 Z332 87),(R Z4531 u93 93),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1230 87),Z5292,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 Z2322 109),(R Z7338 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3326⟩,⟨⟨(R Z511 u78 78),(R Z4773 u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u32 Z1582 32),Z5501,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2552 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z4936,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5868,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2789,Z3821⟩⟩,⟨⟨⟨Z161,Z4202,Z161,Z161⟩,⟨Z1126,(R (R Z5146 u78 78) u93 93),Z1126,Z1126⟩,⟨(R u43 Z2213 43),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z369,Z4608,Z369,Z369⟩,⟨Z1307,Z5321,Z1307,Z1307⟩,⟨(R u109 Z2361 109),(R Z7371 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3390⟩,⟨⟨(R Z587 u16 16),Z4807,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5637,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3632⟩,⟨⟨Z907,Z4986,Z907,Z907⟩,⟨Z1996,(R Z6748 u16 16),Z1996,Z1996⟩,Z2840,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4028,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1001,Z5049,Z1001,Z1001⟩,⟨Z2066,(R Z6820 u30 30),Z2066,Z2066⟩,Z2879⟩,⟨⟨(R u1 Z206 1),(R Z4272 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),Z5193,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u43 Z2246 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z404,Z4716,Z404,Z404⟩,⟨Z1352,Z5417,Z1352,Z1352⟩,⟨(R u49 Z2491 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3463⟩,⟨⟨(R u45 Z628 45),Z4892,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1849,(R Z5738 u93 93),Z1849,Z1849⟩,(R u124 Z2671 124),Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1030 92),(R Z5079 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u102 Z2088 102),(R Z6918 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2956⟩,⟨⟨(R u102 Z277 102),Z4444,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u87 Z1194 87),Z5243,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 Z2301 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3252⟩,⟨⟨Z478,(R Z4753 u78 78),Z478,Z478⟩,⟨Z1563,Z5477,Z1563,Z1563⟩,⟨Z2522,Z7635,Z2522,Z2522⟩,Z3519⟩,⟨⟨Z752,(R Z4916 u78 78),Z752,Z752⟩,⟨Z1880,Z5839,Z1880,Z1880⟩,Z2749,Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4168 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1099,(R Z5118 u78 78),Z1099,Z1099⟩,⟨Z2175,(R Z7053 u16 16),Z2175,Z2175⟩,(R u124 Z2988 124)⟩,⟨⟨(R u87 Z340 87),(R Z4535 u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1240,Z5299,Z1240,Z1240⟩,⟨(R u109 Z2327 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3352⟩,⟨⟨(R u43 Z521 43),Z4782,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1591 27),Z5508,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2556 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3589⟩,⟨⟨(R Z828 u96 96),Z4947,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u102 Z1982 102),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2815,Z3830⟩⟩,⟨⟨⟨Z166,(R Z4212 u93 93),Z166,Z166⟩,⟨Z1132,(R Z5160 u78 78),Z1132,Z1132⟩,⟨(R u43 Z2223 43),(R Z7206 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R Z379 u16 16),Z4650,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1327,Z5326,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3399⟩,⟨⟨Z592,Z4812,Z592,Z592⟩,⟨Z1755,Z5642,Z1755,Z1755⟩,Z2626,Z3639⟩,⟨⟨Z930,(R Z5003 u93 93),Z930,Z930⟩,⟨Z2020,(R Z6765 u16 16),Z2020,Z2020⟩,Z2846,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24599 ok24599)
