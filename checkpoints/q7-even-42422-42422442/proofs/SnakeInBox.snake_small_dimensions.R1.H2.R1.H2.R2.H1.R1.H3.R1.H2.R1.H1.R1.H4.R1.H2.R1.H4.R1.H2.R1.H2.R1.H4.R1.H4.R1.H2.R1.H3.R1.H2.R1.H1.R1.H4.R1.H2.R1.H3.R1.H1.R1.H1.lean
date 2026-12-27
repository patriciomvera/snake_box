import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36605 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3506553) (lf 7231970447087142141994) (lf 90119)) (node (lf 1400995) (lf 900799095412162576) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 819749694074175532) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 666609713886167052) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454789) (lf 13086851100) (lf 9003074071839315427408) (lf 92918464454789)) (node (lf 33538393350157) (lf 83569326637080) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388905489) (lf 1144014369366573110) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114800375) (lf 8707718963693170966540) (lf 17114800375) (lf 17114800375))) (node (node (lf 26939175854093) (lf 107214598307894) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852040213) (lf 1116992771199516700) (lf 7852040213) (lf 7852040213)) (node (lf 14564270233) (lf 1144030862041055308) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 114359142055956) (lf 3326217) (lf 3326217))) (node (node (lf 1261021641035644936) (lf 7084234350616960499728) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953575583) (lf 954849988058759198) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 129757338239024) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 8707628904894762926116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 107212047613968) (lf 855787287454646320) (lf 7158066364012550996100)) (node (lf 12282306727) (lf 711652306021744664) (lf 12282306727) (lf 12282306727)) (node (lf 7181295691) (lf 1144008871808286764) (lf 7181295691) (lf 7181295691)) (node (lf 1648386740300070990) (lf 1044923083876270092) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 2885804043) (lf 107212987383838) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 1143997876692156440) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762089264516544363790356) (lf 1116998268757737530) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1121531563521933528) (lf 134149948997646) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520417976457) (lf 139651063988282) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802505322675) (lf 927851479636181020) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827019) (lf 1004380791624548364) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 1098968479770247204) (lf 3440925) (lf 3440925))) (node (node (lf 972865490711134344) (lf 1143993478645252112) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953567392) (lf 1144001175227039774) (lf 12953567392) (lf 12953567392)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167)) (node (lf 3408207) (lf 104464611000356) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10000375941) (lf 107212048171024) (lf 9002857882564526833714) (lf 10000375941)) (node (lf 57727112224777) (lf 7822131139562495524888) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 94564443062316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709713) (lf 765688905688498188) (lf 15906709713) (lf 15906709713))) (node (node (lf 42334217674757) (lf 878307491728326696) (lf 42334217674757) (lf 42334217674757)) (node (lf 104465014505614) (lf 927828389891653660) (lf 104465014505614) (lf 104465014505614)) (node (lf 974871) (lf 139646433230906) (lf 974871) (lf 974871)) (node (lf 16443613373) (lf 1062937482922655764) (lf 16443613373) (lf 16443613373))) (node (node (lf 1220629) (lf 109964249792584) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 1144030862041055260) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241755165) (lf 1062972117002059788) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 134151156957232) (lf 3211559) (lf 3211559))) (node (node (lf 10478164998020038606868) (lf 9371702673355143708688) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 7822194198753371848744) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 738665108900970504) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391835) (lf 6936741474914936373286) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 89620398997528) (lf 134155988795496) (lf 11208351879)) (node (lf 15771984011) (lf 774702705234247704) (lf 15771984011) (lf 15771984011)) (node (lf 131405666967751) (lf 954863182198292534) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121131093) (lf 1098955282677366796) (lf 8121131093) (lf 8121131093))) (node (node (lf 9961593089371192508422) (lf 954870334929666092) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 94561892663324) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002143725928598) (lf 954868680561950784) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1148553160883421374) (lf 8707628896098669903892) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2080579607) (lf 116561319559252) (lf 2080579607) (lf 2080579607)) (node (lf 12953559213) (lf 7822194193255813709854) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 14161313828) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 1044938478381236284) (lf 3522869) (lf 3522869))) (node (node (lf 8191210140077751713934) (lf 9150404794865009737744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 7822284270745919422504) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 114358336749576) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309929) (lf 846770192460939306) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 9002857878166480322602) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9371846788543219826704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 7600878308063751618604) (lf 128106595131529) (lf 128106595131529)) (node (lf 1639370194458083372) (lf 7010429357724455305228) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 110511187435657) (lf 116561319460892) (lf 110511187435657) (lf 110511187435657)) (node (lf 59927477723173) (lf 864774696439644184) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858284177) (lf 9371873831031705026614) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 9002947933666353479692) (lf 16577880247) (lf 16577880247))) (node (node (lf 44533509398543) (lf 1144021519950659638) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716799950563344404) (lf 116553870163996) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 1007709) (lf 954876377143345230) (lf 1007709) (lf 1007709)) (node (lf 3326221) (lf 134150351650836) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275853246472) (lf 9371630615761105649680) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 17114325175) (lf 7379562407478526738462) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 14966833214) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 855774093315014692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 878296495001272336) (lf 1062952873400696880) (lf 2483101701)) (node (lf 12282290311) (lf 83566776254488) (lf 12282290311) (lf 12282290311)) (node (lf 15772246155) (lf 7822284272944942678060) (lf 15772246155) (lf 15772246155)) (node (lf 17114718439) (lf 6272631652368769122316) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624254603) (lf 107212987531294) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 9150539907251877609496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406084) (lf 1117002666804314170) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833403) (lf 8560136005003482988558) (lf 8523833403) (lf 8523833403))) (node (node (lf 720655664502898824) (lf 927848738507571264) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974220161190) (lf 1144024264971190300) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056403) (lf 87970326142988) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 801734202898137130) (lf 3359007) (lf 3359007))) (node (node (lf 1946378259) (lf 7822131135164449013776) (lf 1946378259) (lf 1946378259)) (node (lf 581699) (lf 954849988864278558) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 720654014831771656) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 129753378816036) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221666949) (lf 107212584484888) (lf 114361826410556) (lf 13221666949)) (node (lf 128104447402121) (lf 6346436649659320827928) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806795) (lf 9150512896649229615148) (lf 61028331806795) (lf 61028331806795)) (node (lf 15973810384) (lf 7010528436916257636364) (lf 15973810384) (lf 15973810384))) (node (node (lf 95117487743115) (lf 1144021519011135528) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635749518) (lf 1144001175226662940) (lf 130854635749518) (lf 130854635749518)) (node (lf 1777863) (lf 7822320312737077985344) (lf 1777863) (lf 1777863)) (node (lf 137455329968316) (lf 6567779561946705330196) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 5704458261) (lf 116559171977292) (lf 5704458261) (lf 5704458261)) (node (lf 94905178124557991190806554) (lf 6346436652957855711262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 87970863112212) (lf 1040479) (lf 1040479)) (node (lf 3195179) (lf 882803394237464626) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 7379472327789397770256) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 819747495050919976) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196222757233557544) (lf 8707601867903835865096) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3318163) (lf 97867675353126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 1144021517937393688) (lf 7231979464182001549372) (lf 1122313)) (node (lf 33538393350187) (lf 7084369463003828371480) (lf 33538393350187) (lf 33538393350187)) (node (lf 8191291231262545068174) (lf 7379562420672666271798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712114405) (lf 104463000387596) (lf 16712114405) (lf 16712114405))) (node (node (lf 87420906365063) (lf 1116999921515298860) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177395601554) (lf 927836086473162780) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901717) (lf 1144019866924875840) (lf 8120901717) (lf 8120901717)) (node (lf 8120967233) (lf 855765297221992468) (lf 8120967233) (lf 8120967233))) (node (node (lf 3691241495) (lf 1144030862041055299) (lf 3691241495) (lf 3691241495)) (node (lf 35738356244511) (lf 819741997492781086) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892547) (lf 1004407181514620964) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 936856485370658884) (lf 3506487) (lf 3506487))) (node (node (lf 106113677861009) (lf 79169937948688) (lf 106113677861009) (lf 106113677861009)) (node (lf 57729796874309) (lf 7822320299542938452008) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960523) (lf 7231970428395444469768) (lf 7449960523) (lf 7449960523)) (node (lf 3342701) (lf 1062942977795948586) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1098976173398310960) (lf 1204359)) (node (lf 1026915284316102818) (lf 1143993478645645328) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8560262142083443769540) (lf 9371765739143089799212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676909) (lf 765699906978791436) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379382255801213173892) (lf 136352529055772) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 9371810764144247308312) (lf 95119232770189) (lf 95119232770189)) (node (lf 696403) (lf 1116992771199860790) (lf 696403) (lf 696403)) (node (lf 9372063017957968363702) (lf 936836692953399310) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 44533509398537) (lf 13086851130) (lf 44533509398537) (lf 44533509398537)) (node (lf 65424633258023) (lf 900825483422728220) (lf 65424633258023) (lf 65424633258023)) (node (lf 1007691) (lf 1144027563506270286) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 8707800032884510294036) (lf 3522833) (lf 3522833))) (node (node (lf 88520954912905) (lf 819734300642738192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 9371810767442782191646) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 16376389748) (lf 15638241445) (lf 15638241445)) (node (lf 3408201) (lf 1071946878650023972) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 864780748316999696) (lf 1098992666072973360) (lf 4630618117)) (node (lf 26940786663461) (lf 927825091356753944) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 900814488574951468) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089199) (lf 6936714439023520940044) (lf 2089199) (lf 2089199))) (node (node (lf 11476885643) (lf 89620801650718) (lf 11476885643) (lf 11476885643)) (node (lf 16040419495) (lf 9372062965723380514840) (lf 16040419495) (lf 16040419495)) (node (lf 9003002017000365523092) (lf 136347495530554) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 738678309751390228) (lf 2056435) (lf 2056435))) (node (node (lf 936836693155217544) (lf 107215269396544) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 34638710399027) (lf 136347495530524) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056347) (lf 1004396184787566604) (lf 2056347) (lf 2056347)) (node (lf 3490079) (lf 882798996190953514) (lf 3490079) (lf 3490079))) (node (node (lf 2080595979) (lf 6346436645261274316816) (lf 2080595979) (lf 2080595979)) (node (lf 1663171) (lf 1144001175227203614) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 738678308946083848) (lf 15638257863) (lf 15638257863)) (node (lf 3539285) (lf 7674692301558441803812) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 134153036005436) (lf 2617319431)) (node (lf 1044928033423917192) (lf 9371702677753190219800) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556295) (lf 9371900847131911159852) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 9002776796880513089548) (lf 16577896691) (lf 16577896691))) (node (node (lf 774698310208405636) (lf 864785690750451747) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416572945) (lf 864783491727163420) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 954868679756578880) (lf 2023635) (lf 2023635)) (node (lf 2089087) (lf 8707601874500905631764) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235077) (lf 139651063988300) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738222026781) (lf 9150341752166807830558) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826975) (lf 122606553661476) (lf 1826975) (lf 1826975)) (node (lf 3178801) (lf 13154648132) (lf 3178801) (lf 3178801))) (node (node (lf 10551960982613777367054) (lf 774698307187736592) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5302198343) (lf 900812289283145768) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 8560036922513145774088) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473761) (lf 134151559610406) (lf 3473761) (lf 3473761)))) (node (node (node (lf 40134926082057) (lf 107213926793244) (lf 8707746011679214305340) (lf 40134926082057)) (node (lf 24741897609229) (lf 7822239225953552613400) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 9150449851752004452406) (lf 1712209) (lf 1712209)) (node (lf 1117027414004498644) (lf 134149814779916) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892722831) (lf 864791194952532022) (lf 13892722831) (lf 13892722831)) (node (lf 4094058517) (lf 1144008871808172060) (lf 4094058517) (lf 4094058517)) (node (lf 6510288921) (lf 954873078608461896) (lf 6510288921) (lf 6510288921)) (node (lf 3187075) (lf 1071938082557001748) (lf 3187075) (lf 3187075))) (node (node (lf 12282175639) (lf 139648916504672) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956063) (lf 7600878300367170224158) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 122606955397162) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491))) (node (node (lf 105563922038928) (lf 1143993478645497872) (lf 105563922038928) (lf 105563922038928)) (node (lf 99135754527527676485877828) (lf 1144006672785178664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 8781496930589865377800) (lf 15906726091) (lf 15906726091)) (node (lf 3342703) (lf 8707664936990316838954) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335435) (lf 3277185) (lf 15570108464) (lf 1335435)) (node (lf 1368103) (lf 9371900831738748370960) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 927836086473277484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438324303) (lf 846764700271607820) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7379454317793767399556) (lf 878296495940796446) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 9371846792941266337816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 105558217064506) (lf 1728659) (lf 1728659)) (node (lf 136905775554793) (lf 846754799298150414) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114908697059469) (lf 13087014970) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512780695877238806) (lf 105559559241756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827037) (lf 9372062998708729348180) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 11007164452) (lf 3490073) (lf 3490073))) (node (node (lf 720660063086346376) (lf 79169937702928) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441187619047702576) (lf 9371846796239801221150) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 720652915320127496) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 7010564478907416199204) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9463472261) (lf 927848735286345744) (lf 127555295051826) (lf 9463472261)) (node (lf 57727649128487) (lf 1143997876691763224) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 9150485875051465343020) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 8707601870102859120652) (lf 17114718415) (lf 17114718415))) (node (node (lf 42333143932939) (lf 1144003926154002462) (lf 42333143932939) (lf 42333143932939)) (node (lf 12819161231) (lf 86865311154204) (lf 12819161231) (lf 12819161231)) (node (lf 729111) (lf 116554675683386) (lf 729111) (lf 729111)) (node (lf 16846332141) (lf 801728704534691860) (lf 16846332141) (lf 16846332141))) (node (node (lf 12013707411) (lf 1144021520621748288) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487963) (lf 1117005965339246620) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510321741) (lf 950362884863918092) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 103364830920752) (lf 3227941) (lf 3227941))) (node (node (lf 86871821664394) (lf 756683907336044560) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042086981) (lf 7084324435803647606824) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 10738532360) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 9002857874867945439268) (lf 3473751) (lf 3473751)))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 114362363281476) (lf 9597689991)) (node (lf 1400875) (lf 7379472332187444281368) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 864791188308705334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315699) (lf 855760899175481356) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 900814494413422636) (lf 1171471) (lf 1171471)) (node (lf 1369129474381414416) (lf 92365419511836) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1826967) (lf 7822347334334842257472) (lf 1826967) (lf 1826967)) (node (lf 140204310388927) (lf 91269397528596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 954846693886673028) (lf 1144027568137027662) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362575917) (lf 7084324430306089467934) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 129757338665068) (lf 876647) (lf 876647)) (node (lf 3375413) (lf 15973220462) (lf 3375413) (lf 3375413))) (node (node (lf 8191075032088930599054) (lf 7084369458605781860368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503843527) (lf 1144006672785031208) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 846751500763267080) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162467) (lf 8560136018197622521894) (lf 3162467) (lf 3162467)))) (node (node (node (lf 92918464454791) (lf 13086703644) (lf 9002947960054632546364) (lf 92918464454791)) (node (lf 59926403964941) (lf 864774695634288664) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 9371846809433940754486) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896951) (lf 8560136003903971360780) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892837519) (lf 927848737836482614) (lf 13892837519) (lf 13892837519)) (node (lf 7852154901) (lf 100060658843676) (lf 7852154901) (lf 7852154901)) (node (lf 14564368585) (lf 1144024264971386952) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 9002812830075578630164) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 6198790635077291409424) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 9371765731446508404766) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 1728560) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 6936741473815424745508) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 7822284257551779889168) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 9371900844932887904296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 6936615359831718608908) (lf 16040943787) (lf 16040943787)) (node (lf 3375481) (lf 114360618450986) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 7084369473998944649260) (lf 128107132035269) (lf 128107132035269)) (node (lf 1639370194860933164) (lf 6567707499954620760076) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 92919001325701) (lf 113254932439068) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477755949) (lf 1116976278525132824) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395921) (lf 7822347328837284118582) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130791) (lf 9002866868873060663308) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 1116992774085738550) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387141673934684180) (lf 1144014369366392860) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 16711884953) (lf 136347495694412) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 127553281785876) (lf 3178765) (lf 3178765))) (node (node (lf 10330573011789929414664) (lf 7822104113566684741648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341567) (lf 86867861520414) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 14161428530) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 801730896981262372) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 878288798419763216) (lf 882808885621522480) (lf 1089541)) (node (lf 11342766215) (lf 756688302966538264) (lf 11342766215) (lf 11342766215)) (node (lf 99740291179273090748661770) (lf 7379562415175108132908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718443) (lf 1062937482385784844) (lf 17114718443) (lf 17114718443))) (node (node (lf 9597722763) (lf 864780749256523806) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 7822347312344609701912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 1144019866924613690) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708339416) (lf 7010609502809062080526) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 114908697043081) (lf 900827140743299136) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015642742935) (lf 954873077803057180) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 666609716234977292) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 11141382182) (lf 3473693) (lf 3473693))) (node (node (lf 972865490711117960) (lf 6715326490739862650896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953551008) (lf 7822347315643144585246) (lf 12953551008) (lf 12953551008)) (node (lf 7047274567) (lf 6936606350433440595976) (lf 7047274567) (lf 7047274567)) (node (lf 3457359) (lf 107763145932836) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 1116999919636250640) (lf 8707718984583891894322) (lf 11074117765)) (node (lf 57727649128457) (lf 711652310450946072) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 1116987273641558060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723298000) (lf 6567806579146423091212) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217805837) (lf 92369916264488) (lf 42334217805837) (lf 42334217805837)) (node (lf 130854635782310) (lf 954849988058529820) (lf 130854635782310) (lf 130854635782310)) (node (lf 103367511432038938879508502) (lf 1144050653250650170) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443482301) (lf 1098966279941685268) (lf 16443482301) (lf 16443482301))) (node (node (lf 1946329107) (lf 1117002671837872200) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665754) (lf 136347495694364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810645) (lf 122606285078542) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 11946688562) (lf 3227943) (lf 3227943))) (node (node (lf 10478164998020038606860) (lf 6715389541134645952528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 774711501327269928) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 90169080578056) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440987) (lf 11140464678) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 107212585041944) (lf 130857722298476) (lf 11208417415)) (node (lf 1053936882281627786) (lf 9150359763266782461976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967695) (lf 100062001053750) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724918087124272316500) (lf 97865930522636) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 87420906365067) (lf 94568939520044) (lf 87420906365067) (lf 87420906365067)) (node (lf 133602945163411) (lf 864785690750451740) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 9150539929242110165056) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 801722100888240148) (lf 8523817057) (lf 8523817057))) (node (node (lf 3691192343) (lf 1117009266760155220) (lf 3691192343) (lf 3691192343)) (node (lf 12886450348) (lf 774706003769131038) (lf 12886450348) (lf 12886450348)) (node (lf 1876163) (lf 14966620196) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 1062952876890751036) (lf 3359031) (lf 3359031))) (node (node (lf 88521357598865) (lf 9371765723749927010320) (lf 88521357598865) (lf 88521357598865)) (node (lf 44535120453701) (lf 864783493874843688) (lf 44535120453701) (lf 44535120453701)) (node (lf 9150634525732254580904) (lf 127552476479496) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178861) (lf 855777391849898026) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 11945787440) (lf 1335429)) (node (lf 95119098552453) (lf 954842291477512208) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107668971721) (lf 7822239236948668891180) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941739) (lf 7231790286609372577804) (lf 1941739) (lf 1941739))) (node (node (lf 110512261177481) (lf 10939531292) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403915789) (lf 7822284261949826400280) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448465) (lf 954863183003811894) (lf 14027448465) (lf 14027448465)) (node (lf 17114783975) (lf 87970460073998) (lf 17114783975) (lf 17114783975))) (node (node (lf 26939175837705) (lf 105564055535674) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387172460931350548) (lf 6442926108) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 761883) (lf 9150539936938691559502) (lf 761883) (lf 761883)) (node (lf 3162383) (lf 7231970434992514236436) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 711647907975233552) (lf 88520954929301) (lf 88520954929301)) (node (lf 140200551833759) (lf 7822284265248361283614) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 15839420524) (lf 15906709733) (lf 15906709733)) (node (lf 3342661) (lf 936838887815643172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 878301992559493136) (lf 1071960072789655600) (lf 4630585349)) (node (lf 15503646887) (lf 864774695634042904) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 864785692898099244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911055) (lf 738667307924226060) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403045515) (lf 927848736225869854) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763625100) (lf 9371900836136794882072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117540287063797563540) (lf 1144024264971190330) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255332411) (lf 8707709957593427836942) (lf 8255332411) (lf 8255332411))) (node (node (lf 936828446616682632) (lf 954868685058244672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 113254932774940) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 122606285062156) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 11409817642) (lf 3408159) (lf 3408159))) (node (node (lf 1946378251) (lf 711647912404434960) (lf 1946378251) (lf 1946378251)) (node (lf 614467) (lf 9150539910550412492830) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 6936615357632695353352) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 130852890460196) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 878288798956634136) (lf 127555966140476) (lf 13221798021)) (node (lf 128104447385737) (lf 756688304174596120) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139599) (lf 9371873825534146887724) (lf 44535523139599) (lf 44535523139599)) (node (lf 15839592656) (lf 7231889365801174908940) (lf 15839592656) (lf 15839592656))) (node (node (lf 95117487743109) (lf 819749701120606252) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416605737) (lf 774711497837576220) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023641) (lf 900825485033406528) (lf 2023641) (lf 2023641)) (node (lf 137455329837244) (lf 90169885884436) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1946329093) (lf 116561319460940) (lf 1946329093) (lf 1946329093)) (node (lf 1548349) (lf 756691602709479454) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 14161182740) (lf 778271) (lf 778271)) (node (lf 3244331) (lf 1062947379332612146) (lf 3244331) (lf 3244331))) (node (node (lf 10551960965571011592206) (lf 774698305845559312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670170696942895236) (lf 819747497601056808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016103) (lf 747672308155727880) (lf 16712016103) (lf 16712016103)) (node (lf 3375457) (lf 103365233573926) (lf 3375457) (lf 3375457)))) (node (node (node (lf 22541666230281) (lf 107212987154460) (lf 7674701321951836094524) (lf 22541666230281)) (node (lf 26941055131661) (lf 7379517368183718068248) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297806) (lf 864791189114060854) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114389) (lf 114358605185036) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731956871) (lf 1144008874291871788) (lf 9731956871) (lf 9731956871)) (node (lf 133052920774802) (lf 954857684640038940) (lf 133052920774802) (lf 133052920774802)) (node (lf 5973385241) (lf 9372062987713613070400) (lf 5973385241) (lf 5973385241)) (node (lf 211114689232960) (lf 882786895388868628) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 7084369466302363254814) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892515) (lf 1062965521542905892) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 747687701318516772) (lf 3359035) (lf 3359035))) (node (node (lf 88521290481808) (lf 954842291477364752) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535120437257) (lf 900812290893873192) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 7674692286165279014920) (lf 7449960491) (lf 7449960491)) (node (lf 3162479) (lf 1098971775351783466) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 12616958000) (lf 1335431)) (node (lf 8412490009117514285188) (lf 7822347307946563190800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7969930299079227113608) (lf 864785690750566444) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941677) (lf 87970325856268) (lf 1941677) (lf 1941677))) (node (node (lf 7379454313395251101828) (lf 139648916504604) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 7822320290746845429784) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 1144014369366736950) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 6936714440123032567822) (lf 2039929) (lf 2039929))) (node (node (lf 10035389073414974177288) (lf 113262784528442) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11437260579116744491030) (lf 105558217064476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 614427) (lf 9372062995410194464846) (lf 614427) (lf 614427)) (node (lf 3375385) (lf 765702107344224292) (lf 3375385) (lf 3375385))) (node (node (lf 119307817394325) (lf 79168729743376) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356260913) (lf 900806791993557022) (lf 35738356260913) (lf 35738356260913)) (node (lf 16443613413) (lf 1044951124644003900) (lf 16443613413) (lf 16443613413)) (node (lf 3424585) (lf 1098968476816900132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 878307490117713936) (lf 103366038880306) (lf 2483200005)) (node (lf 22542605918217) (lf 954846689523630104) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 7600959372857044434988) (lf 59928820162629) (lf 59928820162629)) (node (lf 1958095) (lf 7010501415318493364236) (lf 1958095) (lf 1958095))) (node (node (lf 13624500363) (lf 107212987695134) (lf 13624500363) (lf 13624500363)) (node (lf 12819193999) (lf 756691601501437980) (lf 12819193999) (lf 12819193999)) (node (lf 729171) (lf 139646433067066) (lf 729171) (lf 729171)) (node (lf 2056427) (lf 747685509006147604) (lf 2056427) (lf 2056427))) (node (node (lf 1543675923) (lf 1116998271643877440) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399019) (lf 139646433067036) (lf 34638710399019) (lf 34638710399019)) (node (lf 9224371956932425629850) (lf 122604942131212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522847) (lf 1062942981286101034) (lf 3522847) (lf 3522847))) (node (node (lf 3959676955) (lf 756683906128085008) (lf 3959676955) (lf 3959676955)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 765699906710355976) (lf 15638257831) (lf 15638257831)) (node (lf 3359063) (lf 8560136017098110894116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2617368583) (lf 107212584730648) (lf 127556100358206) (lf 2617368583)) (node (lf 1044928033423917192) (lf 6715389545532692463640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197556239) (lf 1116987273641721900) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 801717702841729036) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567664820362) (lf 864785697394393132) (lf 94567664820362) (lf 94567664820362)) (node (lf 11215908654132547092496) (lf 900812289282998300) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728663) (lf 105559559340096) (lf 1728663) (lf 1728663)) (node (lf 8523800687) (lf 8781388850795878055956) (lf 8523800687) (lf 8523800687))) (node (node (lf 83572884127876) (lf 954876383787122766) (lf 83572884127876) (lf 83572884127876)) (node (lf 4094124077) (lf 9371702681051725103134) (lf 4094124077) (lf 4094124077)) (node (lf 6510288977) (lf 14966587440) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 13959954512) (lf 3211569) (lf 3211569))) (node (node (lf 86441664369572064459407374) (lf 9150359758868735950864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217785703672605851654) (lf 954855485616898088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 765686706665242632) (lf 16712016101) (lf 16712016101)) (node (lf 3490145) (lf 7010609516003201613862) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 100066497314844) (lf 8781532987974186729532) (lf 79791760533807327459983364)) (node (lf 59926403964965) (lf 819738701508034584) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 9371810780636921724982) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 7010609501709550452748) (lf 2023543) (lf 2023543))) (node (node (lf 10671480971) (lf 878307492667850806) (lf 10671480971) (lf 10671480971)) (node (lf 7852236851) (lf 100059450884124) (lf 7852236851) (lf 7852236851)) (node (lf 8120901705) (lf 9150539933640156676168) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 97866467393556) (lf 3252619) (lf 3252619))) (node (node (lf 10671546515) (lf 139651063988320) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 7822239229252087496734) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990851) (lf 1004400584847409194) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 765702099828031524) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 7379562399781945344016) (lf 1335331) (lf 1335331)) (node (lf 99135164195684672269221896) (lf 927833888658145320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 720654015100207116) (lf 15906726059) (lf 15906726059)) (node (lf 3482023) (lf 9002812842170206535722) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 105564055560256) (lf 15838576688) (lf 1597579)) (node (lf 30239321546759) (lf 1116971880478933008) (lf 30239321546759) (lf 30239321546759)) (node (lf 8560262142083443753096) (lf 954857684640153644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1648386740300103782) (lf 855771899526365196) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1138699) (lf 819744752982736926) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 954846689524023320) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 927847081589604410) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933528) (lf 97866064740366) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520417992841) (lf 136350381572154) (lf 88520417992841) (lf 88520417992841)) (node (lf 11437512784544503480342) (lf 1116998268757737500) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810635) (lf 1144050653250650208) (lf 1810635) (lf 1810635)) (node (lf 3522841) (lf 846766900637040676) (lf 3522841) (lf 3522841))) (node (node (lf 7969714099905612644488) (lf 954842291477118992) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691421857) (lf 954849988058906654) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813)) (node (lf 3440973) (lf 8707664933691781955620) (lf 3440973) (lf 3440973)))) (node (node (node (lf 10000343173) (lf 954852740864573456) (lf 129754318340146) (lf 10000343173)) (node (lf 57727112241161) (lf 6346391613663047041048) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 9371846803936382615596) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960233) (lf 8781388846397831544844) (lf 16040960233) (lf 16040960233))) (node (node (lf 24740957921293) (lf 1144021518340046878) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583335) (lf 864777994168942620) (lf 16040583335) (lf 16040583335)) (node (lf 680007) (lf 1117009263874179130) (lf 680007) (lf 680007)) (node (lf 16846332093) (lf 10738630676) (lf 16846332093) (lf 16846332093))) (node (node (lf 12013723795) (lf 109964249628744) (lf 12013723795) (lf 12013723795)) (node (lf 67624059232307) (lf 1144027563506122780) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321693) (lf 1004406080392364044) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 107762877497392) (lf 3309861) (lf 3309861))) (node (node (lf 33537050976269) (lf 7822176171160722800656) (lf 33537050976269) (lf 33537050976269)) (node (lf 46734412128261) (lf 7379472340983537303592) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 846764700003172360) (lf 15503777959) (lf 15503777959)) (node (lf 3490135) (lf 7231979450987862016036) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134560903) (lf 927848735823216664) (lf 129756331606096) (lf 10134560903)) (node (lf 10994736873683535806474) (lf 774702703892070424) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 900819985864540214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 936825693676109836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43432789811215) (lf 900827139401121836) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381381648) (lf 1116985074618007580) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2023623) (lf 927847082797678656) (lf 2023623) (lf 2023623)) (node (lf 1148555360443678942) (lf 765693303735009300) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 116558232961156) (lf 116554675683363) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1004396186398179364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 16375873652) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140627843104918) (lf 819734302119346192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165191) (lf 7379562412976084877352) (lf 13893165191) (lf 13893165191)) (node (lf 16712016073) (lf 1044909887320358920) (lf 16712016073) (lf 16712016073)) (node (lf 3309923) (lf 8707709970787567370278) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92919001325703) (lf 105564055535644) (lf 8707908141265799938108) (lf 92919001325703)) (node (lf 33538393350181) (lf 900803493190123544) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523123217) (lf 954863182198439990) (lf 44535523123217) (lf 44535523123217)) (node (lf 8523800631) (lf 8707709956493916209164) (lf 8523800631) (lf 8523800631))) (node (node (lf 7600770206283894702214) (lf 954863187500105782) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4093943829) (lf 927841584031383580) (lf 4093943829) (lf 4093943829)) (node (lf 16711885013) (lf 9372062992111659581512) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 103364025614356) (lf 3547567) (lf 3547567))) (node (node (lf 12282159239) (lf 6346364587667236257808) (lf 12282159239) (lf 12282159239)) (node (lf 12953575607) (lf 864777994169171998) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1826864) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 7010528450110397169700) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 864770299735310352) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 1116985074618466344) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250155) (lf 7674485122781442850828) (lf 16846250155) (lf 16846250155)) (node (lf 3408249) (lf 127554758180906) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 8560136020396645777450) (lf 1106053)) (node (lf 1351717) (lf 900799096754339856) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 7379517379178834346028) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429720636300764741676) (lf 81373255860236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110511187370117) (lf 113262784528412) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926672416781) (lf 1143997876692008984) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 927841585239539766) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 7674728317161321299980) (lf 16712130743) (lf 16712130743))) (node (node (lf 26939175854089) (lf 1116999922186387510) (lf 26939175854089) (lf 26939175854089)) (node (lf 1387172460931465252) (lf 105557411708956) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 1117012018828214424) (lf 139646433230924) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149))) (node (node (lf 1261056275853262868) (lf 684626314640162832) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200686117023) (lf 1116979577060016158) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693605) (lf 14966734898) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 11006246948) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 878294295977984016) (lf 936852081955274800) (lf 872488965)) (node (lf 15503532199) (lf 774702701744455704) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 864785691555921964) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 1071944681640542220) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 878307491057238046) (lf 10403029131) (lf 10403029131)) (node (lf 1062952877763674276) (lf 927825092565123096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704738771093) (lf 954873077803057210) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905574121688) (lf 7231970431693979353102) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 114909770817677) (lf 105564055633984) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802505322663) (lf 109957605818396) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 950340894631034892) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 846768000148668454) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 711647909854298128) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 927828391100006430) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535)) (node (lf 3539279) (lf 114360215797796) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13221601413) (lf 1144003925214478352) (lf 104466221613116) (lf 13221601413)) (node (lf 92919941079177) (lf 9150296712871999160344) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 1144008871808434220) (lf 1695823) (lf 1695823)) (node (lf 15973843176) (lf 93467883945996) (lf 15973843176) (lf 15973843176))) (node (node (lf 81000834017446539126980612) (lf 107213658783784) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130853293572238) (lf 86867861291036) (lf 130853293572238) (lf 130853293572238)) (node (lf 1777875) (lf 900825483691229248) (lf 1777875) (lf 1777875)) (node (lf 15906611389) (lf 6272631656766815633428) (lf 15906611389) (lf 15906611389))) (node (node (lf 1946361877) (lf 1144024269602144328) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550600218) (lf 139646433230876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 87970863013908) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 846774597218435122) (lf 3326247) (lf 3326247))) (node (node (lf 85837127663780156267462668) (lf 774698304637599760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276696404162) (lf 9150359772062875484200) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751456828358694338600) (lf 6936714436824497684488) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490139) (lf 846767993437683750) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 1116982327987077144) (lf 134156257230956) (lf 13356032135)) (node (lf 1417261) (lf 9371720692151699734552) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 1116992771199549494) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712114419) (lf 7010564465713276665868) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956875) (lf 107213927219244) (lf 9731956875) (lf 9731956875)) (node (lf 100067571941522) (lf 900814488306286620) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288981) (lf 9371900858127027437632) (lf 6510288981) (lf 6510288981)) (node (lf 8523817025) (lf 9932505108) (lf 8523817025) (lf 8523817025))) (node (node (lf 2080563219) (lf 1117009268907638868) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 9150359766565317345310) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 950362886474530852) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 882809991307231294) (lf 3408183) (lf 3408183))) (node (node (lf 106113677910169) (lf 864770297587777552) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259987013) (lf 9150449844055423057960) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 134149546344456) (lf 7449976939) (lf 7449976939)) (node (lf 3195245) (lf 936842186350526506) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 855781789896425520) (lf 1597573)) (node (lf 125905692598437) (lf 79171280273424) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 819749696624312364) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 8707529812508821061644) (lf 15906726061) (lf 15906726061))) (node (node (lf 110512261243017) (lf 13087014940) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 864774697781821464) (lf 59927477723149) (lf 59927477723149)) (node (lf 14027399313) (lf 9150539923744552026166) (lf 14027399313) (lf 14027399313)) (node (lf 17114783927) (lf 10738581518) (lf 17114783927) (lf 17114783927))) (node (node (lf 44531361882121) (lf 107215269134394) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 136347495383068) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 9371900865823608832078) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 9002857866071852417044) (lf 3293455) (lf 3293455))) (node (node (lf 84122774184073) (lf 756683904920027152) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325151) (lf 864777996316704798) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 15839518828) (lf 16443580645) (lf 16443580645)) (node (lf 3342663) (lf 1044925280483147812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 89619861815312) (lf 1098981670956531760) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 900803493189877784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921925) (lf 9150449846254446313516) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958119) (lf 6567779557548658819084) (lf 1958119) (lf 1958119))) (node (node (lf 11476787339) (lf 954852741804097566) (lf 11476787339) (lf 11476787339)) (node (lf 12819194023) (lf 1116976278525444120) (lf 12819194023) (lf 12819194023)) (node (lf 9003002018649834406036) (lf 116553870311482) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8255266875) (lf 8781496933888400261134) (lf 8255266875) (lf 8255266875))) (node (node (lf 936836693155233932) (lf 954870336271843392) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107986125593821334) (lf 116553870311452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056395) (lf 950349690724188172) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 846770199171924010) (lf 3440927) (lf 3440927))) (node (node (lf 3959660571) (lf 9150296708473952649232) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 9371900839435329765406) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 3473749) (lf 134151425392676) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7231862348606289805445) (lf 774708756306296856) (lf 129754989428796) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 7084306412609045069848) (lf 92919873962120) (lf 92919873962120)) (node (lf 44535523106831) (lf 954857685445673004) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 8560054939110678544396) (lf 1990771) (lf 1990771))) (node (node (lf 774698310208405636) (lf 878301994438541356) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055115281) (lf 819747494782369820) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777815) (lf 9150485886046581620800) (lf 1777815) (lf 1777815)) (node (lf 137454792966332) (lf 6936714443421567451156) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 5704491029) (lf 13087014988) (lf 5704491029) (lf 5704491029)) (node (lf 4362575931) (lf 7084306415907579953182) (lf 4362575931) (lf 4362575931)) (node (lf 1827023) (lf 14966489108) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 12617777212) (lf 3309867) (lf 3309867))) (node (node (lf 10551960982613777399830) (lf 7600833256674315042832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1026937276495052932) (lf 9371765736944066543656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257865) (lf 91268592222216) (lf 15638257865) (lf 15638257865)) (node (lf 3408225) (lf 114360350015526) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40133852274697) (lf 107213658325020) (lf 8781505966376422457404) (lf 40133852274697)) (node (lf 59926672416811) (lf 819738700165857304) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125265038) (lf 7822284278442500816950) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205973) (lf 127552744914956) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671497359) (lf 1144021519279570988) (lf 10671497359) (lf 10671497359)) (node (lf 1089971177395601554) (lf 94564442800156) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510288969) (lf 109957605851208) (lf 6510288969) (lf 6510288969)) (node (lf 211114689036352) (lf 1044916484390125588) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 10671562903) (lf 136350381572192) (lf 10671562903) (lf 10671562903)) (node (lf 35738356211743) (lf 7379517371482252951582) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 1062972118612672548) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 91270471270436) (lf 3391803) (lf 3391803))) (node (node (lf 105563922088088) (lf 79171280125968) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 8560136001704948105224) (lf 16040960235) (lf 16040960235)) (node (lf 3211631) (lf 97867943788586) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 12751192112) (lf 1597575)) (node (lf 1026913085091496068) (lf 954842292282884112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560226109437932765320) (lf 900814488306401324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676909) (lf 801728703997820940) (lf 15906676909) (lf 15906676909))) (node (node (lf 7379454317793297612932) (lf 139651063988252) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460059277) (lf 900803494800850968) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 9372062982216054931510) (lf 1728707) (lf 1728707)) (node (lf 8121131113) (lf 6936723447322287325198) (lf 8121131113) (lf 8121131113))) (node (node (lf 79724190736521) (lf 116561319460922) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503578662) (lf 927847081589604380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1007643) (lf 1117009263874277460) (lf 1007643) (lf 1007643)) (node (lf 3408153) (lf 90170691289124) (lf 3408153) (lf 3408153))) (node (node (lf 119307280490633) (lf 864770297587531792) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592305) (lf 7822320294045380313118) (lf 4362592305) (lf 4362592305)) (node (lf 15906676933) (lf 1062972120223285308) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 97867541135396) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630683653) (lf 900827137522073616) (lf 104465550524466) (lf 4630683653)) (node (lf 57727112241189) (lf 83569326391320) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 7822320301741961707564) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 7674584201973245181964) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 1116982328389730334) (lf 1155085) (lf 1155085)) (node (lf 16040583339) (lf 774706000279355420) (lf 16040583339) (lf 16040583339)) (node (lf 729159) (lf 954876376337989690) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 765699907515662356) (lf 17114816755) (lf 17114816755))) (node (node (lf 10134659219) (lf 1116999922857476160) (lf 10134659219) (lf 10134659219)) (node (lf 67624193466427) (lf 954876376337989660) (lf 67624193466427) (lf 67624193466427)) (node (lf 1810525) (lf 14161117196) (lf 1810525) (lf 1810525)) (node (lf 3178789) (lf 1098971778305130538) (lf 3178789) (lf 3178789))) (node (node (lf 10671579283) (lf 7084306408210998558736) (lf 10671579283) (lf 10671579283)) (node (lf 46734412161093) (lf 6715389554328785485864) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 87970057420808) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 8707709969688055742500) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4764852231) (lf 864780748853870616) (lf 129755123646526) (lf 4764852231)) (node (lf 127554691580040) (lf 774702702684110872) (lf 127554691580040) (lf 127554691580040)) (node (lf 61028197523471) (lf 1144008871808598060) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846348531) (lf 9395634188) (lf 16846348531) (lf 16846348531))) (node (node (lf 94567463469188) (lf 864785690951942188) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369129474381414440) (lf 92364077334556) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1827015) (lf 1116998268757835840) (lf 1827015) (lf 1827015)) (node (lf 8523735103) (lf 9002749779680795328532) (lf 8523735103) (lf 8523735103))) (node (node (lf 954846693886673028) (lf 113262784675918) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094124061) (lf 6715389548831227346974) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738600517712) (lf 1826976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 15570567272) (lf 3244337) (lf 3244337))) (node (node (lf 105014166282383) (lf 9371720687753653223440) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 92365419659304) (lf 13893181639) (lf 13893181639)) (node (lf 15638241481) (lf 6936741458422261956616) (lf 15638241481) (lf 15638241481)) (node (lf 3514795) (lf 7231970444888118886438) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 107214597963804) (lf 8560226102284798001212) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 9150404799263056248856) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 7822320307239519846454) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523817079) (lf 7231970430594467725324) (lf 8523817079) (lf 8523817079))) (node (node (lf 13892706443) (lf 900827140072210486) (lf 13892706443) (lf 13892706443)) (node (lf 3422855189) (lf 864791188308672540) (lf 3422855189) (lf 3422855189)) (node (lf 5973286937) (lf 9371900862525073948744) (lf 5973286937) (lf 5973286937)) (node (lf 3293443) (lf 6936777493816350752788) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 1144050655733727352) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 819742000042917918) (lf 69823216705591) (lf 69823216705591)) (node (lf 1597603) (lf 14966669354) (lf 1597603) (lf 1597603)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 864770298393133072) (lf 303139) (lf 303139)) (node (lf 99135754527523827993837576) (lf 954855486422417448) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16846282987) (lf 6051171644292049518604) (lf 16846282987) (lf 16846282987)) (node (lf 3228021) (lf 103365502009386) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1335443) (lf 878285499884830736) (lf 15972810800) (lf 1335443)) (node (lf 10847144912192706764834) (lf 1143993478645809168) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663051) (lf 94564442914860) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318350) (lf 882793497290637324) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1006739467) (lf 878301993499017246) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884133) (lf 83569326784536) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327135043605) (lf 954868679756480570) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437736) (lf 103363622961166) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 114908697059465) (lf 136352529055802) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015642841255) (lf 1144019866924613660) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056413) (lf 1004379691844468744) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 1044925284241702948) (lf 3375389) (lf 3375389))) (node (node (lf 972865490711134356) (lf 79171279880208) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953567420) (lf 86867861667870) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 9002812838871671652388) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074084997) (lf 954870333050617872) (lf 130853829984306) (lf 11074084997)) (node (lf 26940786647049) (lf 711652307900809240) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947140) (lf 927836086473424940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960209) (lf 9002749775282748817420) (lf 16040960209) (lf 16040960209))) (node (node (lf 42333143965709) (lf 774711505823563816) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040386703) (lf 900806791724777500) (lf 16040386703) (lf 16040386703)) (node (lf 679959) (lf 1144030862041055290) (lf 679959) (lf 679959)) (node (lf 16846266557) (lf 846764700808478740) (lf 16846266557) (lf 16846266557))) (node (node (lf 12013756563) (lf 927851487487967304) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115755) (lf 116554675683356) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820749) (lf 950363984375562252) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 127554087092272) (lf 3326245) (lf 3326245))) (node (node (lf 10478020865789331144716) (lf 756683908678221840) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681079912863791333380) (lf 774711499985092648) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1044923083607834632) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 9003074047650059616292) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 954852741401444376) (lf 134154378182736) (lf 11208302727)) (node (lf 11611234443) (lf 7600833261072361553944) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 100060658876470) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 1044912086343614476) (lf 2007157) (lf 2007157))) (node (node (lf 43432789794823) (lf 107213927055404) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908654132547092496) (lf 1144006672784883740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1630359) (lf 9150512907644345892928) (lf 1630359) (lf 1630359)) (node (lf 1148555360443547838) (lf 6567806583544469602324) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 116558434312324) (lf 116559172075604) (lf 116558434312324) (lf 116558434312324)) (node (lf 35738221912093) (lf 774706002426953758) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 122606552743972) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 855787294031331388) (lf 3424565) (lf 3424565))) (node (node (lf 8191210140627843104910) (lf 7822239221555506102288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15503777927) (lf 864783492532666408) (lf 15503777927) (lf 15503777927)) (node (lf 16712016041) (lf 97865662087176) (lf 16712016041) (lf 16712016041)) (node (lf 3211625) (lf 801734195516145706) (lf 3211625) (lf 3211625)))) (node (node (node (lf 110511187370119) (lf 107215269134364) (lf 8781713131959281877052) (lf 110511187370119)) (node (lf 26941055082509) (lf 83567984459800) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412305) (lf 100062001201206) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798647) (lf 8781496932788888633356) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 954870335600754742) (lf 1187857) (lf 1187857)) (node (lf 7852236837) (lf 954863182198259740) (lf 7852236837) (lf 7852236837)) (node (lf 14564368537) (lf 116554675683404) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 104463537258516) (lf 3227913) (lf 3227913))) (node (node (lf 6715326495144419672198) (lf 6715299469142098378768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 86866519343134) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 116011093688368) (lf 7047258181) (lf 7047258181)) (node (lf 3506497) (lf 7674611236765148987428) (lf 3506497) (lf 3506497))) (node (node (lf 1351843) (lf 9150449830861283524624) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 1144006672785342504) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 720657313635139596) (lf 15772246187) (lf 15772246187)) (node (lf 3424633) (lf 129753781469226) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 1138821) (lf 3219847) (lf 8707709972986590625834) (lf 1138821)) (node (lf 3020234789) (lf 9150485859658302554128) (lf 3020234789) (lf 3020234789)) (node (lf 128107668906181) (lf 819749695282135084) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429720636300764741676) (lf 6936642381429482881036) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 92919001391241) (lf 116559171977244) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124849165) (lf 7379562404179991855128) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448521) (lf 9150512902146787754038) (lf 14027448521) (lf 14027448521)) (node (lf 17114783987) (lf 8707800028486463782924) (lf 17114783987) (lf 17114783987))) (node (node (lf 44531361898505) (lf 1144014371850010678) (lf 44531361898505) (lf 44531361898505)) (node (lf 1387172460931465236) (lf 5100748828) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 761931) (lf 1144050653250650188) (lf 761931) (lf 761931)) (node (lf 3244301) (lf 130851816718356) (lf 3244301) (lf 3244301))) (node (node (lf 1261056275853262856) (lf 9150269686876188377104) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12819292319) (lf 1144001175226892318) (lf 12819292319) (lf 12819292319)) (node (lf 7852564549) (lf 14161526846) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 846766893926055972) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1044938474622779440) (lf 1409359877)) (node (lf 100616656707719) (lf 819738698689249304) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893197963) (lf 7600923344060025405484) (lf 13893197963) (lf 13893197963)) (node (lf 1958123) (lf 1098966279404814348) (lf 1958123) (lf 1958123))) (node (node (lf 11476770955) (lf 900827138461597726) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 954846690329395224) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134704470204565) (lf 109957605818426) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 7674692289463813898254) (lf 2056315) (lf 2056315))) (node (node (lf 114909770817673) (lf 107215269232704) (lf 114909770817673) (lf 114909770817673)) (node (lf 855784546461073558) (lf 1117002666804314140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728715) (lf 1004384090159480844) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 93469226172458) (lf 3522845) (lf 3522845))) (node (node (lf 2080612379) (lf 7084261372214724771856) (lf 2080612379) (lf 2080612379)) (node (lf 565315) (lf 9150512888952648220702) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 8707493781512778776584) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 127554355527716) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 1144021517400522768) (lf 107764756545596) (lf 11074183301)) (node (lf 128104447402149) (lf 9371657641756916432920) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535523139655) (lf 7822347323339725979692) (lf 44535523139655) (lf 44535523139655)) (node (lf 15973843152) (lf 6936741460621285212172) (lf 15973843152) (lf 15973843152))) (node (node (lf 81000834017453136398098436) (lf 1116985077504344104) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130854635782286) (lf 1116979577059786780) (lf 130854635782286) (lf 130854635782286)) (node (lf 1827033) (lf 7600959383852160712768) (lf 1827033) (lf 1827033)) (node (lf 137455329968348) (lf 738671705970737172) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 46731190542357) (lf 113262784528460) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178115550791936065562) (lf 1144050653250650140) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 778319) (lf 116009215361044) (lf 778319) (lf 778319)) (node (lf 3162411) (lf 855781796473192498) (lf 3162411) (lf 3162411))) (node (node (lf 10478164998020038557708) (lf 7084324422609508073488) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 954873085387358340) (lf 9371720700947792756776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757367775272) (lf 8560027915313891016712) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3539291) (lf 1044926379994775590) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7305658333200028598407) (lf 1116999920173121560) (lf 134156391448686) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 819738698957897752) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1144014369366425654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662549) (lf 103363488743436) (lf 16443662549) (lf 16443662549))) (node (node (lf 113809185431691) (lf 1116987276527599660) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053122240674) (lf 94563100622876) (lf 133053122240674) (lf 133053122240674)) (node (lf 5973385289) (lf 1116998268757999680) (lf 5973385289) (lf 5973385289)) (node (lf 8523620417) (lf 846758097833033748) (lf 8523620417) (lf 8523620417))) (node (node (lf 2080563207) (lf 1144030862041055267) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244535) (lf 9371720695450234617886) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 1004406082002976804) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 1062953976402378814) (lf 3424567) (lf 3424567))) (node (node (lf 106113677910161) (lf 900799095143612432) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729259986953) (lf 9371810772940340330536) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 7010609499510527197192) (lf 7315742763) (lf 7315742763)) (node (lf 3244397) (lf 1044928579018031146) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1062947375842476080) (lf 1138823)) (node (lf 774711505958748292) (lf 1116971880478769168) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668906121) (lf 9150404810258172526636) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941733) (lf 738678309214519308) (lf 1941733) (lf 1941733))) (node (node (lf 6198790635083801870468) (lf 136350381572124) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460059301) (lf 9150449835259330035736) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912791167120) (lf 9371900852629469298742) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781943) (lf 846764700405825550) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398541) (lf 109964249595962) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638307680295) (lf 139646432919580) (lf 34638307680295) (lf 34638307680295)) (node (lf 679963) (lf 1117005965339394126) (lf 679963) (lf 679963)) (node (lf 3375377) (lf 8707718968091217477652) (lf 3375377) (lf 3375377))) (node (node (lf 88520954929289) (lf 774698303697944592) (lf 88520954929289) (lf 88520954929289)) (node (lf 1144019871287656606) (lf 9150449838557864919070) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15638241477) (lf 16376291444) (lf 15638241477) (lf 15638241477)) (node (lf 3375433) (lf 1062939679261065252) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483134469) (lf 107212047859728) (lf 1044949469739221040) (lf 2483134469)) (node (lf 1384489) (lf 83567984214040) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 9371810775139363586092) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718415) (lf 90169349013516) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 954870333990141982) (lf 13624270987) (lf 13624270987)) (node (lf 11476983951) (lf 1143997876692320280) (lf 11476983951) (lf 11476983951)) (node (lf 9002984002601856041108) (lf 6443073594) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2089211) (lf 7674728318260832927758) (lf 2089211) (lf 2089211))) (node (node (lf 936836693155233928) (lf 105564055797824) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974220062870) (lf 6443073564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1663131) (lf 1004392886252634124) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 855777398426681386) (lf 3473695) (lf 3473695))) (node (node (lf 2080595987) (lf 9371657637358869921808) (lf 2080595987) (lf 2080595987)) (node (lf 1630403) (lf 1116979577060327454) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 81372987424776) (lf 16577798375) (lf 16577798375)) (node (lf 3490133) (lf 7231970443788607258660) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1006706695) (lf 878296495538143256) (lf 130854501072956) (lf 1006706695)) (node (lf 127554691580068) (lf 7822176175558769311768) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028331806735) (lf 9150539918246993887276) (lf 61028331806735) (lf 61028331806735)) (node (lf 7852679219) (lf 8707628891700623392780) (lf 7852679219) (lf 7852679219))) (node (node (lf 79174300680324) (lf 94568939208748) (lf 79174300680324) (lf 79174300680324)) (node (lf 35737416605713) (lf 92362869375004) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728711) (lf 9371846814931498893376) (lf 1728711) (lf 1728711)) (node (lf 134156258083004) (lf 7010501419716539875348) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 117108257235091) (lf 136352529055820) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738222026797) (lf 756691605259616286) (lf 35738222026797) (lf 35738222026797)) (node (lf 2089183) (lf 116009483894820) (lf 2089183) (lf 2089183)) (node (lf 3326251) (lf 12751994942) (lf 3326251) (lf 3326251))) (node (node (lf 10551960982613777399822) (lf 7822194185559232315408) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630279) (lf 864783491727310888) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 6936723444023752441864) (lf 15638257833) (lf 15638257833)) (node (lf 3440993) (lf 127554489745446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926016521) (lf 94568939094044) (lf 7674728343549600366652) (lf 40134926016521)) (node (lf 33538124898341) (lf 7600878297068635340824) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 864791190456238134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443547861) (lf 129751768203276) (lf 16443547861) (lf 16443547861))) (node (node (lf 113810124972175) (lf 107214597996598) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094058533) (lf 1116987273641295900) (lf 4094058533) (lf 4094058533)) (node (lf 8120967257) (lf 1144024264971223112) (lf 8120967257) (lf 8120967257)) (node (lf 211114286383168) (lf 1062930883168043028) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 10268893319) (lf 136352529055840) (lf 10268893319) (lf 10268893319)) (node (lf 69823350956087) (lf 819741998700740638) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 14966636582) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 6936723459416915230756) (lf 3440955) (lf 3440955))) (node (node (lf 105563922088080) (lf 1116971880478621712) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874249) (lf 92365419806760) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 8707709954294892953608) (lf 16846266603) (lf 16846266603)) (node (lf 3285391) (lf 7010564482205951082538) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3211649) (lf 13959299120) (lf 1204363)) (node (lf 1026915284114751620) (lf 9150539902853831098384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262138234951729288) (lf 94563100737580) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 10738565132) (lf 1957999) (lf 1957999))) (node (node (lf 7379454317793767399558) (lf 774708756708950046) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884139) (lf 9150485864056349065240) (lf 130304812884139) (lf 130304812884139)) (node (lf 1990867) (lf 900825483422728250) (lf 1990867) (lf 1990867)) (node (lf 13872496543863466164312) (lf 6936741461720796839950) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520417992845) (lf 10939531322) (lf 88520417992845) (lf 88520417992845)) (node (lf 11437512784544503578646) (lf 954868679756480540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608356753915930) (lf 1144030862041153620) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3424537) (lf 801730904363253796) (lf 3424537) (lf 3424537))) (node (node (lf 119307817394313) (lf 900799095143366672) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362575921) (lf 900806793335734302) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 1062972120357503038) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 6936777502612443775012) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 107212048007184) (lf 107764085456946) (lf 4630814725)) (node (lf 26940786663433) (lf 1116976278524887064) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 900814489917128748) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 8560027917512914272268) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740957888523) (lf 1116999920575774750) (lf 24740957888523) (lf 24740957888523)) (node (lf 16040419471) (lf 819741997224149020) (lf 16040419471) (lf 16040419471)) (node (lf 974937) (lf 1144027563506122810) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 87970862727188) (lf 17114816747) (lf 17114816747))) (node (node (lf 10403094675) (lf 1144019869408149568) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 113256140750876) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 14966423564) (lf 6510321749) (lf 6510321749)) (node (lf 3195173) (lf 1310768) (lf 3195173) (lf 3195173))) (node (node (lf 10671579275) (lf 7379454313390888255504) (lf 10671579275) (lf 10671579275)) (node (lf 55531042054213) (lf 774711498777133096) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 801728703729385480) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 8781496945983028166692) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 878307490654584856) (lf 134153170223166) (lf 4765048839)) (node (lf 127554691563656) (lf 7084324427007554584600) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465414) (lf 9372062976718496792620) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 846753699786522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 94567664820356) (lf 878307491996762156) (lf 94567664820356) (lf 94567664820356)) (node (lf 1369121227708629008) (lf 954855485616750620) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 2023647) (lf 1144019866924712000) (lf 2023647) (lf 2023647)) (node (lf 115457101795695841518534718) (lf 6567788569145960087572) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 116558434312338) (lf 1117005970372755534) (lf 116558434312338) (lf 116558434312338)) (node (lf 33539064438813) (lf 774706001218994206) (lf 33539064438813) (lf 33539064438813)) (node (lf 843877) (lf 104464342736958) (lf 843877) (lf 843877)) (node (lf 3260721) (lf 15839002732) (lf 3260721) (lf 3260721))) (node (node (lf 105014032031887) (lf 819734300911386640) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503794375) (lf 1116985074618155048) (lf 15503794375) (lf 15503794375)) (node (lf 15638241449) (lf 9127198728) (lf 15638241449) (lf 15638241449)) (node (lf 3539297) (lf 7674692302657953431590) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432583) (lf 10939219996) (lf 8707800054874742849596) (lf 84122371432583)) (node (lf 59927477723179) (lf 9371765728147973521432) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523155985) (lf 900819987475267638) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147447) (lf 7674692288364302270476) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671480967) (lf 107214598144054) (lf 10671480967) (lf 10671480967)) (node (lf 7852154917) (lf 900819985864507420) (lf 7852154917) (lf 7852154917)) (node (lf 8120901657) (lf 1117002666804510792) (lf 8120901657) (lf 8120901657)) (node (lf 3326211) (lf 8707664924895688933396) (lf 3326211) (lf 3326211))) (node (node (lf 10671546503) (lf 1144050657881211000) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 9150404802561591132190) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 1004406082405629994) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 93469494558756) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 7600923328666862616592) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 9150539916047970631720) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 78074720927756) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 104465013653546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597587) (lf 89619861569552) (lf 16375513136) (lf 1597587)) (node (lf 10847144904496058220550) (lf 9372062961325334003728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 1116987273641410604) (lf 5302231115) (lf 5302231115)) (node (lf 1648386740300103758) (lf 936836692819181580) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 2885787659) (lf 89620801339422) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 1116976278525280280) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632900) (lf 105559559241786) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437720) (lf 104463134605326) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 114909770817679) (lf 139648916504634) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015642841239) (lf 109956263641116) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810587) (lf 14966390792) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 1062939682751217700) (lf 3391773) (lf 3391773))) (node (node (lf 972861642219094152) (lf 1116971880478375952) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304800) (lf 1116979577060163614) (lf 106115624304800) (lf 106115624304800)) (node (lf 9003074085041038983332) (lf 630578717843881992) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 103365099356196) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221568645) (lf 89619862126608) (lf 134152364916786) (lf 13221568645)) (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344237589254090412032012) (lf 954857684640301100) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927441) (lf 6936723446222775697420) (lf 16040927441) (lf 16040927441))) (node (node (lf 42334217707533) (lf 878296496611885096) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 86866519113756) (lf 16040583311) (lf 16040583311)) (node (lf 581655) (lf 136347495694394) (lf 581655) (lf 581655)) (node (lf 16443613405) (lf 855771900063236116) (lf 16443613405) (lf 16443613405))) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 1117009263874179100) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6241820701) (lf 1004407179904008204) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 129753110380592) (lf 3162407) (lf 3162407))) (node (node (lf 10478164980977407000588) (lf 9150341744470226436112) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 7600833269868454576168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 6125057697579801018376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 765703199339659302) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 954870333587488792) (lf 130857453863016) (lf 13355786375)) (node (lf 15772000427) (lf 7822194189957278826520) (lf 15772000427) (lf 15772000427)) (node (lf 114912858300559) (lf 927841584031416374) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679253) (lf 1062926485121531916) (lf 7852679253) (lf 7852679253))) (node (node (lf 9961376916589078724614) (lf 954857689941966892) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 819749693805658140) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 9371873836529263165504) (lf 2023575) (lf 2023575)) (node (lf 1148555359906676926) (lf 93468420816916) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1237015) (lf 116554675683395) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 7600833264370896437278) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 1004400584444756004) (lf 1925349) (lf 1925349)) (node (lf 3506485) (lf 936852087324147772) (lf 3506485) (lf 3506485))) (node (node (lf 8191210140627843072142) (lf 819734303461523472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 7600923341861002149928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638012073) (lf 103363220307976) (lf 15638012073) (lf 15638012073)) (node (lf 3228009) (lf 11408900138) (lf 3228009) (lf 3228009)))) (node (node (node (lf 84122371432581) (lf 109964249595932) (lf 8707800059272789360708) (lf 84122371432581)) (node (lf 59926672416805) (lf 954846689523875864) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395977) (lf 1116992771199696950) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130803) (lf 9002857861673805905932) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 100066497658934) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236821) (lf 100062001020956) (lf 7852236821) (lf 7852236821)) (node (lf 16711885001) (lf 1117009263874179148) (lf 16711885001) (lf 16711885001)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 684626312090026000) (lf 1253401) (lf 1253401)) (node (lf 140200686117047) (lf 927828389891883038) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 122608163455024) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 8560054952304818077732) (lf 3522881) (lf 3522881))) (node (node (lf 1368227) (lf 9371810759746200797200) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 9372062974519473537064) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 6051198665889813790732) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3449251) (lf 134151828045866) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p36605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a742ed85d30b962eec8b891b90aee19fc358869f0d8e13ec3208bc1078a2ef48d091bd876a3da28dcc60b0d661b1a8b8c4f10a8645c45e0519f8aa20df48cf805903bd467e2a8837d22ce445c0da80209e932b2c7a48b49034e2efc281869f0d0a2ed48bd8bc706f21a748a1854921261ca440687cb237207a45e189b10a76467c8ddc4ed090a15528dcd17b178e15245658f491692069c5df85030d3e1a145da837921261ca4406871d09be450c0ce8141178614ec0e091b786960e8a7a4cbbf0a061a7c342867f0d3a16bc26f914303ca06745db8bb5177e1a7445e88bf0bb6174c5dd85770c161acc3638543210e2f041e28bbd05c20ed47a451b58c2e0b1a399c7810e65450e5dc917b228546ce396831723631ffc3b351af8f9e46b63ff8716a3571a0c8d4c67f0aed1fd63fb87f4a34f18bc23351a58a9e0e140ed85310db9468e0b183732335468623f919f8bb62eea8cec55522d345a4394519b89e215140d9917f0399466635b86b50aed465e0208153002e03528cac4970d6a196a8c9c0ef08d1464624984aca31f05a48a9518d816a04a28c5c493095146263ea87d2a2f72efc340917b0d3d461e09c82e4a30b06b41a881c0a2f7138c28184fb09fe45ea8c1c1c12303449438a511f834e058488f81cca2ff42b40c2517d82c2454a8bdcbc317822eec52491718a8a14dc2488acb177a051c23f83b5094242ec88c40998a9e0e348b84097812e001404c51338ba644ca8b7c6810a9e45ba5dfcbbf178e1a042a788bd117e45be33286690d5e45ba8bcc1472273124489c517785c21cc485387d50ee145d634091738a9e45c635786dca2df1b6c8b6c6230c5215da8b5c503033945a640687caa2cf15441be916582f2076a898c5032261458e3ea8725038145860db80e303b144fe2758491227d457e3e9915d8faa1df25dfcbbf1595456e342915989fe176c35151578862145a8aac80d10152efe3358bc10a7e12442a4865d178613945df814d177a128c3d488090f9a1554238847f1776176c3254bbf829a19a4332853f0922152432e88bd117e139425187a910121f342aa84710c1644b45de85cb08ea2efc6e38648a2a7152c1b481b3039945461fc914f8f5245364048790a2970534251514985c20d0a89bc503226d451e0a681c0a28b1ffc3d55143978e1b9c5e151419012203a89fc4a3030a44f63d488090e2944ee3d488090e5544e625187ab0ffe1c840e0513783ca05b40ce51358b5a1b6a899c6810a9e172c2bb86b70c461b6a898c171033944be2a786af0d021b6c31486230d3e44b633286690aed44ae3ea8730a2530d940e65127a16a0702892c8090e3d448e394880d0eed44860d3909f223f070488ec729101a1c7288dc4fb0d3d44662788554a22f06dc0ed4209806e082288ac4f7030d16ee2dd85b909c1444e34686dc80cb07fc2dd80648ae315b42b8813d05d51f9e02080d48e331f5438c47398e721fdc3f38602a1f70804053829504c50a8615090faa22313fc34f42998be6029c14c8262a1e30b4c06bd0f10e6d034e069800701ad443e281819ea1df080c877510d8bd6442e050825aa1f7010487d5109a11a03523c4c7c90f11441e39f8734a20b16bc2bb46a589f21382032c0650459129e02484a68d3b1a7426586a48fbf1d543fb87de8e0b201c3825103901a1fe2880c74b0de6433287fc5fb0a6543f63fb87e6a1f70354844c6c50d7a42323f1d0e905b51c6e0fe90888df71bec38d46cf8bca1684301855b0fc620143ec46c98d92147436743cd875a0f3287cc06509c143de30182d521eb43c43f250f383fa010c14d820e8de3179c0fc86f0a1e3201c3a950d18b3608460fe82108de3027c21d86f0a19f00440ad47e983fa43423a3c1fd219d1bc630287e30de21d1c12d46f98df21fa239fc8050e7d43be09c90d8a1db07f4025859d0429181e21d86068e871f8c30246f38de61d0a2f7c5ef0be214ca875c2d521d31cfc402875082f705ec19750e78e821d264038748842f07f410b50e5875a012c2ce83c8a1c707f42c88210a1c320143a350df8a8612b286ec70721b71fdc3c350d98ca60baa86bc7e721ab1fdc39c50d38bfa02cc13150d18b36194c1758009042d433e17282e70012158410b50cd83f2014c10f50cb901a1ca2864c5950d8d431e3298670a0bf1a5482f50c580a2169410f50c3816614ca6e3c62b0aed1e563f987949a7f08e41188dc6880f153485743fb880e0fec2704d3d9a7a34fc27042ed8cae080c19082ec8cab138429986550aee1adc34850c1a142078420dc1b70041105620d84c90829129e1d684a70b320f322fac5f70bea14ca85fc501033d42f628081a0a1771f342e4c8090f51171e2e485570b8d42e63d587ff0e4142de29d81bf0aaa42d638f88090f9942ce1ad8398887f107c21f50b1884e11ba129c1fd03fe094a857c3d508d942b6394880d0e2542ae28181a0a1531a3c2bb50a7835a0d541a141a38bfa14ca0ccc1a3099a0662852c0b104c5428e2f38602a14305cc0da81e0869f4284585834f15d942861a8835d1839427e2a581a72129185630686150aed42761b3909b85c20c5a84cc08d082d425e170834d060d42561b6909382d20732848c5450a8e343a847c539090610fa846c0a5015214ca845c5710abe42260238216a10f04e4174508583ea0822841c041019d) (ReplayFast.packedGroup 6 0x185c90951398a7e139c89c512fa2821db2468c3b911a6235c89788d1185544be281912e96b345bc34f48d18a760ee42818c13035a30bc46889c723262d6490e8c230bb61234044841909b60d54900869b0cba19ac61484e52271487629d8503035a13b48bb8c030d0a1a7c32e866b18520d549009138a2ef0ddc35481ad22ee4882468c53b0a06304c0d688d11846176c1aa920103821c74406876b242a300c90cc6850d4548563548375177948060a0814d21be30a2468c53b0a8a304c0d691bb0f9a202438f835511a2070a8f0d21d138d477e05e8e1ea33b022485551938a06234c46b88d583c605b42a880ed03b206d40db8acb03361f9c094476383c601de0b6855101da04bc0ec807700fe06d420d43b9985a0ee43b18c2a91a302f4612476394ae13dc60981ad0dc630bc4688b59242a1c4c40687290ec52346357853b2226300c3e9c16323e21c54254c8090e3e47721dcc3b9185a22f46158c13035a14ec5ac86e3185e1abc277854b11a6235c3e989c70952308c4688c2708fa46743b148d18a9e18bc1ea84870db6119c2128b490baa19223e9c6af16b2152c3678c270ec61ca440687cb0aaa11d461247638d5e153c90c8c030d1a477a367c54f0c5e1b6c26d80f114910ee61dc8c2a8d5715441ea848923250ee661691e1185e1abc8898c030cee22f4277853b0a8a154460981ad249e271c1dc86ab18461b3c613847d0aaa1f34404871f0f32309405e841f038611041a586010d991b3e3178487215d1aae27785450d5e234c46b85bf23761f4c3e787d50ffe20043c986972402197461391b90d8e18bc3078b490db50ee64e3867709de14ec2a281ad11a223542a18c2501a630a405e8483092242dc2aa87cb0f9a1f4c3e7880d10121f543ff87630f3e1efc38f879910021e4c0e19251184639ac2438c27083e10fc220851707721274355833506761a5c18b86cf097e115a928c5bf00de0ed41fc524f82da078c5e386af24a2309c92781e3185a444c6018677117a13bc2a2816d0aa2234c46b8c230b7e48441e88c25083e4954406879f08b2115c06c861703b21b6c0da81b709962b2c0d052558ff21a5c32e83630d95444e2a8838b2225494e1c686dea4a3154431780ef0db6136c524524f83c605b42a8851f071a076a857c55101f242ba926c491094147868f08c2ca49702f40e15249a24a1de2923c3d107ed491627d90dea487150462052418cba19ac626923f8a7e44e291ec5030d3d48ee35185b109c148e629d81a706b61b9c91bc69f246b19743358c512467053489c52318d021a7a917c8e111be45ba8a5c66b22961244614521388e219242ed92128deb000c3e486f4a45b162c2bb522b82c20612256c4930a8612b2894c54b225148a6044848d025d44a633984c122520caa913c0b50255489631d86c8a44702f462252218a960de4849521f8c621b6a90ecc2501a602f42418e1ea437120c61252198a964862254c4ef0a9616fc03791bb090a1f2c3e7880d0ffe1ca43c983f7097e07341b28bc109514866849921786ca2f0290ac16123e1484e611921188fe30928d3c3d5234d483e2808089026204bc05180d5008a010420984dd03351ebe3ea87ae8e231e04388520d901a1e7a0c4c189097206025e0c54f1781482e28a8509038148260a0814d21be313280ec6d52039481e23f8c44a40b46b43bd50df8926437a901c49109d20534330853f094548062df84f300de0f4423d83f6a3ff1b9462a51fd8dd247ee3738c56a3f3133426f869ea3ef1a0c2e5869aa3eb14ec2a2866b18521244272914b217615528f9c5d30c1e19128a5c65d0cd6452c61444a98dc630ba1e0c3c1095147c60a28184a3df19743358c5123db051489f50df8cd6437a8f5c685065d47a607681f0976f13ac5db51e785a23cda8f2c60f0aed478e2438406a3c31b8c61551df87121b725e1c14703812ee68c08184917b2f0c45e8bb8a3bb06b41aa91db828a07028ecc4dd09b60caa8ebc14f0041475633385768653053429f866122710c9e19384df0651474e0b0913ea3a305c427e819ca2cb147c28c9164978f022485e4bc58b921fea565c07f00ee008245ecacb117a2f143718bc7239f153c357868d06fe1b728e6c1b323970c5c8e4c343238f1d948e2c8090ed9470e24883b5093d46fe01c80d0a2f720343b1510385c240d25dfc63516912ed688187628f6720343d984c296931a1c3458576895b13f4256477f8f021dfa3d1c7f30f452b2e5da8bbf15962d225dbc14703092b2e56588bd178a05a40d3854b176e0dcc849872d0ffe1d9c8b8c6772135450e330913e977f2ee45df8bc71e930e142a886af178318c436f4bb9978622f45e286e917712efe5e188bd0dc62f125dec2e1214d2eee84680209493122c23649b18d0a1a7a45ec8bd178522fe2e991b90aed22f64d88b49177e1a74565853b1e9229248bd8bc70a9222f445f85db0ba6172c8df8bbb0d3e45c427d91b9178215dc0a386b10d960d2c88f8377176d26c65de914303ce26c28e0c4bf030546fe33f8bbf0d3a16bc7a48a49117a22fc2ed85d3177615dc8b891b8936326c45df869d1e92292445e88bf0bb6174c2e58bbb012e01b42429171237215dc35886c70c8237825decbbd1785455e394872b101a202438e87a70f8206fc8ab84a0a34301b40c14bbd9e9229245df88bd117e)) (q (ReplayFast.packedGroup 6 0x20142ad47c1900a1faa385c8050e15156e3ec855a8f7f1f6c2ad45178f8e145a3dec7c30a2d1eee3e285168f731efc28b47b78f82145a261c7b909851ed63de84c28f2f1edc261478d8f76130a37bc7b50985108e3cb842287a71e341e940038dee000a92cc169039b152c0e6525789e215562a28554a4ab005c175525382da076a84ac54b21290f062a183c0a26b153c89a52198a064862857c487215d2f063578bc0a22f154488b51878406461a886c1f92219431e2cd90c6a1b3080c86c50b18a9a42c210ac1fd04290f161d683c487970eb41e5465b892e196a852c201214904fe24c813e842707f4109420f83fa083a116c1ff045912c624984b08957124c25544af892612ba215c3b108550f1e1d683c687930eb41e444698a9a11a21efc3af07bd098e100826288d7153423544678a9a119a236c54d08d911be2a6846e8db7153c36d46df8a9e1b7a175c20305d50ba610182e885cb080c17242e784060b9a843c203210d49460b890aa83bf15440ef41d98aa207620edc55103b507762a881dc8dbb153c36e46e18a9e1b828cac68723290a661008298a1a7080486950a18aa24282927c5bd0d39490634f869d23ee19fc45f41e18aa2078291cc3650f5548de1eb84e0a46b072c2898458a44b0f542448418a43f058c88cc4f10a8a061c8d79118a33705848cd52178072023a908c3011b5d0f06249866f078144d63459134a41319bc333916ca40f1abc88952058292450a900c17909c147fe3058b48a3fb16bc2f151e58a9a0f54270519d9b4638fc11d8e78a2c30c047cf515da38a1caa8a6c681013143f60ce81a1029e2b2a86fc55122c11e1e30290fd0f0d2f161e8843f07e645343cc4b5982e2067a46ad14f07e103a65e2869681c7038c07480209017460c0c447ab8a9605840e647a98a7e051c8c2479388f2491a38fc14103391c5e35986b10aed06061dc88bd0f52060426384cb0a0613ec27f871f243e1c5a3b2c7ff0f2512862488147230a42e42504729a44a1a7238fcc37183a31349098a608e2f493c373921683031ea40c0834f8d5e1a045ac41818f520ee445e871f0bb61ca43b28c5514c230741a781ad03023034342869b0cd6482462684eb248106061b588e511c6058c3b689d105a201ac1cc91ff0ef631343ff90df0e2e05040c0476d8bb6123432586490c1e182c31687678aee44b433f869a8ecb176c29d924f035a0d443738a6509e21d9c60883670ec91d9e34292350d351d9647588ed0bb6058c8f791f70d3619fc3b289d505a201ac1cc9205030d1d9624692110c96189c8f247598c1e4802394c71f0f52176c1dc88bd24321ca460e8c55069e30341b592090cf64854170876d0ed6202440687790eca1d641cc831504620c0a394c5db249e0d4429d92190dce30443b38367224246145b3872522ba1ca41cc82d113a91d9e0a0814d21be3142394c16d03c6467238fc7a9077222f439487670f560ee43d488bd186e298403891ff189a437c0a081890e2a202438f924323091eae1dc87a90e5222f460e8767a49e14ec3738c3b14ca485c03890df028247f2394c8bd07721ea43948c55117a0ee43d48729183a1eac1a881ad186e202c3b347318e6245741cc480b8d0a1a7c3359209189a139c920476796c60dac3548549071e303433d909502d21cac396873110121ffc3ea876d0ece204c1a2831b0dae096410c861705851eae1dc88bd0f521ca460e836b06a2238c47288d513a20b441cc8777101a1dac90a8c0d070e457a394d24f101614ec2a287ab0dce30ec5b384ed240e15543e5880d0e52427c60886852471457e1b1904490170d440d6853b06d60d9c61d8c1109da1a1491b47ab90160d4429d86e711da23ac3d5854505a246ec8af8398a49f1b9c610521f8d5e487a90ed24907311c9e3c08726a42f299461d8c51242701c48ffc53f028e47f60c4918123091ea61dc88bd0f5247ec8fe9213183a0d3c0d68c1d16c60da42a588e511c61abc2a786310db61a34343868b181a484484a89d123fe1ca2909c5450dd2307c5b281ad06a20da45b288e711d21abc2a78bc10c620e2436d8c0f0d0e1a2c84a92110e52274c8ffc80d05a247fa908c48d0c92191c2ea92018c1615da8ffc777073147f61dc8c4923f542be31990aea3f747f48fd8c52a3fb1ba48ff51938d5e485a468c6af16b11ea646886af0a9e0ee43d48c1d18922d8c31886db0ce61a34606918f02d2452e39691418ffe1d9c84e509388e63102624c6af180523461dc87a9077247fc62947a9a3fa1abc3d486e918711ea637487a9035a2d64346853b0a8a303c1b38c0316ca424c394880d0f9646ec46886cf13a5300e2a7863124a52d662a7921e91a313b429d85450dd2155423c8c4890171b9c61d47ab91aa27523d4c6e9183d1e7e39091ad03110ee661588bd0772234452b853b0a8a304c0d687ab185e153c35786810db6185c3178c27101613ec27f8c29184611e41e891190f521f2c288880d0f3e115a405c68111ae234c5ac47ab94ae06b4354880b18061eac27d84ff1852308c90887a9828e1244278853b0a8a446485b87cb0f9a203440487bf0f52145c250843118491eae34284f10a7647740a2871f0e4220243ff87150f5606248a580710d36176c611480b8d52295c278853b0a8a0dd433d816323e21c4c38b880d0ffe202c3e786d72232) (q (ReplayFast.packedGroup 6 0x1b8c621531b95de1b8c5785319a2f61c4a98bc483090a30c298ac48308fa30f2989c3b10a654c460e6836507394c3e3178c32a61b14dc2aa530b8c5e119a984cc15090a3072983c537258a4a8a982cc3b252e3052981c3b520dd4c062d69198a5ff08a401052fd8dba1b8491886a30d6e1ad42d6858d0aed4bee0b08149030a44fc389850b2196488297cc043042d4bde110824ea5eb01a412652f387a6000a978c22304994bbe2c985ed0aed4bb611082548c6f036c31b845aa5d7178435152e981b6044a94bc1b3252d4b8e4c781e715694b860b181611386079c5aa52cfa59e297c2788c4ca59f13ac2728a60a5531e2c39e5273a322462c363815125b930be33b8696985b069c9104c2b834e0732613c3df09c12b8e29e843f24e6127a4e3c71d2196483446bd2a90395234e86581ce87730ee446988d71856271c2a192cd185a1b8c61786af25c20ee44e388d711a64b8c571818118564b3461686e3185e4b9c0a886af0a8613f4967918b23fe4b7436d863d184d4b9e357854309fa46449048c230db54b8e4e38c2b0772234c46b8543259a30b43718c2f0d5e4b841dc92e30322271c0a88c2b15c606042a184fd259e462c30792dd0e364b962ef8256a5c730ac46b88d30772271c9668c2d0dc630bc357854309fa4644970d2090db647fc1b186cca5bf1f2c2aa4e9181b63a4296ec60f07914b362a1866b25994b6e0b881a0a5b30f5423352d7a1be201a96ac1a703814b4e31786daa3ff183c8ff4c29883e1dd2612c045078d308e26f819c938f271c6118c2b185214dc2728c2508fe0ed42aa87cd0b9249340a68ae2a5a317240a684a2a59f0ee446988d70d8e1abc61786e3185a4b362819240a597036c0e751a787a2469a964c503258f177435140f783c203ce07980f700411d0e2ad8742a58b45a42aa52c3810e0662960c6af257f1a0436d52bd810e0682742c0bd1d094ae626484dd033d47d62118002a3c317642bb49c798562b8c0c091f5184a309c24689c701a602f470b4c2795c6309c8f051f595c606042ef83b9011a30ac614853709ca47d461692b9257a309495f89c709061554932d2650f994afe2ef848d082a095c024859d8b3a0f3295ec3b92577023485f52b98a0213740b68419091a07ba8fac5df07720234280869d22b2136c8fa847108314ade2418554a56b135c3538532a567137c0d047d18f461f42958c16d03414ab695684a2a55f4934956c5c925571f342aa52a9897e1162953c475234d4a961a581c6a5470dcc0d99258a54319fc17346378a26072a31ac6370c6a44b252bc05d049d0ee661583b914ad4a7e8d79160a53b1abc94dc68d07121b7294cc163176d486e1c581da87730ee490d89c6a2a30ed429e915124994a5e1bb87aaa52b01141e4529381460342948c5dd0d39498693084a2a51f00440a9528d8dba1b6c1b2861703a2116c945c7a30e5d4a260a4913ea50f01040665285a27a062292dc38724b50fde261879507ed4a0e32e9190a50315dc93fc4250c4a119a93ec01702a50fe61fc914fa29e127a93dcb490db511962fa8465085549e68fb92258e2e1b2a613c08b0bbe04c40978415008a1aae05180d48773295c23883b91856309423f84751846309c04585df244a105427c86ab026201141e685950c951aae52b8c2b184a11fc61184710772022c2ef841508ea309c0f686ab01de109c095804501a949de0b081a7039549d635e8532a4e71e743d648d58a7a0ed446a924ca23f05cc01050fda1fa19ac2a1911ea1fb19ac87e527186ee0732937c599079149b62e48765235a42de25181830cba12fc85b50f1a1e24212935c51308b104fe0b9813ea4d31804364433b86761dd2933c6af0dbd43162a08147176e0ed486247bf8dea1efa932c5c92405498e2c783c8a4c344f40c1525f823602043f8525d84420b2292dc221065d05ee113817aa49f029c06a52358096167410b52338c5e489e35786daa377482436d51a7883e115a8cfc247065945e635786cea2c314ec92b511f89f61a748c591910bb2304a87ec5e10d39295e52b8c2a982701241e44a5795c643f452b92570f9a4494609510b8a86462a87ec53b1855304e8ee8c12a18b44f492650c184420c9a85bd24f07ed371e27f85e1082e136c3504d3f81b2489a524c7170db520164028648917f0f5420843b987722b8a40cc03b007e12aa406c5cb117d20262a39234900f13f487e48058bda371a3b6c4ff0ed91ffe29f92328ffb05e48cf47f78a96447a3f9c53f22f11fc62a890c08fdf151485b46f184f21bc2176c01705d91fae17f91608fcb121c8d347db8a9a29223ecc545237508262c482088fab07dc88547c9846e34fa3c0c23b2189073e2a581ce843f07dc10f421d83ee087212dc1f904b50ef61d383bc877f0e9c1df44598a8e1162251c4910945127e248849e83a7152c0e941cb8a96072a0e8c54b03a11b5e2a486d688bb151c22e44578a8e115a22dc54708b51dce3c087728ec31e043b047bb8faa1eea3c6c7d50f191c963ea87248dfb1fdc37e4785900e1e1239bc8070e6d1f1e40387e48f3b1fcc3ce47978ffe1e5a3dcc7ff0ff91d763ff875c8f6f20243db479990121e623adc8090eb51dd640687b88ed720343b544238eea108a1e9c77507a51f163ba87f08f171dd43c5470d8f921c3237fc7c90dfd1f0e3f788188ab7) (ReplayFast.packedGroup 6 0x29540d686a9029a070438e8721224a1dd48a287cd249a15542168a5a88874b3c530825314a6473c532853f0886197422681e712f6053425185c90f9a1f643718a5922b6298a226c4430cba4b3c51d81a70ffe0d5452a4443a59e29841298a53239e299429f86c90c02183c3058a5b089a1f343cc879503ce25ec0698483017a110c22083b50a26107c52c87050fdd1e5629f92cf14c2094c52991cf14ca1b24307860b14b611343e685c9224a1f2c2a284911476069c0a6924d037e10c43ba86a914a9094e29f825314ca1e541a58a55035a48540a68a5d8382205e39287708f2b094c53287950cba205c6168a3b03ce25ec29f814d094617243e685550906296a40bc65d0a7e4b44395479584a6299429f86c90c02183c3058a5b089a1f2c3e690cb224a1e646168a3b03ce25ec0698483017a110c22083b50a26107c52c81bf0e0b297424e84871d111136427884d0aaa1b8c23f8a6314b20f8e27f911123ee46a2129c84d109e4cb453186af14b64cec8ff82530c5e297423a92652619094e36f83851476191c52a8471260d05768b4930c813b4b3c22383b9013a094c0ae83e30cba11341a587f3035a30721f1c15d07c6314c0a381570e071984784444d8e0a05741f18c53259e11345b143e3828e4b3c29f868522b230dc1f1865d09461ec439391dd18390f8e34e85bd0bba22f40388c41076a49343d687b10f2a1bec8e083f482bb4b3c1f1870303ce0572385c06b0311057637186d10a7e274c60f91dd224a205a0abc15d0012055a382c37d07391c0e1f186e30a92051c29f849116ca307c62181a70d52455c94b43e387c6057c0b08685028e14fc38181e706fa0cac16f87050cba128c3d88761060e0d2c1ce470586fa1a148ac81470a7e1a742ee839d117a0d2c385926d00d61c1460a470b939227140388705835a202a381c68522b2051c29f8b5b0e06197425187b10e4e47745ab47038d3a16f42ee88bd00e21c145ae43e38d0a45640a3853f176e1c548d691250f9e15541f181e706fa0e741a581c1035a4c244e243e3976e1c4c865868522b21b441f190c5260a2d6a1f1cb5d252e305a129c1470a7e094c606816307c6450c62943e382c6051c29f913f0cba1a742ed8c37218a3102129c3b904a60f8c0f3870b0e05273624180bd0fdd1db637189d28e17058c3718c0e8e071b445db86e3235a1c2c4e943e38772094c0f580fd25c22edc3718713181e2d948658c2c84a7051c29f83e303ce094c0b192e124da1db432e84a30b921f342aa8483180d094e0a3853f0e0649b43b6865d094649842e4806900d61f3445e85550bba11c424182530c92192c12a85b70bda2374896476d8d3a17742ed88bd180a01ac90f848318610f8e0a3853f03d603f497083e30cba44fa1f1c69d0bb60f8a382c47f22a10f8e0a3853f09222edc3898715235a17243e7924d0aaa0f8c60283b5180d1c0e29f8bb7235a1f3c2aa89cb218a11d44e490af13990f8e86585490cf630b43d9889711320f8c3b68b5a813b111c0a392cf0a7e0ee4382809d239e315462b870303ce275433084a30b92205e3e693208e072d9c226c661268102760a3853f013a303462981632285027604e844d02c63124608444d8a7e051c2268703094649843d885c90df61c9c3e693330aaa0e1408692a507391c0e29f8147089a1c0c1c29333235a1c2e3e793208e074cfc29f86af0dbe18bc1ce9335262a1552226c1e725c2450c4e9409d828e14fc0f580fd25c202748a18b64813b4d0404e8661181d027629f88170aaa47bc0d38545028e14fc248933318ae1c4c38a93490cee432c3d991250e06072c02a844d037e1c2c04e80e0a3df069c5e08365039a1cb48d69298902f069c3e5933521964c42382c3b9088e4b3c0a3853f0d264d2c8f791cf0d0a456461d926d13aa079c9a3816126821bac32e88170d3a1c142ee934926894d2e47288e3265a31528f7c3b9088e4b3c0a3853f2696079c99789d5182249b40b18c3b0bb647bc34e534b8772111c9678693028e07ac07e92e1268e1bac40b8705176e4d260d3853f0e261c548d690cb224a17243e781cb037e49342aa809d006210d4062534796ce225c44c932ca68b4d1445e526d80da1f64242926ca68b01c40c1534389fe176c2085341834e051c29f84a30fe61e9c1a590cb247348e41ce533f8cc2315a99ec7750e3949a632e9268a6770e0c8b95339839a44ec25153378086033299ac7cf235a1f3489281470a7e0d2c0e081ad25323002999d29918214cc62c586c8a65f0e148ba52e381f211ba85bd28b08b9111e1dc8aed088e473c57890b70dc62bba85bc44715da2bac29b8a25259e1a148ac8ae5265e4b8c242806d0fb21f343e785c90eca46b40a490b6a65f111c8e78af1144a2bac5768ae10d0a456457292cf252e432c3e5930d08fe2b9a223caed15d62894967844715de4cbc55a86e318922bc2997cadf144a2bac5768ae10292468a223cadf10e221bc9968af1088e4b8c0b18ae70292120c0c291af2619111e33d81630a8a14dc2488ae103660dcc951872d219644ac39987cb10264c3423886a90f2e145c36b83cf088e107430b846715d14cb6357916f0d0245d436d839b0e514c9e9938a64a6570dec1ce526d8f9a49b43e7532982920612993c6e314c54c963718c4ea6471b8c6105321a61a4c7e241931d988a)))) (q (q (ReplayFast.packedGroup 6 0x1394986540d97c62f7c23a8bdca807016407d42d3a8060b4a830c5030d450c567d69061047e407a189c31509820c4aa05c4ff0a060252a04c0292109501604f9404a80f00bc8424405880a4392a02c5eb05ae500e382825aa803014c2d290e985ae43a410f53ff8aae156430253fd80ea1e2c38053fba7f63bcc17d8f94a7f70bc41778ecaa6970e040f3934aa7f3194c17453f7807204549c853f59f520bd481d53f389f6150c335918aa7e318ac1ec8466a7df10242c7803f07954ba623b92e8815704dc0558020a2d312d425f855522d207329f6c4fd00fe05440cd53eb9cae3e1c1459028a7d300fc2c7840907914f9e14893e5808603527f3c29327413dae2a183cc9b97002c00c80d49b8316542cc86c88f3711fc3cd4dbf9b8208fc11c82431b7d37066e08241046a372a6e0cf6b1b8139867c982871cc13dfe00480ce9cbb39748028fb304ce409a72ece5d04d209ec7bf4e5d9f1a09bc7f34e379c6e3ecc73c827d204d38de9f28e5d04f638da9f2c28705023e329f1c62f091e192a8b9c03b01292efe8b986af177d4f8611a82391f0d4f7e00d800d01a94f764e28ae1017a305a9edc191011d4f662cb8212a55b139495653d783ca076a0aec4e502b94f561aa87fea7a7232c17088ce960f2c1c06180bb13d14eee33093ba960f264c05f8b0693b7030c05d89daa7a3010c107425384a61caa9e7cb0d017627ba9e6c5f921f54f2e7d0905514c639a29e4c27f1eed4f1e133826d04d63e5481d8a631cc54f168469286a193150c33790c923154f0e8059015067a3f7a9e0d12503794efe85a81c2977313bc0b08bb8a77b449495553bba40605343d8876106153ef671e8fbd050a3e4a9dcd0d30bf24ede85285329ed708ec7b553b5961a0b8458053b3960231944e7c9cf1fe14d8e9b18b76a2c732fc1708c90a01f058c7f8c4f117711d7e18391630ebd3e0e7f88f83201e099c7cd4f8384da09cc7c153b1802e056a7f8cff11fba09fc7ba53af8a76051440553ada11a4de406653aba07e3bcc1808f94a74f40e434a903e9ca74e9c71682671ca54ea62748328a74f09c41358f82a74b09f47ba53a38cc203a29d0c59704214e7e020815aa73b150406181c4838f307405d89ec837b06f428581c6a73716bc34853998a86183c33786c6a72f116c9cac5070aa94e4e73f86951cf14e4605180cea71f029c067538d891e192c2318644a717011c2585389808e012c25551bba41246ec32353878d9a46ec365431983ee07ec18c53858b9e18b4324537fa3164dfc8c853838c2a1b329c0c2e70cb2195c36e537f8092054a0bbc4dd02ee11a49bec42700414dee236846b09ba14bc0f053798082011425540e3a6ca038a8ddc6af23fe46ea87fc26321a643fa071c0e308374d940ef81dd02ee106a075c0e501d600829bbc08100f20082531c04314c54a7e94f8bb6a6eb1b745dfcbbf0dbd471e24291c6a6e7121c31786488f370ed41e885370f354dc62ef8648a6df04bc094848d18494db626684dd082d4dae3718a38a6d315b4338532581164c9275ed3691d7a0bd41788f1aa6d33ae47a282fb1e2d4d9e8ae8342a6cb06d40b981daa6c70b845c25361a5520ef29afc48d026104fe0da813ea6bb139429d872b219644942e487cb037e493421a8554a4d3139429f8483017a15543f787cd0a261e642e4844124d2128a9add203029a0d5417087ae8fc3170c03a86ff8dfe1f829acc6e319712ee60a2853b17714d5e0da853297732ee48ee5355814e4d4e01c80cea6a3107c22d534f99164d363718c8ea663184c3664769a6621da495149cf82c6273a88fc177223d4d2e07681dca693051c27581a722fd4726170837323924cc29a3c16302c22ada9a2c6770cea2c0a9a0c381267f03b40ef4ae38c6219123cdc43f15c61e6c3b2869507e10fde2a383d107ed03a627480e9094547b629f816323d94cd60d387aaa667184c364533182d24cc285bc42b0a651da6895876883a742dc0e94ebd9d7a0bbc758533186e645c28bfc16922fe4962996c4a30f5f1ebc1834707a1aa1c1a992c5df091a1052990c61305554c26984932526423f841438e40a64b099c13e827b1c8d4c8613782711cad4c269848f871c5609d47b95309a61238a41408f78a62b099c13f827b200d4c46137827320514c2613582691c613fae8168e6104ea3faa983c047260b166c10b51d38a6e474a970c3772335102e277840aa5a332e43718cbca54b184c152526d948e1b8c521526594e649863718a76a3df05848bf87aaa38f01b488c51c182d2058c522440b89d213dc55343fd88160ff427051a98b6216bc270513fa27e11a28abc5370945450e55484f11a2944fe15f84669d171c5c6f9c58d266136a617089de9887184c0684a638b2e0a7c10b4a5b81de076252cc3b52499273e0b08b7692f71d8440147af8f5e1d7a3cac1630e930b841ba867b242a471c18b47058e921d4a226cdf31b52042c745444787aa121c20c444389de1fba04ec3b9088e027452f92cf189a110c5b081e7139e11348e78c51264a14ec3429159186a1f643e6912523ba306a226c1e7139e302c0b1853b23e246b43e78555090630fa221cc4d14be110c60591cf18a214ec0a28c1b06ee0d543fb4443828a468c60d4253a24a070a04ec4470a7e12441dc92cf013a29842a2825314a6473c53284430696) (ReplayFast.packedGroup 6 0x3beaa8cc5bb0459545e2b485730d22531aa8ac2ad049d544e19783270d120baa9afc08926bd1676025859caa230f1c1e290e5007e163c12b550f876a29faa86cdc10789542e023821483f307e40fd8348aa13011ca7255078b16095aa82c2851cd1540e09c82eaaa0309f473754ffa5462f32a7ed0d30a6553ee2f98262a9f307f410082a2a9ef1da464954f5a0260bc480554f38996133419652638806498a22fc45f0a6553c62cb8214a9df132c266832aa8d751ac1bb837913ad53b6193832f02ea0baaa75d3f51e090c86190831f09c153a62638532a9cf164c2ca84b0a9cb165c10b54e3814e0342a70d1450f79537e3ae830a882b43b420a54dd8b360852a6dc233061549ee317927aa9b318cc078846a88cb15341ea8464a6e702b4164527b84124dcc29684250baa49ea52bca5704ad101e06c8487080d535e2ef92eca9ab473c50c4a5794ae02429f1d3e30c8950ee164943b058d534e8ff86cca163121c85854d187aa039aa67c05d01254da62af9368a85b2ed48b854238b7a1052902c819033542061b6836918cd41fea169423170d3c468408f11093a41fa88ac53d240942b61b4816128b642b488a54cd8b9e175c8cc54cb9f1e4c447f454c984c6157c10b54c7875e125427054c3a98611d459054c58192032c01054c388e611fc59b54c18abe15942f154bf898a134c0ce4c238996308aa5ec16f00cd52ee7068dff04fe3802a55c20303fe0cb2a53c0892956529aa11c369284552e6248853d0f6d52de4438889004152d643a88730041453e8a783f0a16318cc96c40f581ea42c244dc89b113a0082203c633080d4dd635786dd26ea132c86454b386d60d9c58154af82f20e1c0ef4a598a7a2962a11c36706d62de2a00c23928014f7658393dca39306cc8e4524b8a82492a8f8c16323e102be28d80aea2a3139c8a848d589ce23529f3c4f7185d4f6e1b79422a7af00ec9ed52ad8a6e4ab2988c2672621450e2059142a5ab14ec96a44238756108a1e9c3a907a54df62a794aea68305b49eb52af814e4f9a90dc1e726811f960bc921a8413153c3f241f583ea0822352c4e50a6e4aba1e0c4f9078111b6236846b07b64df2232c4930d49115e23c83d108ad02be0578464a963078c0b681a121be2b2aa57c495075e140c34084e087273d3c1c98f36a95b4134733843b208d52ae2b485631ba2178aa54c0c3106d06360c684e0a92b14c43664f7190ce376e37188689ba31234a4a47c99b7e376c3e48f71047a3742a53c3ad075e140420b54a58bba0952a51c361074552860359118a93f177c322549da9363ff413f8fdea937099c139901aa9331c9c0e250998a020eb41d785df21314ce629f9338a92f153c24a83af29171a34a4552cb86ee4b2a49dc471268624ec23a847f127924ee4a38479127552561d683af082702242808412a927122c7c6530ba6161ba43738976a61724d437189389f8f3954737826d1c893e361d883af2615376e6df8ddb1f1a08cc7e35343875a0ebc9a154918a6e4efc986548f899612aaa46c503092a0ebc342948b82e21382a44c16d22d5521e1aa81ad038152168b090b523b9520e0a48145111105760ae81cca67305340d39338a8ff0d6ca3f5481875a4fcaa3fc14d0a7e4482a3ec503246151ee1c49174a8f30b847ca5457a07a3eac177904ea3c30e0c5e04427924e0ed449640e781ce109c23448bf890e22fa1a0c6170b7a191219fc3410a2a0cfa2e8c5d123c11fce27587f298030de41bb8c009b2b0644a2b4d679b2a359c6bb827b1ab5359e1348d669b2b35fc6ae826f1ae1360614c82c69adb36546b6827b051236026b6cd5d050635b2a3bc04528eb16541e654738c5a189c2bb5471927224c43718934a8df0884196546d99ca33843718ce2a8d727c41b989e2a8d3328c64f86e31941519e29186cca1d30aec12a47818bfe15da029c05321d107de0fb8780a8cb017404753d98402098c2b780209acf099c6b34d978dce25626cacd951afe09fc6b34d6980864f626accab10dce2ab26a9c5910086084a6a8cd511ab209fc6a94d3d9ad2135426b84d9098e365c69e54639af60a146c6545fa8be34cc69d827b1a5d517ea2f8d5d0502359aa30c23f04fa22f2a2fc27d050e35faa2ec6e717f5516e0d987aa8f3713cc3cd54598b22092c01e8212a86f0924a1b4d978516365aa02c26b2809515e2a8812103d5515657e8b0906ea2d02a29c5b70459347e6bd8d63047a347aa28c40d0125513e3718c62a89b2bfca25c6e316055126156839ca88f1b8c5995445933e510e4d086e31339510629185210c4e17faa1fcb1916361b8c58e543d8b6608b2a1dc25d25fd350e06d8d42a857153c2a8942b2876508ca0ed41d172150eea15854f0aa22dac639943986ee31626b7cd7b1ade08c46b146f18b061bc2a1bc5b3286b017411654338bce096aa18c5230a324cc219dc0ad0675500e3718ad8867715342a882af049a046ca01433986720ceaa17c4ed199150ae2a8942b285b0dc41b7836b16d150ae2a785512856319c1b48b78a857153c2a8836706da2e1aa14cad90dce2b72a13c37717cd50961b58b52a8470de41ba8b7aa84326d44de86e71381507e0289414a83b0dcc651541b8142096aa0cc5a10b85505e02994158b52087aa09c0530b4a087a87bc5570ab243daa08c1a70a7606faa07c7cb261b)) (q (ReplayFast.packedGroup 6 0x386050910d01c21c343a656338a620782b09c3710fed29263178b491491483e0f49613241d58c62c785e2ac5f14e42419256a7d703bc24593eaac5b18cc323562b82da0684a589629823a589e0da81d8ac4b3aec8c38f42a50b4a1452c55a1a41a432c0d395a09b5336a44f6562387ae105a068c01b001a0342b10c42508dd5266a4c87b0ac3f04dc0dc561d8a6e14e429d8b2cac3711d495656198ce21b22b0bc20103fa4a92b0ac38307414ef6277853b277a4b52b09c1e9294557b6af68f18a34b07940b6868123495846281960f8342067402c803b0155583601e960b8b220852b04c3812c0f07941d05605a586021c38d824cac070e041d056018932124c0ad52758d8a49d2902c4fd02a24812affd1912bfb194c17353eb82da437c0ec812f036a2b2a8eac543273247543635373a40605343d8872703792fa69f58be8a0a34dcc131404d89f201322fdc5fb04c540fe81f905105de3eb2afdc2e11f9157e6103947891b7132c26d88db0bb622fc24384190d3a166601f85990cd60f3246dc67f0d0a136c46c88db180a56d493f848b139230c457280d3182a57de17380bd05c2398aadac6830cfe15dc89695b4abeb18bc96055f3851e576c1758017299157c67c28fa704723db2af7cecb05f23eb29f5d5ef27d609ec13e8e7aa7d757bc72f828727d557be144828b04fe395a5f4d5ef17d238ac14693ea97d30a0c5f455ef9f1e38e41408fb4abdb3cdc11f8f54abd716ec61355e98cf60c6aaf3d4730c8957960a287f691af483486588d6abc7151c29c8c28abc3150c35786c6abbf04dc0a944bb897611443db44dd89ba0762aeec47d2b8e117431bc7cb0c6d576e0048007051e098c2b682eaabb30a4ca7255d79df63c2417e8ecaabab05341af8e06a7ab06b49ea55d3828e47ba85ec6e907711ff60f28171217a02143fe55d1828e1fdaae7c1b306d2073aad1c8f1272f05c434294aa8847108c3a750818bb6486231bc1d1039e12e4ad144b5a41a432c31b445d8e5e4e5c3d184b508b941fe840907e815f14bc057515789ca455a9cac4e527295486246952094b3139c52c53ad89264eb2939c54324e505de0b9817687f3139c1fc50c589d6431297dc4eb25f52f162398bc4a6771a0499d52cb844253b222cc3770366036c23e92cb22d21162ae4c4ed090a036cae455cb89f6572aae6c37b25ee4bb40bd803d0121572e33589b0a51b0db41b88c8e88b71b741b280db08fa116c25c84b5251a144c0e955c987a21162350c5d30d414fbe9f7803f0796166435055c788fa56c2ae2c1492559570e2ed869cab830f44adfc67b2442143c3d9480988fa036c27687d907a21f2c22c920d10112fa61428e30937726ec0368be8ab7b164438d55bb844a0952adcd4730c8d371e0348dc6ab6f03ac095521f80e2487aadac5d30d3956c690690cb01b649ae0e881cf097e49aaa68c08d2b61122624494d0ab5b1754ad655b3808654eaad8c50126da067aad7c4ef245556b62e68576a627125498955ab83220952ad4c17128dd569e03d8b58a97b125c33853958a6e127a3eec22329791e163c287dc8c6f036c31b84bf08b9116639790cb0f461f2c9ca845888b71b6c36e861706ca4e5c0e7850b0a2615543e8845aab4b11f429c85550f96432c90695a0a56f14e495b55a38a1615521bfc68d06fe1b82ad0c41f11af036c46b559fa41a1f2c92b53978e5e432c3d187cb272d5676092864a87b30f643ed51d38292474aacdc3d52aad56660758128ab2f1abca93539d86be4e72acac1a724b1564e1a592d4ab2342d496a52098d5e4e64904958fa32a45b2959c4cb256556361ab83b8ab17051c2515589816a5592ac3cc9d06e631b2ac2c00b003a054aac1c2bd04a956061ab9546aaff1e5c3e7557da32212c427c90e4aaf7185ca9355798ac20baaabbcbe30dc62f9aabac139008e056aab9c3b5129955c61458f3eaadf095412685d7042d53dea7b8cc08f8b0884a8947458f8a1d12ab6c4ab24de4642ab5c047041d1fb63e387ecaa1f543c53e556982d20db40e855678a0205440265565825204c406c847108b1558e3098362a1030dc48405561834e05148f7555f846e507aaaed0cb22a5556e0a48b40aab30d74aa3555781e218cc3ed555587a211cc1f9555380c208b2aa8c5950b26462aaa7d1812455548626d84cb0bbe5482aa6c37f0741552e2f990a4999311fc66455498c023f1c13c82851fbd45768ae8344a49349240e155478a82030c0e1554583664b2a3d6c0bb03850f0e1da87ad234d01361e1881926f24e2402651a788e6469a3d2c6170f49550e0a091d091a7234c3bb446188c21382183c75d060d4d46246864a938f036c20f89c703851e969a887270f4954fe2748661034e05341ad923ea8730de4a1c47ad8f5a54faaa0c3b52a7f13a429e849eaa7b1a3c91b528b81b6107c945553b8522538aa9cc819033d54de2ca83c4a57705c495d552f8c6611aa945c1d1251654baa9ac5fd085554ce23b843eaa6341bc21d8e76aa5f11dc22c552d8c6611b2a95c6670cb554a6110824caa4f1a3436d5525883e52e2a91c37106da324aa69c6af29a623428bfc66f23210f6e0b0917f24b20bc48d9406787b6019aa90c08b08311eb63d187acaa3f547c64f83711981547e1b4837719d1547602194dcaa37414417d8faca7f74fec7cf903305ea) (q (ReplayFast.packedGroup 6 0x1aa48e6c2e123990f6e0d983daa6474c8c60f5647981e1b8c608564598aa29846068aed0f2a30725adca6115da13dc5ad564391c61b8c4754b5b828a2d6cb20c1a723dd4e1e2a186af270d472e25b91caac7f05240a28aeaa12711d48b04c31986211e48494c31986e11d4618563d8a721552acfd59f234d58e62a095e48bdf17bc3635637981a2d8c3b48c1cac6b1da461043db87b6472a7a0d1fb07120e346078b65183e23440b486732296454a79dc4710c8d3cd602783ed00ea1bfc2e34f31808a4422793c58f252901ce027802b0b060fac790810700e53c4e27e918a9d6b3cac1368f369c4f099491a4e258b224be2710c2e30aed387eb1b96349c3b387405d80bf166136ce7ad86951ea9009e13296392c763c9c7a08e110b2e3cec38d804b007a009c1358eb51e6236cc08586c11e6a127478980dc9c3b283c061899e804f58ec7938f412c72009c3608e26804f58ec7938e111e823cec01e8d990096387413296390b2e1c6c6fe849d274208bcb1e80dd0222387c31e86411c4a38842d08695004d58f632e8f138d8a4e2a708cf131c22099c7074f1384fa09ac7894f419e820a041358f2c9e8338641348e109e770994a7296389e4f58ecb1c8f271c2609d479c86c51c2609c478a82751e721b0413285970e363adca728f412716012c79d849d01ba02ec05f8b2cac770994069563984ca58dc0699634ac6f58dc14282791e4d58de799826b1e7d58d67098e2304da3842855c087215558c63748d04ab4303cc3f8548ba32212ac5ac92bb007e49baa2ec819033d49ae1b481b329151e863d0872b24d54baea2e8bfea55313fc34292ea877f16241df92a903e95626ad08a58a717012c9c5533186c24cc23f2c7e50a62444aa57c0ed295d1fde29f814706d20d443fb443f87a2107cac4843eac53028c6215611828e4932b03c66b09f648c2ad0c7a7241a469aac5c53f2b151e7e0a2879f03791c3e05e95a10e1e4ba2aebc00f019d06fe29f8147037d574e27f9230a4d302f40de834b24d154ce2a080bd2a6557362a4853f092206b43d486a9267956362a185329ed3432c6154c2587c20ed42408e1f184a3da28b8c69d247a16f48b8555d8a0652c2a8dc14d22ad542e0b681e321be58a456549c7834e02f423b89c6a5fb0e0c28192fca9cf0a146f754d5810e067aa45c14923dd51f62fb842aa3cb13fc8f2540782d645aa91cc1a724714ede27f8418a633166ca8550cd89c210040d047d58e7e438486685590fa94c4623f930ca50b03cc1599364a4b34df449c517198464acc0a0806922a1451e0a390bd80e24a125afcb4911a12d6e51d8ab5112e2d8a44cd0d30be64eda44bc899112e451c1dc90bd16ca1b9c5b38681244e185c8b7911124662d745ad8b5f234e11fc90687cb22c142f685e91478722051429d84f102fe451c5b28b5723ba1c848d691f116aa572c0ab809d1d75451e8a386e316cd451e8e78b57201e2d52899c09d0741443607f81829ef30294067478b86da0da463247019c2603fc6da40738f161c040394a198a9e522a1ffc3ff1e29285e13c8f7287ff3c9c1388e1280bf0ffc02f83de88bf07fc10082c483af075c22f4a158d0a4b223e8d1a709da14e43e84a1394264c549888fe094273e1c7da826d1ef1282e27581a72ba51faeaeb87eb2a350bce17982fd85fa3e52501c2f3207d1f267cf82f7206511ee24083b507f1074e1e8847b01b6074a20ac48d0bb610543e447858972557438e45c58a7e451a2bdc35b0a764482013c0270af60fb424e83bf0f0a17124fccbd517ae1ba45e749eb8b0a0a2ca0349dd8d0a0caa4ddd13124a200ec0ad498387060e7241ec37b2c0d20eeb0881de81bb20ec4fc80dd107a456c1bd89830d0a05c4281923d2592266e197832b21b243bc11480090126067a4c1c99b107627e48ad898302ae05144ee89bb012e36ba4eed15b0d0a1774ae649a986c20e7241ec0dd142e285441d89f90dc6535206ec0dd135220f450b8a15107627e47a486e3143120f641e80dd135205b441d89f903ca140c8b581a10076056c1c0936481bb27744f5837302d206cc41e899b0ed2073450b872b01ba471490a8a18907b27744c189eb1336058c7f88a149077443450a883d10761b9c3748a19142e1a04913923322de185c5099111141611d450184ed234e1f463e88554a21b285429d899a8d6b45c498c91f0826744cc35a92be81bb51f441e883b22dd00b61b4841f0a82069c2a587750a2e1edc38e87330ee61e840e191852b9e454c1a291a7005a02e409980dd221a1bd637a874c8e631cc492c4819903255b2a0dc58b0d3947a60bc910183b647a40f0439387263d32820c3512b193e7688087d49f2f1a043704781a9ce12c48c884f9252914a624a84970a4e14a43c049bb937601c40358a028797163c1e54f2f8bce506a790c43307d60ef2786c40307893be617a82f91e410cc619b8f5d06620cf47964d119a26337c3748d10866f0cc419b8f2e9deb0194116806309c1102620496309dab003c00380929d930a4ca2c42fb9e7208c479242ef9d920bec77a82fd05de3be2764cec91daa3ee417c8f969dab0bc417f8f9c9d933b2476682f31da93bd617d8ef505ee3c3217dc30105f60bd48204fd5948e1b8c5224f0b801e001c0474035a0463ebc1188fd4806700d401980371e1500d676680351f5d) (ReplayFast.packedGroup 6 0x5b48c3819c8edb1ff431a883d263e1db2426c63523f63f341dc47fd8c6a47ec1dc883d073e1ff43b681e9187a59a41a588e518ae308427781ad181a21343b493bd0652591c0a091d118a1303631a91fb07720e7c41e87fd0eda23946108c5703d20e84b34966b2c8605b486f837d100e59946078c508f5f19843d748e5907a1b8c31a91fb07721ff43b6839f241e30e42769669187a307c0d6853b069607a42aa87cb0f9a1dac892921503821714b23814123a2313a3fec635107a4c7431a883d0a7223941a596690ffa315c61084ef035a274e2aa90b524951ff641e863523f60ee44729669069614e4b359643073e1b8c60f81ad24961c7489290cb0ed61f3490a87d90aaa591c61c84b90ffa49c442648e58c6a47ec1dc83a3107a274c31a91fb07720e7c0f29669109a23945b1c1a7017a19ec616816906f21cac39691252362504492582f1062d274e41e85390c6a47ec1dc839f18ae13bc5b19665181a07944e98554981b18d48fd83a307712d8e31a91fb26560ee2472d32b2c8d238e33d86a9242a44bc36b483d91c6314c41e963716c658241cf48e38c6a315441e8c0d11ca238c7a08aed189a598c60e4b638c6a2394471839f077247ecb3989d1a5921774ada860b0c4e191241ec635073e3f44576839f107a2d8c1bd81710c6a31540d3932b06960e8460e81e90d520ddc4e892430ee2204c853834505be096419586730dae185c16380d9039e1cac8928c40a487069c3928c41a49631027e8c3b923f648642ee96729f933f447b682f71f9148ce0758261058944ce7b682f51f911d863d387b122f61d84a6d95e8a02f194c8434fcd86f60e8231bc0db2b92571c31b4c478d06172c3514b658d0619fc5294a5fa02e3f341188fa494a7192c97786489477236c8ac49d38c6a2d9c3e590cb25463082473d1810305225e3ad8714909f375c6e682311b850e7e31a839f077247ec42792cf112e31345768181252219749ea8c1c912f0e7c1dc86350dce29944278c5123f62bc40c081472522177432e92ad08e2055c1ad8efb0d82192a427c63523f64fcc1d6884f0dce23ac7a0484f8c6a47ec9f983ad11c63d02426c6352caa2d921cfc391109a02741cf8635109e17bcb2f966911ce274a2f7c54309264fcc33592450d3a446c1d6858f0092561426b86830cfe577c2bb87170bdd213e1cf830d0c6a5912426c39f061a18d4b2283a306960e7c31a889714ca213c426965f144a29547a081ad242a598452f4897873e18d444b8af113a7403c6104897873e0e841c089d3188e225a4e9c4f1156a0f6c57048e78dc618d4b348795183d233617096248edb1db44ea439f873e233446586352cca3d041c8809d14a659bc0ab8eba873f239c1cf89d314762ad24e9c39106fa274c899522f8ace1a3c61bc2eb0655274e1be86352b96597cb348c0113a64c8a600c1e70741274eae589d294c327542428c3a93a714ec98e96592cae274a473c39f181a2d8c0bc8c1d243627445308aed028a06b41aa88e700d201ac03688bd29ae30da5adc0a32105239e921880a873f239c606839116b6572c04e8a61189a18d462a8c1d06ee0e7c1a5964d15d92d6e31a8c550392314c60e837716b5239e31a8c0111ce48bc5328c5102c2572c98d8ff1184148be47386350dc648bcb2f932b06964c6c60f853b06ee5792917d5cb14be306c0d992970e564494995834b15d614ec8ed439f86f60e7a473c391093602740ab922f11ce3aea8a8c47f22a148be24d8157144a46de0a68eba980318d4b3288cb119a3d046008c0a9e83150c27d866b248130065298c1118020e4424d8537013a2b7c8db95d09477225c51d4c3d83d20e8a607c66126b51ebe9018355029a1eba31ad67b0c6218d2473c49b2c7d18d631a86e9258223a491388e723fe1abc36f83652a4e303c61e8c49183e2d940d981691e76057236ec58d0db9311e0d3853b09e2051493c857b0e2a47bc1dc912506ca07041a5839e987b18d461e8c4723c218d41dc86e911ce23a47a09374988f313c374967a987b18d434092c10c2e48bc88d923d2462297c27f8c35246630fc61e930f188d48be335922e8c6b312431a567d82c649ae3d49181176d18d631a8c53253a58da31ac8e511c64b0431a917506ca1a045b1911b247a31349678a6124d60ee48e78c0d26922bb2b3dd1e107714af60f492bcacf3188c2ff5677810e07bab3ac1530955567e00a801f02fa531aaa6cfcf047e3f0a980c1e90741072e0e587cb097215527cbc1e92a991b763408f9726021b7297ec68125f9448e1cc9123213d2f161da8bc4a4d730745b1926b18994c3e29c959e987b30c4987847f187959ce0c08aecace34b74363566f828205249228c0a87b70de433d81630d520b841ed566d89fe176c223527989e247c26e0d3f30cd6150c6e09278a41f1234907566b91da1b8c4745669a6362bb2b33d12b2545590eb2188e6ac6b1b8cb1a9654a627006c00f81b926254b6624392d8accb591c6065663a42a06b41aa96618ee21c942e2565fa64e2982b2ec5670bc54e8e0a693a288f714f423d565ba74243443645659a64e1b8c29d89d5188a3084b2bc483290959565b386e316c5594e035880aa74714fc9d148d391a60e62b28c15f2435593e29d8145035a0d54405564d8a7e57424e3c541138d592e275926aac9319ec0b4836d069a))))) (q (q (q (ReplayFast.packedGroup 6 0x462c1d6857696ab001c00481b89423030c05d8a1095d704940694ae995d21a5480c8fa704fa39b2574d01f1f5a09f47384ae79ffa0cf481d4ae58ca657f486c94ed003e42a255ac2b3073929861aa8bbd029a482a52fc1011b31297672a8e2f04ce39124e5d481139528ee1668f848def17bc0ab44c38bba191221fc47307a2124429e83b50dee1ecc26187990f1e1e8c21f49cb89f637024e4c1451d75271600f815a9387371411b8f6e931f098c16348ed82da42aa475c5dd0c95238640887a3234d237e4ea922315e1236e0b1909a8e1f11dc38748d982da03b40ec48cfa20e502221fd55500d210fa466c1790d0a496a465c149245520f634292c689eb13d48d04827a7124c1231ac1ff03fa093a2f8c53f1785094e2a080bd034e094c84a4553a1f257aa23dc4e7076a11cc1e8914e873f069c3f940138c6a0e7c2a985f1247a47e43428013104e304423d81e922d605044668c2088f717c423d855325220602413c553073e17c491e86850d3a140c8fc8013107a1b9c1dc81e9034250dca2c807f0cfe45ac84392bd117a2f1c23d83a106ca209c46c93f3075a4b749318f410c8e232c467861711c523666058c1b109b0b84414d5fb1f2a08c48054827873e004c41e86e7077207a41d08365187a0d2c2a985f10d3a174c91e86850a0647e40d0943728b201fc8b58141257a22f45e3868308f6126c0ad801d003e4904ada87170a361b144138a5f2c5618fc2ff8259105230548b88c1690531394248853b0a8a1aa40d683450ede1dc48a287250f76493496a81c508622d72413c5f1073e154c28191f9107a1b9c1dc801303d245ac23d81a100fe126c0ad801d003e48f4ada8bc70d0a136c2388c3124fe3064b318c088ffb0d540d68a5d2429004e2a9839f0be248f433f86850d3a176c2e980131052209c4e189c91e8203744e583c5138a0b9c426401388f617c42a9839f247a19fc34287fd0026236c1d693f311c1004e2f88553252222f434e85db073e48f434280130406002c46c809300de4f4c6ee48db9e82302c0698c3f2bee306a3fec8db107a11ec2a985f10d3a18d40a688df0ff9236e2a985f10d3a176c1cf923d107a11f424288db1865237e41e847b0be2154c34e85db073e48f4342930d0f961dac46f8c05242a305246fc83d08f64c343e5876b029a1a942f88553073e48f434283b5180e485460b47fd8bb6298461d86a5076a31122f8c47b0aa620f431a865d0cd617c43fe89d518a205349568a6108fa121451d8c4a8ffb20f423d85530cd617c43fe80dd183619ac1aa81ad11be492c61f48df8a761c74892876b0f9a48543ec8c0b22b630d23fec83d08f619740a692ad0be211c42a9883d073e166498b89cb08fe27222f8c5530cd6197441e839f0c6a237c2f8801f001a23b43fe88e091bf154c335865d107a0e7c31a800b003a23ac46f87fd82b61b9c3fe83b9069607a4a44898e8be3154c1cf85030be2311c8964761829a4ab22f8c5530cd6197423d883d0c6a1d8421285f107721b9c6288c4b188a0534b0d45f1873e17c42fbc16d243517c62a9866b0cba11ec41e86350be231444378c208be31d8428d86b30be21b341cf81e9069617f42fb85210a4e15942a9866b0cba11ec281883d0742191c3228365156a1a642ee81411f9a3bd4162811d0342057c472898f16c123960d392d5223a07323b0c6b30aa620f41cf87610dce0ee40f487fd0d821b0c1d088e5156a4c1c3598553073e274431388bd0bfe098415982ad2c3e35bc3f38533025212645654ab583d2159428192c322d6308c89894bf033213640b58ef500fe2b2c3139232931f0e7c41e86e7077207a423d814d22ae1e9c3d8876b0e4e4b545ab92151f9a2d52472c5512aba12649ab486f89ca4f523fec39f107a1b9c61e83b88ec3154c335865d08f620f431a8c51029a455c2e487cd0ec21b0c622847b0aa620f41cf8635187a06049649521262230ea3b0c635107a11ec32e85530cd631443b0814d22ae1ec439384e50d661ff429981a50c161b341a587fe8ffb18d4359883d08f60e7c2a98503093252c45b392d50696182c3664761829a455c2e487cd09ca14ec2a68c4b0aaa11d4622447b8aa61ff4332865d08f620f431a8af10dce0ee41cf81e907420d9461e834b10e221bc7a08aeb0a6e140c57388e520c2456496485bd15ca22f423f83b5272a0fe403481a124a206640af8adf02821d82472cae715c207a426f868518462f1c56f82e7094e2b94426c2e10ed91ff61cf847b107a18d457886e7077207a4438855310de3d04575923d0d3a308c95985bd0bb605040348ae522a22b9a23dc39f0aa6140c438886f1e822bac23d923d0d3a26c433f85d30bb62b7c1738ae115ca0f141708ae70edb0ed481b447b8eda154c1cf8503188e21c4437912d0c1619747a08aeb131e2b843fe862524fe121c5738ae513a222f4322806f0b7a11ea3fec83d10e2154c4378f4115d614dc272863515e21b9c1dc898f073e2ba422c960915691db62a9839f10e221bc32e8f4115d6263c26d906122b24b242de8ae5117a01bc23d8ae68b33140c8ac85db09b61a7420885990831154e41e85530dc61ff431a91fb07720e7c3b6931d241e11fc61c45538c6a3084b34863523f60ee41cf876d03d218d441e87fd0aa6315c1aa81ad065231441cf84fd109a599417096351e86) (ReplayFast.packedGroup 6 0x33429984d922d60e6c69e8012884300540fc801b01f60fdc00f82d9061a140c1d6800d0ade1a748fc93f306c2098c0ad916b033e0e6ca1b82c085fb40fc17e87c887f30dcc1ba88ba87ef061441c82d903f220cc1fb88a502da496443e83ad27e6598c49643f7926211f428183ad075e0dcc31b89230bb6105c493887d00d21c3a16cc1f90a06061441c801b002a0b6441988f3291a30c445280fb03de350a16cc1f90ae6007c1fb960905b220ac41c800d003e006c00a80fb11360fe41bb933b12110fe606d8e9e87ef07e441c800d003e006c00a836506f62404415847d07ee137c0b69159113618dc47a43f783f20dec415890106ca20e4006801f003600549be89090d5223dc1d2838111350e9629c841f08fa151c0d980db0f42569425987b683f3061441c8955189a1e340fc930106ca07a4006801f003600546e88fcd11ea52d42768479074a057c0b6889b076f4b1461543a583d20eb4006916b27e6271216cc1710d0a30da0fcc839030a25540f483a1107206144aa81f918a200342b18215061a15a400a822d003e15cc17482e1070620a446441f983f20b646e8893e85b320e40c28955189a1e3416c81f9107213b423c838106224b146164311875a25aa16cc1e918a20c420fcc839030a25540f481f9035a2984476831083f31e341b28839030a255462681f90d520b64034849b001a007c0ad84e5092207a441c916b1846057c8308c3b0b7a11246274311803e15cc18682e9001a158c43694a3042657e400942d9893607a4006801f05b107e624d8839030a25540f4800d003e07e416cc15b033107e641c818512aa1e34626808903f24cec4a241f989360b640f485bd06ca003400f81f902be056c8b542d983d2003400f906102b6308a0fcc479061a15a400a8087045a01a4272849103d203f41d2800d0f260fdc3c787910ce6172491e865d0746455c1fc834b29ba05041db916b291213640fc86a70d864c4a0fcc76b0cfa19e42a3877503f20d141a184210ab60c443a88fc31eda099c16c478d907206144aa81e90ae6007c2b4801518a23f341748901045a2132224c67b07a2151c1fb878d0f2e204c3de84490dad315e7ca900b04ce3fb2426c8c5001a158c10a884c98a3140c96484df25793136626888d0a7e244a49fc3ad27e624fa627c1e90332522404488a6989b14ec29b88f894c306cc0d6886a92ab298449883ad27e624b4248887d035a313490689272bc625548d34c4d926211e4a07892c989714c43634a619ba2248a4aac6a70d52185c95f8938830b312c5308955030a20e44318c4d189e0d3c4b94c4f92261aa420f81b30a8e14f4a5c872b212a551448088410d0a48646e8923d0b7a250432e847a989b25544a64c4b92aa061441c8863071625cc3548551291a24042a3888d035a253420f8541242a1dc43a484bd0f753116391879d2a6523b60f188ec94c32554459496ba7e622ba4aac95512d61b9c1a788ba92d725ac1b481b30dce24ec530834f125129860068573003e158c0ae930d02be05a43e6937d12121724a468685259248f417582150cba455c6c282f51ac525ae0c28955109606cc1b483ad12764fcc373885f10d205748ba8169071221424aac551030a1b9c8a68929112a21a449d948d261a24243e587cd06ce1dac8928a60871705b49be418592aa15440c2815f0972058c1c5896b120230c442d84ff12c2250429f9573094125ae4aa818502c60e2c0af86e712d61ea489287cd12764c324b5c55112521a04a6384fb240e23f20c2c18511f206147f8891287172234373838b11290616275849b24d6223449d930d0f9e46b4a41818492ab25544b589130fee22324b5d17d21961f2c4b588f9127645824b5c1b306d2058461d4959875a4fcc61d80dc92af11d4b1e495590720eb49f988af10d61ea489288b311521f348494953891a4d0a494c3ad27e625aa489c3ad27e6258247cc3ad001a007c00d801527e652da1c5c00d003e006c00a94b5071645d2455c2e106ce40d2442c1a7230648aa42dc4fb0d0a531a41cc885107224a4455885b075a2554374853b12ae4fcc49d895324ae051c3e69125230a244a455c955107224a41d68885188a255c62588f90dce25649be93f302da254ca3f88aa989731144ab8503107224a424a83af1432365a622c8390dd224a261cc4fd0955251e35793129073244c4aa894711f220e48e789590dc6255a4a3c83912ae1da44558f4912b21b8c4aa493da7563c2417a8fac9073244c61c88f91072131c4d8865d2902254c4aa84e527aa221241cd48112a630e447c895509ca20e445591cf12b2523442d8149122606cc1bb91ee907330e447c86852902254c60f8c35110a13fc4aa8839029a24f424286a5076a251a620d481001a271261fc24b2c1930e64aa801f0ae60c34174948112a6003448982e11872216c0ac81491de530e661c8959122652044a991a526fa22ac0af81b306e630ee49d815c987352044a988852cc6244a61ac1e7295d30ce0d3935d185930c63428c1f8aa205e4a634c198a8612aa3c9c4ed0f25305e5318646982b17942c2860321ae5022608cc1104fa09c47f14c119cb2099c724462186ae1eb230fc51f2929156630f85590c41303650881c29817091cab54c098a765212603ce8b0d9930161038f849787553c0de4b61a712582a5aec5432372)) (q (ReplayFast.packedGroup 6 0x11dc06d88d71bf63abc3e58439017a21fc3ec888c86ff107c420883509de1b8c4ab88470f96432c90692a308ae20ac30b837e86af123c41c83ad003600541ab84bb039203ec3d58841106a11d48de44bb86ae126c247815f09761e8443588a7017a30923d0d60302bd12ee41188410dc63d244234357891e20e425d87a11072006c00a81c901f61eac41088410a7613bc23a86e30aaa211c3e583570f6f432c951882a8f5711dc74847a19072123c0fc84bb801a006c06789611112037423a91de83f320e41d684fd0a8612ac0a08443104611dc0fc4443ac12057a0fcca6110d622cc05e844283a7459c25d4185a0063f9413d8f7c82bf07e40e981850dd2057a3cbc3ad1831057e446815f0f2e06b41a8890110c60d9c84c8dd1118a210416883990ef24494925894c8f2f1e5c0bf87a10f1a25823d0d26b02c624023cbc50109f21ba4446890110c659f44b0415f8f2e1ba444687a10d1a153c431815f09f225843fb92071165057e27b81ad075a531c60f815f116649ac1b491ef12c2050460c47a18dca25ca3cbc495075e140450c86e50dd225ca31bc1e302da18da3c9c1e302da2f1a0fcc1d3030a056441c896f112206b41a8879312ca07e4421847d292202f44a741f99ba2219c3fb88b724d6058c0fc89048f2725bc27c8791075a224429d85430956462c0a0865d230a1c843ae9097120a0d5c985479189f21e361d6800d003e150cb3a467d8ff61d6c84b4637871a4cfa27ac1e3295d12ee0b6951688b701b440544598c26004a1abc495075e13f450c41d3830a05640e9835687f313f460c4357830a056441c8357030a1ba437288b312e64a741fbc76912010d5e4b788b712864c2c27681b3129e255c3e590cb253a425448241d383a625bc624930a83a71ba43728c4912e506160c28c4902b251c20c2c8a5036606144198159126a20e449884ef2b4a249a0c2c93102b24c2c0ac8185107224d462488a503a6248c1e884ef0d5e249c4ab87cb2196483495192a72af623ca0e9cc49294e12340f6892708ea3d4a0c2c159126a20e41d68185106624c42779325124611e498589270a724b7c49386af075a4c9449183d12196483495386172a4e074a0fcd207261506160ac94711262056449a883908fa13bc0c285550f96432c94e81d391e64a8c62488a4830b14ec43e415982b21a042a783f703f2061441c917525820d9430b83571262218c8e7932f120222ccacf8163036613fc0e9894086af05641fb818510724b0430b86af0d02478422d914d11490cde0d6853b22c202ec1ab93be830f3d7419b8f4682b3007c2b982eb107207e41fb83f9001a158c0c388631226126c275814902b222340d6879506aa48fc480865d0d0a11248fc869d233e08520c3c83903f20fdc1fc883907ee11f40fc83ad27e6061c42f8537109206b40a683550975061e41c83f708fa06146268187290a21f20c3c47d075a4fcc31b801f0ae60bac23e84f108b2003400f801b002a5214a4195c510d6061c0af8163296a0e044ee41878cba495c3e791ad09e20eb4a5084f5030e21b46e3887e8c6f003400f801b002a5214a5b43f990d225cc23e8c0911290fde0fc883907ee31341fc8869108e25cc44a948508f2254c4a243f9a3c20fe2228c2e12075112649e93ab05ee57ba1fcc185106607e40c28857126220e443e83f912a6248a1fcc3ad08f24fcc1fc43f783f206141d683f71262215c419887d1276254c9f983f91245109e3e5895687f324b40a384270d490fde228844907f20fdc41c8c4d001a007c00d80150c6e19f41c0837b113519f6006801f00360054600886b1136456c4538479290918de415882310420dec0bc915b0aa206b41ce885b106a0d2c06e8479028e12ee893930c88a30fdc22483f908a21e54410445188a21084435445190721aa4278867b06ea31340b18547035a24ec92b87cb0f9a455436b84bb0f66124418881e70702355a224c3f91082108445943f987ee20e41fc86370892313433d816106ee06cc35485471226124427592970e561cb439987b70f2e205422886d688930ddc0d984488c6f0ddc0d98901089313c43d590cb189a1f2c22443f987f23f32224c93b0aa90fe61fb837b039207e40f592970e5a1d9439591c5224a1a141bb81b30d520e741a583450686096416f832b064e13348fc86a307f20b1c08f86c10c8d0fe62de8221189a20e40068015057a18fc8ad8095025602d40e1888d10da21fc038879287ef07e440e81f907ee21441fc884b0843079cb0143f986ea07e443181b302d20eb449d93f302ba217a1fbc1f910c620e41d6837b186a212c0d9915b073a21641a584ed08f2212462685550f9a44949f981c1029a217a0fcc3f703f20794620948885b34fcc0ad41f985b211241fc81f90842298400a801b01f620e431b81690cfa2564420467d8c6e05a41fc8a610cfa223423e815d11f119f662683f90c6e036c0b48a610cfa1e3423e88092bba057430b893f0bb61e3e30986448f1b4a8c39591c5242a25ca33ec00d0036033400980bb06ae37e231bc86b1176598c1884449a3c20fda210c01b003e06e40fc83f7084218dc1b284488c6f2f0431b467987362f0231bc4210036007c0dc83f705b207e41fc84488ab730447c48f7b04d638ca224c3ad001a0ec424a801f0036158c9f986c10d860d8435d821702b6) (q (ReplayFast.packedGroup 6 0xefe01b83be90a313acb08484d8b063c82425c26d1e5d149e275958a815f149c0574297852e552a421c29f1ad12106059953490733e340ac4837a926056222fc45f287520d627e9272905313c4915482386e250e2410d11d2495207634185b320c10ede29d83b6902705b49f680e2901305a447247d180724a4a3dbcbe90f6d1ef614582711fd11ede15580128f5700e4053812301991e861ca82d48b1316249b081f48e0f161484240c5818a1c1c4f540c5805e10dc08180c48f3704f486c45718ae217d23cbcfa70d2a3eb23c8c27f050a383a3c7c237109d1e368068f9904fa3992388cfa90e1f0a1471746d38da637347e182431f9d1b4e36982370472378a369cdd70476406211ac6d3046a57c2369d54d1ed908d61188235203117de10380128a1b3b1c6ff8ed1050a004a25dc211041e12a62af845d800e098a22bc5852811110e7608f4b05ea3c7a21fce5b1c6a09fc743443985ea3d0a213c1792a25105e47d88fd0dce1ba46478c8d22de4b043408c7b0c2e18bc8888c8308ea1f4463a43f782b600840b78806870b0d541708373036605a4af296410a12472a1bfc0bb2951074e24685e282b3056448c815906fe243437481d286ff074c0ac89190dc64784490432182a612c2188c1a7039d074e0e981591231074e0e9831106fe0c840ac883912420e144a9890e870b11d43e8861725810c8641c81d306220c841bf81590a8e0eb4373890d12a6079c9f9890f122a13b419486d32ca210fa1bfc15912210ce604490be86430564450883902b2074c1888339121a0d3c190433992a6243c276891112ae1f2c3e690cb224a0dfc429833910f10dfe980837b06ca23bcaca887886af15543e587cd2196449419cc1452b2648e2194c4ed234e4834213431183a60ce400a801b01f60ca40ac8839075a0ebc1ab848f09fe176c20b80690622036c450431188fa0dfc45483110a7213944358555017a044e3eb871102250dfe1d693f308fa0e14986837f0f961f5c44084b50e22185c08980bb0f1e23721c2c8f90e1e252a1bfc70f08fa4c343e587d7096a1c4430b92e9017e1e3c4384357875a4fcc23e934306ae036c7578911122a0ed44874357875a003400d88a90622229c1da80cf1d0a21aa19cc1d3229a05641d693f3122a244429c8839065211f419c885324ae1f34892814924d221e219cc15912425824373890c866f13fc20b432982b220ba190c6e7124107e626f92c883a7056448e41cb8a1a1eca0afc53b034e11f406d845d096a072a0acc1d302be056441c833703f2219c1908977252e432c3e5896f09e2255c4a7432183f2219c4a7832912dd07e64b7832103f224148e7897711220ddc354832103660ce44b28491261a1f2caf1894e867314ec1d6854309fa12ac1aa814125aa239489284b9255507e64b781b306e605a4951815d0e5625948e28543112207e490a8976866f057c0e98159116e58240e9815902be3d244bb86a91072151c006801f10ce22440d68339120a0df419b916522ce054c2988145266223a49ef894f083e15049ce80c30e3a348c3ba433786fa22440f3896f108611f419b89a911d10ce60ac81d302be22447a4879512ed0ca627889570f96432c94e92a312090c8623e8479108637444a141f98a9e0c820e9c1f9129a07e419c8841111a06b40e9886302be20e42a3800d0036107c2a080bd08ee033c1ab83290f2225cc4b086a909224cf40df43579082218c00680150122123c4a0806d1b490ce60af81d303f2218c4a6832912e60ce4459835706ea30d4480435783ce218c446800d003e0d5c0aa8961028e0e0475f43578f1a133490d433983f2057c0e98863065225cc4468541252e0cd6254872a865322342a78f4917821abc45983652626150c505896083f3074c0af883909de07e419a83390a9e3d245e091cf0d5e0d9498985430652516c39690cb235a1f2c4ab88f72532252a194cf4909de22a419491af12ad0ce619a853b0dc6254423a9484866b47846ed4329801a007c00d80151e92473c457929911350c867a4894683f3057c37191e11129074e0af81d3064207e419a81e92c2907e619081d302be20e419483390a7613bc6e881f90dc622ec4a28909254611e4962433983a617dc0af43299f2e0ca41c29300865307a46e88573003e0ba419482e11e850ca60d684ef001a007c00d8015113623d423c835506524ef447e814109fa1e5a190c15f03a60c842fb83f711650c860af81d303f30dec98041d383f2074c4a641f983a620e40fc844306720d945e08320867311f427788810a7615543e595b111510cd6371889486431b8c4a841f9906e074e41c801b002a0d5c28081d3039206cc07d81f909de1b8cad28957108e1f2ca4b87b683f3003400d80cf111a210405e80db1bed074e0e984431045074e0e984431165074e1bf83570a02003400d80cf1072107c0af81590a8e15cc24a801f075e0054277853912ae1f2c3e69125064221ac2a8833503a60694a5c81f9296d074e0e9838526810cd63548f4911290c860d680bd249634ac69483390eea385419a82e90642386a1bfc839083e057c2a381e514c221ac45984ef12ae1f340fc9125115e492ca5c834b0d52260c45d435782be20e400d8015091e0d5c0f28a6101f60dfc4358823114e22cc05e879b03f222ba1bfc00d0036033c20f83ad06fe) (ReplayFast.packedGroup 6 0x2bc47d4828504da38bc7bb82b115d6191a740ce5f1f0a399611090d09cbf2c3c5788b032bfa0b842288e8328f20a1498280431cc5380e3608679161e0d84578839b0cd619a45a08e5f160657f417084511d060a1413f94790e364be47018e6502923a02741c2e120153a061b98a3903ca2b2272fc6790cd62d0432e836115e20e6c72f8add21a2081c7c282cd134207a40f38a39168a474c5644e6d8f3614ca72fc6650d0a4b2a72dcee11db609fc7624e499dca3c141368ede887f126c2a68679161e0d84349843f02ae156c51c81490e063bcc6a586c30d764da419e87bd1dbd10fe33c866101fa2c3c1b08af103ca2d145648373160603d40b8863301a62ccc05f8483261a1f342e493952a820ecc5948501217e4b6424388bf28b2434c21f86c11d1138ce33c839b06c2034c59980bf1cb23a0c36087e91a7938a633c81e9288619841a58b451c221aa433a81b306ee0d0c3b78771238a4514895880f2a8a073c36b8b3701b2185c8f18b252a822cba2adc67909360d841c8809d0ab628e44c7c6e31469156e1b081490e063b9436087e91e0a09fc76540f58cf20e6c24d836102ae064c0f280f521de26c471480130ab60ddc4c74e29aa0615b409c815b000e098c02380410b122bc207ac49b02ae07a40c58141073619e44ee80f5168a26845a38661255a120c59940f58936055c0c5839b13ba079407a898f9c22141e3718ac681eb0d8400986a90a92126c0ab81e9028212440d983770a0e38a407a853729c2455a07ac3610026126c0ab81e906ee141c0d9839b23b2267471981cf2a8a036459b863301ea58844c74e338d52152439594b9165d141e2838377036607a4354839b09360d2c0c5855b1c661e9c865876b22aa073c0e68e35868a03642608259236a1b5a2adc1392a06056c2b680070082011c131855a9c6705040d9839b069638a48ab84a3097213a40e68b430e5627748e2914915fd38a61cd849b206a0bdc80a8fa1008e0a740ad9055002e0a1499b8e68861307a41b080130d52152433c839b09220d2c0a6853f035a598c6d394870e3a1c8489290cb0ed61dd43ae91450f9a0c241bb81cd06860d1425c82df04b24f5417b93c31dfa3e84136829d20a90c260f2836100260e6c1a58e2916ea2ebc18481710d0a2774877923c9c530794272855522ae4934216865d173e079428189b116dd0c265ba8baf02e21a144ee850324320cbc91e82df033e19741848249040e2d3a70ad5f32bb6158410b4e1183ca2b126d3c66109d2369c9ea89ed1b931b8c4f84da781764dca5e1c14509ee2f0a6cdcda704fe0a146cd4da79b9209f46d34d3d9d0209fc719433382c213c41db4331802e3dfa0c3c187066234f41998f289c1f07a403f81988e87406411e8fa68b0316043a14821904230b241dc1e502da20ec9294dff83d2021cb02824d0b2209526fdc2e72bfa195c91e4df7a2de574a089c1132619378e241930d029a1f3489292689bb7067c0cc816d03dd09c645d8f8f1fd209c472f4dd78b124e844624dd18aa60cb23c3c5830f0e0ef25bfd24907310d361ad834d16191e2e3c58b7706ce2e125b8cb7f15822e8c6078b709b9b589478c82f71eb51ef685294fc818b0a2c062443f917610fc3de8f8a9b8f42343f34dc19ffe1a547fd4da5a03e3e1417b900a9b33150c8bf40f782f20e1c07b4d9789a217d48d545d18ba21a726c9c35b029a35be2e290b914b10ef62c18031077935ae6488b0114ea3024632457f8afe09048424d69998a33b43738cee9aaf199432d429d8b2e0a7438d470584da0414425870505ad102e8a1840b09ca13ac5564d43828a05346918a409a7b0cc47a24d2b991a403c68a4d298e3a12e47b44d23929e29c2688c005251d31460a29652989f06b49d44c4da72e23fa61dc7710e4a492a61bcc470aed30d60a68145151530c6003927c984b0b846374c1f89f63004336869a9833052458b470382921c0a608d5510c8a30062c7858d23152f1e0a09590929f0dcc4a78bbc94c300240494a5d8a761f6250ccbcb05c22f52501c0472c1528060a2919a93d70a8c4e2d309002525ae1528a13002525662cb85930fd525565f4801292a747c425b88da92a30cfc3b58776929f599c3b8423b9bb208ec813494d8a0626c2254c2e120650f1e1e384a90789251e0ea811f03dd134e26884d3065525162e7893c9287163c78649418526004a303c5e50c0d24f61008497092a24f249fcd65047e364a49ec5f3245924ee11c9412851f0a3c0094935849e08d445e4921816a23e248ac7dd0041244624b849905d500fe01f9474921f048c153490d9a22341c23a8d1a920b013c082807491f30a9c00948f78082580247ac4c529d123be2d4941711d31d1430e48e387d610d44dc85df140123761348e7a91af235c46e8e4104ee395a46ec28d04f23f8246bce5f1fd209d481448c9aa923f1c1358ffc918b552480d48bb917609f4142826b1f0122ee4548e3904ce393a454c26d04fe38a2453c27d050a35aa44dd0e52632462a3e4c7c919ad21b627391c290d3120423f8a1a8f9358c468342fd85fa1f2481f42fd94060bf2383c1f50e0e41c2433c5eb283e439c12d485f8d1244122c4ca5d0b123e141358f768b1309f41388fde87ff38441ff4037806e162242cc1c903d911ee29e847a90a70dd447146b78d6e59e23eec07b0fb9)))) (q (q (ReplayFast.packedGroup 6 0x28cc5168a23145e081c1da8fa290eb21cc1038fa30b123b2c575803902923e946e183eb164521ce5698ad715b22b540a48e328def1144342839b23f20cbc0898203003e0b8c34e85b3101a174c3ac851b0a3a15dca3985fe88a3044c1728009002e0d842918747230e57f407a839b08a217441ba837915c22ae42c481e70199174682b8efd06023e82228c11305ca002400b83610a461d1c2288ade822703d433c83610226174437b86c11d0e0ddc1ba8ab710e621d456f81e503ce264457f8e89059a2b3426988789d130dd4513887510e61b543718b010cd61994334947328aa055c0a48ef09d0f1bdc742c6c107360d84741d01520aa004c142817515de39a237bc0f50ba21bdc740c37515cd380e0d9915d25451e367cc878d04fe099c82182991fdd2b9e1cd91028def0d841cd80f50226174437b8adf15ce415c25a903505f20bdc7fb8efd1f42422c14e90fb2a0a4152573cadf06ee2adc0f3899115fe0b34566929110f31b8c58046f78dee369457f86e316021a7494890e28def0dd4170900c8ba30d84570839b0dee405481a85d10d8205d482a8aef2a0917461cd887710f2415c17c82f71dfa3e84845956b0e3615842c885d120a61a5458646f786c22b840898af301ea0de455c81e503ce264c5858ae70dee0b3456792911d051bde80f900b05f21b8c77286f716192b9e07a8b0b06c22b8436186bb0d822b9c56790d11d02081c6b04ae790ee21e43718b0d09a7199433485dd2bcd044e07a839b06c2044c36186bb0d82134c5738ae11c0643047404e838dc62c32740cae1159e43441038dc11ac63ea49dc8f7704da3e12701c175218243426aec3611f1e357436a8ec71f224ee42db8f7304f238ac84693c518ae07a42fa91d502ad2b9e1cd81130d8203d41b090c121a23474573817498af4f140f3961e95cf43445734a3b95b62b1c10381e71476267a573c3271b820ac462b8ae727860cf49e44dc1a03a348636a8fab04fe418a68ec36100252bbe2cd92f882eb405482a827f1f41044e07a839b06c234740898b0d15de05d45638377202a40d482b84b505ee3fdc21f8fa082eb079c4cf90c115de2c3456d82cd02ea12ec6d24c0ba18255aa089c3610026044c07a8af18dc62c2a089c39b064e03d41b0811305622bc4690906720be0be417b8f0718163eaa690c6d520ae0be417b86951dfa3e84605905295e340d436a903c887f430425d4193848e438a089d3c3096a3ffc7f68dc105f20bdc76f8c0b1eed03d633c839b06c22bc45878e03022603d40c98b03087e4f0a68ed1f913b910fe578839b087e12d6133826d278e09ac19e93ca887f0e6c1938fff1fda0be417b8edf1eee0884ab5419385c23a0c9e38fec82eb0b349e140f58226380c33c8b0f06c22bc40ba843f2a06461c09c80f50cb21a245a085432b961b1c5a384b5147207940f4818b032605445a28ac91342462c0d984ef25ba2ccc2328d20896b05fc0a980410b1110fe25a81750226380c33c836115e234745a0843f168e156c51c81491c5213fc5a28b29166638ce1da847f0d4938a64d892a10d3d156e4a68dfa887f19e41b08af11c06044c0ba84b51a3a2d0416f8b0f09d219842ad81e503d238a456489a1036638cc599843f1a43569459d4d1d8a8612c48c884f9252a162225ac175022619e41b08af10ac20bac00b800908a303542c4417585be380c33c8895161e0d845788893073648d43a384512a060bac004817529ca085c107855f0b2217441108b47065e132c2578b410cc2156c0f281e9257638a456489a1165214dc3ec84850f9638cc322843f0c2e12d459d445186c21d1c91a8e030cf20e6c2b086890e360844110832f099a11442578b4088a3380c33c8d2082270d842288e1506c21144291891121a6380c33c8af10736044c00b80b11a3a49d426c951304422b741038d629a3b0d84228839b0cf2380c089801705d6148c34486590ac2029c0038af10d8e150c7b58b4102b634741038add04420cbc690c17123f2156c5a341138a462bc42fd94fb04c61b1c2af856d0bf2150c599950305d62d145a0800901aa3dac68e820715ba088412682c900d2036408d89a1090602fc0894d1d8a1a3ef424e8fa28a470b9c172856d002e098a228ce030cf22c3c1cd83611a3a348429185fb0d8e150c5a08451089251e407a8b0288a32c3c57884bb255e430458182e11d0611441428e628a472c3c5788007014e148c10782170b221a745a393a705c23a02291c4491b4a30c40f481911342366c0858e2e8a33146429186c69a4334741b090d31c0619e4587839b052e53ec00394e5089251e461896011606062c93a84d7065534761b090d31c0619e457882050892369413e827f1cbe0a6414b94fb000e02b4618960103d2064493a89a11a3a04146904e5fa0760bdc8324e038cf22c3c1b08af107361b0c35d86c11c06081c56e8e5f04fe099c7fe8e6508a23a02732d0d3122257f43cd86531cc9397e578820715ba2c3c1cd8e5f1d063a068608b029cbf0e6c48895fd0f36194c72f90d31ccb14cc26b92ca9cbf526c7ef4e038cf21b041b08e650fd23e141b0839b0cf21b047018b471cbe1b0c35d8e6521b205d400480170f361fa4877891115e23a0419784cb09ae14cc86988bb1e62033425581e90ab62d02740ce650fd23a12732c39b1cbe0c9c7408e651d0b) (ReplayFast.packedGroup 6 0x2f5c38186c11dfa21e476547118ab612d45e9834b159e0d8445e867917b217dc0ab8a4b028a0e6c8f68efd1d96352c6a68a3b1cda21e2387c4eb0a7e1c3c4d981e717aa2d2c0b092d50e4244948ad91ad228a1f345e8818310a20fac8b0470f817606f43909125228a1f34293865d136213fc5ea8a5d17a117de0f281e917aa2d2c4d9853b034e02ec0e1871d224a432c3e68c2d0dc629745e48bd722b62f422adc3610ab63014009455b86960d841cd84b50ab617dc0f3870f0f02004c3888fa11c5e1b5409088751f56370c121863b0e851e0611e82070f011c462fb81e70e1e12d41b0834b0e2209f411e878195c2295460e8b57034e4eba388c0b506c2004c38883610d8a1af46b085891ac622622fbc70f0ab612d41b085f70f020d84009839b059a264c4bf8bb91f42358c7178dc715a51c3e2ad84b506c20d2c0f281e90e1e275400982cd13262694417882d13da069c29d81c30e3a1c848659145185a1b8c4eb89ef0a063d044d880dd0cba546a4eac1e9096a1e061b093dc8e1f07a425a836100261c3c5838e548e1f0d840f480d28ab712d433c8361161e30842ad81e913e20b3446f455b8cf212d41b08c21040e30143c082cd02ae27c4249854313aa358c6bc44b58ab603d433c8361069612d43878bcd14a23bc452881451e62034c7024bcd835a07940f48bfd16a62704798853b03861c7489290cb0f9a4a8c3ec8bcd17da456c5ff84ef0aaa2d9e2418bf08e1f12d45b3855b01ea06b433c839b0696397c0f281e91a3a0b341038a1d135e1c3c06e814d275213947678a1f27aa51ac281865d13611c3e10381e903ca0d842a184fd23221aec3608d631f523a243874e5f896a2d9c2ad836100261e0607a867906c20b341038bb91312397c0a68aab0926150c6b189d50d821af43c088990b11397e1038eca9773051476549d59f52397c14286171c5e049432344b596ce156c07a867907360d845dc8017093204e409b8f0d13aa055c2a18013040e12d46b190ff1eed27560f481911dea27547904f0d977204d409c855b01ea19e41cd834b1e1a06b45fc8157275217140f28bff0e3a2d4c4ee90cb29fd3c361b088bd177212645b3855b01ea19e42a1814f14a23bc477a8f311e5d3bc60f38bfd1de22d4a5dccb670ab603d433c83611a423c340f481e702a6055c2f7804100263d145288bfd16a62ee45ff4f4582ae3c8468f85430926081c1428d791f513c365b3855b01ea19e41b08f0d1e6227567a28a1113a93d1616680129e63270405d88bc9e1b34845b3855b01ea19e47868f2113822fc47988bf91bc62ff2798c361117a2d9c24985431e5f38bc69b8d791e5309fc7374f219c5e08f46d04f0d86c2034a784c5bb235208d25b3c55b01ea19e41b08b669e073e1477282f520153bd600b800901992d9e46f8ef503ce2d9c6028b529deb237c0f48ef50026030c72a9197180a29440a28ee49deb2a846828ef182c23fc246fc0d31caa284446f4ee1aa8e3a7e85a8956809b150c0264dc78d8a23dc6e34e89a75a13f40f54d3d9a7a39623c6c78d2019156e1b08d1d0ab61b0474f8e8387363a0c43cce8910f23abe13f95009d3f0e6c68e855b0d823a460ba86d51cbd156e68e86590ab53a2e00393b09d0f029c3f34dc78d7a0d846e34659873619646b18fa11ac21b5472f86c51af1397e7c28fa910ea1c3a6bcc6bd1d0d19661cd8e5f1af636946bc90152a06196474486c51d0d3a2643c901b0516395272fc39b04fe099c13e8e5f1aea1b140ba88791cdd397e35886bd2a06397a6bace890d8e3a1c69b82991ae93a2647b8d349d0f0d8444c8dc70b1139b636286bd113134b609c8d2183222b3601d81528ab70d84009855b0d820e6c1b08e83159a156c36086bb0d860d846908bf70b12434c6968dc129d64ee471dc2851af134b64888e6c9a430d842ad86c30d761b04566946317ef34dc454949d1a6a39549dc8d2091531b5471c8d2d1c5638ec9dc88a8959b156c360836115992b7e0b889dc95ab172c8964acd87363a0c566801315a71b5443a4acd802621e6a4e93cd1b81156e1cd8361002621e42ad87970ba21b5443a830114764f3478348759f0a3eac7d4826d10e91e5e3cb8ab98e223e12439c2851f511e5e1808ee504fa52ea2adc3610026112448886c50d7a156c2c488991a6e358c13e8d7a8ab71b14439887906c20e6c3cb801305321e0422485d106ee28ec7658f85029a05142ad82cd01ba07a40f38a4094770c04511cee504ce3b7a43cc3610026407c51d8fac8ab72fdc2ad8a4e8f2f174443c88bd0daa288c3cb901f147709f413f82671ce2419414c8ffe94471a543cb83011e063c1c772863b132309fc782487980261b5443c487387360d841e2801310e61b8c2e886d515b221e610387978f2e3e147d5863b1f520a141368e2f10eb4f347bb487394760ddc2e846f7967e1b8c59e43cd8abe15841e3d25504c50f161b084510d0a0e6c8fc832f078a0ac415781131c521324869846f09fe0e442ad95cb013a03d494883c7079a21cc1038fab0daa17421e6c3610722027407a839b146628d45168a23145e28c410383b506521b547dd43c588a21a141cd91f9065e044c71484ff06c20e442ad95cb013a080c37b82eb0ac215cc94883c5079a4bfc007940b10f221cc1038dc31d9601c40a48b22878b4a441e2887510f3)) (q (ReplayFast.packedGroup 6 0x2ac299413d8892055c618854329f617ec36340c5816e044c0c184b5045e0e6c1b090c125ee08841268d1d027a07ec0b286c50a86055c1a3856d05c643ec13184270f2e026c05681eb1f7a049c82e90651ce20314750434782ae088412690c105d64b2c00b80090d0a098c06a840b0bf21e5c9ea925d0236037405d8e7083f71ac492a85fa82cb1b1c2f9863b20a104f61b086c30d76399205bc361002607a40f28183022606b425a8679069602dc09e8bb1135e14ec05d81c3224a1f3452e89b1173104f605b81e90306044c0d684b50cf20e6c1a581651b4e171438e90cb254604f46498d1b044205c48f5413d8306044c0d6834b02ca171438e90cb25461c848a2876b03d219e46d3814d016e080425a839b06c2455c0fd90c102e204f43e286c502723bd43cb41fb9212274464a413da1a609641a590c1044205c416f89110f8a0cbc1a3813d2569059605b81e90226060c25a867902ca1c7489290cb0f9a4a8c0fd83c50a860eaa1e2c0dd191e2974110899119e90eae05b836121a6080425a8679092613f41d58191029e0544126825725e208941108c0127b2242429180b104c21c5c299857709ae54aa1d5c4fd022614ec05b8201096a19e41cd8361248a12ac6cc9191075a1aec36086671cca430464a84ef0aaa51cc79d41fb896a19e41cd8d171926150c27e90c1044205c43e2824d001204e4046956c82cb02dc0f48113030612d433c83610696059450e8d170176150c27e81bd0282464435d86c1103221d20b2c1e9035a19e41a5853b181902de0f481e504b2060c08981ad096a0e6c1b0834b0a921aa418483c506ee380c1a28771238a1dcc8c487252256203c0e78c2b01b212e425e84c102ca059c36b861724ba148c3c681fb016e277c05d81bd05ea3e8205bd5470a764b542aa81c30a2e052c22780b7075617a48fa43c5835a0f1416f82e121822dd44d1853b0176070c89287cd14ba1b8c5b68b77011a178412b43c58d5209640d683470ee21c94aa383c50a461e341ba8b75134614ec3d643c5a1a60804860822102e224441e6832f2a26135c347801f027a1c5c29985431735044e25a839b01ea11441e281e5022638440b88221065e1a1428341138696060c07a811305be114435484b5073606cc1bb83430ee24714895880f039e073406c84c10fde1b5a1e2c451022612d4110824d1a5a114425a82210696060c07a811305be20b4286865907360f143888ac6878b1144089839b0d0a0f1432994ec905b19642288113096a0e6c51b85ef0d0a055c1e2865325951fbe30b925c8cb319644c780f48cb303d43718451096a0e6c32c871183ce4bdc11085df049a109c0088009012119661a5818301ea044c16f8ac50a1b1aa40d9837726ce4a5a0c1c1830cb214345868711161514360c18a2906c22b8407a85ef1612055c0a4850c8e23060c37180f48cb3060c22880f5096a2c2c3718a151619060e25a867906961c4468e882d0cb21fbc0c181e9114244943e6889f13e2297465589b1811a4b9244fc6e3113d228696a81bd0176269244fc9b1113e22847a08b8493634b5438e912521961f3487e8c2d13de319452e8ca904422646046824c83071fbc32c853b105a1c4425a8679069617bc43c89910e1e2e1427892d502c257941bc872118ca46b40c1822125e926461a58679105a19643f787110bde1b8c43cca8519862e1c96a91812b5d1fbe32c87110cf205040a292450fde07a443c47ef8e2205049228659105a34742a184b50cf20d840f584fd23221aec36088190fde21d61cd8e55117639949fa827f1c5d20660a091911dea4eb49bc90d9019a3c0c9fa80a704da09fc6ad46599a3a1c442a1867907360d8432c8141028a330454081e909fa071c8c886bb0d82034c5fb8d3c8cb320b438884b50cf20d841a586590a8633045408b8303d213f40e381bd0e3a432c6168c6304420934046819110311c3e2f78a828cb31c440bf85ef197e20b468e8679069633045c1870f10ea2f0c32c86c128c521d668e87110a86124c1cd83610e1e19646bc8e831d2120b668e87110a86124c33c8361069615440f281e7105a330454081c7028a06f438787210cb235e43ae865d1d060c2a416c71103ca17bc0f384b50cf20d2c4168875028a21e243ac1bd0e4244948d687cd10ea21e654286e3150521d643a89ef2c5e32c243ac6e3031227c4034806d04ae177c655482d8e2207942f781e71a3a19e43f7c0bb1b924f3a388c361002612d433c834b0e221fbc0a68cbd14fe07940f48cb91702037429d81a70176070c38e912521961f3461686e314ba318465d92a919491fbe25a867906961c3c0ab819103ca07a412b882d0fde20be65e935919751fbe6d38cbf170a4f3c4f784e5034e1fbc24285df195120b625a870f02ae06443c0c5dd04ad1c460bf814502ae1c3e76585f713223b922fbc3610d8a1b0435e844912223b9413e82671dbe0a6469388988a1b0e6c1b085f71d8e3b3c36a8ed30e1e143476893cd04da3b12387c4b50d824a422fbc3610bee1b1436086bd0892244471484c71132288a2fbc4b507360d84a4d8e5b0ab611248fc8e290a461f1426582e32595156e1b08e82896b156c25a834b159e0d8445e867917b217dc38785ef17ae1b8c5ea470f896a156c567834b06c222f433c8bd90bee292c0a2839b02ae2f4c3888bc90e1e) (q (ReplayFast.packedGroup 6 0x1fa416083ab0a1a38540ba803d29ca39220bac67901ea0d8402c923505c61fa416083ab0a1a385476f867901ea0d8402c923505c61fa416083ab0a1a385413892ed0b224be413c839b044205d497643cd9c923b94531826b1c090eae2a184b085c703d402c867907360d8419383ab084e10fc1e694ef05c61b0c3608aef104e143413c42e381ea0d8402c92350cf212bc28682e304d63b92286c14d028a2aaa1e6c171079a067a21fc03d048a083a213c3610736302c02c43cd89960caa1e2c36107890eae1b0839b00b210fc1d58aef02360f1606981e9232d0eae1b0839b00b210fc1d5829d09690eae08d86c10969046e76f8fff05f23fb2066c0cd023603f4145811b01fa0d841cd805903f60eac21f84b483f738540fd84b48757430487942e3879a016213cc2e304d609e477742e39c0209b4706428b80b20e6c1b093a129ca088400484272a2605c40f541fba5f23bd4abc411b80b20e6c1b081fb02360a2c70a8ff6851743041e2411b80b20e6c1b0828b0736046c0698e6884e34e84879827085831c6c2b0950283f70b041b080590a1a046c1b0839b00b207ec91a834b13260b8c4f781a7275203742a183ab03d514361cd81fb03ce27bc37189ec85830d841cd80590582079c1e290c10442385421380091dea539425a42c186c201641bb82e302370f141cd90c10442385416082c3022e046c25a863b25d912d646488c485c70d2c1b0867900b20e6c0fd82e303d50f169d090f3097609c2171d23503ca07a44d6898b1b4e0f1406e40cd85c6033402c81fd06c212d40f3882b13be1b8c28689e0896b12d41bb805903fa0d8444e8b750dc62ddc286c17b21a2438c34e44b588a20d2c4eb81e903ce299c6318b69067b0514184d2d50e4246b441440cd85c611441b08059246a0cf4066830918c612d49f98c6107f3378c62e430988a20d8402c923506ee0c2453986e314ea4fcc5388de314d90c26228836100b248d40f2830907f22dca066c451017603f4171836100b24c1cade869d096a0ddc06681e516ea1b8c5bb44b5a89e319219dc0bb06750f3612c8e4914c6381219ec36100b203f422880bb02fe03340a2833b86c2381407e80d2819b011c14e8c31019a53247e342e388a201641cd834b05c602ec19d86a9035a0cf40a281bd0e3a1dac1a283cd053a40541369054879b3ba4704826d14c63c3a19ec45106960b8c05d833b035a0d8402c9235067a0794539853b0dc6070c53a912527e61f345388a5d261a29ac23e90af14dd0cf6228834b067606b435480fd06c2016491a839b03d60c2419e8c8b078b150c1d5c4fd068f209c8c5433d8a761b8c0e1871d224a432c8aa87cd067a2dcc9f98b76867b14ec0e78c2b097213042aa86d708e2042430b8c171cb10cee19d8a6703ca318c5b4853b034e070c38e912521961f3461584b90aaa120c62e433b828a06f489287cd18c658bc62e42e388a20d2c17189d703d2079c5338c6306762da2171c2e3067a07940f3897c867b11441b08059246a0e6c19e81e90612277c06e86e327e6278219ec6a914e61b8c53a93f302ae350c77e42e388a20b8c1b08059246a07f41a5817f028a06f438e90cb252e0d1c44e8b750dc60cf45bb434786c2016491a81fd03ce20ac4ef86e313c20cf69f9817b02ae43cc70242e388a20e6c1a5828b05c607940f389d712fa277c35481ad0a760d1440b91dc85c711441a582e316d2275c0f48a6718c60cee29d95e485c70e6c1b080590516114491a834b0d5206b41a287710e4a171419d82851d0a4154362950909622dcc06e82e303d229c219dc39b20290b8e0d686a9252e1cac8e28345051709ac80a41fb8516064c19387e903f50a2e342869d0d461fa426689dc84e70ddcb2642719192375a0fdc68523f20cba0bdd2910d82134a0bac63b0585044e13881130516285a089ce2b04e6390205bc63b04ad01661b0801300b2044c05b81750b1235ec7c28dc7147505d605b81130d82407a05bc1130d82016405b82671ffe02dc13e826702261af436086c5060235d42fb40b780b2162408980b71222080c25a839b06c2358c844817505ca0bac2b9868902f6008401c9528822701640898165a93a05920c1c01702eb002406a41659eee09b47d4411380b20316a4e8f84816f01640c1839b1a3a02dc062949d02ea0cf47bb40c580b234742c484b50d821af42248dc709ae15346ca865b02b2093412b81ff0b661d6205bcd1d00b23e0c36084491b4a02dc6e38e53274a390a05bcd7304ce357a02cc36121a612d405b80c50a4604f436186bb0d82016405380b118623c0c0098113114e518c299411390ea52ea02cc361016e0314291813d0d82044c0c186790736098c2fc80591e06004c0b2827f29d5059600981751d96004c0a28f9505c2370453b405986c2098c2b780b7018a148c09e86c10d761b0c86984b5073605040ab849300b205940fd85332c3e315c0f3801306c20abc05b80c50a4604f43608201022619e4171855b14223ca446f42e38d821aec3618113030619e41cd836102ea0cec1718e391f360b844ed433b8d821aec36181130cf20d846ae88de85c70a146cd8e2d1bea22a4170810513c507ee009946303f6465c69741fb9af609fc6c64165a1a6348409b85331b2a004c055d4631caa34bc13f8d4080b317e42b78201049a0b2401d833b00b2) (ReplayFast.packedGroup 6 0x4c840ac884115aa06ec2498543134614cc2bb86a70b9e2d8427188a91ad6294446285390aaa1f2c865926514ca2adc6048b6894cb516c1998af2918b2dd4539956115fd22a645488c514ab2ab45408769148523160b188bb118a4a8c701872d0f720d546178b42918b292c5d748bb961655845c148a9915222ec3fc8cb117ae32a429c921e8ff34f9c3fc86e321962c3c99a8b869177058c525900f07b72d1c80783db158d22a624f870f105f470451b874915611c3e61787f90dc6432c9518a46893f2a14371870e837708041b086130d92097c1ce82b50c8a056456a85bd0c8e11c48f083650cba0964454840b142e06ec417961d0aaa4ab43e587cd0f9e432c2e487b9093e229c45d93e72a1e29ea453d2a31faa4f9c0a38ac6905f20bc4538aa508f62a72453c8c5114d20be54a8b2526922e5a0ddc40b105e288c678840b1446345c5538ba9167a2fd4354964100e2380c0dd8da0944758742aa87cb21964a8c46e4a179446294450b8c8b269a3232528caf916de31f41998a6c942f11ec50b4a2395ee31dc535833316d9285e6428c890dc6321a454c15906c237cc2de91e10c261b2432e84d30b9e102c38b93310a6a22a450a8d6b142e49949a3816127aa2dca50ac16902c649b48e048a98816285451188a9149750b46174a3b976a236a454c40b115215543e590cb25462ecc56387951489288e5118cbf15062c341998b8494474b4433b9289274628a250acd6b142a285e62f8c5b18c211ec62e4a15881651349ea934e93ab27547cf8ff504ce404a4eac9d51fbe09ec7bb49d584de09a47c249b38c8e16b432549b1824a56742d686469347150c35886670d9526464c88fc104ce3f124c8c27b04de3efa4c7c3af0cf20562484cc31002e001c2a1937f075613e496e48e18dc62aa246fd36b146d23765d686e31755235e132835f029a575476694611dcd2326319815928e5231629387a721964cd45d28b9d08f62e5a454cd0f1152345423d8cf6914f2c2c4538b3c91532a7c67f8b3111522e7a45dccbb161a149c54148a98a4e44ec99a48a7966e2b145a281b3252e1aa43958b2f1143151ca92489f88fe0eda402c48b100922767b88862912f3fac44b8e7f04d6402244bc28104d2394243cc5cf0e2d21d67e6830d019a4caa416d4f51dc920ae0938c3f0c9520a609582b70c8d20667f082ff1db51fbe13587e984d2399a3e2c52d27e21c5a178ce550f8a3f847ee82f11db51f1613a90128f5b1e5c6bf8d3304ea35c23cbc7971aee0a04698479784d609a469d426d91ae09b43cb826b11b91e5e13690070502393a136c283050a09b4723471194c61c44a72479196a61b8c5a8478d82ae56142f0471b89265632388c03d025119e624584688cb319643ca8c7d2c722dd232cca4322ee29ca2fbc00b003a056a0b2c8e10dad03160b280c48bc31c5c8ea41958a06311c89695b5247906360ca96010319156e008800502b512be14580a704e111460a6853f2932480a21fd00b1f2a09fc81d4427829a051453f441b81e6106a1e6c4fd01e90f160b890c10442544c197813918450d1e29982c19d16587a107c20f2ad6383a145ceb505820a2c79f433b80720352171c48d29810b0675a8f328517099c78f427986c203d426384930d764c145aa853284e309c43c88f1f04fa388a138cf152ae2384a0e3c0590741064e02c9602822722ec0894175870220ea02cc361002609e40c981e903ca05d4066830d08a20d8433c834b00b20a2c0e38271185a069c39591250b8a070c29d8cb8838f02ec0e380dd134a0534404405984f20d8402c80cd061a1d1c5734279832607a40f28175019a0c34228867904f20a2c1b98bad176226bc14ecde317410a2e65e89f11982378c6594279819a0c340c981e508a207a40ba837506f209c65c089a51706378c5be41fb807a5164982869c8327064c1b080cd061a01643a38e8106c20e6c02c80cd061a1d1c228839102ea02740ab819303f629fc0a68efd019a0c34228817506c20e6c02c8747072202740ab819303f629fc0a68379147a079c19d897e83f7051477e8ef30daa0c3c7838ed905620f3476f419382ea055c1b080cd061a114402c8747040a19e41cd834b0a1a07ec5428cbd23da4eec77e8ef30cba330c187869d03263b620fdc679019a0c34228817506c214340ab80590e8e0b847794175819a0c34228836100b248d4102867906964fcc07a84e309fa13e40ba81fb150a3304655814502c614ec43c91c703ce27c20fdc2e103f62abc0a291f1112e0c0a0fdc1ad201e14ec5328ab115321da452381e7131202ec9df8a5c82eb0d8402c80f509f213f4271923527e6033418684510e8e0e6c1a5817506ea440a0bac175150205148f887130e2a432c8928c2d037a2e0c0f381c682eb0c34102853b0dc62a0c654814502c649e48e387130e2a27bc865875b03ce30b49b1830281eb150c91a8346819b0d84009836100b248d433c834b019a03d40ba8c67035a07ec98395bd008e0a741e2869d192a4ea4647910b09fa30c4a6484b483f706b40fd8271191e4ea42e28c950e42451413c865d22ae324a13cc69d21c6178463c8a59190109c60fd9235040a0eac649865d0a76521ca6f872083f748d40a68145191e29dc2a184fd104e0eaa0bac36100b20b8c0ba81e9051607ea0bac67901ea0d8402c923505c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9cacd8b3883631b8c29c860b0c1e13c410080c1111246ac8888a6f08fe29ac34e40c18cf60de4305860f0c02080402a847108fe0304acd887f235606be3e286cb0a360574264869e82bb18cc23340c182b20f8ca614055892214e42a2855502ba1f2c3e685130a2a06bc0d890cb22aa1ecc3cc844103a21b5c1e783a9087a030406c80550c2e169c22a83b50fb6220c97943e58a7219748f0820110d62b243718ac72356444455e847f243e4a4455943d78376299c073865d121253ea0e5d1e109e2080457c8b03156e0f5c37181cb1602272c57e43d7a3c22c0c3e590cb252e2bca073d1e106ae0bb4278820110ea039c57c944b1602272c57e81cb0f9a17240a4915683974c444ab8af72b362bea073ca6723c2180443a871105da079c9a384f101ce4d14a2385390dc6072c246959b167611d44ab841f22321f343e780690f321ee421e93e70766508a0e5c6e3039611fc59441cb89e2151429c86e30aaa446459487cb0f9a1f3c3cc87b927ce0fb41f381cb0879039e53391e10c0221d438882ed03ce4d1c1ab84f10a8a039c2de83d7098a2b1c5938b31168e14e423f867b0aaa1f2c3e690cb0f32488428785130f660f9421e44c5898a299a436c66511910f5e30591e10c1e0804246886d13964d0c27f91ab222244b41eb93b7007e1042436c48d0c92183c5638b471192268c97d8b3e81cf299c38881e706ae0bb453b80e710da2b1c448860b0c1e08048e98b3f134656b4464864890db182c30782010bb64d0c27f91ab0d45039e53b81bb14ce182c8f086010e22079c1ab82ed040221d456980e716622afc59989cb25f62cb2073c1bb14ce478443a871105da079c9a383570402039c23f8abd16524bec53740e78a72182c8f084f1040229b42aa87cb0f9a432c2e48a9f1396039c436888915ad039e278854516462ca4248867b0f660f3c073826295af13c429c85550f9a1724307921f10da2b5c53592910cca2012569d34709e215142228159154a14e4a618957083e004c3e587cd21961e642208ad315c22b545638b272b822d1a570d02f050241d2569d031050241e2552c54516622c7c59989cb08f22a9253bd1e110ea1c4417681e7268e0d5c2788545040211c4246848b14da29dc5988b1f1666272c552c3d10cf658745968555092255fa53bc20109e20bb41ab871108e212342458a6d23c221d40f393470a8a255c3e590cb2b8a29bc1e88a7713962a7e56392a3161929de8658ac32b7e2d02537cb2713962c8a536cb3916562c844e58539166a155485d886c94cf1c441ab82ed09e206ec43a86c90cba21c4238848d09160494009815917d222a432285bd14ca117435986cd0a6a150c2aa87cf0f72299c9f395c514d72c8c59f921f0bba2b5a533caf915ee2bec23d8afc88bb1b242cd82010aee173c22e821294cb15b422e930490e306ec10083910c8e192c4d985f9056e37cc4a2812b28b22fa404e887114ab268c2bb49458bf21e4605382628e230e8c1abc05903760e841598357056a1b4e388864528b24abc09443578376016443a8523027a1b040098f3706ae3ea4a75827d232e39ba1abc1bb00b2004c13f8f1885db06ec1ab860b05da016487d94fb001e001c05694e5025204b42468641012a54541d042ed86ae06eca7d80b1269647841ce83a306ca0ab426282ed08e2190409383330da609543c842ed86ae13140dd839d056a0e8ca7d8017001e21d4058934b02fa02b400d80070532434c8f08391025654bc3249459128a4e6c17689a30ca205542244945a8b2182c1008a55012a25142e7875907be268c04e850528be138252ad4592b5a103c200849713461384263d45f013913160dd94fb015a006c003800f0532182c30782012356456426286410bba025409544c58d461a7426284c711771ae435f8898884333fc3718d0086af108429d84f111760164525847106ad292e32382b7279a04b245dc421117614ec2788356918b2fa404e44218842150c52586c70cce4e640dd88c50696434c29d84f10402232432384710aaa1f348928a55034a476a52ac5430d8e0164249934b0a6609e46a8801294a3001c0588c3111ea55b2525c1bb118a01642a186b30bf61aec87d8c312afa25561388012918b150c36486cd0cde17ec00380a7042e2552210c4210d920164462864514470ad41d048c588421b240ab8059037621d40c988a7028e3b0475b8013050a09fc6fe8e251d61229e5b9900f1701108629d84f110ea197445385f90c8e11c42aa87cd0f9e17248d68527084247c45b948a7837623148f08201214a4d2c45348c58cba051c95684710c8e0adc462805921f604b2462c65d028e4ab445dc4710c8e22a615a839c914f2eb45cd88af0dc62eac56a864b0c8a4d44245882f8c2e2e541948ba28a7b14f443647f9ac3a15543e787b90f96432c51188a725591c3e10088c889c71b8c5c343db89c622a438784f102c60f6c52587f887b713c41ed8b0d2ac22e121edc16309e23fc41ed470f8e1e20bc541470f89de1b8c3878a84915329540b188a9197e2d0c3a48d1a9153058c27b8a4b1175138e2718b7514e62bfc648884189ee5582271c4e309e2210437193b290832c0cab08b7889c7498453a41bb86c2184c364865d0c3e50c412c820110ea0e741d1836503ce478415a825f0c8e19142388125024e123424585bd1be6) (ReplayFast.packedGroup 6 0x1bac1ab837907520f3c1da847f20b10f3e53d93d514590ea688a8149098203a21bcc3a923a60de45c943a994fa4f545174379ab8a474c23c8b7086af0d5c1788b2d195a2a6c5cd83552bc90d5e5ca8ca50ed231d2178c32908fe2a8c65a8c09166904c6a5180478026011c098805505e21b0406242f18262015417891970b110cee30793f32356012488892dc85e304c402a88750b1209e422442ef9eea3fcc1808edc84f3060c1724131808e015413c813127420bba098c04704f2016402a83a105e200f4098812905de190415c825485e3011c13c805529ca0bbe02c8e1f002509e60238059008643cc97c8a630b221914325812307420aecab74047808e09e4146c04304db539498286c88237049478d40af800a003c06a409d80a216943f0408b82420e8a025cdd904de374a023c055138a015409783a3008e012c2cd8217000e00f4305809d0d7e1ae4004805503ce06e4045409d8a4210ac2458649015e04aa045c59b042e00340fe839111ea209c04e808b092e1eb4299408b986e19c2025d65b008e1b2408d804b25ba123404593712b0604aa08dc6c92a12046a134c02b1e69046e43a965b07560e7417782f1048a01541c883a3013a225c023869d0816079c364860f045e07f407e91e1044a0aec38b87590c921934238848b0e8e196c339882d0d3a0a3416d826d0aae1d543ab8d6b21221fd43e18a150cc61bbc248930d02361f2c13582690f66168c73c42f1875e0ec40ac848b227d0bbe364965b008e095404094e485db0ec44c7428d85da09ac14090051baa0a3480042ed85da09a47268d9d051a392a176cda31cea39e4146c3ed0afa090c2e182898fbe0b6a136c69504da09ac140900484db4e4c1348e4c82fb368c73e955f1c7d04f61238288808f04f413c83a30026079ca2c81fd1be6015443a8211042e4be42e785dd0bbe0014004800d008e09b40be875913461414146889705da206480982751ca90bb63f7874702350a3624b812b27f21944178879709c203c41ef42898b66554a141c8c9058509e602a89d5002509de0c282691f1507468018267204906ee78d8f2d04ce3ce20d8c3af0762119c0ac413d827a057609283a282ab284c0aa815d04d20a0c7c0415d9f1e09dc7b9415594264c5414494ca827b190402a812f84da004a073c0e7025e39541418e6e825f0a34140901a81cf404c7338285209903061d783b102b2122c0ae405583760d5c8f0805510ea0e741b283810a460304073835506a62bb2073cc1d06be2c2a060c0c115022c2c6579639170503062548aff0cb2324a02ac055018206ec43a852300b2288c1d082b30da604f202ac0c100b2288c0dd80c100b21b04525848d0d861aec86986450b1a01542b281cb14a2098a02ac0c10d8219140dd80590d86434c02a80e72c0609e2073c0c10d7601643608a4b091a191402a866b0402122c0ac91d5298203040dd80590d82292c1d082ad049a1eac4aa40558b7a030402c86c11496122c24684710cba0154073887503260e841b281550cca47840974155818206ec02c858d0d82292c0ab81930916056436186bb10ea148c86982010ce215dc2ee90d104c2004c781827101aa00240dc84431aa209fc6a78532818306ec1c880c10a86055436481b1115219146f983a3013a04945f4965b14ca177433841cb8ace172c33841b183760e4432382b7128a04ac096882b118904be205853b0aaa1f2c8658a17025e1fe451e41558182150c0dd88750c1e1afca7d8007002e0554291821705dd030606086cd0532030436683a303ce06ec30786cb00aa039c10088750722434ca7d800f000e005c00d80b102fa23d40d8848d0916190409381cb2b76084c6188a51013a517c2998e3706be235c6be893f149d06c60dd90d30d9a53ec05888f50746079c0078875002e05f4056801b000e1b2c10083912b6e54bc0d8808b270a072e305860f0eb244b41ef84971346085c263865483631b343078213012a06bc3ac84971346131c29941af8c5a173432440c18376080435886b30bf6003c00380170036029c0608759035e1904ad685cf012a56da0d7c0c1074606ec2fd86b10c1e1c3c35c8875002e0ba43248127073a0ab412a84bb05f904be9518c2d150903060dd85fb014e006c35986b10d5e039c06088a90c890306364820108ba2b545f4932680ab039c02a860b025e17e432280c10a8646e433591e111bd03065148875144e06ec1708523145e12345168a3312861db202ac1bb10ea06bc30780550746098c36080070a46085c09e4055835e183c300887501ce289c0dd91e1147219ec5178849144a080402c81e7144205a41bc86e3146e272c51984e5018201543328ad508ea201451841af81ce06ec5178849144a04bc246848b145a28c43c881af00b20ca43648be90c2e1914532845c835f06ec097879101ce12348f088490402098c0078007015a04a404a83a302f6237a097c1bb0c8e0adc0d7812d025e029c19d41af80b221c2073c20110ea13c417683570e22079c9a38a670c1e182c8f080e70cba072c0d88881288e2cc48d59111154a2cac24581ae836321d40dd82ed06ae1c440f38a6701ce072c32e860b23c2183c9a384f1072214e41eb809d07ca06c40e885550f96432c9518b0e83a311fc23a8b292b362cea0d8c60109e20de433d86e303622cfc02a847f08ea)) (q (ReplayFast.packedGroup 6 0x3340f38047167a02ac06e84830a72221c4448b090366109c59f81950d66182c43a8afd0c0251540b492a305c22d048b4872b0e661aa433d928b238a205436b8349166a185c12c84c7884a17fa213c1e7167a1b8c2e143a58076433c04942ef82de06820f3c1e72c12011a0f3c0cd015603740f38b811972478465e8b6305dd079e05580dd019a02f40f38541074a2ea48f088dd06aa070c38e91250b761f345b98a5d22b62e521d2c0cd0156037402391e1084e21d40f384dd074a131c95143a58156037405e8541191e23ec47e86a906ee06541aa83a50abe15b430581c3190656e489284870f9a1f6463a44dd815603740f38521098f1cac89283552495109e43a80ab01ba079c64584271a2d131620e841f1a12119e24594d8884f0d54410440b8c2217543254335800a575a177c87518c1079e0d381ad1701011e06681e7167a28cc58482ef1e922d0402380dd2c5e1f2c8bd887515fa515433d88da85df079c59e8b091586170c51980cd252e432c02387cb2c5e03720f3c0cd03ce0bbc53f8335008e037405e962f0f9a1f3c89291ad084e49e40de8c6106be0df4233433583ce0bbc53f84f1019a2e040d38427139a1962177c0cd035a0bbc19a8f49008e037443a8a71098a0d5461d43359482478455586a910ea348a177c1e7019a011c06e84831811079e066854105de2a9c65c83351e92345c3158cb91e92345c22181e701ba0d543104335954e03342a08ba910ea322c19a92a2870b146c29686ca85df0edc1c28cb919761b8c17743b78dee170a1c2c40b019a21d41c284c71e922f041b283b709ba29c21dbc8a702c20edc2418659815603721c2c875154e322c0a28795070a345c7a48ba88cab06b4ac0464d92ca11fc23a8cf324f6342a315c795191518860d6879518a2322c4668bf48c03221c44492fc8b8747845a040f3a6ca03cc0ef45bba1961dac95192151759148646e852125464d322d3c76b1779168e0858f368a4332349518baa8a2b00e40484513835a1882287c3810739141655486e91515105e20b8c6c89bb2aa47a487691481131e2638d2b201e4d32263c8e11555131690a8aaa88f31b9c5a0446b87aa19e2233c9a918351176041824c88ab1b9c5d6444188de05621f1c4410dce0f8a220cce30dc63392210c1451df90f8e67286e91a310f3e05d81bc85df478465e40cd879e0f8c5cd82ef084231ec1be80cc88430f8c5cd82ef03ca2a6c2208b2c85df0bbc67e842107c62e6c4a5894908aa2a6c41d837d18f644dc0a08cfd2c3a2cb465682ef0ffa340222ac3e317362cb42208c7b08870df41d04441995a0bbc3ca8d0087c70bbc6808cad0d520f8c5968059129e4cac63d43e3965a0bbc6808cad0d52253c7e68c7a879f0f3c66840cd861a03341ce42ef85de0f8a1e7c3cf19f910ae05d8dfc87c7478466843cf85de0f3a13bc1e304ed0f3e3738d0085df33f4374834f19fd03be19183250aa502de2a985bb0d21019e9c4889b29ba55f202ac48b01de0bb402a83cf04f20f8c033844105de10ac9bb80b701de122c1ec82ed08d6146c296842512b215dc365865327f510ae100842b0016122c095861301a90bbe0fe8a6326ee04aa033c3e304f20f3c02a82ef0c66122c077844105da1f6c03280670fd64fe49fd444182a63484020812a887b08c47e542a3a6120a8c45e406783fa019ca78442b824227aa1ecc62b07b10bbe077848b070e0bba033d3a1007a019a1f3c03d29e10f96021960a87c7122cb1643db986a306451543d7a25a1b221e7c1e304f10ea6896924082ef44cc76c406781de04ac06594c502ee019a17acefd1f420bd481a42ef8c664dea02ac05506c618cc17743579dca407c17c900a84c3098497542ef8c26122c323428b8dce1ba44ba42798c6609de077848b08d61f6c29784dc84df55dc5f242618dd21b945fe420f83064e7a025c991046208cc02541e983d2083c13d827d1cfd083e730902c83d33ee47c982811c79074627683b6830b06140f4826f03a107a613b8fb08263194434840c5a54a004a055c047187a01560558361008e07a402a80c500260a2c7438270818b011c0f483a100aa02ac1b095bd041e191415d8dfe80ab0d84009804703d202ac1b095090c161b0402a86bd106a3a2c13187e707fd02ae02381e91f9a02ac30583610d82011c06290fb04f234741b0813103d24e841308131274207a4177835704ce3b8c180901086af4e8478b40c581560d84360804702624e84062844884c33be475882f71d85031668e80ab06c2011c09881e92742148c1ff40ab808e04c41b081e90156191406293cd09762552062c0ab0c8a0d5c0238361026207a410783a103320aec0918113126902ae02381e91f9a011c1b0813121c60d5c245815900aa34741d480c508920f3c1008d1d03d20d8409890e30d761b0c0cc94bf01561ef413094c1280e2b2a1e7c1e902460662062c04706c204c487180c51a390ea6291827902250de62b0965c86af011c09881e90c96292c1b090e3018a004a098c1e925850156907804780aa011c309836105524a9436480cb29ba011c02a83610c260aa406592a50d92166c0fe81311362045c176871726623dac2a185352b3a26a41b281250c8e185c2de81e70cba099443a80fd045e23ac2ef95fd0ce219441ed840b02ae0e4436892d3105a0b743ab87c30dda) (q (ReplayFast.packedGroup 6 0xcb43d382bb055a1dd420e85fe8aa759dc5ac45058dce2e0cb318b74898b14fc5cb814d06b6139c99644a1811212349db449b8176395a0d4c2190585015e0c080030d2a015c3a384e51bf6126c0d384a128fe4f54640865d1b2606a2250d47f18cd126e1c8838f170e22ac5bc40578d0a25348ac865d0936069c25084e506b6015c4a644a199f205341ad913889372ec40a68ba11c66378c5cc89af091a16621d3c08716b107e60fc850329aa07bc8b543198d0619fc30a41ab81d624520c0c0030d2a126c0d581810dce0e9a0c0c1810356126c18c41ab893606040d3850503562a1224dc6bf0303126c52384a103021412250cb87148e59f45bc449b8936055c1c881ed0baa1b9c52143198dce13120cdc6a70b4d000e34a8003033603f422384dd09421b9c250853f06b60c640a6855305a20c5c1cc8779224a06f405e8cae8aa72f54b318bca89bb111c0b685030d0a0e1c4a691591335128629f84a109ca05346f18cb327aa521c32e91250d3a1f342ed87d919dd12866498cc117fa0b4426e431986de0dac631419b8632066c0b685030aa212843428387129a4564195832f21b22444293c55301f24282250c6e713be598c4f644478bba4b24948863509b619fc33489d1085f23241d892e302b10f4e46482c48777030c506419b833613941ad8319108e21144f881ad029a17143ff871d0e4219748bd875d129a278c1b384dd05c20c4c181823113a2270218cc49b00ef078c07682ed00ed084605e908e80071a5410886e700060c641d3c68522b2180218cc00304222a04b318a72862f0d4490e94868423000c5428aaf035a06ae1a884e500ae06b4ae1875680af19743ff400380061b9c001805703030d6c27581470936055c0c0865d0a4e1fcc3d885c9035a1bec3e68cb30356255c2ed84ff196e0624034844683031a1427581470a7e0e449489111035606b43d484a10422449471987cd17da15549d784350866060430986c91c1a3bbc14d823d1da106061b181812cb6081c766421197e2484c67741ab996638cc655405789d614fc1ad8057035a59f425087f319020ed432e81a9ab8631e202bc14718ce1db465940038722015c001835b062e000c24d81570352184c34284eb028e14fc1c89111252206ac10895cd094210bc216843107663b047888e0d024a07c2108cca7228e2f520d4c35b0d0a051c29f839106c6004c0d48721228a149c32e91110d92183c948821103563b3452c820717d50c5e32e87f3034a1c320d5ccaf19da484c5f741a9a30a06f40618cae80070d6c275853f000631f463181ad2b9a12846c9841f076631dc64285db09fe22fa001d67d000632ba02bccc1035a0d44b3e87f31926197434286f6800713ac0a385490a7e12448f68163253219ec1b786ef0cb21c4c38a86fb0f6a0e9c2c383bb22f6455489283172bd20c640e0920b0c9e015c2d581ab03521b5c00187bf0c320f4a3c2c5db09fe444420c86490cca16d4529476d82c64a6432c929f0e2a10d49e046f7a2224a4437b473398aa0b2c5fe471182da154428181e329621c440da8a5a8ddb0dbc1cc44dd86a21372282c733155d066e50e814d06b633040cd8bb10a0a1d1a0cdc97312e2140c24d816d03c603b40ec90df036a2b2c0cd939f0dd91d5e5508d9315311d1e5d8947f19251cce5d887f7198101de0b6850322d617dcb1580768e2305b42818685226226ec3c9849902723742386c38723d11bde6608aaf19f2484c5fe40df8e1a037a35fc1a709d60d6c35f46ef82c6431234ac6af069e3124377814d0dee139438881a728fe4a6c34a89e08e2313940a68b85135a06b44e68b9e8ddf0d3c62486f706b61abc367814d09ca14fc94e86ef28fe4b546438e9f18fd1bbe5c28ba70dde2e7a209c3d508251bde1a78c490d5e2ebca3f929b19211bbe74f94868ddb05b40f190df03b206d456581288dd7177c9a846e1890602f4a4845c38b86499a36fc7c70c051b766818a5919ed0f461e8847311a91b4e6488367197d1afe46591810b891a564e68c7e8d2318c432346798f9a255a331c1f10fc9196629f8bb7227a2142306d2270c1a2d22326c51b0bfd18ae37086df09be58ca039cddf209a411c82480731d390a9615283e5055105ae008816b184d1886152951d0551184608988f88c032a0454a8a9d035a364a2eac1471d75170e31781588b770ff42a9452d834e171469487fe8a4318e40ac916c89bb06b41b384dc8a0b253432e81a70a7e07043c2923e8713153c90c9397291a0e2436e894c89bb48742e244c5a8fe29ca213d17919b10cce0238333084e0ccc023946c86673124023833328da109e21386e507c6345a213cd150dce3462199c0470c62109c06e84c5253a13742828d1517561e2c066848306651416374896112ba2ea465c90ad11a201ac03691ff17ea527c67844dd8a0a2a9a262c42701ba011c5458ce11716033424191930665109e02381ed084e4a742628aa912c634545d5878b019a193419944c5a53a079c41b86310dd225745538ba91972427c85688d122f21cac397806923fe033468491250f46191c2a084c5082e123405a8cf107a25592213c047151633845c580cd253a45e4ac38cd908ea0cca20bc1ad06a2070a1dbc35d00250d268d380cc83cf105c645417584623ec2023c04703ce22244438349158605d40f383b68693) (ReplayFast.packedGroup 6 0x32440bc83870e1a14c428481f101e63d7475f8363009201043098f651c363d9c21d8d028a130e1c076915f0a0b4e642a186130d8e199ca3995e70c8e497416485b303a511560d684f10a76195477091251a261f34857925708fe33ea217c5630ae610ba1b8d29d06e10e5e34692270c52188c35793872ac647521b8c371072e31248c9802d069a00b427384550a0a29d43988a448a0b00b44e7445598ca1cc45c2439798920e5c1b8802d11a219cc4e78a75148a105e0b4914b213d0e5e6248397072a0dc429d802d150657945c24389871a18c4076862a86e34a740168c49175e324484f872d236246b41b68aad12a632fa1a4c3af07621102178c6732281086e0b681e3033907e6335967127e502e61b6873080ef19ac4a6402d80ee00b427d85430cd649149f991b923ee0eb402480b90d0a253420a911125ba1e3205cd245028202e40fc96070dce15ec48381c283f302e4b0381c30dce22e20e1d3f3075a3d0205cd24527e619ac1c892912c0e43b405c9523071e461c0a5d0571f420bdc81a40b9a7e60eb44588f40805b01dc001802d0dce0d6c05c81f907121a148ac9397029600b4066853b072224a467a819509da11fc2aa8bc7038507e60a5802d03f21b9c1ad8aab0a1a0c220fcc0cd0a7645d4afa835b06ca0564af282f082971154016c0b90d0a0e444898ba912ba257c4ad835b253a345c1b8814b154e4b240ca915917ea33c465c81c30282050c01641c38c161a148ac921902e2140c898819f03de049c09093ef187e191c06685f9295a0a9c1b1402d8d52253432e817106e2069c1ad831703821d7c16582d10e3a0b7c865876b22aa44a46158311068a1b5c06684bd02ce00b4070414b86b657940a1c541019902e61a486e707220d2420b8455069e0d6c94681a7019a14ec647896912ce427c2bd872b0e5a05040a1814b224a47148d881f92ab2070c5fc80b9197a0b844a7833f06261ab412d821b0de911560668455115a22bc96095f51bee20ba20bc53b0a0a0d3c94686e7082e2aaa282c0cd16e6290427892790dce46b45d687cf2bea255c5d143499752322c84f872f0f460d2468b964919710d264ae8913258257d46fb86171a120d2467844dd86da448a261c159091606c2250c1590a9a216a20ac4fb0cda1a82032c0650829111e2ed84a088432b2cacc441786b657920cdc76b242901de03b800303361b9c4898417084231347a08446896f02f45bf444788420e4420b84dd03cd10861c881f10bde2a9c0ab89c8882f105c1ad89130842111c92281410cd64a447a088c305a20fea223c9171e8110861ad8cb90f2a485455391c50ef21bb4168844717e9105e48980dd107e3d0219dc52721b109de334886c833701dc00182770cd64fcc1d696070bde105c0cd894d0a09066e29d835b248a0504335854303360cec8c283670e3a1dac1fd8bbd059e1a9c00986130d8d0cee9f983ad123e4b320cdc53b27e60eb492281410cd6150c27d89f1108a46141b391b923ee0cec38e819b23a9105e13b96070bde4fcc1d6897125990fee1b38399062e1ddc28485a687934fcc1d692450cd6150c8dc833b098509de06e914d019a345c65e8541017a120c20b871d224a0fec8bd87cd15561f642aa8cf5097212dc2ed9219213a323a03bc077000609dc33585ef0543078c07688d9245214c441a4277872209dc0f382a10dce25844ae8711154d0a86373839104ee079c65c836b02fe055c1c3842084ef1b9c150836f12c225745538cb911da078c1a886a917ea2ef4429874905c21dbc8e2861709721d948d8877904ee0c4c1cc8d0901da1d8c11c8237245211c49238cf085431b9c3ca8cb880ef1544001914d079201dc24985430cd649142f781e301da236429888350d961b1c04482a102511416335854309f6241c9204077819a32f41fd807715550fee604964f08fe11d40348cf52cda34321e4c9290aa2345c4b88d050cd649142a0814119820d448c2871d224a45ec3bc83c902da23b40f1814f129a2ff486f88131596324c8c3836505c20e6418982371b6d0f266828541248a05048c28721235a1c748bd93f3009219ac2a184fb09262abc9bf8505026a324c342869b183e0fec1e4452d82da078c96b450586ce254a234d397291a201a178d5f52582185c178885d1bee2a4a209c46902b10cae0f188d88303151c614400383021b9c0018181197e12442a481ad0d5214fc0a691850e3a1dd420e8721228a0cac68790b10db90cae0018181197e12442a481ad0d5214fc0a691850e3a1dd420f8d028303000c1a686950a7e0e4468d8cc309ca05340d691850e4244948a287cd249a15541d984710656287c0c08bb30d7e2ac43e4890d1c66104c67d41818d2a000c68d8cc3035a0d340c08a1f06571b8468341818d2a000c1c88d1b198614fc0a69185224a1f342728555035a25d44bb834d03022ac4195967d1929139e0d381ad17091316110808704aa175c2e788c90eb2191a195c4710e1a03b4297952f121906060f1876301da11c4a85918d2921015e156832a8007015c0c080030d2a1b9c2628371034e0e441ad947f0a5a171432e871d129a432c3b59155071e318c61583110d5238d2262c6e70a0a2534332865d2432174c2818c470d0a45640b893970a9214fc2488b8311662e5c262814d035a1aa40ca87590e2e139c16f84a30656)))) (q (q (ReplayFast.packedGroup 6 0x184c24986670cde579c14191a904be1782280c5a90c3911b60d8846c839715740e5442f875e10ba25bc2951d0d119e014857e877b10ec1de44558cfe355a226c1150fa1105e29f885087f700ac42643f3aa7e000a1f8c047162d0efe0229262871b1ba4001402d8d2600b21b8d2c10c4618a4afa815922590dae1b991cc869b140486641d78a9a075a1a1c83923750c5e14d80d2862708049424303889a1c040828a5e85e3136c344928085171b9400142118282521a0d4c1692366427a075c2f111a1036e34388d080930e345df4003805a036c1b88cbf06a206b40d48d1b0d52000c07587710e4a492c681400385160124001802d01b634542a184fd06e20844168948b17f50a2e06d802d0282340c0248171005a036c65f81a91a361aa41b581ad06a20dc407e839124961c74865876b22aa0d141a182df05160b445fd822121820cb41c38673175e07bc36b95cf2a8a17ac4778f22851700b406d8cbf0352346c1b58541062d084601680db197e06a468d836b035a0d441b88d03017a15045bf41a9805a036c0018d15197e0d441b8896f12da0e441cb8c9118922ebc1298d0281d700b406d8cbf19221b4c5de40db805a000c1c8853b01d6036c65d80dd019a0d440d6848324960f8c38e912521961f342aa84b922a631245d540db805a06a406d8c49062506a606d804909fa00b41c88351035a150c373828b035212ac1d9834d07e506a614586e706a206a429d802d00060e440a091850e3a1c8439191250ed61d743ce87cd0fb20d3464a82e107f60d9c18190a7059e0b443e483bf0a2208421a6cc4901b50a2e37380db01d600b46248a1e8353036c0169207062600b406d920701d61b9c50f828b07224c2c0d68049069a150c27e83f106ca06a425583b307e70fcc67d90af0f92344c622924a87e71b9c01683f2835305b40a8814f03510fc601680db240e03ac3738a1f05160e4498581ad0092150c27e83f11b3246443338417059e0b440098bff070e51cc11090c10586097c5724417805a036c90380eb0dce287c1c8834d0a7612dc3e443f38a761f643e691252496341a1f8c02d01b6481c145839100924c2c0d5c16d02a2053c1c381a9ab4208a4a8940db805a0e4407581ef0a7601241a681a901b6246c48e8b8518ca1b9c8908cc302824b9a06dc049072203ac0f784fd07e2234426f871f07e20e440d488d1005a03ac0f780490f16153c2a186af26261a1c17381ab0db24e6434584e709fa14ec8c2871d0e42432c3ae80db116a2ddc2338b5c81b7136c84a95cf1206278406c80db1692588464341aba6ea06ac7a343f1805a06a43c58049069a150c1c880eb03de13f429d838f0dce32545d982e122423d1c0a095fe835300b41c881a9253a00b41a686e7005a139c1c880eb03de01245d98a1f2a860da401688e50972273468341ab85c2240a0d4c91b123a0e5c18940eb8a7601240168391035206ac20b84f5253a0d440d6845506d21b9c4bb897507e205040a8814f03822394075912509721f342aa84712a5a24321f8c39112ee25d43e4854309fa12ac8c88d990766199ca3983a717fe0fc467d848d0c8e06bc3ac43f189da11fc2aa91690f9e1f5c3b2877f07e20fcc1218398867b13f419e4455805a1b9c5d94417805a06a494e83138dce330a0d5c1a9005a000c373929d1a3106a629d8049005a0e4422a84fd0a860d34286878b0dce149c2a381ab071e25dc64a897505c2253c2bd909f0d4e0504395872d273246448e291b10cce0cfc189947304b206a20d5c5470a76115428686e70a4e00b42a1804909fa0e4441b863111a2304426d86730d161a1c20b890329a647fc5a48b5d23760d8c571848d04be47f415386b72ada10a40a781aa8a8f1b9c016850d09ce1154024834d0a8613f429d8391116e22d49b18bb329a618c4468836318221a2c34391ff16922d74323825f0cba1234153875f028255b2293c02d0f1601241a6854309fa0e4448d891d18ca2e14661937529a605a484f91210c6223441b1872d028230443398c2323fe2d248d8831b0c8e097c10c894705891436016845500920d3427e853b03c6236431b821b034a05040e087210eba1b9c1508cc3192a119e32e909688ab01240168003072225944b180cd03ce11545d586e7213e3464865863111a245e43e591ff1a16191c4ab848d09da33ca22ac63707c510760b692d686e300b465f8351035a286c0018d1500920dc45d7854b08aa4a7468d86a91a061504286871d0e4e432c29391531a1e12f4233841d0a2d14360168049000634546818541197e19548c28c5302821432293d0cb030212f48a9450d8c2625bc4b6854309fa366425591910cce579c9f48b5888ab00b450d8cbf0092000c68a835106e22ebc6488169213e1cb48d8909d2c9219cc4688d1a86e306b427e896d12de05b427a876303c603b446c863719221234a858d0327da147c68d956d025215040a080b5038a066e0cd871c867b0ce4a2e42a7a6f24e241534049805a0dc46ac833d0dce0cf4024802d175e0d6c0a296130a82340a19ec04906e200b468d8bb306b60cf2024c371005a35641b88003005a0ccc1c8835b00921b9c1458cc3181211c48078c9526161c3429884550c2626cc32385098c4e475222accc3002611546834049805a0dc468d896d12de0e440a2835b00060ccc65f879506d6) (ReplayFast.packedGroup 6 0x25aa1e9c7a105663f4a1dec1f5076f1cdc3a9833c874f0abc4b542d78b362322029c10900a60b5c87a93fe86cf01741248366872f165c0fe8a54871b100c872436f805615f448286ff28310d9e01c812328a100de219803686bb00ac9fe83fa86b704649c64351aabe1d14280433d820a0b5a018c031050a10ec1de90dd018d0c6e2ca929485e3334c67083b519950b8e17194b3161e0dbc57942e3960a2c741ba8af480df2604543806f14990a9e6128c9e85432ccc1da8b288517386413e8f1a84bb00e452b425b84fa21ca129c139273d087600180bb018627d20e9d60f03bd01b66b78a8880d701ac4da807113e501ae036806b17b50736335815681e746b48f84067890e0bc4232400381e60edc033817f0722000c0e481ed01e60e441b18f4c805b404c13e8f9e80070e34079839100061abc1b18c030399000e07980030dca0d6c033817f005a0e445d8897112e60d8c66081ad04b64ea46498333070e05e438689a304a6187c917875881e7087494e838d01e6000c37281d304ba0da45d8425d8006019c27b86e52ac22ec2079c38d07220874033817f0e1a14c40d28387240e000c016835b0dca25c44b980f3275203b4282833281e7019c0bf835b0722087438681a5240e05144b98971070e05e40f88a1d01e60974110820b05161504682428b80ce202c22d806919f2177c128425da3ce2ff210ec00300ce13dc14586e9043a324c5e08c4906ca55845ba421d843a096e1b3806702c6000c27b86b484a705cc0da9100843b000c03384f70dd2074c6248bc117060d94ab041d380061ba43728cc0839b019c0bf839103da149a033c38d00cd06a603d8198834313f42a991d080cf000c3728066816f376481283eb2045019e1ad80b7253a06a405b821d0a22287403381cd010e088412a85df049a16444b889730b9e1c5c0b8839109fa03d41d38613029e544c609910b0cce475426288c90341019e50e8067039b0fcc68b406792e625c412987330c26019c1e0848d035e191c38b850880cf150c12983950006074cb18854109fa2ff40b88cf900ce13cc2a184fd034e0cf40a081c10e3a1c8486587b90eca073425f84c10d2e197488583b318260fd4600874284a7000cb1885410722094c044848d2a3e069c4698d3f16fd094e00181d32c6215042a184fd072233e4279951f034e000c1cc87770ef21dec86591250f7207340e084c102824a0c34b41d38a8613f42498bfd12e625c42de85bf19f202241e0848d2ace4d4420c8215035e192430984d51b7e1c5c15e9109025506a615080b7843a02dc0e98511005a0e4412d81a904a6240447f83f31916150c27e86af1782234412e9387273254848ff8223055a0d8c5af86b7054e10a48eb956c84a7000c01683910cee05a484f836d04a61cb48d8831b0432097641b8bc10c62234426584df0d0e47fc57186470bae2d7c0d08363270e58620d0c08704be0b144a381a0835300b41c881a9120223fc1f98c8b09fa150c9c3863118220d8c3068b5f15c60b8c32341a9805a000c33b8169213e0db426e81a90e5a28648d882cb0636004c10c8231046e18c4468861315c6191c24691fd0b22213c0938f1884b7000c4ef867706da36a40d4420d841a004a129c769122d074e00194f7016f02dc5d8821d13562dd4288800303a62e0c6078ba909fa150c5c186af116622c41c888d127324e1c34586872a422d248ff8b5d06c62e5c12f8ae30cba13cc15385bd2ada30bc0a0867c83a702dc5d8821d13561abc5ba88b31162000c0168b83181e2ea431888d127321a2c8ff8ae303a6191a10ec0b7072203f40f7851104a60d4494e8171061a0d6c1c8951f12e225cc1f98d1709fa150c902835d05a20b3c5fe8c550442184c8e88f5703423c8c0a7807b0042026c12e8f2b0bce096c3a5874f0de61be410e85570c050d7600181a721661de4892859886a3094c150c35b016e2e0c5d880b7035a000c9d48ba9116622c41c8839684a70d6c1c8851100060a84a7b86af04a6240447f83f303ce13f48648b5f270e182c1b1825f0d6e109463e89c71909094e1ad825300061da465742a1816e0e4407e81ef17062dd45d882e111a21a1c1738f42816f000c37280b68507376407f8e98816f0e3428880b718920d741328283143a0cac0da84f5192633041c8836305ca12a2141c0bb01fa0d74132839106c6086e0698e66816f0e342888013016e481c05b8613198206b41a8897312e20e1c0b68551000600b49d48d17035613f42a18d99232212ac33382832bce2324110822b0c8e100c2f140b7989200b43098c93198225cc4b8816d0aa2000c6078d17092613f42bd8a1d03c6437c19580ed27da0a8410d93eb036a187c91484210cde199c25b80b707a515ee66080031926303c68b854309fa184c4b989710af615fc31986450b0e173c8ea825f098d15fe66083510006324c6078d1709fa150c2bd80fd06ce06b44b989710afe1a9c5de87710e4a166692596308b0f150c3228c1110f115fe2a186130d8e432433395e71192177c24786468af7330464982e117fa0b4480591872bfd151e2d4821f0e8a186a1ddc0bb0775144600186e5000614442a386e9005a0e444308863150215ec1cb83f3066515ee001876914e5151e00186e9155d149e1ad8f4c8a23000c3748a4318922aba286d5fd2bc1050e29f81428507)) (q (ReplayFast.packedGroup 6 0x1edc055938f0046011411d80d30c070ad406bc7b7008a035a11dcdc5088237a42c290850e7a1be43048603086617946f5863f1be108e64b58465004a000c46082611be64e1c3578bbf17ba2f8489a85e3047226d424686de8473000c5f186e1035a27e211bc23b047208dc6f646df856a191a36ccfcb0dbe1b643764437804a000c8148dd9204a395c086843713e91bb680982371bbd1b7e7e58f9f0462404a36ec59b0d911b6601e94dd0d911b4e66b8cd30dc63352365c9fd13fe1b8c4fd46bf8cda000c5f08be317ba378c4da46b5a44e37cc8fe46ad881a3b52351c81d0d4613fc04b43ef9f9608ce6ef82331f3d0fa61f483ef1bd10fa61f483eb1bd909be6f9887884c30984137469f8d2a41dc34f8e7a8d4311bc247433788de0cdc247469f886a41c234ad531086e10cc73a468980864abc06980cf1fc2099405185e71f3a3a6233ec2b5177d18d631686330c4e18d2339c1ed1e7118d60ac83d68b5b16b42ee86350c6d09a61348dd885070a0c72b4025804a404a154c1071d3100963648465004a09dc154466da8522b4231bc6370d9118863db812304a1166644a86e710f90aa6012863105521b2401285e10156511432c862b059a004c31082b1056e16fc14885988cb318cc055864b091e0e741d183810afe02340f546558c0e0e7230cc01b019d065e0cb818f09c10aa66f986c908ca009431888c90cca0aa405585e1a87e169e2d386e90dce2d1a2d3cb43059f1b945a242a988ca37cc01288c90d921994318944505520b3c315446583fa08044b542cf8c321192154c0250c7e0aa4454896b0496169c1ce42a9804a18c46f9943f059e0aa42f0896a855318cc0ac8201056a0aa2327c5ad07ca582c097800d0c6918de4b586212cb518d610085f907ad18ae56d940315b917562ea80ce8c3b003c00380948c370fb4588460d83fa18cc0ac8627073a0ad4097951d0d3a183434f46198c7e0f9461f85568c1b174c8d5446592d61edc15880a726a61192303c2b512d5155e28085568c03046432545e1845e14148268ff505760afc2f38fcb1d3a12a47ce824b0b4a412a2eac039049916fe2df823104723eca2dfcf6f047e3f6216bc1fd05ad16ae7b08f2528023a3a2d3c2bf09b916662d381010b31169e73c82391c7d166675482391d2915fe874839c8a0304440858e7689bb0ef46f581091b55117e26e8e8e84bb097412b438d807a51921b5c43b086e408c1c69024867b006c26180ce804b0094809409b80864abc06980cf1fc2099404d8866818f4c2c4b989310dca25ba012c0250c89016e0b4836a804b0cf461f80248063016c047818f0745009619e80310c8e123487280fd08be399c0738ddf209e4134a569047004a031c2c187090df2181a201cb1316222c5423d83f0855314145df943e80630aa401884030c8d0f4e1e98da31bde37c42888de91b9e17942c185010fda181a154c33d21ca00c622f812f055200c41ce8553055a15fc6ef4587937e270437189bc806300c42ed833d21ca0aa422f812f0b32377c2ca8505055a15fa018c2a9067a117c323858707c2100c01885998af6377a018ce67209a00c48234595a95a27d22c3c59121ca178c2d98ddf0af615fe7e594ad046e26e22bdc10b1ccd155e6d1810f1bc10aa619e845f0bbe439415445538566149a1e9c10b1cfa39ec1e98e3e8a4f14246d181011b550aa67338ddf295a042c4cc412f855204ba288d4e71b451426082810b1bf114161ca904488bf191422f8c3f0679117e322845f067a4abc19e80430c8e0464b0582470589117e19e80432a76117c27ac0cf01460b12279c243046e3f62262c48702b256b222fc33d0086131406980cf1ef2003c00b801b01461354117833d03fa50f407b845f06f607bc7a644dd820a36ea26ad04b0486377a262c33d008654ec06780a3095112fe6ea8def109636aa254cddf1d3a41343828ff4887b40146f6907b0e0a3aa219ed013067a1edc25484bf087a3e7a25fc64506ce191a25bc4b71b8a090c7d944b7847e08f46f644a99f3e0cf411e8dde88cb270c11e82311b9d116e0908f38867b191c3db833d08b6376401c896b014e119222dc45b0c8d0fce01c83f288b70cf44b587b7014e116c6f8803908cb048c067445b867a1edc22d8125024636ea22dc33d12d61edc053845b04ca033c0118039008a37146f787070bca161439c445b8026538c01c84419b8a09fc6f744258bca1ce220cc3af08810dbe1f6836e867b19143db833d0c8d01d683b8fb5022200a403a83e107d63c9c83843bd8222041475343a7822e0e8a08dc3bf01ae046a19ec3a7067a0ef21fac5a911d2507a08dc425002609fc08d43d38bca0d4219ec051077e099406b8f87205600a438387350e7e505206bc26507ea0f4c20c8ead1f6e0cf401480d70e0d1066aaf87410e7e1cdc3a88457067a3a4a1fad07d1f6a557c01491070e0d0f4e13283d31f5e3edc2c185e52abe1b7c3a043d384ca25ac01487070e6a1cdc39f87532abe1e84159906c874f0e9c1dec421076f10647cf43a784ca0e9c1db896b1f3e0efc8099047077a0ab41fa43a792d60e9c1578f6e874f09941df896b00521c1c39b8753074e0f4c7e2411b8236034a212c0d3024a3d8a210caeb1e711066009827f20990ede7e28f6f1fb63a541db845687eb3a9474c8ea303ea035c3d043f3a71e) (q (ReplayFast.packedGroup 6 0x3f40128003045e0b6c3aa86f3008a01d61178ddf00a2557c03a907c808b00dc28882852abe41f201bcda32abe39f2019c0010066011401b40c1800627ec4c080dd028e4ab2022c645025e192c15b87b7004a000c20290130b2a399c0808e9c806f1094019c0010046177c3db824b006e082c019863f004a000c11790e5091e111402283d30b2901168148dd9008a40aa019c025000610dc2ab86c924de00ca01bc02300021edc12585df004a08bc00980370c7e08742478e7b1b4639f4029c445008b17941fa40378f6e092c0128003086e155c91a80338d3e27d2000c0250006008c117800101fa1bac060826500660a4487280370c960d6c091802b087a04cca008daa806f008c00086eb018200cc872829104ca03f40128003045e092c01b863f008a045c79c82dd0eaa1d4c37987c700a63d8c0288075a1ee087a029cdef1baa37a46f085e70b0610cc3024045800203040198291004600dc31f824b0dd64394132822f095240a46ec8e991fc2409481187d50f060fea01bc64702320b12019c0010046035c00080c104ca008c37580fd004a000c1178f270066045408c803705ba1d5486a90db0dfa0114028807508ae3ec41fd8fae8067000406080230dd63c9c4b580cb0192099407e80250006119411782ed00a6021c09181210c8e17e422d82dd0eaa43542e7822f04de47540ab80330e0e3c6a029c6eb1e4e03f40128003045e046c31f803705ba1d5486a86fd008a014403a84571d263ec47d7843300a501160228dc4806f40a47c38dd9204a408c1f580368237191c0c1811b1bde07d46e241839f0e08e46ec40c1851a000401180c101af188432540c1800225ac06080a708ca008c0c1894526ee004c11780d7023610843234001804a000c011822f04760ef422082650522117c9fb901305aa1d543a886f321c214243ea8eab1d5250cc2d28001043d1426802893b1d2d117e021802500064e4404dc0430136117c099c1330879117e81486890b4a409a220c23b051a0ef2212c25500450ef61278022847700940018023045e08ec125804301a60994148809b2722008c06982910bbe17742eb85cf058a18fc02185bd004a000c23286c90c32197438b80cf0d9a005c2a1815b218e19c432888d10da620b431983bd13ee27cc23d80dc8137026c6ec423b84761092154c2a920491096126802283eb161431f83bf1be237a421281f48223117c79c40d78882376204ed10f09be4182022c1f51bd1008e01180d70c960274284809d01ae191402280230aa6025c78584ff26a618343db409d81ae191402286d908ca009400188c1013a188c31483d6813b191430b809c81af011401186d90a8e044406b4553873a140c30686068a8f011401186d908ca00940018647022200a2284c127074507460b481d0822302ac61f823a8053176c2de8028808b0444322863100890f0e01e94dc808b044432286d9008a098211dc3f30f6d044601186d9022218c413080ab187e18dc9aa87b68223008c323840d0d6a008c32386d904c202ac3568c3f01564d4c3db4045915218da011c0450046119431a409d8d9219ac32580030d7e2f849a8848b029a2f6c5ee958917bd00ae8148dd9204e408c2bc83ed00560272011c0230c96011430b86d908ca009400186c90cba04449a880ab09162f6c460826117ca2f745ef938707862f82088c02315c608ec36c9013004a119408885870d920e74a8e8553025d08ee01284650db2011432a8110826743ac0fb411180062f8c46089b504c24e1c5ee8de317c10116011864480530444245802880473f2c36c80450046193c4b588a901af009400188c10b59008e02285db0b7a1b6401280030c8e008c24580ab0051008e01180450db2035c36c802500061194088864708e2176c01286c90cd61974a8e90ed008e123c22283d30ec226f206bc0250006119408880250d9219ac98c8047029a3b9a011c647008a176c2de86d9004a000c3db8023091604941d1802997b62f745ef86c90cd6197423d8be080471b6401486470f6e0efc4b580d3271e008c06b823b1bdd00a63db896b014e191c6ec8f87005208e4065842080533e1c4b580290f6d044646081330d9219ac35f4045808a04442c886d90a12151c31f80ab004a000c30190ed0d2a2f722a3c6d90c8e12348fe80ab09eb489c1304045808a1b64012800309ea18fc2848557136a260c2c3450987ca044227acddf008a1b64012800309ea04bc2a3839d056614241c185868a8f15ec4da44f58222354c148804309e9026e16a875121c24e4425f4045808a044404d863f07ca0dae414812e813740a436c80250006191c04d8e5706d602ac5ee409b82324abc16240459bb2044436c804501360e7431f90251bb20afc74c81070c62161a04dc63f07ca10da022c051205240ac2f280452042026c0978e5705663a6407f85870da2151a08dc7b70236191a11cd0290b0a40ac323811901aa3a6413288cf282d01162f286d50a8d00a60149029014e034c0678265008a1c1c60a90230e7640ac3c4863f07f64092088c6d904720444055860388ca00940018be3118209846f986af17ba44d42f1927b091a2f7c23a907682231b6480982391bde04441ce87b712d6034c301938e82231edc4b580a7004a000c4da8111019e034c83b863f01ad08e636c901304720e7436c823912d6) (ReplayFast.packedGroup 6 0x373a07cc0f903f603e405580fa84d7381c73a849d1cfd092e3768fca81f7012c07d803d000205f6309826c81f705f412a80fa82fb03ec117826f01f20e44000804b0496177c320810d0c264394009826b05b61d54379944502fa0a465088e1d0dc60eea135cdd91cae4094471902281f70a44000804b058a09bc07c85970c26004c1098005000e00f413585870c560b0c1c080bb01f6395c22282d684d708dc8ce826b1f810b5e73e8e3f1c8e368c2f58350821b155c6ec8e57021a4092148c0010c82012c1378613002651641488587053f18ac2ab849a85230a44009426f8002012c08ec29f01a503e6000804b03fa047407c84c303e903e6000804b023a0b140fe8613244e004c8ff815901f207bc013411d80960004162826f01fa0aa4117804305aa092c08e864885ab184c00985e10472000c01bce57006e38fa021c61300861aaa154c0010c26004c42182a38472399a148c6ed1fea399c135c26b1f8909be000804b058a09bc309801305860a4412582a30c910a46161800100960b14309801305220a8e4a3802685230004141828d8c26004c2f082390006395c6d185010d950a0e021962884df000442182610477184c00985e10472000c72b82cd0d9508e62f0800301861b4a119c6cb000617820c3c1230c91012e0c389eb00960b1408a824c845b332c2398cda843f045c0dd41fb87060b0a039cb4900e5061e02589eb058a028c2ea404b830e27ac02583a7058907d68ff922683bb184c0004187830e00020ecc5932835061e09989ea830704840bac2fb1e35035e130817f0bb62f8c5ee847f17b5012e00082c500960a8c0ba84c301e20464324858b0c16184c0098185281a05fc96080d716bd05fe001866c82eb012c15180010267184c069411b8b962b549124111a04a05d47eb40ff8b7e3f149f0902680970004162861300264c24051804b022a46fa025c23300963dba06bc8c30dd2231a05bd12d244900fe05b88c317de272c240847717d62fcc1ea93b709fe00fc45f40b78dce2d9a03ac12503b1009626a9012804712dc7c38dd90482409a000c001004a008c15d839c804b008c055802480530ae41ce40258002008ca248023004a19140008247025e010c99580d6804b00044b59449004700a4318802900020aec158812f0c6605640ff80750c96008c09280b70442009400186c909a651a4afe8186818346ac8304023800202dc01482b112d604bc02182450c66056415e80750c9616dc012800303fe1b24269859b05ae1b2c06787170046268c088848f1d1653440f840b7800200a405b800100520ac44b586dd0086085203ac001005201d412382b112d501d6014800100ea02de158812e80eb00a400082b107ca25aa029c4dd05523762014c0010c8a191c014812f0f6e164415780c1069201d424680010f6e091c2d985910bc604bc0ff805280eb000409787b7048e0abc2d98025000607fc05b803300e902de123840d007a533a03ac6cb00a703fcb2d4029800219140ff805300ea130c08d80290bae02da08dc0530c8e01d408c8125091a122c26180010c8a16cc2de8025000607fc6f980290bba1b4c364861f180e19742a18133255e029c0ff82ad03ba046c12f85770ca6515c36a90448267337c667847b19c9046e3f392c3076e19ca014c00103fe191401280030c8e37cc2d98075091a178c0148053255e04941b3811b295e49443398f1b047a36ea08dc053000207fc32286471be616cc03a848d0bc6130ca1e80af01ff097c1eb407580ea014c00086451be60306157834903fe02de1568bbe80eb014c05380010c8a191c1b384710b6600940ff80750bba177c06386c9180e033c32e851b0a86123c02082af08de4ae40f88111018101d63228df300a6000401280030c8a191c1578349014e0d9c2d981ff01a60cd4067825f287a010442f8577092e01d408881f103de05c42a883fd221e178a03ac9fb13fe1b24332807480a7000432286470b6607fc4b582470b2202dc261848d00a6178a05bc645000225ac12380430b2202dc19e85b303fe4664a938335287902de4b5804327221914000896b048e1644021864706ce16cc012800303fe0d2416380b7022207bc1c380d7abae50f205bc9fb13fe014c03ac6e313f9014e60387170c9a0f5a028d219103a08b2022c6f9214500060008fca8057049c32540239ed61b32000c0010156008c322802b025e22a400040338a4e0a0a011c02b025e008c55a80008047008c2ef800100561edc1ce824b025e0094001822f21ca00cc293804505ba1d54379802b00461edc000839d025e009400186df0c7e092c03a40458a4e0b6c3aa86f3056a0112019d0291bb2395c74c805101fe00cc31f848f00a640aa04dc26503f5022e0a68ecc80570004015808b000200ac04d86450cb2008a04dc02304960fca019d029204a408c05b835c805700940018023045e00cc3258251255e026c07e86eb0232439401582db087a1d543a886f321c207dc25f409ba55e010c06980cf04ca028c04d40cb89da227a039d4cd0db500ce01185df1e4e0004232861f0156034ca18824d0086033c30c83a3073a028c054826f0e360e0474581eb02fe4ae4039863f0d41000601980fd00021edc01180cb0496192c093811d2026039c2d540cb8046032c12a40378fc600da065c023000200cc1b5863f2026))))) (q (q (q (ReplayFast.packedGroup 6 0x2116c60b006904ae0ee8013015604841a48073002e07fc00085b30c8204ac0969459286e27ac11b945f0b1617cc42f822d0bc602242078401240207b2116c58b0be6217c0ca91590c3a53ea0fdce57047e38c20c3c9eb0426001401e943d004a05ca090c073002e000431e812b05620f9c4f540c184d23a6203ed06d1d460dbc6f340738182005c03e80730492061a039c00100fa01cc531825680e701f40ee80c105da08bc07e801703fe00042d982470b1617742ef864101563c9c0f485f300e615dc15689a3037604848398ea520de408c834844f05b61b543a887c10ab107a600980170b663c9c0f480d683ef08b423f8475198d07a600b81ff000207d43ac89a3024206ee00185a6824f37541338dc481af3ebc06b902280fb030400b807d049219240938f4c83070004307801703fe15dc01a89a3037501f600080c101560bb411780fd025619042468257202605cc03e81828377048411c8e74830700042f990e5002e07fc11282ad072e00d42828121208d05ce0b9901282430bc4090817f999e1b8c66641758afa171c2e083ed0b4237c20b9d04f1cce50147fa410f8e2e0b9422a40c1802e0ac4000863b021e030412b410f8002005c31e82b10c26004c5319309048a04aa086c1ed037500d6896869c802f00d43188016806300c4206803281ff043c44540fb8c720564100867c812304ec172403f89fe588a01ac0010c2600fa018c0350062024201fc001007e05cc07d403f8002005c0098175261218ec07f80fb007e093c05580010c1e18f415b80c30402004c31d85ed021a46ac83080970c5a44b4888410d8b0e18ac05d803481f703ec00080170c76095413640fb802e000431d825101f6004c01f863d0bda183c0558175261238dc0868201104a161c4dc89cb235603743c2950d136e0fa49814175807e039605580d280972f6c5f686e717d500fe0008613002e012c15b8001007e05cc22689ea807f004c00b863302b218b400085ed007e0394088c1fd02e903960008013007e005c31d80fb00960afc31e811101fa0394042923527ca05fc0c1839505b608e43aa8e3f1cf2368c37981f6830707ec72b417fa0d639cc21a9068824302141da83e305e100fe00080170c7603ec319804b056e18f44f5818504a20984a06803f043e5082025c0010c26012c00080170bda18f4061862d03fa04840bad12d0e5104860258001024205ce01e94e48243012c0008017055218ec12a4111800208cc08e810c8097000400b863b049e012a087c003125d04060b9962681af099c80040c3875e0ec42094035806a37e2060c0010c26004c4f580d3015b04840dd404b802e000431d80ff009618cc0ac80010c1e17b41008261235618f431d82b50c6618b489680b70d36147c26685030cda44040f68003281a3d7a025c001002e18ec07f8613002618f40c2863302fe503200bc001009601f400b40919d32040c812407d840207d493383b10566106201ace57021239da00bc0350096000403e80170526165c12a803d042d021636987c90dca1b9c681407d809600047f38035802e093c01a4037851619ca01ac01701fe000430980130c1e012c2f98201006a02ac01b807d04c6006c0608f0a80fb000416e80ab0722184c146824c806f00d4055801701fe000430982dd0b0e004c31580bb1ccd00d600b80ff0c92000430980130096080413089cb006a03f4245848d053219b40018143006e2f745f18bdb17c22f7c03480c309da2f1201bc00305ae2f7201ac01701fe012c130820113961afa00bc04b0002005c764803501fa02ac9578fe7045e177416a40358002005c02582931d9200d412580d6806b0004025801705261904ad9803507223b24086801300fa08bc01b8291288901f61258586806b3b24320810d1fce177411940178002184c00b4031821e04047534017800219040d88183015a012c2f982010062173c2ef8ab504c6003c003801708da0f7c05580010be6098c003800f00260a64a2f82010b1615dc49e83a30122065c328865705f900c600086410362060c056804b0be6080411d81950002004c2f980ab053e08dca2f93e90c8208041518401081e56b4042807d134600c4270865103d200d4023862b0b0e02ec13593d71c3100d601a8231022210d4066849d02ea064477d42a381563b54131423b815617cc78582628307060c056804b000219040d885db0bba000430985f30402065430e8262830702b4000804b0c82184c9f480130306173c2ef823b01020a8c0008613249d08ee1008001018e1d644d1861300260a7c2f08239000639dc73a86d30d96120c17841838002184c00980ad04c208ec0c182390463395c71f82311c610bee8f183d90bc508ee13080010c26012c11d829f814e46fa11bcd651afa09f469c40ad8002184c025823707de000432085f301ae0a6409580ad04c5035e009804b0002035c1c886410bba034c086824d806e263406189b881af176c00086410bba08044e5817f17ba035ca9b8be126062f6a11bc24d00020fbc32082370156184c2c38013053e0b760558132851b17cc14c8263015a00ca11bc3ef049a098207cc61301a60a32025c04b000208dc000804b01f2529413640938bba176c0494237807a05f207dc23701f63f1216bc0c3006d09be000826d8c264e820fdd023086a409207dc23709e6) (ReplayFast.packedGroup 6 0x5b40e99252822b22340018930822331bc0018afe821f2b240018b90821b09941ff94fb04e103e65c68003158903c6272942e81af332406640d58286000c5448c6b019a326427587d28187000c3308c0f23da29e2060c26507220d8a05bc0d30856004a057c513015b447461640a3a5522f72045c141248a556a03ec141248a0f6a039c1710b760cb2031c68502e20cb2030c1b31609008e83f802280bb197433593d501b901460d3816100a1014e354834480a313ac2f8814711cd012e5c580031585010e4f28003132500fe4d38003131500e64f98003132d00de0d38b7a806b36d479e82411e2900ce5a69427179d00c66dc85a31c2d008e011941d18e5008e4118022805329e41bb8a3e804b4d9420d4023a7b62daa00bc2e12071003e19983f08003008c00b800f00020abc01889eb0072028c08a8c428047005c0078025057a008cacb80010066210c1578029006a09843098013040e3e1c166821f046500d600b8023000200940198843001e0abc01486130026034c08b80ed24a20432011c001004a00cc4218017001e0ae41578029057a01840ff9553287a15742b485b900462efc27a89cb0c2651dc0098063007e012a019c00f002e0abc4f5803184de0096007801700020abc0128031048a27ac01c96288063003c00b82bd057200a4018802503fe000401982570b1619040d88bbf01f100ce000800f24ce184c1418233010a004c05f8e6680631e04000801703fe0894123822d001a05f2014c0170052003a012c017001e0abc01880f102b20ae40ff8001004a2efc2cb9506804b005c00782af006200a40788159044a0ae415e80010c26182c009802504ae19240219235091a047c1c98182804b005c0078029055e009407881590002184c11082bd027a177c0f489ea8063045412289ea804b005c00780f102b208940ff80010bba08b2007c00100a6000400b81ff00e600c40078025006a184c01b801304c2021416680bf1cad009601b8232801f01cc0008133002e003c01a8050801f000402980350062003c039803323c200942c3405181aa0f9c0004035802e00c403981ff000200d41228613006e004c028839d0466021405f821a80a3184c15680d313d500d600b8031001e01cc0ff80010c2600d401b823301a600ca01bc631069207d201ac035023a095a01ac033045e15fc1ce82ad02e500c600b8073001e00c401b805d006a014490b40358002005c039800f006200dc1f3807d069227ac2f981ff03b200d48d586a280fb017415894532432485c1c689ea80c702b472e83ed01ad00de000803700a701cc09940378066003c01b864908e20d24018869300e6005c0ff80010c1e184c305826d1396004c8d5802313d6037471b9061137a0ab403e897902921a9201bc031001e01cc00b80010b6e0aec31e86310186014c1ce9421004617b40884031801e01cc00b81ff000200c412280370692018c045831901a5022e964915904b9018e000801703fe01cc0078031006e0d24112824513d617cc01a40378d3a091411181ff0c7a0ac40618b6513d64b248ac85148063000400b81ff00e6003c11280310c920d24307860b079202dc3b384c909fe54dc19b4031802e0894110807303fe000431e82b1018617b430786130eb204440878ef513d5003e039801703fe00042d9858b011618ec3208349001e00dc2f180c10062014c4218299286e103c20082c706460c9430987590026125c6b384e0806f000431d83490116162c00b85b300e607fc2ed803700ba025ca1b8093129a00f401c89eb0be60ab42bb865315bd00de000864100a6003c000863b0692022c2c5801700e607fc309860b015e004c56a811b0a3e018c4a693a103e21c3401b4063802e07fc000863b0692162c305811b0a3e184c009808b015e003c039943d000a018c0c3819502fa0ab40f881e1006d0356a2489ea801f0004045801700e6184c06988750b16184ca1e8005001e084ca7d89ea811701cc00b81ff00020924045863b0c8217741a48053018307d4119408b802e0924123807300020e74156838313d619042ee85df00a6184c18d801301ae061404580ad07d628243718a04815b049c6ec408b940e21a45074073815a0bb400080730242210c00b81ff0182022c3248123004607d4095408b815a0bb40908073002e07fc00085b30b16022c94e9199287a1b6c002800f0d0e185406a408b818200042c58073015a0bec32080170b660bb4090884303fe04ac05586130eb2004c4d182071f0e3edc7498fb10596113c2f0820f01163362060c0ad05da000400b81ff03ea02b400080730242210c00b81ff02ea192424681230636008c0ae86131396004c33680c1000641cc06b8be70daa0ab4834415d824202b40ae864882eb02b4176800100e6048400b80af8b1616cc0ff86130c1644b43ac87172356196c057943d063a3602095c0ab04c102de8968384815b02dc00b82b10c62000431d80730242210c30980ab002602b413040b7802e0aec15880010c7616dc2f682ed00e6048442181ff0c1e184c0558767016e004c26685030a3e078408640ad815a008a090c1210692005c0ff800103ea04aa060c66d00062f745ed83b517c101f601180c100fa05d41ca8288825702ac03981dd025608c44f580131c6e517c11b823b04c208e40fd423b800222ec34e4231a742)) (q (ReplayFast.packedGroup 6 0x214c3b787710ee6184c8a28725024e084492241278006206c0f981ff040614ec2a2892b0bee1244272814d22ae493428b8ed71dee071432f84310bd216a42c04039989200e2033c1591072075c1a44039804a00e427e849301aa06b40b685510a76000c06b930b06aa049c119821302fe0f04042848324961c74892876b0f9a155425984ef19d61aa490a818103ea048ca9e806684270d540d68a5d0f9a066e892924b0109049e01280d50072035c985852c81af150c33593f323720eb40ca4039989200e406a80d707c6378c04240d7807203540d680250006140c06b908106aa03c463680cd19ca066c92540f186aa176c0d6853b09ca4f540a685c50cba1c848929111228a1f3426d924d261a0ecc238841081af00e407e80d5035a14ec00180f106aa035c00185c5224a1f3409340d781ae274c0664039989200e2103c50303f70dc4918403981aa067430981ad004a14ec001803907c608cc1aa814d03c609e4042812308ea07740bf935f091a48a405a864701b21e940e241ddab120d041e8403981aa067430981ad004a14ec2a280030072176c84081f901ba27fc4ec84910d52214c90a86170ee2190c3dd89f5090e107c4fb403981aa009400180f100fe03744ff8039029a07744ec92150ede451452c89f483bb01744a6419d86c64104000418d8b9e579a03fc50303c605b4958819d00fe061ca5881b50655061e00f83ad05b103ce0b681e321be15440c6948d030d0356b04802481a737244f740c393c21b8c4f140a386aa0002036c683246d0096036802503e2028c06980c3028a3aec0ab9585042603cc238861306865782061c0d5004a034c051806d000607c45478a69042629e4061861305c22a2c2868f4281ab01b401280d301aa028c340806d004a0772069c0a300da009433140a381a6051427880a300da000c012823328d206b44e6808481a7028c001802503d1028e012806d0146034c06ac0f303f6120c2f780d483f7000c021900f13b1034e0518003004a14ec5488a6900fa1ff453c40a380da00940f881790d0a084c30981dd03f6028c27d84a1082a150c33580d32489028e001807d0d0a055c6a380a3193a081c8b092ad0f9e19748d692910e162f3a103c48508fa325c8f28c9a814713c429d8003035a30241aa8c51139a12140518cc483f713c4342800300860174948911100d6593a0eec00300fa14ec4c08a79290e1c8489291450f9a297454391110cba19ac8ab8a8a81a747dc8dc878c804b3d240fd802509e214ec06981dd06c2184c00086c906aa1974103816323e246b437d92890f9e200c02392570a8619ac33784712662192c4d985bd185e247448d8716840f0d8430986c900020d5463386e318ca19ac1fc804683bb034c012814503f613c4036801306be07740008721224a01648d687cd23e258bc10385ef18fe1b8c640420782ae02da069c1fb004a01b429d80d306c2184c00086c906aa19744f889d70dc6058c4f792890cd6011a069c025028a13c4036801306be034c8f8900f0e2a44949ee81bc81a7004c1af800100b200940a281fb00da278c37189e10bde055c06989db1bf907ee1be89a900260d7c0008059088507860ab8dae83bb0d7c1e740259e92078424f81e100da14ec1aa8001004a07744c483610bde004c558851309de081a0eec355000201b429d86a90dc60d8400985ef130e077453a8513102e2ef2012c35500020784036853b004a26240fd8ab106c213bc0098513040f44943e692b7154100960bc837d06aa00040f0806d0a761b8c0fd889d10ca261c2a1836100b2004c88b8513224a1f3452e8a97004a13e49bc9389021907ee0bc837d0926154427d868513ba456c197833b22350786036804703c225fc6f18a7c83c30d540008047029a055c036836100b2110c05b89892cc625f2036c389015607840368003042607ec0fa900f28d107ee30981f90bde07ea079c4f10006458460480f283f7051400181fb201e325c64e8e3301a907ee0018c5918d2079c0d683551ade31aa036c003015607a403e81e114d22a4442a8a79042601b490a88530c26132c341867f0ede185c0fc8645151245148f98a870d322d7452c8a8a81e71f3c0798c5883c3081c055800303c251a498582131812184c2388647136607ec0918625010a11fc0bf8489081601543c6801d1c4204fa0fdc4750109078605582070d0a07ec109861303f20782109c00307720d8c107c35f000107ee922958503f5078600181e1193a035c60441e1828a000c0f081450a76000c1078e33193206b48ee8c0906aa1c848a2841707d6202a107c4910a7615140018c971ad206b435491dd18121c743908775228a10b420b41fb939607ec1b142078156000c0f4868500db000c05581e900fa29e40d6835500020d8c30981f9150e07ec0368a8a83f7184c0fc924527e6105460941f98bb64d420facc730dc631c20f4ca8f0dc62a420f0ccd71c66333a0eecab106ea29d2025c047009507662ba842e83a71ac422a41b187ee054a03cc07924bd06360b88468830f4e5c388416b893205aa0c2c03b0319060e26b8d9682fb1a0c91d41758a8607e20b9c9110ae1057621d8786828708643c7413da61253ec5f4413382e252aa093c53b01e2049c2aa92b708fe27ca093c9f514ba3312091ccdf0dc63372090cc4928d10476038884e8237) (q (ReplayFast.packedGroup 6 0xbcc99c401b90f6053401288a318662492005c00b002a019c43d8019004a228c05b88f1012624cc0fe82030cd6581c03f80ad126d002e00a806710f6006401288a3016e23c40498933003a002c0ff820302a601f40f6801b1d720c3c75940b7802a019c0498933003207f400e800b04064e5c42a84f110f6054c03e80250a76228c0f68ebd06962212049c067003200543718937253a00540498067016e228c42c81ff040623c47918f43061e006a05bc067002a02dc00c4093802a019c00c8093016f009443d4093802a019c45180190dc624dc09988f10ed2242a03fc4ad02824b541a582fc80cf006437486e70006224c1a7888e803f25441cc401b802a215443d801b108224ca00dc01510f60074005815310aa282c922892a803303fc00ac01500b2028c00981fd0032372c08640158146004c10081fd00160064055930918860552006c07f02b215342b984950aea158c2a1800d01261abc29085c300ce4c4a006c159002a18cc1a480a301560344009807f001a04f41e683a3073a07540f5400d80fe150c0ac854d075a00341d884950d8249d478995df0961005605180ab01a2003400f801b002a4f64089407f82b20ec42b985750ac602dc10485210d5e499ca93836523c2045403f8003004a23cc4938923114a05a4065407f80fe2244374887c816f01fc0498219016e2244371888c816f024c05180470156004c01c837f00fe25bc05180b70025024e063807f875e0564aab81d9022a01fc0ec81592bea24e4001889480ff1b9c03f81d9114a009443e407f812613c40ec83ad0dce20cc9f9892d124e4adc03f887c812707640498857000621220ecc0a30036004c049856f03b207ac1318026827b006c09e41138146004c0068563042e044a0c3c0a300261b245778154812707940068015030e308c0cc809320c1079610d838b03ca04540128598843707bc05181590a9a52340068573003e158c02c82e9042e061c9fd416382c64ca2109c2b1064d04ce34681328423334c0018b2e83e732840018b0c83a30d7c1a98359160906ce5a68003156505fe11581b309fa05c4347856702fe0cbc1969503033e47441cd81d10aa207bc27e8543011255b20e8c68f02e2159c196950309fa150c249817f2a7a55b20d9c68f0ace15940bf817109fa124c0d983cd04560cb40e8953d2352138449a83dd078e15ac2b484fd0a86124c984815506363c4c25586b9029e2eea0e8c01328be35b414c8d668367184c2a194670c2613f424981710d1e46a427085b50c8905fe0b885430241049e093817e831b0dec1e2418185ee3c62090c4fd024105869c5832082430544a9c40a38156028a06bc47f1665028e1b0850f01460d8430986c90cca0e74a5180d703d503c64cf80391435028e1b0821b073a0d94995838102c2184c0908181014600048f080390a86268c33786cd11921acc3228647098a11c41aa8c6501e207446544181a3c20d84995821b02c200040908181042250c430983a3073a0e040f595fd06aa24646318b83185a1cac2e49203008e124c2a189a30cde13f436682132bce07cc0c691a9042a062c9fd418186c200048f086132656197437180390a7613bc4d1866f1192191432385bd08e215543e787b906aa30bc633416186c20e741c0932b23c20d940a3821f036605845808b47276a19ec0b491b3244105860c086e302c1028e0518cbe843f2b242838ac484370d849994219912a00e44b942138e2e4e0a108c0a31981081e27e90ed2712537478941f3a7124de415541d7933e009450d41bf80f60bba036c4ff00d9063648b8919031a1c5a02dc6a90cf6016a0cec6750d2d06065818769159105863b48afe828f2c3c5788b0c8243006400580cf29f101763ca89de806b00d402e8db104863c7205dc4eb094502be5fd802515b5017601a823f047a36f2021d0ef21b2034c0cf4039808e01748f0804306c2000401c86e31bc60d54659403980860d84000803900ba011c6f183551961010e021801300ba02ec02340438026478401c805d008e378c683804700ba00e48f080430a7632c4057887518fd010e012804281e3138c5c2404380861b8c14e40bb817602de1af9372808700946f18b9e8073010c43a8dfb03a602dc1ce80d7007102de02188751bf6074c2818c47008e053402e80fd00b20d8405b80131d1617dc6209287032a1d648458270816f03f405b40d7ac2e184c3648669119219142ee82a50566097c1a4819481a7004453040398072000203fc7cf235a1f3489287cb2196069c0a3816124ee44340df405da3c20174069804700ba035c05589f1029a01fc4eb8c3313d101fe8ad89e700fe27a2069c0ab01a5035e01280ab13490176023805d23c202ac0d683552752287cb318875018501760218503008e1394055835500ba03c4000923d2522016495983a51845035698890bb0a79010e0ab8047004a02ac0f591b680730d7c0094025807203540018121004a010c01c80d50006242c1038ca28087000c01280d500721b8c0218ca11216035a021c181008600e406a80031bc632720c0c03901aa000c64c4043804a035401c86d10085049e19481228087000c485804280ff05347194043800651a403f8042807300e406a8003024e24cc3718c49126d049e8a68025000600e406a95a305c20d540ce8265035a14ec49b86a9242a) (ReplayFast.packedGroup 6 0x406fc22304a101fe1af8012809f212c082804f01be1d32023c5e702b900b60238a8b000628ca003c00700b201fc016801300020a0413a8fde80ff001c02c801305ba00b4097406780fe38ba016c00700b200b404080e2805b004c16e8067005a0a1c1408f8480cf3954733827b1c5d001e0bb85f302de001c00983a30d8257640e3837b0526019a0bbc0130156009a08dc4fd023504be72287e91ca9038e2f9816e8103001caec4079810201e40714107830e04ba081c1070205058e2758162801b078c00640a381460a3a0b7c2630025047e357800b03d64e64329852081eb002c0d8406f999a000c593406b80d601ba060c28b128102e60128ad0815309fc00382950d8212d4054826281672c6c0128ce681531b0c13f8007050600242fe936901ea23d4054825c803709fc00382950d8212d4141801b018202cc05c40c19a6a38ec6c540b98d8609b429940b384ba09fc00480070153064c0dc40a7829a51b2052cc6f004a2bd204ec9fb004a2652022c0450e79024e6c882f71ac5019e17e84590126369403382970166029c04e80b880cf369417e84590126019c2c48267014a02a405ccd6324e9027613e807e80e70274009807300160dc405c409d802619a403982b90016030414793190786085404e8005287a0dc41c782770585045e001834b27aa00dc3ff40c18026197415c866b018201ccafe811709be063c0c5816f20c23c0ca1e817681830b3c0608003179e21bc5f0411780e657f4009800b06e20e3c0118d8705ea004c039800b06e20e3c33486c30cd6140c15c82c10ab6045c83084d70462060ca8c825f0585045e009866b0ab60ae4039943d0322002c1b8838f03de116413b82490586045c08f882885b74c641e1819e85b34fe480b940685af1b9c087410982f20242081c1090206367a0bbc14302ed0b560f780ac859f2acc02d8ad08483370c6d783011bc905ce18a81732422370a0b9c74302e609047c242c99222024a0c0cf5b03023d0a15fc6572a050a962a6846084873e94780830120b902e601180b882e7090c3a1416b962a016c56040eb80b62c62060cb4f00b62f8a045cba500b6336a032c17301a1016e0458065054a016c001834f0dce2c0a045c0eb00cb019494e81ba80cb51ec06082bf054a01941b4919b0dce000c04540c1a53a03040dd807388b2002c34285032102065491e9061188e157c359825f0c4e131ca2085290c8e05ac86c8072857f0a9400186e7253a28e215cc00b02f50a961c8806504ba1164152805b02221a14001800b0386456459e8b252c9628d44a69219032a197435d85bd04be189c263821108f62cda152c05b0722044494e82a500060b3a152c003168503ae02d8003072204443748b0081131b9c5874065854a000c3738b0f0d5e1ba402d834f2536319202dc0eb0006016c37380891472019456e81bb01af002c111408980b603ac0dd86e70006022c8d18b0e80cb016c37380eb06da0c340e48003072202244d0806503da02e61c78f4e81130d2c02d86e701d60db400182d1073202e43bb877d0a16432cae391890fb255a459d84071651019602d80eb03761b9c186800301ae2ca4044806481af016c07580d70a720a8a032c22f00ca111a06bc05b0dce03ac00184ed01ae15543e590cb231e2c3a02dc0eb00060d2c5a2805b1615053e0a7802081d7000c1a780eb16861da458540eb869e05a400186e9161a4a8c075872c84930e3c16441af89fe176c24681f9035e183c30582488557139445086788553327c152c003161504ce080813280eb046403a42a380061b9c599426588f20fc2051c2651c29004e0518012853f09941e6429d84ca4a1a14dc2a500250a6613295bc852b099457740f584ca03d2149c2650a450a461328898851b243c009428b84ca53ea144c2652cb50a0e13285fa84ff0994982427984ca5422137c265274109b613290d28417082c009426b8536004a134c2950025097e12f801284c70994131425d84ca0d8a064c0c90025096e9da802522c5095612880a32cb5094602c825504a2016405180131e6e096c05681411e32373413f86c11ead096e8c395fd016d0956051801327424f4425d8e1e84a301647e6424d816e436405640e581460392065d4530195019e0338f76825704ac2c3424b9a2245ca006c00d0839046e006811a849300343b34049801a01220d5c00d0355091600683d6847f00341d4423b801a1e3211cc00d2b1d01e60068078832b00340ca4237801a134a118c00d235503de00680f682f700340bd422d801a37da0c1c00d030508ae0068bbe844b003442f41b1801a06c2111c00d13a1087e006911e843700341894219801a2d7a10bc00d2bcd082600691d48407003452441ff801a56b20f5c00d2411079600694d283b3003493d4159801a52c2071c00d01c505560068716827b00344064133801a2b2a08ac00d2259044e0068b48821b00348cc40ff801a1fc2068c00d0aed00860068020819750f432240c783de02de75d8f5b06023c62056cebb08723c62049cd611b1e0bdc6c1407f9ce20bdc731406da23648f40ab40679ffe0bdc7f6401d9e0a40ec17c90648037518c69b40199b4a10fc12d8e7105ee38ba00ac00d00da44b2005c067002a02dc4788093126600640fe820310f600944518169001624ac272814d003624dc8ba836511ca)))) (q (q (ReplayFast.packedGroup 6 0xa3408c8f371b723a3479587051ead015e22c800b03b2420c246947d0c8d015635d86c30b1a00bc22c800b00ae14ac29280b12c3e012401780570d76116429585250d8602c4b0f88f9026e06940a0801300160d2c0dd85e1010a02cc01280e90b9e177c6658113017a01dc02a8cdb03ba043a089c01308a2043ea36825f041103a601780570d76116429585250d8602c4b0f8013037602cc2f0802519d219d4042854111f2163432e8141001616f413080e701d205e4a368667094a3c2412f80d0820b1634071c00b0091015e01790ef08b2004c47c80e309b2135c02b854f0aa250ac1c78d8881c71aec361858d0016038c08781050e3652f429941058026178432e802f0282039c0dd8013001600bc0a085e1020a17f4877858d08b2044c2d985cd0396173c0bf824b1996098408e81e8822708ec0b8805780ae0cb2087c58d09a216bc09881a30449038e35d86c30b1a002c08784d10346044a04ec151029d00be0f5802f0892004c00586af226a0274001805b01c62b1c5a18b31240e0b9c2b0856d0cae080c9138b390c7e11d412140e380061abc37480e2829b000c0b786e916790276009802f012211640f586af2bc202740b7800f19c2327406683f1004a031c02586cf067207dc3b4824303ce18fca93409d802600bc048809d163602cc2738cd5018e05dc19c81e0813b00bc1648013012211640f586af226a57842a78449001616f4381814d16262c64515818d018e0274903848305ce090c2b0856d0cae0ff4101848e831b1b3c19c818c829b004c1a5814d24061ec439382150552009496a8b7a842b198427493d483d700bc22c8013001606ec2f09469035a07ac2eb85cf0bbe055436380850a8651b40f0c14d06964ea40f041eb805e004c0dd94690bc2112416f826103d605dc0f4813b028a2ee4772946d047a0eac9f4824083d700bc00985e1037651a4048844905be12b4a36813b018e0ce41bc82eb00120f2c0de808483c335bc03741bd829a1ebc77f83b500dd04ee3d780b280cb07c475d402f8b1a002c01786530d861aec173813b0a9e44d403295268277004c017858d0ca619c4175813b037a07840f681bb0bc227240f4c1e915190786017858d0ca60b9c009879b0ce20bac09d870d037b1b0c61c84fd27d2067a017c58d0cba004c2de8f0303c206ec2f086c30d7651a40d6802f042a19c4a36865103120b540f581712b520ce41bc418986964ea4059402f802617840dd845929d603dc07e80ad00260d2c0f68025016633a4546814509ee3b2c0ce85850ff620048928719037a0624017823d21e1085624984590026002c61c84fd042a154409f816d016204848d4819f004201ec204421589fa07ac0b881a102fe10240cf41eb80460e3c17a41e188b21a4422c81e111f2163400586af0c7e1b6c12f811283c31b0c357800b03c24da431183430db60efca4741e18b1a002c10c40f783e202b2018c0311e6e3d6479594051c2d00460058005002203dc17241d784e212bc14e40b1a11a02c20a9c153021106a60d481d702ae04220ebc22108b906a6005815b004206a408440b1816223e2084c1f1016d02462248091021205c40bb41b9829a33820d8c31f0121064e0f68f371eae385c79580310bce027c169418d96360fc4330840283170c34170838f004640d20c3c00300b62b1c097c6e901f1007600e812f050a0d5a0aec15d1e0504be0978e04830707b40c0417783da02da0b7cb3f0006338a049c0931b09052e1c78023029505a6100837082bb3abc55c412f9ce20be473141178226043e07d86da816302c4861410d84360402082c00328d21b041a580250a76041437186a9171e0ddc96a88e50e3a449425c84c122aa1f3436b85550c2e3cea082c02500061b041a5865d021e33ac9de84ef022e11c41f186470cde03c633388c881cf000ca34834b01ce00940fa806b00461b8c404810e81cf000c1a58c6f19d2485417083070edd01ae0128003171e31c4035880881c72c6402d8c0301f100fe09483030072016c01f40df97c6000c56c407d800601f206ec5210c8902fe10e8995017e2c4a069c51b0a3a44d4061c10d0d6e044c36d40b983de02e45f140bba8da4eec2f04039807227fa03bc03913fe000c4d0406b80d61e2c5c7837318e101ae3c58ca080bb07f42cd822a807f26bc01cc03900061b9c4ce403980d6037402e803913f61b44119809d03de265401f814d00ee276461989f480ef140c8409251107a034c4dd406b80ba00e4368823300ee27944ec809d132a45dc01f405d807220c43688233038600e44c086d1046603740a4805d25221a742ed809700d6078202ec0390cba027401c898101ba01741a589a7073e265202ec039130203740a489fb0a6e13c402e865d01761ec437d80c32456269a061c039013901763648459041e265201cc007002600e4b1d80e68073037c02c80391f9a017201cc2510016037c36886e3007205ec4cf403990ea00e42f780c313de403c4c3405d930a267402e89ec81bf038c06f800b0385038e00980e3133a286c107805913da1aa443a899d13da004c1af89df2392580c4d540e38da21b8c43a899f03ae030c4d681690e9227ba06fc0df01e21b8c06f80dd133a286c009820f00b209444f68c0f031a277a06fc01301c6041441f80df041d04164ce80e3802600e440f899306a6) (q (ReplayFast.packedGroup 6 0x7c477282cb08b207e459790bd164900e600f8033000600b40a4815725221b0401c8ebb003e055c94886c11e0a17740f8959d0dd63814597951108763bfa01cd2910cba0524956847111d500ce0018a350dce28e2016c265167900a615c801f069600a406f81b3059e00cc29d80752bca2932014c06b003e0d2c039800300fa00a41548a7906122dea014c01f00d601cc001834b005233a454680f904e63382014c01f00d6055c0f68eb704ba11647608d491a8a01cc0018037069614ec0e0871d0e424494865876b228a1f3401c802d152228fc01484e5249a4c34354831100a610cc3ba80a10bce212c2258422807314ec0018459069613c4628964f110a00e403881f9171101ce05e807507b628ac58e8abb25c22c12035c01f0bdd010e0e6801f81ae007c1288072803f010c00f80c901e6078c16c404381ae032400f816d0a0657f4840804280c71804308401f803e02ac281800b00e60cac0ac8137027d007e00f8503188e032406b800b04a20974039866b0d861b0411f8ddb00d6036200fc503188e035c1288073003e50d41c38ade803f035c12880c90d8201cc075816d22d60f0c0e486650cd219ac12e80f10a06311c005806301d2029417a81d5042e232400f864681e30324005837080e7032412e807281d705b42a880c90d761b0c33580d70786140c0058191007658040ad817d026e040408a85330bfa2d6c308407580b60b5a030c2a31625007e2e9800b0a0607ec06b8251069611c431f82c504b2097c06881d305be007c132930d0f961dac19f8060803f0d2c58c82a900ea007a052c003004a029467482a92cc63382074c2e3000600940528ce906ea0aa2067c51f1895032606b8251129a140c0059231247a1a748fc867f0192280c843813d0a3e033c195814a819f48f433f894d0a06035c34e91f90192280c06784590d06002c2e98b5d032a0366745908304be1842067c0d704a20972064c19f187e0b9c22440a38cce19bc068401d8036007405184b4817b03ac07c40b19cd6416c82c86f11ff1027e02d8ba8811305b407681e321be04cc094407580062b6456282d103c62672019c03300b650945a5406b8a0605b416d406180ba0224582405d80ba47840a3405d90ee01740bd805d252217743328669000e1914387810680bb2b3c00980ab13260b3412a8c050025005e35d80250552017403091132bfa005c0524061804a02cc35d86c1001633a433a93a3001e199c9cc821680bb097402040578166015427b804f240e19741a585bd040a015c012814519d20c2c4bd819c80af013c90385e0809f097432e834b0b7a01041028c3f009e02cc052805527ce1fec3ad830506160b840a28b0480ab28ac0128a8c809f0974135828f2bfa1b04001804f00aa1ba451a405580061974030805700aa0174171406186ca015402bc6e90221015637493e70cee28ec154404f800607240f9825b1602402c81d8e631fda37744558f43013e013c0ea8e9a808300bc0a0801306960154357804100ae339c58d929b00d5015e02080550d5e000c02d8c03158d010602a8c490081012e0c88180808300bc020845900aa578474581570a320b240098075006e012c0f78181230e04e415f950302e20d340d48378806f015c0d6803680af018455d404b802600bc0a0805500821164af086af009613a436385350cc2128c2e487cd06964ea402b807580b604ba02bcb191626255c8bc8b1480970d2c0a6804b019a33841f893bd08ea109a02ac02f0282004c1a581bb0bc251a40d6805500ae146c2a1946d010a4ea42f081ad037633ac6738b8f0d52378c1bb807726ba078415581cf02460364235405780aa004c0dd94690bc206b4020802f028211641a586c70d4e1ac4a81805719d6339c5c785490a760ddc96a88e503021c7425e84c102ce07bc865876b22aa1dd407e81cf068a1b5c22980e080af004c02a8041005e116436386b12a06060c0dd805700ea51b4789815124c501d60dd9469042a1782033c34b2751015e0098055008200bc22c86c70d62540c0c181bb28d217840d6800b0696015c05a8451136651b40aa84fd1801015e00985e108b2019c04280bd00ee191c47c8829056e06440964055802606eca3485e1035a02cc02a81bb0bc20d2c2a193a928d90156009845900821464017800b0d8e46e435881ff2a06369402a81550b6216cc2d785cf04c23f240a181850495015600985e1004a06ec22c80410d8e1ac400591b903fe332c0179503016633a433a85bd0b1e175c13093a328da3c4c0f4824b00e2370c6f282f71bb9010601784590026002c1a586c30d76015405a8269008223dc02b81bb0bc251a40d680b10aa202cc8468451043e51b425291a90412032431f85ff210614bc03a40c98aa223dc02084590016191c2fa95df001a420a058c013005e015447b80410d761b0c05881ef1aaa423406740b18026015c0dd94690bc206b40178055016a163432e814108b2002c1a580850a82071439091450162191c078946d2406455c67340b1805e0154064961f0026015c47b804104d21aec36184590c7e0494146848b0232123407a813501620984a608d1f216d02c601790ef0026173c058946f071e0b1a058d5290261015e02a81050d8600bc47b854f0d764234b0f8533226a0104134858d08b2015c2f180cf045e45e4a3e8647024a) (ReplayFast.packedGroup 6 0xa340928034806700bc01c8045007e010422c801111f257841299195002200bc22c88f9008600e432580632b3a00cc146936f0b3d01160218039005e11640098011008a05dc00f80410c9623e414681250331011601c844905be00bc22c8013001601142b086b10d8e150c024802903761784a34813b28d90116021802f08b2004c00882e705d6481c01480410c96018c47c81250201010e01c802f08b2010c022803f00822b8a022c03b005e004c0148044808700e401780130212031c00f8041001e00bc00980390212007c023403f8d0201b201dc039005e00ec020801f0bb2004c00580290d0201b402481768077095c01f802f002600ec0f881ef031e020c03d802f08b2002c322824f05760af407f403b807e00e40178013016e060401d813902a6056c04680391b661a7401784590016191412782bb02364f8c021403f805e1164008828d0c9500e60178039007e03f402084590022192c47c828d024a095c02595ed0255012e0178039008f0104023403f805e00e4020803f008f1164571403f807200bc020803f04ae00e40178013008900fe01c802f002600fc022c261005e004c02095ed001e07ba01fc039005e004c2f081bb007e010422c801100160d2c04688f90c8a192c007824f016a16dc021937328da028c312848e808700bc00981bb28d217840208b8f19d645dc97b8c70807f00bc01c804108b2004c008834b007e010c0dd85e111f2095c0f480b500d21e7a021c02f002607c401c804108b2004447c8645023e055c198824c807f00bc01c8041002600fc13081f12bd900fe01f84a7005e004c94e95fd01ed00fe01c802f008200fc0178459002600440f88f551eae36e47958f191ea215f40228466807f00bc009845900223c2c04b83e103e24d4c7ab8e171e56011c7a84039805e004c0058371005100be12e80e504ba016400883fe8057339c00f8a8c8007000c01281b8804f2b1c02d8b1a8033047caf0400f8032003c00881f1004d003e00c82330016116432285e1037602cc0f894690c2e00940d68ce9004219d43548853001e04440bc802b0dae0d940ed862d0c4e14c4104402b8696066c407402188b200441a593bb08a2081449040198376006400ec34b28da17840598c4f28d1006600881bb0166006414f963b0c221b045744019837617840128ce90a8605b409084fd0926154400584590c8a192ca34861710a604440bf8019040e08340aa82090bea06dc0da80212b4e089cad581be8033178401281bb19d251a430b88530222150c0b6812109fa124c2a8800b0032093c12b8227057a023407f80ef064a0a9200cc00b04c208d415e8387045203fa00bc1ef007d004602980170022007c00c828f008208d4158801c802f00640098011003e0984008801f00320a3c015804b005e093c11a80af0032004c017828f009600ac008801702da00e412781e3046a02e437480de80730adc15a81de805f012c021855d005e00ac00c828f00a608d401c4053809600ac00c828f049d012e1588016808703ec00b40398022007c00c8013069606cc167805b034e2f949d48be0805f005c2fc801908b2002c05195e080570064008801f051e010200bc011003e00641478041003900460088c49002200641478459002600a42f081bb004a0154a348ce90f2a04443868387019e1e6c00b85bd0426007600c84590c89004600c801102ae007400981ed051e116400585ef008257b41308257159a04e40c0866f0cce085a00ec01908b2002c35795e10cde097c08b40118032004c1478011005205a40bb4011803a004400c801303da0a3c01795ed253a0064147801325ee0982008c019051e57f4008401d8032004c0f6828f0159006e2f081bb014d006612e80190d7a006c04080c08037006436286c1038e0b24148837b0526024a00cc01d01ca006400d804302ba21d4afe401d80324a44128401980b20e84159825104da002c07280ab00560dec1c082b50526191432385d70b9e177c0aa848f0a9a11bc26780190532007200cc01902ba1b0c1a3402b8a8602ac072805907420944005837b056a0a4c32285d70b9e055436380a903ae0572008c03900821164164851900a60044015844905ce159c32b864b0c8a18cc02f8197016d00ae8c3804a8023004c0088183230e05da008c0530072010400980110056093c0308acd00760432030c00b0122042415680788023014c22c80cf00720104009806108920424172801100124d4404a406188b23444125803b26a2023a029c03900a6004c020845900c22b8c1c74061802601848c3938100461742030c01300821164571814a80a7004c01c804104ae014c8c382e702e6195c04c826080a7004c02080530006009405982a7274d014e0098c490bc100ae01c8041002611641278053005607c2029c0130322021c22481ef05ca0ab415790a08073004c01491750d5e0ad495f403380160372014c06b003e00a40198039004a055c1ed8ce100ca00941a5825d193e11640d681f919a635bc66540398066007c1ed815700ca007c019802d16320f6c12e845903f201847198b108067007c0ab8029000600b4019814900723b941ca83871df900e600f80330072000c3368157005a052402980710dce14dc2758b031dca058c165871508b207e42e482a1249901c600f806480a70524001801f1d76))) (q (ReplayFast.packedGroup 5 0xbc0028c3f15c600bc0028c3f0c8a18cc01a80130042007c0c380370bc200bc0028c3f0c8a185c1a5801b0022048ca3680772752057c5c74021805e001461f864b08e200d40098009030e00742f081e9181251a200ec02f000a30fc5714017806a004c66d8ccb042207746704005800a002601a8013069e00a2002c00515c60014322864b005e00d413580130012003400d848b08c6005a00dc00d0c8a192c00580110c5a189c10481550782123a008c035002606ec32286170c961234042801119ce3374194806e802306eca34812701f2022c674951f19961aa433a8164801b00d40098543037651a42f086450c2e192c017826b001602cc012800f19d2123424586a90cea02148728ccb19b6469c3d188110dae0d943168627011203b485080a302c1002601a8010800b00d401785910012091c2d98a032c16178c00280cb253a01340084009805e164401a800b004200249b48671218e194410c801303761784a3481ad004e00341c78023220600e2008c013003a006a006c32d02f2006a004c021005e00d413580130022002c01881bb0cce002411785cf01460034019803f2a0606840c9403f806a004c0dd802f04d60044a7983270c4e0b14323894725b6064a019c02f0376002c02b816d09fa06ac0cf400d805e004c004822f037651a4135800b2bfa00cc01c82e1007e003403b900b1bba042c731403f802600e40dd818b28d100e60dd81f5022100ce017826b0026004402b81928013150c2f081bb0cba00bcb058b61040e00240f490d9028a53cc0734031804200bc2c886af226a00c42f186c3007d00c63579135005e1644005822b004200d41358013002208bc10585df06864a742a1811f0146489c0618429099655b4019804f03da00c2019c4db00164acc04e89470fb9009e0dd946d03121782010c02f0b22002c01a80410086006c11583650d5e004c0c3826b00221b1c01b859d01a618bc31f823905be55d40d88027004202c2013c02f0b3a061c013816f03e600cc66a90bf0379006e0098187005e09ac1a585e1003651b401c84910a7e2e3c0f98ceb19ce139c2a592d50d520ddc472871d224a13040b390cb0ed645543ba87cd039e0d1436b8453261a040c07040418082010e01785910016150cabe86c71406173c0aa4041806a004c020801d83760072020c02f0b22038a01fc02f09f2177c5b0403b813e338201cc02f040a0d2c05d403584ba00bc01a80ab062d00d600884b4803700a400d4033830e07cc0138b8f19ce28045474021802600cc0108b1902d611d4589403399c2336423a80cc805f010c01d802f08b2004c008803300520984020864b11f2) (q (ReplayFast.packedGroup 4 0x1c0fe82010005002e0058008800300040e8400b800206ec2f0835528d1001e22c8631244e003c57180db0d16146c00680d104be030a002c0110b960014005801300120d7c0034013802600442e580050016006c0034013800200442ed800b16262c4458c8009038600641f8400788b2001c0014011800200440e8800880231164009400580220014009c64500160052002c011000a002c2ee85cb0026001e12f8006802b18b4313800680231164002c001069e002c04d8e27000a09bc531859704f217740e1860b044608c400b8009005a0d6458983db002202fc14081af1dda36b430d8eea802300046928e0b1a4e0ed4588911126da0052002c00b000a08dc008401b86b2002200cc0d505fe38ca001c0030189005e001820e8027000c14d401180060a22007c00303c900360018df28003000c000800d00fe0172006c00300020d4c009400980060002003c00304890016364800380061164003825c800700740048011005e001461f864b006a004c0dd85e1001e00340128003091a122c00b4011805e001401e8069006a004c005834b002203e405e805b00321a4c014802b0d5e014401d822d02e9006601a8013002203e402d802f000a30fc3228ce7003600ec3198018803702f407c81a700cd00660178005187e191400c801a8023) (ReplayFast.packedGroup 0 0x50006000400440038016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36605 : (runProg 6 (evenMask 217) (s36605,get4 s36605 0) p36605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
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
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h78 h87 h88 h90 h92 h93 h102 h112 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36605 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3863,Z7598,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4868 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z5443 u93 93),Z1873,Z1873⟩,⟨Z2734,(R Z6905 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z179,(R (R Z4160 u78 78) u102 102),Z7838,Z179⟩,⟨Z1109,(R (R Z5007 u93 93) u112 112),Z1109,Z1109⟩,⟨Z2062,(R Z5686 u102 102),Z2062,Z2062⟩,⟨(R u107 Z3031 107),Z7012,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z356,(R Z4496 u112 112),Z356,Z356⟩,⟨(R u26 Z1327 26),(R Z5135 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2277 107),(R Z5827 u102 102),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3359,(R (R Z7251 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4741,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u87 Z1606 87),(R Z5262 u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2527 49),(R Z6480 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7419,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R Z7652 u88 88),(R u65 Z34 65)⟩,⟨(R u87 Z967 87),(R Z4904 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u45 Z1904 45),(R Z5463 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6927 u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4212 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R Z5035 u102 102),Z1141,Z1141⟩,⟨Z2177,(R Z5714 u93 93),Z2177,Z2177⟩,⟨(R Z3102 u92 92),(R (R Z7135 u28 28) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z390,(R Z4552 u93 93),Z390,Z390⟩,⟨Z1399,(R Z5158 u78 78),Z1399,Z1399⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R Z7305 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R Z616 u92 92),(R Z4767 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z5291 u102 102),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2576 49),(R (R Z6721 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3682,(R (R Z7445 u28 28) u92 92),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u112 112),Z7703,(R u65 Z66 65)⟩,⟨Z1005,Z4931,Z1005,Z1005⟩,⟨Z1967,(R (R Z5483 u102 102) u112 112),Z1967,Z1967⟩,⟨(R u120 Z2878 120),(R Z6959 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z266,Z4276,Z266,Z266⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5066 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2224 43),(R (R Z5746 u93 93) u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3202 126),(R Z7184 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z459,(R Z4604 u112 112),Z459,Z459⟩,⟨Z1488,(R Z5182 u78 78),Z1488,Z1488⟩,⟨(R u45 Z2338 45),Z6088,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R (R Z7341 u16 16) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z694 u16 16),Z4798,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1771,Z5321,Z1771,Z1771⟩,⟨(R Z2650 u56 56),(R Z6781 u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3735,Z7492,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4102 u112 112),(R (R Z7761 u28 28) u92 92),(R u65 Z126 65)⟩,⟨(R u87 Z1084 87),(R Z4961 u112 112),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2028,(R Z5657 u93 93),Z2028,Z2028⟩,⟨(R u26 Z2962 26),(R Z6980 u88 88),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z323 u23 23),Z4348,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1255 26),(R (R Z5091 u78 78) u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2241 107),(R Z5774 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3262 u128 128),Z7223,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4676 u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u126 Z1560 126),Z5216,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u113 Z2508 113),(R (R Z6310 u28 28) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,(R Z7365 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z776,Z4846,Z776,Z776⟩,⟨Z1837,Z5376,Z1837,Z1837⟩,⟨Z2674,(R (R Z6842 u28 28) u92 92),Z2674,Z2674⟩,⟨Z3799,(R Z7569 u88 88),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7603,(R u65 Z21 65)⟩,⟨Z906,Z4875,Z906,Z906⟩,⟨Z1879,Z5447,Z1879,Z1879⟩,⟨(R (R Z2760 u56 56) u62 62),Z6909,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z185,(R Z4168 u78 78),Z185,Z185⟩,⟨Z1113,(R Z5013 u102 102),Z1113,Z1113⟩,⟨Z2082,Z5692,Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z7025,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z363,Z4512,Z363,Z363⟩,⟨(R u26 Z1332 26),(R (R Z5142 u78 78) u93 93),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R u45 Z2300 45),(R Z5838 u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3380,(R (R Z7255 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4750,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u87 Z1616 87),Z5268,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2532 49),(R (R Z6540 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3639,(R Z7426 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R Z7656 u88 88),(R u1 Z38 1)⟩,⟨(R u87 Z979 87),(R (R Z4910 u78 78) u93 93),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1936 109),Z5467,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u120 Z2818 120),Z6933,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4224 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z5044,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2202,(R Z5722 u93 93),Z2202,Z2202⟩,⟨(R u45 Z3121 45),Z7140,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z400 u88 88),Z4564,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1408 u92 92),(R Z5164 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6037 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R Z7321 u16 16),Z3460,Z3460⟩⟩,⟨⟨(R u45 Z625 45),Z4778,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5298 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6732 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,(R (R Z7449 u28 28) u92 92),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u78 78),(R (R Z7735 u28 28) u92 92),(R u65 Z70 65)⟩,⟨Z1025,Z4937,Z1025,Z1025⟩,⟨Z1999,Z5491,Z1999,Z1999⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6963,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z276,Z4312,Z276,Z276⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5072 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2228 107),Z5755,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u126 Z3206 126) u128 128),Z7191,(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4626 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1492,Z5193,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6171 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3519,(R Z7346 u16 16),Z3519,Z3519⟩⟩,⟨⟨Z724,Z4804,Z724,Z724⟩,⟨(R Z1780 u102 102),(R Z5352 u93 93),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2654 u56 56),Z6789,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3756,(R (R Z7512 u28 28) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,Z4120,Z7769,Z141⟩,⟨Z1097,Z4992,Z1097,Z1097⟩,⟨Z2044,Z5663,Z2044,Z2044⟩,⟨(R u126 Z2983 126),(R (R Z6993 u28 28) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z331,Z4360,Z331,Z331⟩,⟨(R Z1304 u90 90),(R Z5095 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2245 43),(R Z5782 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3283 64),(R Z7230 u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u43 Z531 43),Z4691,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1575,(R Z5247 u93 93),Z1575,Z1575⟩,⟨(R u113 Z2513 113),Z6320,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3578,(R Z7377 u16 16),Z3578,Z3578⟩⟩,⟨⟨Z820,(R (R Z4851 u93 93) u102 102),Z820,Z820⟩,⟨Z1849,Z5384,Z1849,Z1849⟩,⟨(R u49 Z2693 49),Z6849,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3817,(R Z7574 u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R Z7641 u88 88),(R u65 Z25 65)⟩,⟨(R Z931 u90 90),(R Z4882 u102 102),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1884,Z5453,Z1884,Z1884⟩,⟨(R u120 Z2773 120),(R Z6919 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z189,(R Z4180 u78 78),Z189,Z189⟩,⟨Z1127,Z5020,Z1127,Z1127⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5699 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3047,(R Z7062 u16 16),Z3047,Z3047⟩⟩,⟨⟨Z372,(R (R Z4524 u93 93) u102 102),Z372,Z372⟩,⟨Z1375,(R Z5148 u78 78),Z1375,Z1375⟩,⟨(R u45 Z2309 45),(R Z5846 u112 112),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,Z7279,Z3399,Z3399⟩⟩,⟨⟨Z602,(R Z4756 u78 78),Z602,Z602⟩,⟨Z1625,Z5276,Z1625,Z1625⟩,⟨(R u113 Z2552 113),(R (R Z6564 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3653,(R Z7431 u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,(R Z7676 u88 88),(R u1 Z42 1)⟩,⟨Z990,(R Z4914 u78 78),Z990,Z990⟩,⟨Z1950,(R Z5473 u102 102),Z1950,Z1950⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6937,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4234 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1187 87),Z5055,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2206,(R (R Z5729 u93 93) u102 102),Z2206,Z2206⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7173 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4572 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1467,(R (R Z5169 u78 78) u102 102),Z1467,Z1467⟩,⟨(R u109 Z2327 109),Z6052,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3465,(R Z7325 u16 16),Z3465,Z3465⟩⟩,⟨⟨(R u45 Z633 45),Z4784,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5306 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R Z6764 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3715,Z7455,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4076,(R (R Z7739 u28 28) u92 92),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4951,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2008,Z5498,Z2008,Z2008⟩,⟨(R u113 Z2921 113),Z6969,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4329,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1218,(R Z5078 u78 78),Z1218,Z1218⟩,⟨(R u107 Z2233 107),(R Z5762 u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3211,Z7198,Z3211,Z3211⟩⟩,⟨⟨Z500,(R Z4648 u102 102),Z500,Z500⟩,⟨Z1522,Z5205,Z1522,Z1522⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3545,(R (R (R Z7355 u16 16) u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z749 u16 16),(R Z4808 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5364 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z6801,Z2663,Z2663⟩,⟨Z3761,(R (R Z7529 u28 28) u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z161,(R Z4132 u78 78),Z7778,Z161⟩,⟨Z1101,Z4996,Z1101,Z1101⟩,⟨Z2049,Z5669,Z2049,Z2049⟩,⟨(R Z2996 u90 90),(R (R Z6999 u28 28) u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u87 Z336 87),Z4474,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u26 Z1313 26),(R Z5101 u78 78),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2249 43),(R Z5802 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3318,(R Z7235 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z548 107),(R Z4706 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1582,Z5251,Z1582,Z1582⟩,⟨(R u113 Z2517 113),(R Z6404 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7406,Z3595,Z3595⟩⟩,⟨⟨(R (R Z829 u78 78) u112 112),(R Z4858 u93 93),(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1858,(R Z5396 u102 102),Z1858,Z1858⟩,⟨(R u113 Z2713 113),Z6853,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3825,Z7584,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3890,(R (R (R Z7647 u28 28) u88 88) u92 92),(R u65 Z29 65)⟩,⟨Z936,Z4893,Z936,Z936⟩,⟨Z1888,(R Z5457 u93 93),Z1888,Z1888⟩,⟨Z2801,(R Z6923 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z193,Z4196,Z193,Z193⟩,⟨Z1131,Z5028,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5709 u93 93) u102 102),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3080,(R Z7109 u88 88),Z3080,Z3080⟩⟩,⟨⟨Z383,(R (R Z4536 u93 93) u112 112),Z383,Z383⟩,⟨(R Z1384 u28 28),(R (R Z5152 u78 78) u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2313 109),Z5861,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3437,(R (R (R Z7297 u16 16) u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4760 u78 78) u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1646 u16 16) u28 28),Z5284,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2556 113),(R Z6715 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z7436,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4024,(R (R Z7692 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z996,(R Z4920 u78 78),Z996,Z996⟩,⟨Z1961,Z5478,Z1961,Z1961⟩,⟨(R u87 Z2833 87),Z6942,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z256,Z4250,Z256,Z256⟩,⟨(R u87 Z1191 87),(R (R Z5062 u78 78) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2214 43),(R (R Z5738 u93 93) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3189 126),(R Z7177 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4588,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1472,(R Z5175 u78 78),Z1472,Z1472⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3491,(R (R Z7334 u16 16) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4791 u102 102),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1748,Z5317,Z1748,Z1748⟩,⟨(R u113 Z2616 113),(R (R (R Z6769 u16 16) u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3721,Z7459,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R (R Z7748 u28 28) u92 92),(R u65 Z115 65)⟩,⟨Z1042,Z4957,Z1042,Z1042⟩,⟨Z2018,(R Z5653 u93 93),Z2018,Z2018⟩,⟨(R u113 Z2937 113),(R Z6974 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5083 u78 78) u112 112),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2237 107),Z5768,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3255,(R (R Z7205 u28 28) u92 92),Z3255,Z3255⟩⟩,⟨⟨(R Z509 u90 90),Z4672,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1530 26),Z5212,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2495 49),(R Z6280 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3563,(R (R (R Z7359 u16 16) u28 28) u92 92),Z3563,Z3563⟩⟩,⟨⟨Z772,Z4839,Z772,Z772⟩,⟨(R u107 Z1827 107),(R Z5372 u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,(R Z6820 u88 88),Z2669,Z2669⟩,⟨Z3765,Z7534,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4148 u78 78) u93 93),Z7785,Z173⟩,⟨Z1105,(R Z5002 u93 93),Z1105,Z1105⟩,⟨Z2054,Z5679,Z2054,Z2054⟩,⟨(R u43 Z3015 43),Z7004,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u87 Z346 87),Z4488,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1317 26),(R (R Z5130 u78 78) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2270 107),(R Z5810 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3328,Z7246,Z3328,Z3328⟩⟩,⟨⟨(R u107 Z557 107),Z4735,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,Z5257,Z1591,Z1591⟩,⟨(R u49 Z2523 49),(R (R (R Z6454 u28 28) u88 88) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,Z7414,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4862,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,Z5407,Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z6892,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3858,(R (R Z7591 u28 28) u92 92),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7599,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,Z5444,Z1875,Z1875⟩,⟨(R (R Z2756 u56 56) u62 62),Z6906,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z181,(R Z4161 u78 78),Z181,Z181⟩,⟨Z1110,(R Z5009 u93 93),Z1110,Z1110⟩,⟨Z2064,Z5687,Z2064,Z2064⟩,⟨(R u107 Z3033 107),Z7014,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z357,Z4502,Z357,Z357⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5137 u78 78),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u107 Z2278 107),(R (R Z5829 u102 102) u112 112),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3372,(R (R Z7252 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R Z587 u16 16),Z4745,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z5263 u93 93) u112 112),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2528 49),(R (R Z6494 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z7423 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3984,(R Z7653 u88 88),Z35⟩,⟨(R u87 Z968 87),(R Z4905 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1913,Z5464,Z1913,Z1913⟩,⟨(R u120 Z2815 120),(R Z6928 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4214,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),Z5036,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2178,(R Z5716 u93 93),Z2178,Z2178⟩,⟨(R (R Z3103 u92 92) u128 128),Z7137,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z392,Z4556,Z392,Z392⟩,⟨Z1403,(R Z5159 u78 78),Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z6033,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R (R (R Z7310 u16 16) u28 28) u92 92),Z3455,Z3455⟩⟩,⟨⟨(R Z617 u92 92),Z4772,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5292,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2578 49),Z6722,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3684,(R (R Z7446 u28 28) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,Z7708,(R u65 Z67 65)⟩,⟨Z1008,(R Z4932 u112 112),Z1008,Z1008⟩,⟨Z1969,(R Z5485 u102 102),Z1969,Z1969⟩,⟨(R (R u120 Z2887 120) u128 128),Z6960,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z267,(R Z4294 u112 112),Z267,Z267⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5067 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2225 43),(R Z5751 u93 93),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3203 126),(R Z7186 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u26 Z465 26),Z4612,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1489,(R (R Z5184 u78 78) u112 112),Z1489,Z1489⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6108 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3501,(R (R (R Z7343 u16 16) u28 28) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z695 u16 16),Z4801,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1772,(R Z5322 u112 112),Z1772,Z1772⟩,⟨(R Z2651 u56 56),(R (R Z6783 u28 28) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3737,(R (R (R Z7502 u28 28) u88 88) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u112 112),(R (R Z7763 u28 28) u92 92),(R u65 Z128 65)⟩,⟨(R Z1093 u93 93),Z4963,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2032,(R (R Z5658 u93 93) u112 112),Z2032,Z2032⟩,⟨(R Z2967 u62 62),(R (R Z6982 u28 28) u92 92),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z328,(R Z4350 u112 112),Z328,Z328⟩,⟨Z1296,(R Z5092 u78 78),Z1296,Z1296⟩,⟨Z2242,Z5776,Z2242,Z2242⟩,⟨(R u64 Z3270 64),(R Z7227 u88 88),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4682,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),(R Z5217 u112 112),(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u113 Z2509 113),(R (R Z6312 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,(R Z7366 u16 16),Z3572,Z3572⟩⟩,⟨⟨Z808,Z4848,Z808,Z808⟩,⟨Z1838,(R Z5377 u112 112),Z1838,Z1838⟩,⟨Z2678,(R (R Z6843 u28 28) u92 92),Z2678,Z2678⟩,⟨Z3810,(R Z7570 u88 88),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R (R (R Z7633 u28 28) u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z921,(R Z4877 u102 102),Z921,Z921⟩,⟨Z1880,Z5448,Z1880,Z1880⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6910,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z186,(R (R Z4170 u78 78) u112 112),Z186,Z186⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u120 Z2085 120),(R Z5693 u112 112),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u107 Z3042 107),(R (R Z7056 u16 16) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z365,(R Z4514 u93 93),Z365,Z365⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R (R Z5143 u78 78) u93 93) u112 112),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u45 Z2301 45),Z5840,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3382,Z7258,Z3382,Z3382⟩⟩,⟨⟨Z592,(R Z4751 u78 78),Z592,Z592⟩,⟨Z1617,Z5271,Z1617,Z1617⟩,⟨(R u113 Z2549 113),(R (R Z6554 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3641,(R Z7428 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4004,(R Z7657 u88 88),(R u1 Z39 1)⟩,⟨(R u87 Z980 87),(R Z4911 u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1939 u102 102),(R Z5468 u112 112),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2819 120),(R Z6934 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z231 65),Z4228,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1147 u88 88),Z5046,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2203,(R Z5724 u93 93),Z2203,Z2203⟩,⟨(R u45 Z3124 45),Z7141,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R Z402 u88 88),Z4566,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1409 u92 92),(R (R Z5165 u78 78) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2324 109),(R Z6040 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R (R (R Z7322 u16 16) u28 28) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u45 Z627 45),(R Z4779 u112 112),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5300,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2591 49),Z6739,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3710,(R (R Z7450 u28 28) u92 92),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4056,(R (R Z7736 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1031,(R Z4941 u93 93),Z1031,Z1031⟩,⟨Z2000,Z5493,Z2000,Z2000⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6964,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z285,Z4322,Z285,Z285⟩,⟨Z1212,(R Z5073 u78 78),Z1212,Z1212⟩,⟨(R u107 Z2229 107),(R Z5756 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u126 Z3207 126) u128 128),(R (R Z7192 u28 28) u92 92),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4628 u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1519,(R Z5197 u93 93),Z1519,Z1519⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6194 u28 28) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3521,(R Z7349 u16 16),Z3521,Z3521⟩⟩,⟨⟨(R Z746 u16 16),(R Z4805 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1781,(R Z5358 u112 112),Z1781,Z1781⟩,⟨(R u120 Z2659 120),(R Z6794 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3758,(R (R Z7522 u28 28) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z158,(R Z4124 u78 78),Z7770,Z158⟩,⟨Z1098,Z4993,Z1098,Z1098⟩,⟨Z2046,(R Z5664 u102 102),Z2046,Z2046⟩,⟨(R u126 Z2984 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4366,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5096 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2246 43),Z5787,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7231 u88 88),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4692,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5248,Z1576,Z1576⟩,⟨(R u113 Z2514 113),Z6334,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z7399 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R (R Z825 u78 78) u112 112),(R Z4853 u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1850,(R Z5385 u112 112),Z1850,Z1850⟩,⟨(R u49 Z2694 49),Z6850,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3818,(R Z7576 u88 88),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R (R (R Z7643 u28 28) u88 88) u92 92),(R u65 Z26 65)⟩,⟨Z932,Z4883,Z932,Z932⟩,⟨Z1885,(R Z5454 u93 93),Z1885,Z1885⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z6920 u16 16) u88 88),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z190,(R Z4186 u78 78),Z190,Z190⟩,⟨Z1128,Z5023,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5701 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,Z7073,Z3052,Z3052⟩⟩,⟨⟨(R Z375 u16 16),(R Z4528 u93 93),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1381 u28 28),(R (R Z5149 u78 78) u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2310 45),Z5851,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3432,(R Z7294 u16 16),Z3432,Z3432⟩⟩,⟨⟨Z604,(R (R Z4757 u78 78) u93 93),Z604,Z604⟩,⟨Z1627,(R Z5277 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2553 113),Z6582,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3654,(R Z7432 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R (R Z7688 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z992,(R Z4915 u78 78),Z992,Z992⟩,⟨Z1955,Z5474,Z1955,Z1955⟩,⟨(R u120 (R u87 Z2823 87) 120),Z6938,(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4236 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1188 87),(R Z5057 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2210 43),(R (R Z5731 u93 93) u102 102),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7174 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4578,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1468,(R (R Z5171 u78 78) u102 102),Z1468,Z1468⟩,⟨(R u109 Z2328 109),(R Z6056 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R Z7328 u16 16),Z3467,Z3467⟩⟩,⟨⟨(R u45 Z634 45),(R Z4788 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1731,Z5311,Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z6766 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3716,Z7456,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4080 u93 93),(R (R Z7743 u28 28) u92 92),(R u1 Z100 1)⟩,⟨(R Z1039 u92 92),Z4954,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2012,(R Z5500 u112 112),Z2012,Z2012⟩,⟨(R u113 Z2928 113),(R Z6971 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4330,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1222 u23 23),(R Z5079 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2234 107),(R (R Z5763 u102 102) u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3216 64),Z7199,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4652,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1524 26),Z5207,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u64 Z2452 64),(R (R Z6248 u16 16) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3546,(R (R (R Z7356 u16 16) u28 28) u92 92),Z3546,Z3546⟩⟩,⟨⟨Z750,Z4810,Z750,Z750⟩,⟨Z1807,(R Z5367 u93 93),Z1807,Z1807⟩,⟨(R u120 Z2665 120),(R Z6806 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3762,Z7531,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4142 u78 78),Z7779,Z163⟩,⟨Z1102,(R Z4997 u112 112),Z1102,Z1102⟩,⟨Z2050,Z5671,Z2050,Z2050⟩,⟨Z2999,Z7001,Z2999,Z2999⟩⟩,⟨⟨(R u87 Z340 87),Z4476,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1314 26),(R (R Z5127 u78 78) u93 93),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2250 43),Z5804,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3322,(R (R Z7238 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z551 107),(R Z4708 u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,Z5252,Z1584,Z1584⟩,⟨(R u113 Z2518 113),Z6408,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,(R Z7411 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z830,Z4859,Z830,Z830⟩,⟨Z1859,(R Z5398 u112 112),Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R Z6885 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3830,Z7586,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3935,(R (R (R Z7648 u28 28) u88 88) u92 92),(R u65 Z30 65)⟩,⟨Z944,(R Z4895 u112 112),Z944,Z944⟩,⟨Z1889,(R Z5458 u93 93),Z1889,Z1889⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6924 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z194,Z4206,Z194,Z194⟩,⟨Z1138,(R Z5030 u102 102),Z1138,Z1138⟩,⟨Z2155,(R Z5710 u93 93),Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R (R Z7118 u28 28) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z384,(R Z4542 u93 93),Z384,Z384⟩,⟨(R Z1385 u28 28),(R Z5154 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2315 109),(R Z5867 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3439,(R Z7298 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z613,(R Z4762 u78 78),Z613,Z613⟩,⟨Z1654,(R Z5286 u102 102),Z1654,Z1654⟩,⟨(R u113 Z2557 113),Z6716,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3674,Z7440,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R (R Z7693 u28 28) u92 92),(R u65 Z63 65)⟩,⟨Z999,Z4922,Z999,Z999⟩,⟨Z1962,Z5480,Z1962,Z1962⟩,⟨(R u120 Z2867 120),Z6943,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z261,Z4252,Z261,Z261⟩,⟨(R u87 Z1192 87),(R Z5063 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2216 43),(R Z5740 u93 93),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3191 126),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4592 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1473,(R Z5177 u78 78),Z1473,Z1473⟩,⟨(R u45 Z2333 45),Z6068,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R (R Z7336 u16 16) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z688,Z4793,Z688,Z688⟩,⟨Z1749,Z5318,Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z6770 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3722,Z7461,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4096,(R (R Z7755 u28 28) u92 92),(R u65 Z116 65)⟩,⟨(R Z1065 u23 23),(R Z4958 u102 102),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2020,(R Z5654 u93 93),Z2020,Z2020⟩,⟨Z2942,(R Z6976 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z309,Z4336,Z309,Z309⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5085 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2238 107),(R Z5769 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3258 u128 128),(R Z7215 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4673 u112 112),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1531 26),Z5213,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2505 49),Z6300,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,(R (R (R Z7360 u16 16) u28 28) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z773,(R Z4841 u102 102),Z773,Z773⟩,⟨(R u107 Z1828 107),Z5373,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2671 120),(R Z6824 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3773,Z7535,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z175,(R Z4150 u78 78),Z7787,Z175⟩,⟨Z1106,(R Z5003 u93 93),Z1106,Z1106⟩,⟨Z2056,(R Z5681 u102 102),Z2056,Z2056⟩,⟨(R u43 Z3018 43),Z7005,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z348,Z4490,Z348,Z348⟩,⟨(R u26 Z1324 26),(R Z5131 u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2271 107),Z5815,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3339,(R (R Z7248 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u107 Z558 107),Z4736,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1603 87),(R Z5258 u93 93),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2524 49),(R (R (R Z6456 u28 28) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,Z7415,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4863 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R Z5409 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2725 113),Z6895,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3859,(R (R Z7592 u28 28) u92 92),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7600,(R u65 Z19 65)⟩,⟨Z883,(R Z4871 u112 112),Z883,Z883⟩,⟨Z1876,Z5445,Z1876,Z1876⟩,⟨(R Z2757 u56 56),(R (R Z6907 u28 28) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z182,(R Z4164 u78 78),Z182,Z182⟩,⟨Z1111,(R Z5011 u93 93),Z1111,Z1111⟩,⟨Z2067,(R Z5688 u112 112),Z2067,Z2067⟩,⟨(R u107 Z3035 107),Z7016,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z359,Z4504,Z359,Z359⟩,⟨(R (R u26 Z1329 26) u28 28),(R (R Z5138 u78 78) u93 93),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R Z2294 u112 112),(R (R Z5831 u102 102) u112 112),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3373,(R (R Z7253 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4746 u112 112),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1608,(R Z5265 u93 93),Z1608,Z1608⟩,⟨(R u49 Z2529 49),(R (R Z6496 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,(R (R (R Z7424 u28 28) u88 88) u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3988,(R Z7654 u88 88),(R u1 Z36 1)⟩,⟨(R u87 Z969 87),(R Z4906 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1930 109),(R Z5465 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2816 120),(R Z6929 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u65 Z225 65),Z4216,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1143 u88 88),(R Z5037 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2197,(R Z5719 u93 93),Z2197,Z2197⟩,⟨(R (R Z3104 u92 92) u128 128),Z7138,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z394,(R Z4558 u102 102),Z394,Z394⟩,⟨Z1404,(R (R Z5160 u78 78) u112 112),Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z7311 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z618,(R Z4773 u93 93),Z618,Z618⟩,⟨Z1678,(R Z5293 u112 112),Z1678,Z1678⟩,⟨(R u49 Z2579 49),Z6725,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3688,(R (R Z7447 u28 28) u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4046,(R (R Z7733 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z1018,Z4934,Z1018,Z1018⟩,⟨Z1996,(R Z5487 u102 102),Z1996,Z1996⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R Z6961 u28 28) u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z270,(R Z4296 u112 112),Z270,Z270⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5068 u78 78) u112 112),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2226 107),(R Z5753 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3204 126),Z7189,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 Z471 26),Z4620,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1490,(R (R Z5186 u78 78) u112 112),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6169 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3506,(R Z7344 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z696,(R Z4802 u93 93),Z696,Z696⟩,⟨(R Z1778 u102 102),Z5324,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2652,Z6784,Z2652,Z2652⟩,⟨Z3739,(R Z7503 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4110,(R (R Z7764 u28 28) u92 92),(R u65 Z130 65)⟩,⟨Z1095,Z4965,Z1095,Z1095⟩,⟨Z2038,(R Z5660 u93 93),Z2038,Z2038⟩,⟨(R u126 Z2973 126),Z6984,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4352 u112 112),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5093 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2243 43),Z5778,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3271 64),(R (R (R Z7228 u28 28) u88 88) u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4684,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,Z5219,Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z6314,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,(R Z7370 u16 16),Z3574,Z3574⟩⟩,⟨⟨Z809,(R Z4849 u93 93),Z809,Z809⟩,⟨Z1840,Z5379,Z1840,Z1840⟩,⟨(R u49 Z2682 49),(R (R Z6846 u28 28) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3811,(R Z7572 u88 88),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7635 u88 88),(R u65 Z23 65)⟩,⟨Z922,(R (R Z4878 u102 102) u112 112),Z922,Z922⟩,⟨Z1882,(R Z5449 u112 112),Z1882,Z1882⟩,⟨(R u126 Z2769 126),Z6913,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z187,(R (R Z4172 u78 78) u112 112),Z187,Z187⟩,⟨Z1115,(R Z5016 u112 112),Z1115,Z1115⟩,⟨(R u120 Z2094 120),Z5695,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u107 Z3044 107),(R (R (R Z7058 u16 16) u28 28) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z366,(R Z4516 u93 93),Z366,Z366⟩,⟨Z1360,(R (R Z5145 u78 78) u93 93),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z5842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,Z7263,Z3388,Z3388⟩⟩,⟨⟨Z593,(R Z4752 u78 78),Z593,Z593⟩,⟨(R u87 Z1618 87),(R Z5272 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2550 113),(R (R Z6556 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3651,(R Z7429 u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4006 u93 93),(R Z7658 u88 88),(R u1 Z40 1)⟩,⟨Z986,(R Z4912 u78 78),Z986,Z986⟩,⟨Z1944,Z5470,Z1944,Z1944⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6935,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4230,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1185 87),(R Z5048 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2204,(R (R Z5726 u93 93) u102 102),Z2204,Z2204⟩,⟨(R u45 Z3125 45),Z7142,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z403 u88 88),Z4568,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1410 u92 92),(R (R Z5166 u78 78) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2325 109),Z6042,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R Z7323 u16 16),Z3463,Z3463⟩⟩,⟨⟨(R u45 Z628 45),Z4781,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6752 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3712,(R (R Z7451 u28 28) u92 92),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z87,Z4062,(R (R Z7737 u28 28) u92 92),Z87⟩,⟨(R (R Z1036 u88 88) u92 92),Z4942,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2003,(R Z5494 u112 112),Z2003,Z2003⟩,⟨Z2893,Z6966,Z2893,Z2893⟩⟩,⟨⟨(R Z294 u78 78),Z4324,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1213,(R Z5076 u78 78),Z1213,Z1213⟩,⟨(R u107 Z2230 107),Z5758,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u126 Z3208 126) u128 128),Z7193,(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4632 u102 102) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1520 26),Z5198,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6196 u28 28) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,(R (R (R Z7353 u16 16) u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R Z747 u16 16),Z4806,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1782 u102 102),Z5362,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2660 120),(R (R Z6796 u28 28) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3759,(R (R Z7525 u28 28) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z159,(R Z4128 u78 78),Z7773,Z159⟩,⟨Z1099,(R Z4994 u102 102),Z1099,Z1099⟩,⟨Z2047,Z5666,Z2047,Z2047⟩,⟨Z2986,(R (R Z6996 u28 28) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u87 Z334 87),Z4368,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1306 u93 93),(R (R Z5097 u78 78) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2247 43),(R (R Z5791 u102 102) u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R Z7233 u88 88),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4698 u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1578,Z5249,Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z6336,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R (R Z7401 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z4854 u93 93) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z6851,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3820,(R (R Z7578 u28 28) u92 92),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R (R (R Z7644 u28 28) u88 88) u92 92),(R u65 Z27 65)⟩,⟨(R Z933 u90 90),(R Z4889 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1886,(R Z5455 u93 93),Z1886,Z1886⟩,⟨(R u126 Z2778 126),(R Z6921 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z191,(R Z4188 u78 78),Z191,Z191⟩,⟨Z1129,(R Z5024 u112 112),Z1129,Z1129⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5706,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z3063 64),Z7086,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z380,(R Z4532 u93 93),Z380,Z380⟩,⟨(R Z1382 u28 28),(R Z5150 u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2311 45),(R Z5854 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3433,(R (R Z7295 u16 16) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z606,(R Z4758 u78 78),Z606,Z606⟩,⟨(R u64 Z1634 64),Z5279,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2554 113),Z6588,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3656,(R (R Z7434 u28 28) u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R (R Z7689 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z993,(R (R Z4916 u78 78) u112 112),Z993,Z993⟩,⟨Z1956,Z5475,Z1956,Z1956⟩,⟨(R u87 Z2828 87),Z6940,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z247,Z4242,Z247,Z247⟩,⟨(R u87 Z1189 87),(R Z5058 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2212 43),(R Z5732 u93 93),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),(R Z7175 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4580,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R Z5172 u78 78),Z1470,Z1470⟩,⟨Z2329,(R (R Z6062 u28 28) u92 92),Z2329,Z2329⟩,⟨Z3488,(R Z7330 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u109 Z657 109),Z4789,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1742,Z5315,Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,Z7457,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4082,(R (R Z7744 u28 28) u92 92),(R u1 Z101 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4955 u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2015,(R Z5502 u112 112),Z2015,Z2015⟩,⟨(R u113 Z2930 113),(R (R (R Z6972 u28 28) u88 88) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4331,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5080 u78 78) u102 102),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2235 107),(R Z5765 u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u64 Z3220 64),Z7200,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4656 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u26 Z1525 26),Z5210,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R Z2457 u16 16),(R (R (R Z6256 u16 16) u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3547,(R (R (R Z7357 u16 16) u28 28) u92 92),Z3547,Z3547⟩⟩,⟨⟨Z758,Z4812,Z758,Z758⟩,⟨(R u107 Z1815 107),(R (R Z5368 u93 93) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2666 120),Z6809,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3763,Z7532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4144 u78 78),Z7782,Z164⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨Z2051,Z5674,Z2051,Z2051⟩,⟨(R u43 Z3005 43),Z7002,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u87 Z342 87),Z4480,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u26 Z1315 26),(R Z5128 u78 78),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2251 43),Z5806,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3325,Z7239,Z3325,Z3325⟩⟩,⟨⟨(R u107 Z554 107),Z4726,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,(R Z5253 u112 112),Z1585,Z1585⟩,⟨(R u113 Z2520 113),(R (R Z6412 u28 28) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3613,Z7412,Z3613,Z3613⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4860 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1861,(R Z5403 u112 112),Z1861,Z1861⟩,⟨(R u113 Z2718 113),Z6886,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3845,(R (R Z7588 u28 28) u92 92),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R (R (R Z7649 u28 28) u88 88) u92 92),(R u65 Z31 65)⟩,⟨(R Z958 u23 23),(R Z4897 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1890,(R (R Z5459 u93 93) u112 112),Z1890,Z1890⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6925 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4208,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1139,(R (R Z5031 u102 102) u112 112),Z1139,Z1139⟩,⟨Z2175,(R Z5711 u93 93),Z2175,Z2175⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7128 u28 28) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z386,(R Z4544 u93 93),Z386,Z386⟩,⟨Z1397,(R Z5156 u78 78),Z1397,Z1397⟩,⟨(R u109 Z2316 109),Z5956,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,(R Z7302 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4763 u78 78) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5287 u102 102) u112 112),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2558 113),Z6718,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,Z7442,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R (R Z7694 u28 28) u92 92),(R u65 Z64 65)⟩,⟨Z1001,(R Z4926 u93 93),Z1001,Z1001⟩,⟨Z1964,(R Z5481 u102 102),Z1964,Z1964⟩,⟨(R u120 Z2869 120),Z6944,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z262,Z4254,Z262,Z262⟩,⟨(R u87 Z1193 87),(R Z5064 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2218 43),(R Z5742 u93 93),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 Z3193 126),(R Z7179 u16 16),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4596,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1477,(R (R Z5178 u78 78) u112 112),Z1477,Z1477⟩,⟨(R u45 Z2334 45),Z6070,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R (R Z7338 u16 16) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R Z692 u16 16),(R Z4794 u112 112),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1754,(R Z5319 u102 102),Z1754,Z1754⟩,⟨Z2628,(R Z6774 u16 16),Z2628,Z2628⟩,⟨Z3724,Z7484,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R (R Z7757 u28 28) u92 92),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),Z4959,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,(R (R Z5655 u93 93) u102 102),Z2021,Z2021⟩,⟨Z2946,(R Z6977 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z318,(R Z4340 u102 102),Z318,Z318⟩,⟨(R Z1227 u56 56),(R Z5087 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2239 107),Z5771,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3260 u128 128),Z7216,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4674 u112 112),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1533,(R Z5214 u102 102),Z1533,Z1533⟩,⟨(R u113 Z2506 113),(R Z6304 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z7362 u16 16),Z3566,Z3566⟩⟩,⟨⟨Z774,Z4843,Z774,Z774⟩,⟨(R u107 Z1830 107),(R Z5374 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u120 Z2672 120),(R (R Z6829 u28 28) u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3794,(R Z7567 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z176,(R Z4152 u78 78),Z7791,Z176⟩,⟨Z1107,(R (R Z5004 u93 93) u102 102),Z1107,Z1107⟩,⟨Z2058,(R (R Z5682 u102 102) u112 112),Z2058,Z2058⟩,⟨(R u43 Z3019 43),Z7006,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z353,Z4492,Z353,Z353⟩,⟨(R u26 Z1325 26),(R Z5132 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2272 107),(R (R Z5823 u102 102) u112 112),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3353,(R (R Z7249 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z559,Z4739,Z559,Z559⟩,⟨Z1604,(R (R Z5260 u93 93) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6458 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3618,Z7417,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4865,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R Z5411 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2726 113),(R Z6901 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3860,(R (R Z7593 u28 28) u92 92),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7601,(R u65 Z20 65)⟩,⟨(R u26 Z894 26),Z4873,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1877,(R Z5446 u102 102),Z1877,Z1877⟩,⟨(R Z2759 u62 62),Z6908,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z184,(R Z4166 u78 78),Z184,Z184⟩,⟨Z1112,Z5012,Z1112,Z1112⟩,⟨(R u120 Z2081 120),Z5690,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u107 Z3037 107),Z7023,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z360,Z4510,Z360,Z360⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R (R Z5140 u78 78) u93 93) u102 102),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u45 Z2299 45),(R Z5836 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3375,(R (R Z7254 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4748,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u87 Z1615 87),(R Z5267 u93 93),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2530 49),(R (R Z6538 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7425 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R Z7655 u88 88),(R u1 Z37 1)⟩,⟨Z970,(R Z4909 u78 78),Z970,Z970⟩,⟨(R u109 Z1931 109),Z5466,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6930 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4220,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R Z5042 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2201,(R (R Z5720 u93 93) u112 112),Z2201,Z2201⟩,⟨Z3105,Z7139,Z3105,Z3105⟩⟩,⟨⟨Z397,(R Z4560 u102 102),Z397,Z397⟩,⟨(R Z1407 u92 92),(R Z5162 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R (R Z7320 u16 16) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u45 Z622 45),Z4774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5295,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2587 49),Z6727,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,(R (R Z7448 u28 28) u92 92),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R (R Z7734 u28 28) u92 92),(R u65 Z69 65)⟩,⟨Z1019,Z4936,Z1019,Z1019⟩,⟨Z1997,Z5488,Z1997,Z1997⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6962,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z273,Z4302,Z273,Z273⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5070 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2227 107),Z5754,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z7190 u88 88),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z472,(R Z4624 u102 102),Z472,Z472⟩,⟨Z1491,(R Z5191 u78 78),Z1491,Z1491⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6170 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3517,(R Z7345 u16 16),Z3517,Z3517⟩⟩,⟨⟨(R Z697 u16 16),Z4803,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1779 u102 102),Z5326,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2653 u56 56),Z6788,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3741,(R Z7507 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z139,Z4112,(R (R Z7766 u28 28) u92 92),Z139⟩,⟨Z1096,(R Z4991 u93 93),Z1096,Z1096⟩,⟨Z2043,(R Z5662 u93 93),Z2043,Z2043⟩,⟨(R u126 Z2978 126),(R (R Z6992 u28 28) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z330,Z4358,Z330,Z330⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5094 u78 78) u102 102),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),(R Z5780 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3274 64),(R Z7229 u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4689,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1573,Z5221,Z1573,Z1573⟩,⟨(R u113 Z2512 113),Z6316,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,(R Z7373 u16 16),Z3575,Z3575⟩⟩,⟨⟨Z811,(R Z4850 u93 93),Z811,Z811⟩,⟨Z1847,Z5381,Z1847,Z1847⟩,⟨(R u49 Z2688 49),Z6848,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3813,(R Z7573 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7639 u88 88),(R u65 Z24 65)⟩,⟨(R Z930 u90 90),(R Z4880 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1883,Z5451,Z1883,Z1883⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z6917 u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z188,(R Z4178 u78 78),Z188,Z188⟩,⟨Z1126,Z5018,Z1126,Z1126⟩,⟨(R (R Z2097 u102 102) u112 112),Z5697,(R (R Z2097 u102 102) u112 112),(R (R Z2097 u102 102) u112 112)⟩,⟨(R u107 Z3045 107),(R Z7059 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z369,(R Z4520 u93 93),Z369,Z369⟩,⟨Z1371,(R (R Z5147 u78 78) u93 93),Z1371,Z1371⟩,⟨(R u45 Z2308 45),(R Z5844 u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3392,Z7268,Z3392,Z3392⟩⟩,⟨⟨Z596,(R Z4753 u78 78),Z596,Z596⟩,⟨(R Z1621 u93 93),Z5274,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2551 113),(R (R Z6562 u28 28) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3652,(R Z7430 u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4008 u93 93),(R Z7673 u88 88),(R u1 Z41 1)⟩,⟨Z989,(R (R Z4913 u78 78) u102 102),Z989,Z989⟩,⟨Z1949,Z5472,Z1949,Z1949⟩,⟨(R u120 Z2821 120),(R (R Z6936 u28 28) u92 92),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1186 87),(R Z5050 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2205,(R (R (R Z5727 u93 93) u102 102) u112 112),Z2205,Z2205⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7152,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4570 u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1411 u92 92),(R (R (R Z5167 u78 78) u102 102) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2326 109),Z6044,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R Z7324 u16 16),Z3464,Z3464⟩⟩,⟨⟨(R u45 Z631 45),Z4783,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5304 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6754 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3713,Z7454,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4064,(R (R Z7738 u28 28) u92 92),(R u1 Z89 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4946,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2006,Z5496,Z2006,Z2006⟩,⟨(R u49 Z2902 49),Z6967,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4326 u93 93),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1215,(R (R Z5077 u78 78) u93 93),Z1215,Z1215⟩,⟨(R u107 Z2232 107),Z5760,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7194,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z489,(R Z4640 u102 102),Z489,Z489⟩,⟨Z1521,(R Z5203 u112 112),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6234 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3525,(R (R (R Z7354 u16 16) u28 28) u92 92),Z3525,Z3525⟩⟩,⟨⟨(R Z748 u16 16),Z4807,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1784,(R Z5363 u93 93),Z1784,Z1784⟩,⟨(R u120 Z2661 120),Z6797,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3760,(R (R Z7526 u28 28) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z160,(R Z4130 u78 78),Z7776,Z160⟩,⟨Z1100,Z4995,Z1100,Z1100⟩,⟨Z2048,(R Z5667 u112 112),Z2048,Z2048⟩,⟨(R u126 Z2989 126),(R (R Z6997 u28 28) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z335,(R Z4472 u93 93),Z335,Z335⟩,⟨(R u26 Z1312 26),(R Z5099 u78 78),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2248 43),(R Z5795 u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7234 u88 88),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4700 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1579,(R Z5250 u102 102),Z1579,Z1579⟩,⟨(R u113 Z2516 113),(R (R Z6364 u28 28) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3593,Z7402,Z3593,Z3593⟩⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R Z4856 u93 93),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1856,(R (R Z5392 u102 102) u112 112),Z1856,Z1856⟩,⟨(R u113 Z2712 113),Z6852,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3823,Z7580,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3888,(R (R (R Z7646 u28 28) u88 88) u92 92),(R u65 Z28 65)⟩,⟨(R Z934 u90 90),Z4891,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1887,(R (R Z5456 u93 93) u102 102),Z1887,Z1887⟩,⟨Z2787,(R (R (R Z6922 u16 16) u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z192,Z4194,Z192,Z192⟩,⟨Z1130,Z5026,Z1130,Z1130⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5708 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3076 u28 28),Z7098,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z381,(R (R Z4534 u93 93) u112 112),Z381,Z381⟩,⟨(R Z1383 u28 28),(R Z5151 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2312 45),(R Z5856 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3434,(R Z7296 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z609,(R Z4759 u78 78),Z609,Z609⟩,⟨(R u64 Z1640 64),(R Z5280 u112 112),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3670,Z7435,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u102 102),(R (R Z7690 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z995,(R Z4918 u78 78),Z995,Z995⟩,⟨Z1959,(R Z5476 u112 112),Z1959,Z1959⟩,⟨(R u87 Z2831 87),Z6941,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z255,Z4244,Z255,Z255⟩,⟨(R u87 Z1190 87),(R Z5061 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2213 43),(R Z5737 u93 93),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),(R (R Z7176 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z437 65),Z4586,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R (R Z5173 u78 78) u112 112),Z1471,Z1471⟩,⟨(R u45 Z2330 45),(R (R Z6064 u28 28) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3489,(R (R (R (R Z7333 u16 16) u28 28) u88 88) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u109 Z659 109),Z4790,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1745,(R Z5316 u93 93),Z1745,Z1745⟩,⟨(R u113 Z2614 113),(R Z6768 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z7458,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R (R Z7746 u28 28) u92 92),(R u1 Z104 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4956,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2017,Z5507,Z2017,Z2017⟩,⟨(R u113 Z2934 113),(R Z6973 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4332,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5082 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2236 107),(R Z5767 u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3237,Z7204,Z3237,Z3237⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4664,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1527,(R Z5211 u93 93),Z1527,Z1527⟩,⟨(R u49 Z2490 49),(R Z6261 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3548,(R (R (R Z7358 u16 16) u28 28) u92 92),Z3548,Z3548⟩⟩,⟨⟨Z764,(R Z4838 u93 93),Z764,Z764⟩,⟨(R u107 Z1818 107),(R Z5370 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u120 Z2667 120),(R (R (R Z6819 u28 28) u88 88) u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3764,Z7533,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4146 u78 78) u93 93),Z7783,Z172⟩,⟨Z1104,Z5001,Z1104,Z1104⟩,⟨Z2053,(R Z5675 u112 112),Z2053,Z2053⟩,⟨(R u43 Z3009 43),Z7003,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4484 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1316 26),(R Z5129 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2252 43),(R Z5808 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3327,Z7244,Z3327,Z3327⟩⟩,⟨⟨(R u107 Z556 107),Z4728,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,Z5255,Z1588,Z1588⟩,⟨(R u113 Z2521 113),Z6416,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R (R Z7413 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4861,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,Z5405,Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R (R Z6891 u28 28) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3854,(R (R Z7589 u28 28) u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u78 78),(R (R (R Z7650 u28 28) u88 88) u92 92),(R u65 Z32 65)⟩,⟨(R Z959 u23 23),Z4902,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1892 45),(R Z5461 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6926 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4210 u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,(R Z5033 u102 102),Z1140,Z1140⟩,⟨Z2176,(R (R Z5712 u93 93) u112 112),Z2176,Z2176⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7129 u28 28) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z388,(R Z4550 u93 93),Z388,Z388⟩,⟨Z1398,(R (R Z5157 u78 78) u102 102),Z1398,Z1398⟩,⟨(R u109 Z2317 109),(R (R Z5992 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7303 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R Z615 u92 92),(R Z4765 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5289 u102 102),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2574,(R Z6719 u88 88),Z2574,Z2574⟩,⟨Z3680,(R (R Z7444 u28 28) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u112 112),(R (R Z7695 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z1002,Z4927,Z1002,Z1002⟩,⟨Z1965,(R Z5482 u102 102),Z1965,Z1965⟩,⟨(R u120 Z2872 120),Z6950,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z263,Z4256,Z263,Z263⟩,⟨(R u87 Z1194 87),(R (R Z5065 u78 78) u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2223 43),(R (R Z5744 u93 93) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z3201 126),(R Z7180 u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z455,Z4600,Z455,Z455⟩,⟨Z1487,(R Z5180 u78 78),Z1487,Z1487⟩,⟨(R u45 Z2336 45),Z6072,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R Z7339 u16 16) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z693 u16 16),Z4796,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z5320,Z1755,Z1755⟩,⟨Z2648,Z6779,Z2648,Z2648⟩,⟨Z3733,(R Z7489 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R (R Z7760 u28 28) u92 92),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),Z4960,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2026,(R Z5656 u93 93),Z2026,Z2026⟩,⟨(R u26 Z2956 26),(R Z6978 u88 88),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z321 u23 23),Z4346,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,(R Z5090 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z5773,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3261 u128 128),(R (R Z7217 u28 28) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z512,(R Z4675 u112 112),Z512,Z512⟩,⟨(R u26 Z1536 26),Z5215,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u113 Z2507 113),Z6308,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3569,(R Z7364 u16 16),Z3569,Z3569⟩⟩,⟨⟨Z775,(R Z4844 u112 112),Z775,Z775⟩,⟨Z1833,Z5375,Z1833,Z1833⟩,⟨(R u120 Z2673 120),(R (R Z6839 u28 28) u92 92),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3795,(R (R (R Z7568 u28 28) u88 88) u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z178,(R Z4156 u78 78),Z7819,Z178⟩,⟨Z1108,(R Z5006 u93 93),Z1108,Z1108⟩,⟨Z2060,(R Z5684 u102 102),Z2060,Z2060⟩,⟨(R u107 Z3028 107),Z7007,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z354,(R Z4494 u112 112),Z354,Z354⟩,⟨(R u26 Z1326 26),(R (R Z5133 u78 78) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2276 107),(R Z5825 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3357,(R (R Z7250 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z565,(R Z4740 u93 93),Z565,Z565⟩,⟨Z1605,(R Z5261 u93 93),Z1605,Z1605⟩,⟨(R u49 Z2526 49),(R Z6460 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7418,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4867,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,Z5416,Z1870,Z1870⟩,⟨Z2731,Z6902,Z2731,Z2731⟩,⟨Z3861,(R (R Z7595 u28 28) u92 92),Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36605 ok36605)
