import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26428 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 199017) (lf 5639) (lf 5639)) (node (lf 49108619) (lf 17068231524380) (lf 49108619) (lf 49108619)) (node (lf 5948486421909898250) (lf 11288262494216) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62248619) (lf 6909218880781372) (lf 62248619) (lf 62248619))) (node (node (lf 44899979) (lf 30115938332) (lf 44899979) (lf 44899979)) (node (lf 30700083) (lf 14178781256744) (lf 30700083) (lf 30700083)) (node (lf 108179) (lf 8386818906552334) (lf 108179) (lf 108179)) (lf 16593399697616)) (node (node (lf 6414433838244998) (lf 15420057501768) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5660817894048289818) (lf 16522768597038) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 38427) (lf 16791485081650) (lf 38427) (lf 38427)) (lf 63087)) (node (node (lf 85667) (lf 7895063669542936) (lf 85667) (lf 85667)) (node (lf 11263474171670576) (lf 15421642156108) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 26511909) (lf 12941557526566) (lf 26511909) (lf 26511909)) (lf 198961))) (node (node (node (lf 68101) (lf 213369) (lf 68101) (lf 68101)) (node (lf 31724754084) (lf 16521157978140) (lf 31724754084) (lf 31724754084)) (node (lf 11759150178276366) (lf 8174887233413128) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 63298277) (lf 8319482677219408) (lf 63298277) (lf 63298277))) (node (node (lf 27686409350) (lf 13424769657896) (lf 27686409350) (lf 27686409350)) (node (lf 30689813) (lf 8457466018824232) (lf 30689813) (lf 30689813)) (node (lf 42567) (lf 6203739358644244) (lf 42567) (lf 42567)) (lf 64349909)) (node (node (lf 14863981684872) (lf 10878086297624) (lf 14863981684872) (lf 14863981684872)) (node (lf 96829) (lf 16517131442230) (lf 96829) (lf 96829)) (node (lf 113245) (lf 16386952846444) (lf 113245) (lf 113245)) (lf 201607)) (node (node (lf 31052353159) (lf 14589757504540) (lf 31052353159) (lf 31052353159)) (node (lf 11428729413) (lf 21513676308) (lf 11428729413) (lf 11428729413)) (node (lf 62771943) (lf 6697972791801898) (lf 62771943) (lf 62771943)) (lf 219451))) (node (node (node (lf 69127) (lf 25812567616) (lf 69127) (lf 69127)) (node (lf 8468057615) (lf 15414394379294) (lf 8468057615) (lf 8468057615)) (node (lf 107089) (lf 7331836686534664) (lf 107089) (lf 107089)) (lf 32275025102)) (node (node (lf 40708755) (lf 15417633194038) (lf 40708755) (lf 40708755)) (node (lf 33201942183) (lf 13218583964718) (lf 33201942183) (lf 33201942183)) (node (lf 126663) (lf 8175026282980372) (lf 126663) (lf 126663)) (lf 127609)) (node (node (lf 9998691925767188) (lf 7892177451498520) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 8740695583) (lf 14593515624506) (lf 8740695583) (lf 8740695583)) (node (lf 15491736383696) (lf 8385997225615396) (lf 15491736383696) (lf 15491736383696)) (lf 214297)) (node (node (lf 14103629321) (lf 24979725340) (lf 14103629321) (lf 14103629321)) (node (lf 60658375) (lf 28366106672) (lf 60658375) (lf 60658375)) (node (lf 6489413298765219880) (lf 6909079831214128) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 214345))) (node (node (node (lf 9808654857) (lf 42753052) (lf 9808654857) (lf 9808654857)) (node (lf 63275697) (lf 7894514719031326) (lf 63275697) (lf 63275697)) (node (lf 29663817) (lf 12113701527566) (lf 29663817) (lf 29663817)) (lf 29678161)) (node (node (lf 28493292676) (lf 17067437518906) (lf 28493292676) (lf 28493292676)) (node (lf 17068569) (lf 26863505454) (lf 17068569) (lf 17068569)) (node (lf 56994505) (lf 13078754262052) (lf 56994505) (lf 56994505)) (lf 128755)) (node (node (lf 7824008685366414) (lf 6767926803721240) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954184863) (lf 17068231530560) (lf 25954184863) (lf 25954184863)) (node (lf 124651) (lf 16789594468388) (lf 124651) (lf 124651)) (lf 199973)) (node (node (lf 31319216807) (lf 16517131430940) (lf 31319216807) (lf 31319216807)) (node (lf 31325523593) (lf 11015016163336) (lf 31325523593) (lf 31325523593)) (node (lf 32407655081) (lf 16379155083314) (lf 32407655081) (lf 32407655081)) (lf 210263)))) (node (node (node (node (lf 75397) (lf 209257) (lf 75397) (lf 75397)) (node (lf 49636011) (lf 15420031537180) (lf 49636011) (lf 49636011)) (node (lf 20223557) (lf 6203875186985992) (lf 20223557) (lf 20223557)) (node (lf 65918635) (lf 8386962519522364) (lf 65918635) (lf 65918635))) (node (node (lf 13904191757451) (lf 33337176092) (lf 13904191757451) (lf 13904191757451)) (node (lf 13388309) (lf 6556822717099048) (lf 13388309) (lf 13388309)) (node (lf 6128138514200037396) (lf 11291507836948) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 16593130201264)) (node (node (lf 9857674860046344) (lf 28496930892) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25416263339) (lf 12806270252086) (lf 25416263339) (lf 25416263339)) (node (lf 113363) (lf 31180509240) (lf 113363) (lf 113363)) (lf 62049)) (node (node (lf 10280713976038404) (lf 16513104910360) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25953657505) (lf 17072526508108) (lf 25953657505) (lf 25953657505)) (node (lf 61196965) (lf 6909078489036838) (lf 61196965) (lf 61196965)) (lf 219445))) (node (node (node (lf 18092549) (lf 199555) (lf 18092549) (lf 18092549)) (node (lf 6589011471) (lf 17074673999900) (lf 6589011471) (lf 6589011471)) (node (lf 28105873039) (lf 12937530994696) (lf 28105873039) (lf 28105873039)) (lf 29679183)) (node (node (lf 7689) (lf 15419379335208) (lf 7689) (lf 7689)) (node (lf 7664854567) (lf 7895065817026600) (lf 7664854567) (lf 7664854567)) (node (lf 60951) (lf 6696320571557908) (lf 60951) (lf 60951)) (lf 64342741)) (node (node (lf 8141339) (lf 12802238986264) (lf 8141339) (lf 8141339)) (node (lf 17070621) (lf 13219123986490) (lf 17070621) (lf 17070621)) (node (lf 24422989) (lf 6626091413294116) (lf 24422989) (lf 24422989)) (lf 208131)) (node (node (lf 8104935117636742) (lf 22560657436) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336935760900) (lf 14525349788692) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64872167) (lf 12255703884848) (lf 64872167) (lf 64872167)) (lf 211265))) (node (node (node (lf 37556871) (lf 13424765463576) (lf 37556871) (lf 37556871)) (node (lf 5444222897855679502) (lf 6767927609027614) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 21274189) (lf 8599298724896776) (lf 21274189) (lf 21274189)) (lf 29679213)) (node (node (lf 7400970914441363) (lf 17068650459190) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16929599868054) (lf 15417615608878) (lf 16929599868054) (lf 16929599868054)) (node (lf 111193) (lf 13076581085204) (lf 111193) (lf 111193)) (lf 31773241)) (node (node (lf 19662099985422) (lf 6766964731039768) (lf 19662099985422) (lf 19662099985422)) (node (lf 8471211567) (lf 7895892866672698) (lf 8471211567) (lf 8471211567)) (node (lf 52837) (lf 6697284791723044) (lf 52837) (lf 52837)) (lf 211229)) (node (node (lf 7661177353) (lf 27669322780) (lf 7661177353) (lf 7661177353)) (node (lf 8106588688450694) (lf 28369254456) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489413298764681256) (lf 8386823469955120) (lf 6489413298764681256) (lf 6489413298764681256)) (lf 216397))) (node (node (node (lf 27022135943) (lf 25007256604) (lf 27022135943) (lf 27022135943)) (node (lf 15494707) (lf 7895064474849310) (lf 15494707) (lf 15494707)) (node (lf 32405562063) (lf 8385994272825358) (lf 32405562063) (lf 32405562063)) (lf 29676081)) (node (node (lf 6565383) (lf 26222827584) (lf 6565383) (lf 6565383)) (node (lf 31748633) (lf 17069305270318) (lf 31748633) (lf 31748633)) (node (lf 65389273) (lf 22322114598) (lf 65389273) (lf 65389273)) (lf 65918651)) (node (node (lf 30249665177) (lf 6768201681630232) (lf 30249665177) (lf 30249665177)) (node (lf 13219823971486) (lf 8741143242129472) (lf 13219823971486) (lf 13219823971486)) (node (lf 100003) (lf 8175715625236516) (lf 100003) (lf 100003)) (lf 208165)) (node (node (lf 31317117577) (lf 24984450076) (lf 31317117577) (lf 31317117577)) (node (lf 31329718981) (lf 6624850704607240) (lf 31329718981) (lf 31329718981)) (node (lf 8460291869348008) (lf 8597929972496434) (lf 8460291869348008) (lf 8460291869348008)) (lf 210267)))) (node (node (node (node (lf 75399) (lf 207213) (lf 75399) (lf 75399)) (node (lf 49636005) (lf 28476217372) (lf 49636005) (lf 49636005)) (node (lf 28615245) (lf 7329775102217224) (lf 28615245) (lf 28615245)) (node (lf 12814822679300172) (lf 8317006091683900) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 18427027657732) (lf 13426109218846) (lf 18427027657732) (lf 18427027657732)) (node (lf 16019989) (lf 7049678807921704) (lf 16019989) (lf 16019989)) (node (lf 32939281045) (lf 12253580518420) (lf 32939281045) (lf 32939281045)) (lf 64874163)) (node (node (lf 9857679021582344) (lf 33337176140) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33738815147) (lf 7894517940256822) (lf 33738815147) (lf 33738815147)) (node (lf 114379) (lf 15968193531964) (lf 114379) (lf 114379)) (lf 49729)) (node (node (lf 15690632610948) (lf 11566088993820) (lf 15690632610948) (lf 15690632610948)) (node (lf 25953394848) (lf 18275397640) (lf 25953394848) (lf 25953394848)) (node (lf 64342725) (lf 8386822127777830) (lf 64342725) (lf 64342725)) (lf 214327))) (node (node (node (lf 18106885) (lf 211867) (lf 18106885) (lf 18106885)) (node (lf 14914708015) (lf 7048440515153950) (lf 14914708015) (lf 14914708015)) (node (lf 27836386959) (lf 16785836371976) (lf 27836386959) (lf 27836386959)) (lf 29138479)) (node (node (lf 21241353) (lf 26220194862) (lf 21241353) (lf 21241353)) (node (lf 5588619561984091158) (lf 16515252394024) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 6274932737073172) (lf 111303) (lf 111303)) (lf 31780407)) (node (node (lf 15482395) (lf 14176633763864) (lf 15482395) (lf 15482395)) (node (lf 96955) (lf 8457468434743354) (lf 96955) (lf 96955)) (node (lf 115421) (lf 6274522567693348) (lf 115421) (lf 115421)) (lf 198925)) (node (node (lf 7661178405) (lf 13766462820380) (lf 7661178405) (lf 7661178405)) (node (lf 14595424355460) (lf 29980442686) (lf 14595424355460) (lf 14595424355460)) (node (lf 60657319) (lf 8597242509288496) (lf 60657319) (lf 60657319)) (lf 222127))) (node (node (node (lf 43851399) (lf 14594741413912) (lf 43851399) (lf 43851399)) (node (lf 17064495) (lf 6768202486936606) (lf 17064495) (lf 17064495)) (node (lf 25469519) (lf 12940773718030) (lf 25469519) (lf 25469519)) (lf 15195755089)) (node (node (lf 22295061) (lf 13770116599866) (lf 22295061) (lf 22295061)) (node (lf 14970409) (lf 15418152481838) (lf 14970409) (lf 14970409)) (node (lf 23374361) (lf 6909076073117716) (lf 23374361) (lf 23374361)) (lf 17144231350488)) (node (node (lf 21650812559) (lf 8455814603886616) (lf 21650812559) (lf 21650812559)) (node (lf 16545327) (lf 13769685110848) (lf 16545327) (lf 16545327)) (node (lf 118501) (lf 8315765919867940) (lf 118501) (lf 118501)) (lf 220445)) (node (node (lf 14107828777) (lf 33317477404) (lf 14107828777) (lf 14107828777)) (node (lf 14112033289) (lf 16246165788732) (lf 14112033289) (lf 14112033289)) (node (lf 33481412265) (lf 8599304093605936) (lf 33481412265) (lf 33481412265)) (lf 216399))) (node (node (node (lf 13764332424324) (lf 26886311964) (lf 13764332424324) (lf 13764332424324)) (node (lf 32664022707) (lf 15414394394654) (lf 32664022707) (lf 32664022707)) (node (lf 32267148488) (lf 12938336301070) (lf 32267148488) (lf 32267148488)) (lf 32409246441)) (node (node (lf 41759383) (lf 15419385626688) (lf 41759383) (lf 41759383)) (node (lf 5624718865320136728) (lf 32241653806) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 65385113) (lf 12942925920304) (lf 65385113) (lf 65385113)) (lf 64346813)) (node (node (lf 30115185310) (lf 8738526533284888) (lf 30115185310) (lf 30115185310)) (node (lf 98881) (lf 15420031539272) (lf 98881) (lf 98881)) (node (lf 30724709) (lf 8177090014781476) (lf 30724709) (lf 30724709)) (lf 207143)) (node (node (lf 15965644998792) (lf 16517668303900) (lf 15965644998792) (lf 15965644998792)) (node (lf 31327621769) (lf 8313700577454088) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 8601365946358834) (lf 120427) (lf 120427)) (lf 207763)))) (node (node (node (node (lf 99979) (lf 209263) (lf 99979) (lf 99979)) (node (lf 25279157412) (lf 14596199980060) (lf 25279157412) (lf 25279157412)) (node (lf 10892383759) (lf 7330049980126216) (lf 10892383759) (lf 10892383759)) (node (lf 25028950542412) (lf 8388199470112828) (lf 25028950542412) (lf 25028950542412))) (node (node (lf 20733455) (lf 15419376713758) (lf 20733455) (lf 20733455)) (node (lf 30700053) (lf 7050091124785192) (lf 30700053) (lf 30700053)) (node (lf 8600133718083732) (lf 13490531108884) (lf 8600133718083732) (lf 8600133718083732)) (lf 30729813)) (node (node (lf 29167530633) (lf 17070935568468) (lf 29167530633) (lf 29167530633)) (node (lf 8809175004832938) (lf 7895067696074806) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 128723) (lf 16793095694398) (lf 128723) (lf 128723)) (lf 29672001)) (node (node (lf 5299825684777029154) (lf 13215362726940) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 101059) (lf 15352396292104) (lf 101059) (lf 101059)) (node (lf 29151847) (lf 8597241703982122) (lf 29151847) (lf 29151847)) (lf 205113))) (node (node (node (lf 43330181) (lf 219519) (lf 43330181) (lf 43330181)) (node (lf 14910510631) (lf 8737290388000798) (lf 14910510631) (lf 14910510631)) (node (lf 7825252091006094) (lf 8175711867140104) (lf 7825252091006094) (lf 7825252091006094)) (lf 16524813913294)) (node (node (lf 41521) (lf 13218609922102) (lf 41521) (lf 41521)) (node (lf 25683650199) (lf 8459665042096168) (lf 25683650199) (lf 25683650199)) (node (lf 126675) (lf 12251945788436) (lf 126675) (lf 126675)) (lf 65400503)) (node (node (lf 49100435) (lf 17062862796824) (lf 49100435) (lf 49100435)) (node (lf 8740697647) (lf 7895068232945722) (lf 8740697647) (lf 8740697647)) (node (lf 114335) (lf 6274934884556836) (lf 114335) (lf 114335)) (lf 216337)) (node (node (lf 6587436553) (lf 15415736553500) (lf 6587436553) (lf 6587436553)) (node (lf 101959) (lf 14525085546532) (lf 101959) (lf 101959)) (node (lf 16270021161) (lf 15966568214576) (lf 16270021161) (lf 16270021161)) (lf 209221))) (node (node (node (lf 70153) (lf 21918923804) (lf 70153) (lf 70153)) (node (lf 29655601) (lf 8738527338591262) (lf 29655601) (lf 29655601)) (node (lf 21273161) (lf 6626088460504078) (lf 21273161) (lf 21273161)) (lf 15195742769)) (node (node (lf 20440228996) (lf 15419384053818) (lf 20440228996) (lf 20440228996)) (node (lf 8739122713) (lf 14182002491438) (lf 8739122713) (lf 8739122713)) (node (lf 31765065) (lf 11429486808100) (lf 31765065) (lf 31765065)) (lf 33484820696)) (node (node (lf 25677344399) (lf 14588952206360) (lf 25677344399) (lf 25677344399)) (node (lf 16543263) (lf 14182002497600) (lf 16543263) (lf 16543263)) (node (lf 120551) (lf 13078728568868) (lf 120551) (lf 120551)) (lf 217375)) (node (node (lf 23800925861) (lf 24447577116) (lf 23800925861) (lf 23800925861)) (node (lf 5912387943877872648) (lf 9776433994760) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411241) (lf 12943168139314) (lf 33481411241) (lf 33481411241)) (lf 214357))) (node (node (node (lf 13766483841668) (lf 27700010012) (lf 13766483841668) (lf 13766483841668)) (node (lf 16655124874386) (lf 12529507523624) (lf 16655124874386) (lf 16655124874386)) (node (lf 43603) (lf 6909075267811342) (lf 43603) (lf 43603)) (lf 32408720081)) (node (node (lf 48049811) (lf 17068653080640) (lf 48049811) (lf 48049811)) (node (lf 8471209515) (lf 17070110579758) (lf 8471209515) (lf 8471209515)) (node (lf 47643) (lf 23932727346) (lf 47643) (lf 47643)) (lf 33618507964)) (node (node (lf 20003) (lf 7894513913724952) (lf 20003) (lf 20003)) (node (lf 8740172337) (lf 8459669337063496) (lf 8740172337) (lf 8740172337)) (node (lf 28625477) (lf 6626778876502054) (lf 28625477) (lf 28625477)) (lf 199979)) (node (node (lf 10488934797427722) (lf 14182002491420) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 8177644761352328) (lf 13490527963144) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152811) (lf 16243057784888) (lf 29152811) (lf 29152811)) (lf 220075))))) (node (node (node (node (node (lf 4650039322884967428) (lf 201065) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61699755) (lf 26863505436) (lf 61699755) (lf 61699755)) (node (lf 61710027) (lf 6625950216243208) (lf 61710027) (lf 61710027)) (node (lf 65920747) (lf 7331431348993084) (lf 65920747) (lf 65920747))) (node (node (lf 53288587) (lf 32255041564) (lf 53288587) (lf 53288587)) (node (lf 16016933) (lf 15415736556584) (lf 16016933) (lf 16016933)) (node (lf 109141) (lf 8386956345506830) (lf 109141) (lf 109141)) (lf 16593399697584)) (node (node (lf 78361) (lf 16519569137736) (lf 78361) (lf 78361)) (node (lf 5660817893911712794) (lf 17072526508078) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 63003) (lf 25274906680) (lf 63003) (lf 63003)) (lf 56895)) (node (node (lf 87715) (lf 8739488605966360) (lf 87715) (lf 87715)) (node (lf 25954187953) (lf 16521157978188) (lf 25954187953) (lf 25954187953)) (node (lf 62247653) (lf 13078997004326) (lf 62247653) (lf 62247653)) (lf 201009))) (node (node (node (lf 4613) (lf 214393) (lf 4613) (lf 4613)) (node (lf 31724757156) (lf 17070915889180) (lf 31724757156) (lf 31724757156)) (node (lf 11759150178274318) (lf 6626912288924680) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 123629) (lf 8389851421921360) (lf 123629) (lf 123629))) (node (node (lf 27690344074) (lf 13426111840296) (lf 27690344074) (lf 27690344074)) (node (lf 10844766130430996) (lf 8738940997632040) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 42519) (lf 6274108103346196) (lf 42519) (lf 42519)) (lf 65399525)) (node (node (lf 14864921996424) (lf 11565283686424) (lf 14864921996424) (lf 14864921996424)) (node (lf 17070651) (lf 17066889353270) (lf 17070651) (lf 17070651)) (node (lf 25475669) (lf 6203878945082404) (lf 25475669) (lf 25475669)) (lf 203659)) (node (node (lf 12529537205382) (lf 15414394371100) (lf 12529537205382) (lf 12529537205382)) (node (lf 11428727301) (lf 28361959444) (lf 11428727301) (lf 11428727301)) (node (lf 64869095) (lf 7331291494119466) (lf 64869095) (lf 64869095)) (lf 220475))) (node (node (node (lf 10228231) (lf 21917349912) (lf 10228231) (lf 10228231)) (node (lf 14914706983) (lf 16513910201374) (lf 14914706983) (lf 14914706983)) (node (lf 10892384841) (lf 8177086256685064) (lf 10892384841) (lf 10892384841)) (lf 32139496654)) (node (node (lf 47000211) (lf 15419383005238) (lf 47000211) (lf 47000211)) (node (lf 13081309170838) (lf 13768341875758) (lf 13081309170838) (lf 13081309170838)) (node (lf 102039) (lf 8315763772384276) (lf 102039) (lf 102039)) (lf 31779433)) (node (node (lf 81439) (lf 8455127409114136) (lf 81439) (lf 81439)) (node (lf 17071671) (lf 15418152491066) (lf 17071671) (lf 17071671)) (node (lf 15491736383648) (lf 8597103459721252) (lf 15491736383648) (lf 15491736383648)) (lf 217369)) (node (node (lf 7663276581) (lf 25786604572) (lf 7663276581) (lf 7663276581)) (node (lf 52792967) (lf 29976719408) (lf 52792967) (lf 52792967)) (node (lf 6489131342348980264) (lf 7331292299425840) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 216393))) (node (node (node (lf 4758337233296296964) (lf 51141660) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 32397157033) (lf 8457464676646942) (lf 32397157033) (lf 32397157033)) (node (lf 29672017) (lf 6626775655276558) (lf 29672017) (lf 29672017)) (lf 29678129)) (node (node (lf 28494080644) (lf 17068651507770) (lf 28494080644) (lf 28494080644)) (node (lf 31752761) (lf 14183076237358) (lf 31752761) (lf 31752761)) (node (lf 65385173) (lf 14315704852516) (lf 65385173) (lf 65385173)) (lf 128747)) (node (node (lf 25946308249) (lf 12527365811224) (lf 25946308249) (lf 25946308249)) (node (lf 25684700831) (lf 7895893671979072) (lf 25684700831) (lf 25684700831)) (node (lf 120515) (lf 6697971986495524) (lf 120515) (lf 120515)) (lf 202021)) (node (node (lf 31317118601) (lf 17066889341980) (lf 31317118601) (lf 31317118601)) (node (lf 29180138181) (lf 5991532002289672) (lf 29180138181) (lf 29180138181)) (node (lf 33481396905) (lf 16791473516594) (lf 33481396905) (lf 33481396905)) (lf 214359)))) (node (node (node (node (lf 83589) (lf 199021) (lf 83589) (lf 83589)) (node (lf 62218923) (lf 16519547359260) (lf 62218923) (lf 62218923)) (node (lf 28613195) (lf 11425701448712) (lf 28613195) (lf 28613195)) (node (lf 61707947) (lf 8598068753628220) (lf 61707947) (lf 61707947))) (node (node (lf 14859) (lf 26213899294) (lf 14859) (lf 14859)) (node (lf 30696997) (lf 6767928951204904) (lf 30696997) (lf 30696997)) (node (lf 6128983214411523092) (lf 11428946791444) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 124531)) (node (node (lf 9857679021583380) (lf 28505319500) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 25416263323) (lf 7894105623393334) (lf 25416263323) (lf 25416263323)) (node (lf 113355) (lf 32791128120) (lf 113355) (lf 113355)) (lf 62017)) (node (node (lf 44386949) (lf 17062862821400) (lf 44386949) (lf 44386949)) (node (lf 25953925296) (lf 17074673999948) (lf 25953925296) (lf 25953925296)) (node (lf 64346853) (lf 7331290957248550) (lf 64346853) (lf 64346853)) (lf 220469))) (node (node (node (lf 18949) (lf 201607) (lf 18949) (lf 18949)) (node (lf 14911036971) (lf 11566090571806) (lf 14911036971) (lf 14911036971)) (node (lf 32132931271) (lf 13074970472456) (lf 32132931271) (lf 32132931271)) (lf 29679151)) (node (node (lf 25103) (lf 16515252375587) (lf 25103) (lf 25103)) (node (lf 8470687271) (lf 8458015774642216) (lf 8470687271) (lf 8470687271)) (node (lf 12041175985327126) (lf 8596276678510612) (lf 12041175985327126) (lf 12041175985327126)) (lf 17075377129684)) (node (node (lf 7616019) (lf 13214557419544) (lf 7616019) (lf 7616019)) (node (lf 21723960603676) (lf 7261199774810170) (lf 21723960603676) (lf 21723960603676)) (node (lf 24422941) (lf 6696460157996068) (lf 24422941) (lf 24422941)) (lf 209815)) (node (node (lf 15829951136902) (lf 12529507520540) (lf 15829951136902) (lf 15829951136902)) (node (lf 30791799493) (lf 29973626916) (lf 30791799493) (lf 30791799493)) (node (lf 62770887) (lf 6626917657633840) (lf 62770887) (lf 62770887)) (lf 213313))) (node (node (node (lf 43848327) (lf 13425302336536) (lf 43848327) (lf 43848327)) (node (lf 90673) (lf 7049402587835422) (lf 90673) (lf 90673)) (node (lf 13040393801) (lf 11015017736206) (lf 13040393801) (lf 13040393801)) (lf 15195757137)) (node (node (lf 76309) (lf 13219146793018) (lf 76309) (lf 76309)) (node (lf 16930540702870) (lf 17066889341998) (lf 16930540702870) (lf 16930540702870)) (node (lf 25473621) (lf 14313536385044) (lf 25473621) (lf 25473621)) (lf 6777679273082794040)) (node (node (lf 19662099983374) (lf 11565293129752) (lf 19662099983374) (lf 19662099983374)) (node (lf 8471211551) (lf 8459667458015290) (lf 8471211551) (lf 8471211551)) (node (lf 54885) (lf 6908391025828900) (lf 54885) (lf 54885)) (lf 212253)) (node (node (lf 14107824677) (lf 28476202012) (lf 14107824677) (lf 14107824677)) (node (lf 102985) (lf 31197024312) (lf 102985) (lf 102985)) (node (lf 33483510503) (lf 8177091625394224) (lf 33483510503) (lf 33483510503)) (lf 210255))) (node (node (node (lf 22722974341) (lf 26221245468) (lf 22722974341) (lf 22722974341)) (node (lf 14444051) (lf 8458014432464926) (lf 14444051) (lf 14444051)) (node (lf 32405562057) (lf 12251140482062) (lf 32405562057) (lf 32405562057)) (lf 15194169905)) (node (node (lf 14430743) (lf 14594341644352) (lf 14430743) (lf 14430743)) (node (lf 8739115545) (lf 27669338158) (lf 8739115545) (lf 8739115545)) (node (lf 59093657) (lf 12941583743014) (lf 59093657) (lf 59093657)) (lf 65923821)) (node (node (lf 25812090008) (lf 12802243720216) (lf 25812090008) (lf 25812090008)) (node (lf 25819968670) (lf 8742242753765440) (lf 25819968670) (lf 25819968670)) (node (lf 8530729332999330) (lf 8316453114640420) (lf 8530729332999330) (lf 8530729332999330)) (lf 197927)) (node (node (lf 31319216777) (lf 14181197181980) (lf 31319216777) (lf 31319216777)) (node (lf 31325522569) (lf 6906325683415048) (lf 31325522569) (lf 31325522569)) (node (lf 8741766846058664) (lf 8598067411450930) (lf 8741766846058664) (lf 8741766846058664)) (lf 212315)))) (node (node (node (node (lf 83591) (lf 209261) (lf 83591) (lf 83591)) (node (lf 62218917) (lf 30089975836) (lf 62218917) (lf 62218917)) (node (lf 28613189) (lf 8174200038640648) (lf 28613189) (lf 28613189)) (node (lf 25028950545508) (lf 8387374836385852) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 73231) (lf 26213914654) (lf 73231) (lf 73231)) (node (lf 30702137) (lf 12804391203880) (lf 30702137) (lf 30702137)) (node (lf 8600134121530564) (lf 21513662484) (lf 8600134121530564) (lf 8600134121530564)) (lf 65922739)) (node (node (lf 21649239701) (lf 15420862808142) (lf 21649239701) (lf 21649239701)) (node (lf 25145726619) (lf 8457467897872438) (lf 25145726619) (lf 25145726619)) (node (lf 128735) (lf 16243071440956) (lf 128735) (lf 128735)) (lf 31777377)) (node (node (lf 85543) (lf 21218475036) (lf 85543) (lf 85543)) (node (lf 35395) (lf 14525078206472) (lf 35395) (lf 35395)) (node (lf 64342693) (lf 8177090283216934) (lf 64342693) (lf 64342693)) (lf 217399))) (node (node (node (lf 39129733) (lf 213375) (lf 39129733) (lf 39129733)) (node (lf 14911036943) (lf 11566098436126) (lf 14911036943) (lf 14911036943)) (node (lf 32132404879) (lf 6697968228399112) (lf 32132404879) (lf 32132404879)) (lf 6597218146260130862)) (node (node (lf 21258767) (lf 26894700590) (lf 21258767) (lf 21258767)) (node (lf 5588619149531696150) (lf 17065010305064) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 126681) (lf 12114506833940) (lf 126681) (lf 126681)) (lf 60983)) (node (node (lf 41760403) (lf 14588952197144) (lf 41760403) (lf 41760403)) (node (lf 99005) (lf 8738943413551162) (lf 99005) (lf 99005)) (node (lf 113365) (lf 11704337454116) (lf 113365) (lf 113365)) (lf 203021)) (node (node (lf 5513169417) (lf 22568521756) (lf 5513169417) (lf 5513169417)) (node (lf 15694935983236) (lf 32807665780) (lf 15694935983236) (lf 15694935983236)) (node (lf 8671741968485542) (lf 12942899703856) (lf 8671741968485542) (lf 8671741968485542)) (lf 198981))) (node (node (node (lf 52240007) (lf 15419375140888) (lf 52240007) (lf 52240007)) (node (lf 29647407) (lf 12803049026590) (lf 29647407) (lf 29647407)) (node (lf 29663823) (lf 6274107298039822) (lf 29663823) (lf 29663823)) (lf 15195755057)) (node (node (lf 22297109) (lf 26221254714) (lf 22297109) (lf 22297109)) (node (lf 14970393) (lf 16517668303918) (lf 14970393) (lf 14970393)) (node (lf 25473609) (lf 8175713477752852) (lf 25473609) (lf 25473609)) (lf 33484826856)) (node (node (lf 25677872791) (lf 8737289582694424) (lf 25677872791) (lf 25677872791)) (node (lf 16545311) (lf 7472856570040384) (lf 16545311) (lf 16545311)) (node (lf 120549) (lf 8386134664569892) (lf 120549) (lf 120549)) (lf 210207)) (node (node (lf 14105727497) (lf 12806265531420) (lf 14105727497) (lf 14105727497)) (node (lf 14114132489) (lf 16247776401468) (lf 14114132489) (lf 14114132489)) (node (lf 31333388969) (lf 8319478382252080) (lf 31333388969) (lf 31333388969)) (lf 221519))) (node (node (node (lf 13766479907972) (lf 26894700572) (lf 13766479907972) (lf 13766479907972)) (node (lf 12806297306258) (lf 16513910216734) (lf 12806297306258) (lf 12806297306258)) (node (lf 32271082190) (lf 13075775778830) (lf 32271082190) (lf 32271082190)) (lf 32409244369)) (node (node (lf 40185479) (lf 16518487007296) (lf 40185479) (lf 40185479)) (node (lf 95803) (lf 33317492782) (lf 95803) (lf 95803)) (node (lf 47699) (lf 15966582919216) (lf 47699) (lf 47699)) (lf 64338621)) (node (node (lf 30115185304) (lf 7050088977301528) (lf 30115185304) (lf 30115185304)) (node (lf 8740696625) (lf 16519547361352) (lf 8740696625) (lf 8740696625)) (node (lf 27576901) (lf 8599302482993188) (lf 27576901) (lf 27576901)) (lf 208167)) (node (node (lf 15966585310344) (lf 17067426214940) (lf 15966585310344) (lf 15966585310344)) (node (lf 8177645701663940) (lf 8384069322156040) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29153899) (lf 13081949796408) (lf 29153899) (lf 29153899)) (lf 211297)))) (node (node (node (node (lf 83603) (lf 216433) (lf 83603) (lf 83603)) (node (lf 16243075667108) (lf 16520352668700) (lf 16243075667108) (lf 16243075667108)) (node (lf 14918915599) (lf 12112896221192) (lf 14918915599) (lf 14918915599)) (node (lf 63298283) (lf 8319479992864828) (lf 63298283) (lf 63298283))) (node (node (lf 10615537167) (lf 16514593382430) (lf 10615537167) (lf 10615537167)) (node (lf 16009749) (lf 13216708067368) (lf 16009749) (lf 16009749)) (node (lf 45639) (lf 15964432289812) (lf 45639) (lf 45639)) (lf 31779413)) (node (node (lf 11015690987656) (lf 16522790363232) (lf 11015690987656) (lf 11015690987656)) (node (lf 8809175004832922) (lf 14180660320310) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 128715) (lf 16381584137284) (lf 128715) (lf 128715)) (lf 26404414603328)) (node (node (lf 5299825134215644166) (lf 13765120637980) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102083) (lf 29972569102) (lf 102083) (lf 102083)) (node (lf 27577895) (lf 12942094397482) (lf 27577895) (lf 27577895)) (lf 210235))) (node (node (node (lf 51718789) (lf 221567) (lf 51718789) (lf 51718789)) (node (lf 8468059663) (lf 12528165346334) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252632206) (lf 8316449356544008) (lf 8389164252632206) (lf 8389164252632206)) (lf 32275027174)) (node (node (lf 21258761) (lf 13426115510326) (lf 21258761) (lf 21258761)) (node (lf 24608853655) (lf 8741140020903976) (lf 24608853655) (lf 24608853655)) (node (lf 108183) (lf 6626913899537428) (lf 108183) (lf 108183)) (lf 64874167)) (node (node (lf 49100427) (lf 5921852599843864) (lf 49100427) (lf 49100427)) (node (lf 8740697631) (lf 8458018190561338) (lf 8740697631) (lf 8740697631)) (node (lf 115297) (lf 12116654317604) (lf 115297) (lf 115297)) (lf 220433)) (node (node (lf 14105727527) (lf 16515252375580) (lf 14105727527) (lf 14105727527)) (node (lf 20746823) (lf 15972892200996) (lf 20746823) (lf 20746823)) (node (lf 15194165801) (lf 16378886647856) (lf 15194165801) (lf 15194165801)) (lf 209223))) (node (node (node (lf 10760713) (lf 26213891100) (lf 10760713) (lf 10760713)) (node (lf 10703754299202600) (lf 13215365890078) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 25469517) (lf 6696457205206030) (lf 25469517) (lf 25469517)) (lf 29678185)) (node (node (lf 14588969297028) (lf 16517668303907) (lf 14588969297028) (lf 14588969297028)) (node (lf 7664849433) (lf 15418957791278) (lf 7664849433) (lf 7664849433)) (node (lf 23368217) (lf 12254120535076) (lf 23368217) (lf 23368217)) (lf 33484296408)) (node (node (lf 7821947101064334) (lf 15413589072920) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 16539167) (lf 14594320930880) (lf 16539167) (lf 16539167)) (node (lf 124647) (lf 14315683868708) (lf 124647) (lf 124647)) (lf 218399)) (node (node (lf 22726658697) (lf 14180660309020) (lf 22726658697) (lf 22726658697)) (node (lf 5912387943877871624) (lf 6624438387743752) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 31332864681) (lf 13080607617074) (lf 31332864681) (lf 31332864681)) (lf 217429))) (node (node (node (lf 22027) (lf 28496930844) (lf 22027) (lf 22027)) (node (lf 16020019) (lf 12804386479144) (lf 16020019) (lf 16020019)) (node (lf 109267) (lf 7331287736023054) (lf 109267) (lf 109267)) (lf 32408720049)) (node (node (lf 41758343) (lf 26894702664) (lf 41758343) (lf 41758343)) (node (lf 5658706694147429402) (lf 15421642156078) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 42571) (lf 12943194355762) (lf 42571) (lf 42571)) (lf 33616410812)) (node (node (lf 22051) (lf 8457463871340568) (lf 22051) (lf 22051)) (node (lf 17070649) (lf 14596199980108) (lf 17070649) (lf 17070649)) (node (lf 28625445) (lf 8174891259944998) (lf 28625445) (lf 28625445)) (lf 203051)) (node (node (lf 10492234943714850) (lf 14594320924700) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8177645701663880) (lf 14315161690120) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 16380497262648) (lf 62773995) (lf 62773995)) (lf 221537))))) (node (node (node (node (node (lf 69253) (lf 202089) (lf 69253) (lf 69253)) (node (lf 16105366963338) (lf 14183076237340) (lf 16105366963338) (lf 16105366963338)) (node (lf 16108059722890) (lf 7329637663262728) (lf 16108059722890) (lf 16108059722890)) (node (lf 62772939) (lf 8175856285416508) (lf 62772939) (lf 62772939))) (node (node (lf 44906123) (lf 32263430172) (lf 44906123) (lf 44906123)) (node (lf 16016917) (lf 16515252378664) (lf 16016917) (lf 16016917)) (node (lf 15725791765) (lf 7331837491841038) (lf 15725791765) (lf 15725791765)) (lf 16593399685296)) (node (node (lf 7656974857) (lf 17069324955720) (lf 7656974857) (lf 7656974857)) (node (lf 25685227187) (lf 17074673999918) (lf 25685227187) (lf 25685227187)) (node (lf 12182188888462362) (lf 25543343160) (lf 12182188888462362) (lf 12182188888462362)) (lf 26267245665342)) (node (node (lf 91811) (lf 14588952221720) (lf 91811) (lf 91811)) (node (lf 25954187937) (lf 17070915889228) (lf 25954187937) (lf 25954187937)) (node (lf 64344805) (lf 15965226037286) (lf 64344805) (lf 64344805)) (lf 203057))) (node (node (node (lf 5509637) (lf 215971) (lf 5509637) (lf 5509637)) (node (lf 6589011495) (lf 16522768597020) (lf 6589011495) (lf 6589011495)) (node (lf 11759150042745870) (lf 7330599735944200) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 121573) (lf 8390126299830352) (lf 121573) (lf 121573))) (node (node (lf 27690344070) (lf 13770111881256) (lf 27690344070) (lf 27690344070)) (node (lf 10844766130423828) (lf 13766463885352) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 60999) (lf 11289873106964) (lf 60999) (lf 60999)) (lf 65399509)) (node (node (lf 14864921995400) (lf 20413167640) (lf 14864921995400) (lf 14864921995400)) (node (lf 8740173341) (lf 7895480012938294) (lf 8740173341) (lf 8740173341)) (node (lf 25475661) (lf 6274247689784356) (lf 25475661) (lf 25475661)) (lf 206083)) (node (node (lf 15829951401634) (lf 16513910193180) (lf 15829951401634) (lf 15829951401634)) (node (lf 5839625836689654788) (lf 14523470733332) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 61198023) (lf 8175716430542890) (lf 61198023) (lf 61198023)) (lf 198973))) (node (node (node (lf 10231303) (lf 26212317208) (lf 10231303) (lf 10231303)) (node (lf 14910508559) (lf 17063668112414) (lf 14910508559) (lf 14910508559)) (node (lf 13040393805) (lf 8317823746088968) (lf 13040393805) (lf 13040393805)) (lf 123505)) (node (node (lf 47001235) (lf 16517144830006) (lf 47001235) (lf 47001235)) (node (lf 16930540709030) (lf 24447577134) (lf 16930540709030) (lf 16930540709030)) (node (lf 126615) (lf 8597238751192084) (lf 126615) (lf 126615)) (lf 31779385)) (node (node (lf 19657937923086) (lf 11565285265432) (lf 19657937923086) (lf 19657937923086)) (node (lf 17071663) (lf 16517668313146) (lf 17071663) (lf 17071663)) (node (lf 15491736379552) (lf 12254093272100) (lf 15491736379552) (lf 15491736379552)) (lf 218393)) (node (node (lf 6587435529) (lf 26862443548) (lf 6587435529) (lf 6587435529)) (node (lf 60661447) (lf 14525088692272) (lf 60661447) (lf 60661447)) (node (lf 6489412817325690920) (lf 8175717235849264) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 221513))) (node (node (node (lf 22722974343) (lf 24470383644) (lf 22722974343) (lf 22722974343)) (node (lf 32262677160) (lf 13765121708062) (lf 32262677160) (lf 32262677160)) (node (lf 30253883081) (lf 6697144399978510) (lf 30253883081) (lf 30253883081)) (lf 15195218481)) (node (node (lf 77335) (lf 13770118172736) (lf 77335) (lf 77335)) (node (lf 14963225) (lf 14595394670638) (lf 14963225) (lf 14963225)) (node (lf 56994457) (lf 15964972306468) (lf 56994457) (lf 56994457)) (lf 128699)) (node (node (lf 30241275545) (lf 7893826718952472) (lf 30241275545) (lf 30241275545)) (node (lf 13219823971486) (lf 8458843629594688) (lf 13219823971486) (lf 13219823971486)) (node (lf 120483) (lf 6909078220601380) (lf 120483) (lf 120483)) (lf 204069)) (node (node (lf 23800924809) (lf 13219120837660) (lf 23800924809) (lf 23800924809)) (node (lf 31327621829) (lf 6202638236395528) (lf 31327621829) (lf 31327621829)) (node (lf 8742248285587656) (lf 6697973865543730) (lf 8742248285587656) (lf 8742248285587656)) (lf 217431)))) (node (node (node (node (lf 99973) (lf 200045) (lf 99973) (lf 99973)) (node (lf 49632933) (lf 17069305270300) (lf 49632933) (lf 49632933)) (node (lf 14651005509) (lf 6626087655197704) (lf 14651005509) (lf 14651005509)) (node (lf 8812479994762410) (lf 7331843665856572) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 14853) (lf 12528863702046) (lf 14853) (lf 14853)) (node (lf 30696981) (lf 7893828866436136) (lf 30696981) (lf 30696981)) (node (lf 32940337813) (lf 11703824700436) (lf 32940337813) (lf 32940337813)) (lf 30729779)) (node (node (lf 5047131659050690568) (lf 30115938380) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 25684698795) (lf 13218587115574) (lf 25684698795) (lf 25684698795)) (node (lf 128733) (lf 13494292351036) (lf 128733) (lf 128733)) (lf 57953)) (node (node (lf 60117669) (lf 7895888303269912) (lf 60117669) (lf 60117669)) (node (lf 25953925280) (lf 8742247048732768) (lf 25953925280) (lf 25953925280)) (node (lf 62245573) (lf 8175715893671974) (lf 62245573) (lf 62245573)) (lf 210231))) (node (node (node (lf 35333) (lf 213919) (lf 35333) (lf 35333)) (node (lf 6589009423) (lf 6555859302240286) (lf 6589009423) (lf 6589009423)) (node (lf 28105870991) (lf 14311925772296) (lf 28105870991) (lf 28105870991)) (lf 15195741743)) (node (node (lf 41487) (lf 16515252389416) (lf 41487) (lf 41487)) (node (lf 5586648824694721558) (lf 14591099705384) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111315) (lf 6274245542300692) (lf 111315) (lf 111315)) (lf 126583)) (node (node (lf 7616011) (lf 13764315330584) (lf 7616011) (lf 7616011)) (node (lf 50690747) (lf 7472306008916026) (lf 50690747) (lf 50690747)) (node (lf 24418845) (lf 7329778860313636) (lf 24418845) (lf 24418845)) (lf 222127)) (node (node (lf 86569) (lf 12804386476060) (lf 86569) (lf 86569)) (node (lf 28641168005) (lf 29977296946) (lf 28641168005) (lf 28641168005)) (node (lf 62770855) (lf 7330605104653360) (lf 62770855) (lf 62770855)) (lf 215361))) (node (node (node (lf 52236935) (lf 13426107645976) (lf 52236935) (lf 52236935)) (node (lf 8737021481) (lf 12528171117598) (lf 8737021481) (lf 8737021481)) (node (lf 15187877449) (lf 6624851509913614) (lf 15187877449) (lf 15187877449)) (lf 15195757105)) (node (node (lf 7614997) (lf 13426116558906) (lf 7614997) (lf 7614997)) (node (lf 8668436843023510) (lf 13219120837678) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374409) (lf 16787446984724) (lf 23374409) (lf 23374409)) (lf 33485089513)) (node (node (lf 10066995192540174) (lf 7470652178059288) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 16545335) (lf 8741142436823098) (lf 16545335) (lf 16545335)) (node (lf 54887) (lf 7330603494040612) (lf 54887) (lf 54887)) (lf 215325)) (node (node (lf 14103628297) (lf 30089960476) (lf 14103628297) (lf 14103628297)) (node (lf 14114132549) (lf 15971287879740) (lf 14114132549) (lf 14114132549)) (node (lf 32407670441) (lf 8317829114798128) (lf 32407670441) (lf 32407670441)) (lf 213327))) (node (node (node (lf 27022144137) (lf 25812566044) (lf 27022144137) (lf 27022144137)) (node (lf 15449482771) (lf 8739489411272734) (lf 15449482771) (lf 15449482771)) (node (lf 16522794081480) (lf 6626913094231054) (lf 16522794081480) (lf 16522794081480)) (lf 29663793)) (node (node (lf 14433815) (lf 14594751899712) (lf 14433815) (lf 14433815)) (node (lf 16257413673) (lf 28476217390) (lf 16257413673) (lf 16257413673)) (node (lf 65385161) (lf 15965240741926) (lf 65385161) (lf 65385161)) (lf 65923773)) (node (node (lf 30107057304) (lf 7894101596861464) (lf 30107057304) (lf 30107057304)) (node (lf 25819966622) (lf 14183076239432) (lf 25819966622) (lf 25819966622)) (node (lf 117349) (lf 8386821859342372) (lf 117349) (lf 117349)) (lf 200999)) (node (node (lf 12117354301576) (lf 14593515615260) (lf 12117354301576) (lf 12117354301576)) (node (lf 31329723081) (lf 7328538151626760) (lf 31329723081) (lf 31329723081)) (node (lf 8742248285573288) (lf 8599304362041394) (lf 8742248285573288) (lf 8742248285573288)) (lf 218459)))) (node (node (node (node (lf 99975) (lf 201071) (lf 99975) (lf 99975)) (node (lf 62225073) (lf 32241653788) (lf 62225073) (lf 62225073)) (node (lf 5984586550283113540) (lf 11700579357704) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12814822679300172) (lf 8177093236006972) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 12336655) (lf 14594742986782) (lf 12336655) (lf 12336655)) (node (lf 14961173) (lf 7894103744345128) (lf 14961173) (lf 14961173)) (node (lf 7755433910044820) (lf 12940775290900) (lf 7755433910044820) (lf 7755433910044820)) (lf 8813030826419378)) (node (node (lf 21649239689) (lf 15421668114516) (lf 21649239689) (lf 21649239689)) (node (lf 33737762475) (lf 13768342933558) (lf 33737762475) (lf 33737762475)) (node (lf 114331) (lf 16380510395452) (lf 114331) (lf 114331)) (lf 31777345)) (node (node (lf 7394316839) (lf 12528165338140) (lf 7394316839) (lf 7394316839)) (node (lf 36419) (lf 15349711927304) (lf 36419) (lf 36419)) (node (lf 60132005) (lf 6626779413372970) (lf 60132005) (lf 60132005)) (lf 219447))) (node (node (node (lf 43324037) (lf 215423) (lf 43324037) (lf 43324037)) (node (lf 8468059687) (lf 7892865451577374) (lf 8468059687) (lf 8468059687)) (node (lf 32132402831) (lf 6909074462504968) (lf 32132402831) (lf 32132402831)) (lf 32409245391)) (node (node (lf 25097) (lf 51157038) (lf 25097) (lf 25097)) (node (lf 5588619561984085014) (lf 8458428091505704) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111255) (lf 6626776460582932) (lf 111255) (lf 111255)) (lf 65400563)) (node (node (lf 41760395) (lf 15413589063704) (lf 41760395) (lf 41760395)) (node (lf 97855) (lf 13768879804474) (lf 97855) (lf 97855)) (node (lf 115423) (lf 6626366291203108) (lf 115423) (lf 115423)) (lf 206093)) (node (node (lf 14103629349) (lf 14178781253660) (lf 14103629349) (lf 14103629349)) (node (lf 8036632260609156) (lf 15348108648484) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 13080339181616) (lf 119401) (lf 119401)) (lf 200005))) (node (node (node (lf 43855495) (lf 16518886776856) (lf 43855495) (lf 43855495)) (node (lf 17064489) (lf 7894102402167838) (lf 17064489) (lf 17064489)) (node (lf 13040392777) (lf 6625951021549582) (lf 13040392777) (lf 13040392777)) (lf 29679185)) (node (node (lf 28628560531) (lf 14594750326842) (lf 28628560531) (lf 28628560531)) (node (lf 31748663) (lf 17067426214958) (lf 31748663) (lf 31748663)) (node (lf 31769177) (lf 8316450967156756) (lf 31769177) (lf 31769177)) (lf 33484826840)) (node (node (lf 25677872783) (lf 12527360039960) (lf 25677872783) (lf 25677872783)) (node (lf 8470158879) (lf 7895069038252096) (lf 8470158879) (lf 8470158879)) (node (lf 124645) (lf 8597240898675748) (lf 124645) (lf 124645)) (lf 213279)) (node (node (lf 14107824649) (lf 13218583964700) (lf 14107824649) (lf 14107824649)) (node (lf 5912387943877872708) (lf 16385220598864) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 33483510501) (lf 8389847126954032) (lf 33483510501) (lf 33483510501)) (lf 211285))) (node (node (node (lf 7048439726935172) (lf 42768412) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 16655125669538) (lf 17063668127774) (lf 16655125669538) (lf 16655125669538)) (node (lf 16522794081480) (lf 15962004811790) (lf 16522794081480) (lf 16522794081480)) (lf 32409244337)) (node (node (lf 48050839) (lf 16518897262656) (lf 48050839) (lf 48050839)) (node (lf 8471737899) (lf 14596199980078) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 16241460828208) (lf 47691) (lf 47691)) (lf 33618516188)) (node (node (lf 83491) (lf 13214560583704) (lf 83491) (lf 83491)) (node (lf 17071673) (lf 17069305272392) (lf 17071673) (lf 17071673)) (node (lf 27576869) (lf 6626366559638566) (lf 27576869) (lf 27576869)) (lf 216361)) (node (node (lf 15966585309320) (lf 13769684058140) (lf 15966585309320) (lf 15966585309320)) (node (lf 7614145052117128) (lf 21510516744) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28628523) (lf 14318905096248) (lf 28628523) (lf 28628523)) (lf 213345)))) (node (node (node (node (lf 99987) (lf 218023) (lf 99987) (lf 99987)) (node (lf 31721608356) (lf 17070110579740) (lf 31721608356) (lf 31721608356)) (node (lf 11759150178276422) (lf 6626774849970184) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 121579) (lf 8389848737566780) (lf 121579) (lf 121579))) (node (node (lf 21243958406) (lf 16518888349726) (lf 21243958406) (lf 21243958406)) (node (lf 30702117) (lf 7472303592996904) (lf 30702117) (lf 30702117)) (node (lf 61017) (lf 16239310198804) (lf 61017) (lf 61017)) (lf 30722645)) (node (node (lf 7610840062175368) (lf 17072546181216) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8809175004828826) (lf 14592978753590) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128667) (lf 16248977021032) (lf 128667) (lf 128667)) (lf 197891)) (node (node (lf 5299825683971458054) (lf 21226339356) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 104131) (lf 15349981936654) (lf 104131) (lf 104131)) (node (lf 29150759) (lf 15965762908202) (lf 29150759) (lf 29150759)) (lf 212283))) (node (node (node (lf 51726981) (lf 201089) (lf 51726981) (lf 51726981)) (node (lf 14914706987) (lf 12803044301854) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252630158) (lf 8386818101245960) (lf 8389164252630158) (lf 8389164252630158)) (lf 16524813913294)) (node (node (lf 18702447680520) (lf 13770115551286) (lf 18702447680520) (lf 18702447680520)) (node (lf 33199842983) (lf 8742239532539944) (lf 33199842983) (lf 33199842983)) (node (lf 114375) (lf 6697282644239380) (lf 114375) (lf 114375)) (lf 64868023)) (node (node (lf 12803069781130) (lf 6766277536267288) (lf 12803069781130) (lf 12803069781130)) (node (lf 17071675) (lf 8739493169369146) (lf 17071675) (lf 17071675)) (node (lf 24202299093072) (lf 6626778608066596) (lf 24202299093072) (lf 24202299093072)) (lf 211225)) (node (node (lf 7661178377) (lf 17065010286620) (lf 7661178377) (lf 7661178377)) (node (lf 5876288089845695494) (lf 29974097958) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16267907625) (lf 16791205081136) (lf 16267907625) (lf 16267907625)) (lf 211273))) (node (node (node (lf 19149321) (lf 22591328284) (lf 19149321) (lf 19149321)) (node (lf 50684585) (lf 7261196016713758) (lf 50684585) (lf 50684585)) (node (lf 29663821) (lf 6626363338413070) (lf 29663821) (lf 29663821)) (lf 15195230801)) (node (node (lf 28494080658) (lf 16517668308538) (lf 28494080658) (lf 28494080658)) (node (lf 16255315481) (lf 16518473613358) (lf 16255315481) (lf 16255315481)) (node (lf 31765017) (lf 22053679140) (lf 31765017) (lf 31765017)) (lf 128635)) (node (node (lf 7824008820896918) (lf 16513104895000) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 25954186935) (lf 15418957797440) (lf 25954186935) (lf 25954186935)) (node (lf 118467) (lf 15964957601828) (lf 118467) (lf 118467)) (lf 220447)) (node (node (lf 31317118629) (lf 14592978742300) (lf 31317118629) (lf 31317118629)) (node (lf 31325523653) (lf 6694807132445704) (lf 31325523653) (lf 31325523653)) (node (lf 33483510473) (lf 14317562916914) (lf 33483510473) (lf 33483510473)) (lf 218453))) (node (node (node (lf 11279883) (lf 28505319452) (lf 11279883) (lf 11279883)) (node (lf 14968357) (lf 13216704912424) (lf 14968357) (lf 14968357)) (node (lf 108227) (lf 8175712672446478) (lf 108227) (lf 108227)) (lf 32408707761)) (node (node (lf 48053911) (lf 14183106911304) (lf 48053911) (lf 48053911)) (node (lf 5660817894048293930) (lf 16521157978158) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 42523) (lf 13080633310258) (lf 42523) (lf 42523)) (lf 17212680288444)) (node (node (lf 26147) (lf 13764316401688) (lf 26147) (lf 26147)) (node (lf 17070641) (lf 16520352668748) (lf 17070641) (lf 17070641)) (node (lf 30722629) (lf 12254361707558) (lf 30722629) (lf 30722629)) (lf 208171)) (node (node (lf 10492233332311050) (lf 15418957791260) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177645701662856) (lf 5851894024521736) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 16792815695928) (lf 65919723) (lf 65919723)) (lf 197987))))) (node (node (node (node (node (lf 71301) (lf 207209) (lf 71301) (lf 71301)) (node (lf 46487205) (lf 14595394670620) (lf 46487205) (lf 46487205)) (node (lf 14649955909) (lf 8174062599686152) (lf 14649955909) (lf 14649955909)) (node (lf 62772907) (lf 8316593774820412) (lf 62772907) (lf 62772907))) (node (node (lf 53302923) (lf 33328787484) (lf 53302923) (lf 53302923)) (node (lf 30702131) (lf 17065010289704) (lf 30702131) (lf 30702131)) (node (lf 6128983214411523140) (lf 8388193296097294) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 16593398636720)) (node (node (lf 9855475836790792) (lf 27700010060) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25685227163) (lf 6768205708162102) (lf 25685227163) (lf 25685227163)) (node (lf 114397) (lf 27959271480) (lf 114397) (lf 114397)) (lf 62065)) (node (node (lf 84517) (lf 15413589088280) (lf 84517) (lf 84517)) (node (lf 25954181793) (lf 16522768597068) (lf 25954181793) (lf 25954181793)) (node (lf 61196997) (lf 6697972254930982) (lf 61196997) (lf 61196997)) (lf 211253))) (node (node (node (lf 9703941) (lf 221561) (lf 9703941) (lf 9703941)) (node (lf 8468586027) (lf 17072526508060) (lf 8468586027) (lf 8468586027)) (node (lf 32132931275) (lf 8597237140579336) (lf 32132931275) (lf 32132931275)) (node (lf 122479) (lf 8390129521055848) (lf 122479) (lf 122479))) (node (node (lf 14177456166022) (lf 15415754145832) (lf 14177456166022) (lf 14177456166022)) (node (lf 93751) (lf 7472853348814888) (lf 93751) (lf 93751)) (node (lf 36375) (lf 6625951826855956) (lf 36375) (lf 36375)) (lf 33484557013)) (node (node (lf 79387) (lf 12527360030744) (lf 79387) (lf 79387)) (node (lf 16021021) (lf 7050093540704314) (lf 16021021) (lf 16021021)) (node (lf 25475613) (lf 11429459545124) (lf 25475613) (lf 25475613)) (lf 207763)) (node (node (lf 15828072088710) (lf 17063668104220) (lf 15828072088710) (lf 15828072088710)) (node (lf 5840188786643076100) (lf 28358766612) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61197991) (lf 8386822664648746) (lf 61197991) (lf 61197991)) (lf 209815))) (node (node (node (lf 18632199) (lf 21917359128) (lf 18632199) (lf 18632199)) (node (lf 14914706959) (lf 6556821374921758) (lf 14914706959) (lf 14914706959)) (node (lf 15187877453) (lf 8388192490790920) (lf 15187877453) (lf 15187877453)) (lf 15195757161)) (node (node (lf 47003283) (lf 16518894641206) (lf 47003283) (lf 47003283)) (node (lf 16930540709014) (lf 14592978742318) (lf 16930540709014) (lf 16930540709014)) (node (lf 8670640303869078) (lf 12939141607444) (lf 8670640303869078) (lf 8670640303869078)) (lf 16271069753)) (node (node (lf 19662099985430) (lf 6415121007530008) (lf 19662099985430) (lf 19662099985430)) (node (lf 17071647) (lf 17067426224186) (lf 17071647) (lf 17071647)) (node (lf 15491735330976) (lf 6626916047021092) (lf 15491735330976) (lf 15491735330976)) (lf 220441)) (node (node (lf 14105727525) (lf 19946524) (lf 14105727525) (lf 14105727525)) (node (lf 60657287) (lf 15972895346736) (lf 60657287) (lf 60657287)) (node (lf 6489413298765205544) (lf 8316454725253168) (lf 6489413298765205544) (lf 6489413298765205544)) (lf 209227))) (node (node (node (lf 27017941639) (lf 26220194844) (lf 27017941639) (lf 27017941639)) (node (lf 91699) (lf 7261745772531742) (lf 91699) (lf 91699)) (node (lf 32401366729) (lf 7330463102296078) (lf 32401366729) (lf 32401366729)) (lf 29676113)) (node (node (lf 8139287) (lf 25812572224) (lf 8139287) (lf 8139287)) (node (lf 31748649) (lf 15420031537198) (lf 31748649) (lf 31748649)) (node (lf 59093705) (lf 16789606033444) (lf 59093705) (lf 59093705)) (lf 65922747)) (node (node (lf 30249665183) (lf 8456776676568088) (lf 30249665183) (lf 30249665183)) (node (lf 25819968694) (lf 8459668263321664) (lf 25819968694) (lf 25819968694)) (node (lf 124611) (lf 7331290688813092) (lf 124611) (lf 124611)) (lf 207141)) (node (node (lf 31319216805) (lf 13768878748700) (lf 31319216805) (lf 31319216805)) (node (lf 28104297097) (lf 10188750858248) (lf 28104297097) (lf 28104297097)) (node (lf 8742248285587624) (lf 8386823738390578) (lf 8742248285587624) (lf 8742248285587624)) (lf 221527)))) (node (node (node (node (lf 71303) (lf 203117) (lf 71303) (lf 71303)) (node (lf 62215845) (lf 27669338140) (lf 62215845) (lf 62215845)) (node (lf 21273157) (lf 6696456399899656) (lf 21273157) (lf 21273157)) (node (lf 121453) (lf 8176268602279996) (lf 121453) (lf 121453))) (node (node (lf 39453) (lf 13424767036446) (lf 39453) (lf 39453)) (node (lf 16020005) (lf 6768203829113896) (lf 16020005) (lf 16020005)) (node (lf 32941386389) (lf 12116141563924) (lf 32941386389) (lf 32941386389)) (lf 64349875)) (node (node (lf 9857679021583368) (lf 32263430220) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25684694683) (lf 7472305472045110) (lf 25684694683) (lf 25684694683)) (node (lf 113307) (lf 14318926078012) (lf 113307) (lf 113307)) (lf 57921)) (node (node (lf 60115589) (lf 8459662894612504) (lf 60115589) (lf 60115589)) (node (lf 25953919136) (lf 14519709476872) (lf 25953919136) (lf 25953919136)) (node (lf 62245541) (lf 8316453383075878) (lf 62245541) (lf 62245541)) (lf 213303))) (node (node (node (lf 9710085) (lf 210303) (lf 9710085) (lf 9710085)) (node (lf 14911036967) (lf 6766965536346142) (lf 14911036967) (lf 14911036967)) (node (lf 32132931215) (lf 15961199505416) (lf 32132931215) (lf 32132931215)) (lf 29152847)) (node (node (lf 12852745) (lf 16518890971176) (lf 12852745) (lf 12852745)) (node (lf 5588619561984091174) (lf 15415736571944) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 114393) (lf 6626089265810452) (lf 114393) (lf 114393)) (lf 62071)) (node (node (lf 15481371) (lf 20421031960) (lf 15481371) (lf 15481371)) (node (lf 50690747) (lf 7894518477127738) (lf 50690747) (lf 50690747)) (node (lf 59095765) (lf 8174203796737060) (lf 59095765) (lf 59095765)) (lf 206089)) (node (node (lf 6587436581) (lf 13216704909340) (lf 6587436581) (lf 6587436581)) (node (lf 15696547384002) (lf 41985592) (lf 15696547384002) (lf 15696547384002)) (node (lf 64868007) (lf 8386136275182640) (lf 64868007) (lf 64868007)) (lf 220481))) (node (node (node (lf 39657095) (lf 26212341784) (lf 39657095) (lf 39657095)) (node (lf 12869161) (lf 7893827524258846) (lf 12869161) (lf 12869161)) (node (lf 21274185) (lf 21512089614) (lf 21274185) (lf 21274185)) (lf 29679209)) (node (node (lf 11416121877) (lf 13768902611002) (lf 11416121877) (lf 11416121877)) (node (lf 17068599) (lf 24984450094) (lf 17068599) (lf 17068599)) (node (lf 31765077) (lf 6697969839011860) (lf 31765077) (lf 31765077)) (lf 33484559065)) (node (node (lf 21650814607) (lf 7892864646271000) (lf 21650814607) (lf 21650814607)) (node (lf 8471207455) (lf 8742241948459066) (lf 8471207455) (lf 8471207455)) (node (lf 6381115388755739682) (lf 8175028430464036) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 218397)) (node (node (lf 7663276553) (lf 32241638428) (lf 7663276553) (lf 7663276553)) (node (lf 10890807817) (lf 15972898492476) (lf 10890807817) (lf 10890807817)) (node (lf 33481412297) (lf 8388197859500080) (lf 33481412297) (lf 33481412297)) (lf 215375))) (node (node (node (lf 11565309168772) (lf 26222821404) (lf 11565309168772) (lf 11565309168772)) (node (lf 25146779283) (lf 14589757528094) (lf 25146779283) (lf 25146779283)) (node (lf 30119664840) (lf 8597237945885710) (lf 30119664840) (lf 30119664840)) (lf 6633282059200667696)) (node (node (lf 40185491) (lf 15418975371328) (lf 40185491) (lf 40185491)) (node (lf 16255308313) (lf 30089975854) (lf 16255308313) (lf 16255308313)) (node (lf 56988313) (lf 12942120613930) (lf 56988313) (lf 56988313)) (lf 64346845)) (node (node (lf 15418974878872) (lf 8457051554477080) (lf 15418974878872) (lf 15418974878872)) (node (lf 25684438174) (lf 14595394672712) (lf 25684438174) (lf 25684438174)) (node (lf 28627557) (lf 8597928093448228) (lf 28627557) (lf 28627557)) (lf 202023)) (node (node (lf 15966585310372) (lf 15418152481820) (lf 15966585310372) (lf 15966585310372)) (node (lf 29180138121) (lf 8172963088050184) (lf 29180138121) (lf 29180138121)) (node (lf 8742248285049000) (lf 8601228507404338) (lf 8742248285049000) (lf 8742248285049000)) (lf 221531)))) (node (node (node (node (lf 75403) (lf 205711) (lf 75403) (lf 75403)) (node (lf 62225061) (lf 33317492764) (lf 62225061) (lf 62225061)) (node (lf 106063) (lf 6626362533106696) (lf 106063) (lf 106063)) (node (lf 25028547102796) (lf 8317830725410876) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 20725263) (lf 15415081746462) (lf 20725263) (lf 20725263)) (node (lf 30700069) (lf 8457053701960744) (lf 30700069) (lf 30700069)) (node (lf 8600134121530516) (lf 13078214245396) (lf 8600134121530516) (lf 8600134121530516)) (lf 125557)) (node (node (lf 21649238665) (lf 16521179750484) (lf 21649238665) (lf 21649238665)) (node (lf 6697975103968410) (lf 7261748993757238) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 108235) (lf 16792827258940) (lf 108235) (lf 108235)) (lf 31769153)) (node (node (lf 5298136284355380230) (lf 12803044293660) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 38467) (lf 14527762571272) (lf 38467) (lf 38467)) (node (lf 118375) (lf 12254898578474) (lf 118375) (lf 118375)) (lf 198969))) (node (node (node (lf 51712645) (lf 217471) (lf 51712645) (lf 51712645)) (node (lf 6319525391) (lf 8455815409192990) (lf 6319525391) (lf 6319525391)) (node (lf 8389164252632262) (lf 7331286930716680) (lf 8389164252632262) (lf 8389164252632262)) (lf 32409243343)) (node (node (lf 41481) (lf 28505319470) (lf 41481) (lf 41481)) (node (lf 25683650215) (lf 8458840408369192) (lf 25683650215) (lf 25683650215)) (node (lf 108231) (lf 6908251439390740) (lf 108231) (lf 108231)) (lf 65400551)) (node (node (lf 49102491) (lf 16513104885784) (lf 49102491) (lf 49102491)) (node (lf 8740697655) (lf 7261749530628154) (lf 8740697655) (lf 8740697655)) (node (lf 114383) (lf 8596691142857764) (lf 114383) (lf 114383)) (lf 211217)) (node (node (lf 7663276583) (lf 14591099686940) (lf 7663276583) (lf 7663276583)) (node (lf 15696546595972) (lf 29973573668) (lf 15696546595972) (lf 15696546595972)) (node (lf 16270021193) (lf 14317294481456) (lf 16270021193) (lf 16270021193)) (lf 202053))) (node (node (node (lf 52252295) (lf 17068642594840) (lf 52252295) (lf 52252295)) (node (lf 29647401) (lf 8457052359783454) (lf 29647401) (lf 29647401)) (node (lf 15187876425) (lf 11426506755086) (lf 15187876425) (lf 15187876425)) (lf 29679153)) (node (node (lf 28628560517) (lf 15418170064954) (lf 28628560517) (lf 28628560517)) (node (lf 8739122729) (lf 25789759534) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 8597925945964564) (lf 25473561) (lf 25473561)) (lf 17144231350488)) (node (node (lf 25677346447) (lf 20421041176) (lf 25677346447) (lf 25677346447)) (node (lf 16543279) (lf 8458018995867712) (lf 16543279) (lf 16543279)) (node (lf 117443) (lf 12941289091108) (lf 117443) (lf 117443)) (lf 215327)) (node (node (lf 5335924988247820296) (lf 13768341875740) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 5911824443228325896) (lf 5217063493704712) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481411273) (lf 8390122004863024) (lf 33481411273) (lf 33481411273)) (lf 212309))) (node (node (node (lf 13766483841670) (lf 51157020) (lf 13766483841670) (lf 13766483841670)) (node (lf 16654588003474) (lf 8742238190362654) (lf 16654588003474) (lf 16654588003474)) (node (lf 32271082184) (lf 6697969033705486) (lf 32271082184) (lf 32271082184)) (lf 32409232049)) (node (node (lf 41758355) (lf 17068242825280) (lf 41758355) (lf 41758355)) (node (lf 8202774059) (lf 16520352668718) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 16378899782704) (lf 63069) (lf 63069)) (lf 33618516156)) (node (node (lf 18979) (lf 7472301445513240) (lf 18979) (lf 18979)) (node (lf 17071665) (lf 8458432386473032) (lf 17071665) (lf 17071665)) (node (lf 30726757) (lf 12116922753062) (lf 30726757) (lf 30726757)) (lf 197931)) (node (node (lf 87595) (lf 25789759516) (lf 87595) (lf 87595)) (node (lf 8177095005538440) (lf 12940772145160) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29152843) (lf 15968178829368) (lf 29152843) (lf 29152843)) (lf 215393)))) (node (node (node (node (lf 6836920372497540) (lf 203659) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31724757162) (lf 15421642156060) (lf 31724757162) (lf 31724757162)) (node (lf 11757088458443790) (lf 7330462296989704) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 63298277) (lf 8390123615475772) (lf 63298277) (lf 63298277))) (node (node (lf 14177456166022) (lf 17068644167710) (lf 14177456166022) (lf 14177456166022)) (node (lf 30702101) (lf 7894516061208616) (lf 30702101) (lf 30702101)) (node (lf 45591) (lf 16789066016788) (lf 45591) (lf 45591)) (lf 65399539)) (node (node (lf 14864921996436) (lf 17074693664880) (lf 14864921996436) (lf 14864921996436)) (node (lf 8809037429298330) (lf 15417615620150) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 8811378329097370) (lf 16386415975528) (lf 8811378329097370) (lf 8811378329097370)) (lf 199555)) (node (node (lf 31052354215) (lf 14177439071260) (lf 31052354215) (lf 31052354215)) (node (lf 100933) (lf 15352397864974) (lf 100933) (lf 100933)) (node (lf 27037223) (lf 16790399774762) (lf 27037223) (lf 27037223)) (lf 215355))) (node (node (node (lf 13491068014725) (lf 203137) (lf 13491068014725) (lf 13491068014725)) (node (lf 14910510607) (lf 13215362735134) (lf 14910510607) (lf 14910510607)) (node (lf 8389164117101710) (lf 7331424369671176) (lf 8389164117101710) (lf 8389164117101710)) (lf 32275027150)) (node (node (lf 39660179) (lf 26220206134) (lf 39660179) (lf 39660179)) (node (lf 25683644055) (lf 12806265531438) (lf 25683644055) (lf 25683644055)) (node (lf 126687) (lf 7330601346556948) (lf 126687) (lf 126687)) (lf 17075645566134)) (node (node (lf 16005653) (lf 7047752515075096) (lf 16005653) (lf 16005653)) (node (lf 8740695599) (lf 14181197191226) (lf 8740695599) (lf 8740695599)) (node (lf 30257029793) (lf 8174890991509540) (lf 30257029793) (lf 30257029793)) (lf 213273)) (node (node (lf 14107824679) (lf 24441805852) (lf 14107824679) (lf 14107824679)) (node (lf 54366919) (lf 15352405205034) (lf 54366919) (lf 54366919)) (node (lf 6489413298765219912) (lf 6697973597108272) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 213321))) (node (node (node (lf 19157513) (lf 26216517660) (lf 19157513) (lf 19157513)) (node (lf 63267497) (lf 7472302250819614) (lf 63267497) (lf 63267497)) (node (lf 25469513) (lf 7330050785432590) (lf 25469513) (lf 25469513)) (lf 15195230769)) (node (node (lf 14588969297028) (lf 16518895689786) (lf 14588969297028) (lf 14588969297028)) (node (lf 17068585) (lf 17068231524398) (lf 17068585) (lf 17068585)) (node (lf 59093717) (lf 12941315307556) (lf 59093717) (lf 59093717)) (lf 63035)) (node (node (lf 7824008820894862) (lf 17062862806040) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 25954186911) (lf 16518473619520) (lf 25954186911) (lf 25954186911)) (node (lf 118435) (lf 16377276035108) (lf 118435) (lf 118435)) (lf 198949)) (node (node (lf 23800925833) (lf 15417615608860) (lf 23800925833) (lf 23800925833)) (node (lf 31327621831) (lf 7328125834763272) (lf 31327621831) (lf 31327621831)) (node (lf 33483510441) (lf 16241715605554) (lf 33483510441) (lf 33483510441)) (lf 221525))) (node (node (node (lf 40705675) (lf 30107549724) (lf 40705675) (lf 40705675)) (node (lf 14968341) (lf 22568524840) (lf 14968341) (lf 14968341)) (node (lf 124627) (lf 8316450161850382) (lf 124627) (lf 124627)) (lf 32407659185)) (node (node (lf 48049799) (lf 14595423774792) (lf 48049799) (lf 48049799)) (node (lf 5660817894048293914) (lf 17070915889198) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 63051) (lf 14317583900722) (lf 63051) (lf 63051)) (lf 32811104444)) (node (node (lf 84643) (lf 7472851201331224) (lf 84643) (lf 84643)) (node (lf 17068593) (lf 17070110579788) (lf 17068593) (lf 17068593)) (node (lf 30722597) (lf 6697285060158502) (lf 30722597) (lf 30722597)) (lf 216367)) (node (node (lf 10492234942923786) (lf 16518473613340) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 20748875) (lf 6274106492733448) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 16795500060728) (lf 62248651) (lf 62248651)) (lf 207203))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f68626246814a60c85ee61b80f610b988a2fa985a17c987e0c5831a09f983e0bf972e5cc8f2e3b583ba6218ade32f8c2a4058e3e3bb83fa11484565ef988e0288b5a0d5857e16086f23d28d5636c89e20714f4b3448ac231d4ed760c8bea72183fa3bb8e3e3c09d05246c41a61b8ed62469849395ce564094ed73b581864084ed7189814a17982fe748462b4148ed5189c2fe0bd82fa60c984a3d2985a0c6841a61b852214997da62481867388d1e1008406186862a1899d193d2c2f660c841e1b9c1221b99891052c14a0bf8f4a2c7832210b807261b902374497d93d2c14a2ca98821c982fe62281226248aee1d286e660c8f4a0c8804201c97da03d88267338e620ff4f4b052812262486e660c874a6228aee2ca988209f983e2c4988632f8e6b03d882673283fd2cac2fe01e8b2a0c84e4f2bb8c2f2098c2d1d2c122624988a2fa98321b9c41a1b94123622827e0bf8b260c8804201e807262097da1d281222fa9ce51d2dd1e62241236228af2209872630a901e4088e463938f6e39a8752069812203d9ce5052c27e60f835a052984a3d2985a13d84fe140874a61b97da62498320c5842e740988a3bb8ef22fa8e3e3908f024058eda3cb9d2612d8c2a1678a922b7833262183ba6085d2709f9d1f331983d742d01630a4edf3918edd3d2c14a612827e60f891a60c9c860ee985a62184f613f850261b97da624807210b988a03d8ade32f8bea0ff8eee38f901630a8f2f2099cba620491b616874b13d841a61b46f3246892226387ee1cd80a621a8b561e446e7747986d0fdcbea0fd414b6169d3674297da0bf814a7158d1e6248526198986d052dd2660c831a74297da06180720d6827e60f854e74b9d023bb8e3e3c08f2e3d28f661b9842e61b85261bc989212d814a36085e208181b11becbfa2ff8a3d052cc8a09f983e5bb890624886fa620811e04687263348cae1d29886623879605246e7749983209f9d2e7408eee38f8f0274d835a60f988a74f986e182987e1b99d3974fd88a0d6827e60f86f274eccc612d5d2f60c9d2e60f5d37749983274297da061827e60f82fe73884e6624985a149986e10b988a03d8bea0ff8eee3bc8e3e3908f023b68d2674bdc86113856e61f4d2761681860bf84f23498ace13980720d6827e60f9d2e74cc3ba15b988661f8cbe1b984b574bc54e5cb9732608832e020808a00f97be04180fe28f8a660705d2774297da06182fe106986e7499d237389d21749c41a61b831a186862a18984021019d263479d2174aced64148f01749d86e7469d236249d1f1499859746c2fe715818601c972e5cc9d161ce8a3e24781c1745cad600f83422b5803e35e81fe1655d0b7429ce760c841a7395d131489859743c02e10084f11bec6fa1955d0b61683ee09f983e148986e10b988a03d8bea0ff8eee38f8f024059d060ee98862b78cbe3095d070d6983e7218cc61bf84b5740c0f60fc5cff4158ef173ecde26225cf73988f4973cc73201e8b2a1d95cef1cc807a2ca876973ac73201e8b2a1db4e634148eed09fc426108840e622986e60c827e39898826169ce65f69cea0708922149989173ac18613d9849739d85a148986d734c2aa0b54e67299892d398c05a109988a2098af21c9842261b840e60c827e03d8bea0bd82fe39883222aa8b266248c2e405901e38f8e463bb8f6e0ff875217985ee242984a73497d9398c42662288262bc842210398322fa82fe0ec83ce608985a6218b363988e3e4058c2d398d88a2bc872603d8bea0bd986e3bb8ffa0ff8a9e17985ee345984a13c818614897d909fc0f62fa82f60bf8012010807a01c98825f687262bc882609f81223988e6638f8e463bb8f6e0ff875217985ee242984a6249ce334784f1737c70e5fd5cdb407903e3b15cd70618d1e18484f1734c18613c5ccf3988f6604881a61d45ccb30a8eee4149015731c8265b05c8339b96fb4188ea5052cb427204147051801e05256ef3478d555b6d6fa5b696e622496ed5b6c8ba22996d95bec8c222c889e5be5cc32f283ce2c1844172fc95e25680fe0418a3d536c10230084092f7cbde51894da2dc94d53e1d03a3e15c87608983e11298312f7cbde51c8b6e51b4bdf2dd8b7a53b4bdb2f78aa22f647d329a88f626f898d1eec7d21ee898d31ecc0e31e4dd372d8c711fecdd23738ad509adc860b0826a00f47ef1fe89621fb5cbb1cc89222c8876d72dcc0a3018a3d72cc9de0905caf277824572acfea2e4d05a3eb4b8f2e48a922e35ca73ec904a3a65ca33a5905a3fa5c9f35b8d6a3718ad5726c2d24cc5c973728df9604d81260d837e6104c83303840931fcc822ac8c7d724c21e723cea64188e7941cc9e209146333ad8ff241c424b097864e17f4237092896a08d462f18c8a3a18b5c8b2fa8c25721c1ee09982c1720cb0a2f25c7f0949c5d71ecc3a3128ad571dc26e0ae5c73167866e71bc4d21585c6b2608966719c0da1fc5c6313486461515c5f1a09c5b076828d715c18613b5c530bb8311) (ReplayFast.packedGroup 6 0x744c95639e90623f0588b14390623c685613a9d88a3a95d0f26b8262741c0f20a35d0311f9b9173fc8f624b5cfb23d8925739c25e1928281737c282734ce5a39f5ccf09481ce30b828d03cdc8e08540ef03b800a03c5ccb2988df172ec8b60c45c870698ef571fc19e3bdc8f23bd4eb71348eb60928ff23d05893278823d623c5a6158588b4188fe5620ca721b081fa0ae587f2788ed95cbc9a223c972d616cd72612c9da2ee8db1417d062417583f2ee8d1160cc15208458230878522084580b1b181fa71d4f2f29a8f2d5fdc676098828d5f6c7b63ebcfae4168f7d3bbc9e23bb57bf06982813ecd04a3ec573341690655cbc916085903f3eb905a39f50273eb905a3aa4f2f2748e3d3bdc9163ec904a3a682813bbc2c6078823d3b6c1ea08f4ed736a8ec734f8d462b54ebf3fc8eb53a2dca20a04e5b4168e9538fca622a14def0949c7e30bc2822b8cea64188e912b2c9c636a431326b8a79018c0620c44a972d88b5e26347bb3038c751b2cae23618b8115ecaca2ac80960d3456f3fc8e89113c04238f984910acb062f343f73b1903e4078c25010c42a6168122602804215b9831017cb4e37b404339686ca61f805e60f844e179805e60f8122602985a0e182ee14a852e5f69892010857a0c48ebe4148eee0fd9cf915ec12215e98091b2c60a3964613276898d17ac9e2090457b2c08db6620456f1848ed913ccd2236a442b6168122602852a14b97da2469891017ce5a1049832048980a0bb842a62280562bd985a01798860e583123b1903e4078a95017c4f2396841260c8122602805610a988a2fa8af6017985a0bb972e5cc857a182870615b98220d883123b1903e40786ca1ee8c2e620456f0c2856e2d383c20d2457b396841260c985a0c2987e5fd85ea60884763b544f3396841260c805e616830a259898a348824206184f2715860a15e97f660846cb07885721b247bb2c387321ee875e1d989ca01d8241246c30a2464ed739197bd139c30a74384090ffcbf6110427f2fc847e03e83f9017c05e60884e6028827e616812260283fe3b64e472d383c20c7427f616830a048980a0d6839609f834d0ffced660c80f6048980a015842a6228bea2bd985a0c282ee0c48ebe4148eee0ff85e63cb9ce214b9891139c05e6088ed660c830a5ef8ef611d847e61f988e15b8b5a0d58022391986e18284e53bdced660c80fa61681226028eda01798223b59832616812260282ee10a85ea622856e1c18af62fa80560fe8ef640f8ec60c485be1689581017ced660c985a048980a0d897f640997be03e846e022852a14b851e5f6989261b8d1e01757f7048980a61f846a3b685eb048980a0bb842a17a9889409dcde73497f5408c186402c30a1394f672d08c753d2c30a13c4f2f048980a616818614a97d93bcca5e24b4edb147986d3b5c412396d86e391c122602851e6164e433988ebd2bfc62a3af45eb2fa80f617a8e620fe4a9732d9c890cbcc8e2a5405f061830a048980a0bb9c5613c854e17986120cb98323b69cfe0fc4043048980a010806201798825f6892206181c12a5cbe630945eb03d8122602805661f82ee3af8afe0fe83f22a58bea17a9c52622986e10a8f492bfcafe6088ef23908eda3af8122602805661f812260282ee3919c522a483321559859391c12260283626164e3b270898d2bfcebe048980a015830238e98862d38e3e6128afe7148e466208ed66228e5a0d681226028d1e3cb8cf63d2d83e0e198593cbcb062f38bd236787ea1cd9c793b5c726048980a3af8056714835a4058f662fa814a2098e4e322874e62487962c28bd1391c1226028e46624985a14a97da0618e8f01d89220704e470488e466024e5b6248e4714b98592bfc1226028af62bf8b0262298926208d1e1cc9c7938fc12260284fa6164e3b3af812260280562ba9c520e5985936dc07672e4da7369896636d4dff40f900909dc27609c803d37bc0a20d54d2738e8005118c46212d42b30ac81392b6d03e407490b3968e8d1dbcb12344474b37b8a1a37f46e702b898d189cb422f445f32d08bcd17bc7321db414b2fa82f603d8826052431f028834d09fcb4e621414b73283f9048c2fe189814a17985f20c78322004827e6248122738841e10b984a60c85ee61b427f17c82fe0c7832201c97da01080122ca98821c9862605285e609f8afa146853e612986e139841a10b9d2e60c988a1d280f620983fa3989ccd0c7c5f22c786e660c827e60f8b12621988a32f8b26624874a0c78ada2a88b2a620872618982fe01680f62098c2a405901e38f8e463bb8f6e0fe87527218906242834e5f686f300881c117cd85a17c984a189814a17982fe1bc988a10b986e14885265f69892246c18673846f317c984a2469832189814a179827e0bf8bea03d86f262485325f681861399d2e0fe8eee3bc8e3e3908f023b68d251bcc91a60c85f261280f62fa835a189814a179827e60f82fe34784ea74b83fa3bb8e3e3c09d3274145f3616850262484fe)) (q (ReplayFast.packedGroup 6 0x2583dd7bec9ce2358a8d7bdcdca37d5ef374b90617bbc1d616e9d5d5f6c74229497da7815eeb1a99e257b9c1ce04b8212799ce827995ee32ef8da57b7c77604b9ede7995cc373089157b7cf821ec4a872738a857b6c73e06589297b5c94e0875ed30cf8d7a2d95c87721820d7b3c0920385ecb0389ec700881b17b0cfa23ac5ebf068972d7aed05a1fc5eb740f820d7acc9563e187b17abc80631a886d7aac26e0b05ea700b81b11edc7b63ebcfae2435e673ab8f9e7995ea31df88717a7ddba7a6de1e37c501b07585a608741ff07f90197a5c9d22a05e9307382520a2483b75988397a3c742781882a3e48fb578cca521d09e327815e8b26f8e3d7a1c2b609b86cd7a0c74264c5e7f2da8dad792cb221d95dd72988a89414ca5a0679d5e1d090513f3ce4a3f35d4b2c38765730d03e0845c9b29789be2a05c87362891571fc7fe20e5c630ee8591418ca4e0c4505b2608db1415c0761d9505340f9e05412c9da2f187f22608dad411c77e1f9503b019806e24a503307f809b026898d40bcb162c68da226087e5406c1f200f50132e59d493ffdcc22f64e6b2bc8e693feca567214ff32959c7d09aca7209a4fe33599dd53f7c59e7184b0314f9e49018cb02018432f2b7832d3d8c2ca72643370bc83350ccc2f20cc43fb0bd83f90fcc2f60fc474f1c9874d1d4c7261d4491723c8915243c8f22434f473d88f453c5cf623c54fcb3fc8fc93a7cff23a74f6b4158f693b0d0563b04fdb41590193e4d03a3e44e7340e8e713bad03a3ba4e534128e513f1d04a4114f8f4168f8d3d3d0623f14f374188f35200cf4e200477b3d387793f5cf4e40c4fd33d390113dccf4e3dc4e5f3f88e5d3ccd02e3cc4a9f4148a9d349d0523494a9f3fe8a9d3f3cffe2a74a0b3f78a093f2cfda2824fc73f48a093e3cfd628249573f289553ddcfce2554e533f18955200cf8e200477b3dd8779001ce520015e7b2cd833b0bc833979dc1e20ae47572998755783c9e2783405f0c0805d09fc2f609f431f0c0831d536c30653656ef2c996ed738c30a7384c830c18c810c8c2fe0c8475f1cc875d1dac7321da4d2b23f8d29064c90206443530c083510d5c3020d54a8b29a8a892a1ca6a2a14a8329a8a810d3c3020d3434b0c083490d1c3020d1493323d893124ac8f624a480b1ce88091d8c7321d847671cc876521cca6e21c4a8f29a8a8d1e4c7361e4440b0c1840921dca6e21d486f29b886d21eca6e21e487f29b887d13bc30a13b44eb0c284e9715c30a7155e7307a90710afca720af42b729c82b50aeca720ae5da31b19da1391c3023915e6f36a8da676e8d6a75242c329c82c179ac7822635e670a29e63280883d797c9ae0879d2e0c45d0f0739d0d796c9da2ee8da1795cab62f35e5307585691d5c8f63548755793ca6e1df898d792c5321509aad1f0c7c22635e4716d81d65cb4f6f19a86352b6cada3db5e432da9e3f34b8da578ecb122f45e3707a824178ccfae1ea50434108d9578bdcde0835e2b0b29809789c1ce0a35e23295819e7395e1f3718dc22b54f834128f81244c8f20679ce67298911786c0c21759e11785cad63b18d6a3685dc330f9dc177edce677e87013a8cf623a85e13295819e0839cd27394e974168e967675df72989df5770cc362b557332989d6d16bc5ae7704f3b5cc8f393adc25e3ad8fb9783cd7236c5e0b36f869a7564f7b0888f79781c8f22445e030668a5634d972d77fc19a2959ccd77ece5a3d55df729a82d62a15df31dd87b177bc22239b4e672718e653bdca563bd5deb2788da9779cdb22d2898d392c0063f88e49778cb062b55ddf073821524bc8f6299892d776c0b60874fbb1ac9c593e5cff23ee4e773d88e75088d0623e5420f088893e0835dd71ab9da9774ca6275cca6a0b29d71773ca0627b8281772ce823d64e6723d8e65771c8f226781a634d8a562455dc3126867e1c0503740e903576fc96a2628da976ecd6e2e58da172adcaa29e49272638da22ee87911d5c7562495db70b9980976cc19a5cb4e673528e65757c9a27575daf2089b1d604daf60ea981176ac32a15a4eff40e8efd769dcd20855da329c81fa09b82c1767c25e193819a0a05d9b06a803d765cd422b5458b0698a5634d8ef5161c5862628589764c1ce5cb5d8f07a89ca08f5d8b2868a1e18d580b29c9809761ca6a75c5d832178145410cb924105d7f098856217f8f1f3c79d7b4168f3975dc8f21d0890d3c6d0623c65d732758a853f0d0623f0895524bc9ca24b5d6f29a88d62738a8175ac50666e4f5f3d88f5d759d06e3e8d03a3e85d6302e821d757c19e0854e3f29a8e3d71bcd6216a9c6d756c4d20925d5714c8211754cb4e2f45d4f35c8da9752cbaa7508ad5746c65e7465d4702e8211750cc363718de971dca7271d5d3f26988be29e5c771af9c753bcc8f63bc4ebb3d88eb974eda0668b852e66f5d3728e8df174cceae1588f234128f2174bcfee3a0d04a3a05d2735b8d6a2b55d231ff812e747c77620f5d1b3728df1) (ReplayFast.packedGroup 6 0x86fc30a0c1863d86ec09603761b78238b815d8c6e25d861b32d3834986bce2255d5e270989e2586aca2637c61a74ee869a4f661a35098e1250b619f4fe8e12500573704b9735052caf2052619b2fa83f9865ca7285e86b61a894a1864d44a863ce12514618b2d68349861c0a20d1617b1a2a17957bca6e29c948604b95ed860c12e56c617f2f98c2985eca7219e868e51e617701980e585cc0960d3616f025834585ac096859cb4e0d361632898a0e81955033158c52540615f384937118cc632382576385797615a9c9a65a9548f1a3868619e948d857ca6a856ca720b861570d08591854ce224dc614f29c959a1a9947d852ca721b56137021a135851cb5a0d3433b0218339850cc8a31f613f024814d84ed4f61a9945584dcb3a0cd61333038b5a321612f0408c8184acfe67eac9967ea579738894695e3cfd23b9576f2d6831d157c55e5e597860e3976d5ddc9e236c576b148852a6b7455f157978e0e59769157c3860e89775156c55e254855903ac9da27880e9849c04e71440570159c512a6c7ce73c4a932a48a9a30a5973849997214d9a89849c50a1419949848c5a680a611f485921200f611b34784ed845c52a13f9a71062c18a15c84ed844c8ee21b610f2718a663529cf9842cc6e1e2886d690c18203f803d68fc9362538a7a3a9828d1d9c06e2c387d61d959ef69099ee32f9a3d841c32a1ab9b05603e1066ae9a5e0de980d841e1060d88392609610761783666c2610329985ed83fcb1a2c8874983ed4162dc93612dbd3762db93611e6c79a5b960f74dd957255b956222d81a672a60f32998d5583bc36a0dd9a7910acce210a60eb0a780fe04e522708b80dd226d236480889a4895cab2659ca90aec2c60ae6017265a015839c64e3fe60e30b48e3d835cd3683560df7fa8bcd836c15605c9f3a0a260d777181a63ef8f1615260d34f984d24f160cf68284fa670607326ba071832c02e07060c7831a0ca6aa853265160cb14b852a66260c76f199721509a89162c99e162504334d90417cfcb5a7cf60c38308e1246c60c3384918680a910182fc8b6231931182eca6630f8d5237a60b721089eb27a8a79394cd122178d05159c07201e89290bec2f20be856527dceb23e88eae04b877639489f620f60b326e821582bc9be297a09f73ea09e73f60ab71e8df5829c26e0b660a373f9cfa061a09f01d81b1826ca1a2878639825c6ae20ecc621dd87fe20e8e09824de1e37d5ef37bc9d5d823cfd23b4608b1af826e18d498725a89861fc4aff2bf83352b0cac235560871428561820c26607b82b981fcd66158607b2658a4e3aa96fa2e48fe6781881e29e60771178e093dcc11a3dc60730668a4e769dda6767606f21788e581ac7fe21060673118df571bdc6e7f79f0d818c27213b588b6228e79817c1d607393297acc7767ac49573e18955410c99e410891576cca560759db1816c2527896057311874971bc1da71b60532028a3d7f7cebe3ca5ee77f7829971bc69671b40f307680f27164f131dd9ee5151c9163c48545813cc46111604b38495a155fdfea2f28ab6355547781294761ad86a2523547751d86a655f604b1ab869a1ac9479764ca467645d0f1a99d0d741c1ce74152cf38392cd7b9c0ba7b9604729489151f6c7da1ef898d810cb4a2d1898d5f6ca4624548af22b97d980fcb263555feb2c29fe980ec1d671b6037075821580cc742781602f2348a893e5c4062b54f133e58f1180ac1d63c7c4d21a68d667828f1e1585fef1979fed7f2c19a7f2602736e8b9a382a0233138d05807c1ce7ba8eae3628e82757601b0a08e9e3d060173a99fa9804c5de071c0b608341bb071801206e600f2768bba1f9600b2d38355801c9d275360030738252268819e2959cc22458faa5be81520a25fff3d38e917a3c99a7a35ffb0a390262454f7304781161d38f720015ff7040803d7fcc8c629e5fef1ae87157facb061d25fe712981797f8cbc623b5fdf7b088457f6c1a2169972d7f5c212608821e13f85fd7f4c0b20c983e57f3c1a27f2c5a60855ddb1779dd97f1c5627f0cf1a39e5fbf01b85ed7eec73a28f5fb713187157eccfd20015faf02f81797e6c6b67e65fab2918a797e9d6fa3f99d3d7e8cd2e7465f9f1aa9f9b04a82957e5c69e0a45f9307381a216982165cb8e7a27c96fa3ee4bb73138b652e9cba62ed8ad57e3d6fa7ba5f8b2c58bf62b55f0704b9f062105f872f18db17e0c12e0a25eeb0989ee97dfcb1a1d95f7b35885aa3655f770948fb97dcc2520a347931e4898d7c4df120a25f6f5be82917dacb221d75f6707a82457d8c77e21b5f5f09482817d6c0ca07985e97d5c7fe3d35f532789f467d3c98a08f5f4b04b829171fc77671f5f472789f432ef8db17cfc0a20d55d0b2a79d097cecea629e5f371388d297cccbb22b55f2f07882e17cac8b629e5f27277984a7c8c98a0915f1f078824572adcaa2455f1b72a9e057c5cfea29e5f13253883d7c3c6967c2c2627165f0728082897c0c77e2395eff))) (q (q (ReplayFast.packedGroup 6 0x3be62372ee9e0d27cc2960a4893e27c5f0708896fa7c15faf12a9fad764ceb27648fa224d884540bc9da40b57db26597d985ec27288d60c3265a3017cdcd767cd5f9f2669f9d08ec9de08e5cab85e9ca9305cc1689d492776e8925825c5d283049f722789f520ec88620e5f93359a0951edc99a1ed50532689051730c9a27e44e6b2689cc10bdc2f639a5e5f1729e5d27ac6a6098812e22889e97d2cb9e36849eb7d29a3e27a6353269a351252c94a382635322f812e8d4635f271a35d8d8cbc61fc635f3529d4d416c96241655f304b812a57c635b2d687b984ae34a84a62cb04ba2ca21063570f084c98d4c77627a634f2ea8dad8d2c8a27985ae31699ae18d1c1a25da634335b8db18cfc01a2b5554f02e954d8cecb9e36c6337182859589bc4e289b63332ef83e9755dd5608758cf05a98cd8cbc90223f84ed412c0b2412632b38696d53f8c5b63f8632702d85b6087632300a80321cd813a21c631f2ea8da5798c2225be812e0a582922539e611a7c69e583631b12781797eec8fa7ee631708b83e58c4c8be23196ad8c3c1ea8b1630b2ab8ace3556237137a2358c1c0ce72c6303291890d8bfcbc21f962fb3da90057c1c12e7c1894e21162f704a9fe56c9c2626c962f302f87b182dc0ba05e49eb3ac96fa3e88fe627a883d7caca4a7ca49f327c8a797e5c7fe7c4c12e7c45d933ac96fa3e88fe682d5b2704a9f956b8c1a276458876219ae20d99b257c8c78a26349672599f218bbcc524fc5e03067891573fc1ce1749e01270c01600d81b124cdcfe24c89c273c62eb384953d8b9c0720704fd71d0921910ac07610a4ee73f58ee5792c92a7929cfd40acfda40a62e307686820a5475b27781ae1d662df3509f358b6c37284d62d70c2830618b62d301c9f018b3c77622187ad76ac1da1aa9da98b2cfa63ae8289724c1ce72482898b1c6d616362c30989f498afc0a204e475b1d6903a159807d71fc88671f5f6f7db8f5174cc4aa4d456771ff9d31548d5222dc96758aecd7a79a62af04b87fe8ab62b740e82412c6cb1a1d762b32349c9937ec9ce37e62af0a59ec274c480b30588098aac8267065d33224883d748c8b27484ef326f8ef11dfc9ce1df88ca1fa4ee339b8179392c7fe04b889288e828a2508f8e3aa4dfb2328a81316ce4a3b84c3f3548c3e37e40f307380f2716850a74c488f223813631662a76fe85366b0597365c9aae6ec851266362a32a5835135fcaba2b38d7e83e4bcb2ab8aba2f2405f0f6805e0fa62272ae87362b1873a889629f02481398a6c5961618d763d2529b02f92998a5c4ba1c862931f387ca73a83e91d8c7621d79cf201b8b0e0fa628f01c83218a2c1863d2628735e8d7671e62830d1834a02a8a9589fc9be3bc9e4a1da627b0d380aa163627704384091e1c78638e62730bf830610c626f0c284de745626b1f688ed899c80628f62636d9850a6d45d4b1f29d49826c416826625f2148a3d896cb1e0c862571308721034c78603487f1894c12e20f624f02480dd07cc58616581f23d2624b1299591257c95e28f624710086397c0cb260c8518f46383e97bfc4c21c5518f7bf80e1462d18a463803d1fbc7f27c087ed21dc87621f877e23b62431ad92b92b0caa62b04c5b316a06988fc00a003813988ec7fe04b828a7b0883d83ec73623e898d2dbe0fa2de8b6d88dc1de0645f4f2599f4d865c30a0c08591853cf4a164603323c8a523e35fcb43d90fa00f511f43390ca00f4faf3eb87a9446d11a447803d08ec1e6033823978cc1a278c5f9f294a0317d7c1d67f25ddb26e9dd922bc99a22b5f270369f2578cc99a78c502f2c1902d72ae196853522701992255daca4672a480314c97691dec1da7e7472f2939f5d1cac72e20045fb1ca877910acb2217e42ef2d084290aec1e20ae40630bb8061735c30a7355f1b2658a467c6622f078a22d1dac9be1da60e3275a0e188cca627a54757270875588bc2c671d4e3b23d8e397f9c0ba7f951631a5869e4585c4726f8a5e73e5c437109b963269c4588ae0c666684fa655622731d887d888ca3a37d621f1cc873627787f1886c98672b62171318bbe0f95e5f02d9e5d7e3df8e3ea62131318721187c61e28f620f2668ff9719c9de1cc87362f09c657feca567fe620b3728a3d7d2c6a67d251fb220a00e882888a22a91f9882d20e22591f5873ce22873600f1cc873680361f3386a1f1881c9e223e873635c81ea2636203078989187fc64e0978281728d0627289d9d87ec1a206690f9805e0160a35ffb06982527fe4def1948ded87dc73284361f387a8ad587be0a628f61eb6f39101879c9da7e15bcf047921937bc1a62958ded6f0c4261d25abf6f09bce6af85066fd5bcf13e84f66b65bc36a99bc21479bcd878c4ba0c861df4748742476504723390451daca5e24a45fb248876917dc5fa28185f57cccba27cc4ff32688ff1876cb423018ad5875cb1a17b61d35ae88b25aa61cf38491f1872e1c65818e0e58061c73848e1a58261c32898df5) (ReplayFast.packedGroup 6 0x29e64b77f09d6192cc9b61dd89e577dc9d277d64af076a2ad92ac6fa37a48972259fa91e6c81e1e664a756e8e2258047a732e8d8e1e983aa2e3578f2cd837e022846e5e3404b082804a03164a32729cf9754df4e5dd4c230f09d512b6cada308649f2cd978d8bee2fa2e34f6f3478f6d926c0b612a820e772ddca1c050674198eaa1ad9f9a9178c562548a063825ebb2769eb97e1c9da35c9f85925ce4636964839209f9d924c666819625f0768d661aca25d923c7762278845922c19e78164872998e66352a10e37a80767df64833ea822271f5c772959e0125ac2ce71d896a91e647f1988df191ec2ce38f646b7118ef201d8a5e26fa46a2a064773188e097ffca5623c825e7888dbe7ff64732998a3d91bc9d62988a82352a10e39981ae91add4a36964675be9f717e5c8927e5646335b8d6a71e645f04aa45b1ad8291590c62e18e827284653c359093c17cedb2622d9f39590c11e59064570689d05914cb0e3685e4f2769e4d913c1de624644b1a88c6236f8e09911c9da1fd64432178c7d8dec6a21ad9459161c30a0c085852b9cae68de40032ce8bf211c8001696db4a6c6846e63e58879109a5a0e09885910c30e0e698855e3c3365e38b8190fcc469005caf0369cad124c49e12440c3175819e0309eb56f7c4fa6f7637323f8f498a9c09685d625f27d82997f5c4ae5af5e7f0418141026c1e60265583566947e1a595816ecc2ae8974bcf2988a8127ec77626d88f20678a5639a821234b8e7a3a18fc23e18d5a79f9df1279c1d67d7819a1948e7a39f8fc239689fa2798281184cbd22f38d721844b732718a662d1450719a870e1c18b726ec95a21af86ba520959235981da12e95064e69f763ab8f221688562681850614299ba8b4992579cdf762b897bd6ecc4ba5419bb256486c2520a2a6581870e79c92b60738dbe0988b7219a80b67898eaa3ab8d4a75e8e8257d89a27f55bb3179a2a65818b721c1854e34f84ea13484ba54185a26ec864e4e662a738384c258062470de97ed6f0c3920de9a51573db160d89acd2c0e3722c0a2a52dcc7061c38b721c19bc21c19bc6573850e1499a8b14e9a896fec50e6f14b732dc92fd573c7065739863618850214b9a8d618daae1459bb1573c70657399ae6f18b732dca439573c8022c09bf92dcd5ce5818ab62aa870e12e84c254196022f38b721739a11573cd1e3488daa2769dea4ad8da62ad8aaa89195ce0f384c22f455cf3488d1e2b295f677a92b60688daa27695ce1c1a37206181be01980ba618980214e985190ec18671586ba3d2624717284ba541427700f827689147b722c87421ed5ee71dd889e04b9ee55efca565ef4a8f0b28a8d90dc9e27e164330aa814590bcaf6015642b1178c657acc77626e9eb23dd8d922429d61909cd7216364231689da98ece3b20af641f0b38f2d906c1c2090641731a88dd904c6667bf640f0089ce1902c0ae0d34b4737c8da636a8b46787640707585ba0856403372866237d5da706685c276963ff297903a89f63fb2c18da51b2ccb61b2554f2d3831d4bfd2fe64a9a2e14c9a054bfd2fe649852664f52ff148853e685529b4a680b6553529b4a692fd8fdc7ca1d74a8f2758a8d5b4d6d2383a3dd7a1c1ea277a2b96f4de861b65adf32b8cda3319c49662dade6f4a3f614e85066625adf8fea3fe6b7851a6a363ff142853e6aa63fb651994e14399558fddbd265d851666b5bd315085361449bd18fcc01e00380dd8fbdb826b2835e6c440030cd80020fe5ccf1a39ccd80dc5b280d5d6326d9d6172eca4a72e63eb09982b5761c2d27615eb77ad9f9d8f9e3e21fb88ed8f8c9da27488ed5c6c02200b81415b4d6d23878e225c663df3858e125b356d38ca96d108ec00a00881c208e63db06082798f5ce0e48d63d3199a2958f3ca462928a4e50863cb0bf83020f663c704084098f0e3be55e8e1a55d63bf3848e0e55c63bb0fa83de8edc0960d563b32789a43091823e024806669063af01aa3ab2c483218e9c90223d81c18e8cd1e13a639f759884582ec26207686960a65d97299a0ba7658de98e6cade2cd87a632e8b858cfc16a5fb601f00381411ecc93e25387b17e3c9a2295a01e7e39e016f1e33e6aa9bd21479bc58cfe33e6b784fa6fe633f13d85066b05e731ae9e716bec2fe8cfa1e12c8c5a20ca84d26be45ef01b8b2235285ed124c32a124631f35b8d6a2b58ec68c74bfb3008bfa18e639701aa1e18e4da766ae8376693594b652851a6b0638f2a5879115acd6615a638b0669ccd894c94e8945f572929f558e1c18206c5fe72309fe582dc8be82d638322d9f3a1de484b0a5829225389522808a062129d66382637f8d29d9227ccfe627c637b1e8874d0fcc0fa0fc63771868c818c4e3125aa88c25b36373663999a14e99498dbca663529d1979cc9e207a9e7261f8d727839d4e24683d685a8591839c25e839636b0679d0589ec5862ad8d7689e636738696c9589ce1a589517345ca30307a8d72865627716787011cac72a)) (q (ReplayFast.packedGroup 6 0x48687fe2969e0a1678f423c789463f2514b422811e427512b0b28f2d3f5d1262b9c11e42d46f78439129085d0f21bda07229c8216072893e07591fa3889186571920e276922a4808a563f58911085c2167a7821643c86f681c9eb226b8a4e76948971cca10e48b42172b38ad22ab8ac62ae90f21bda07287c89a208595c627691fa192825e3fc9e220678a562b98d2e3a68e5a24485d63a08fea36982124528bbe48d8896481514b454914a1e79fa947ece22440421726889062b38ad22ab8ac62ae90f21bda07287c801a00e803200a9cde871910244785b247e9faa3fb8e8287e8215871c64a0978ff22b98d2e16c85d67b8914181cc20627495c6736a072871a2223879cdf4429cde4f06223387922d871c9d257181d638793c181cc20673689d2571a01e812a07a07585b281c607b047917d81cc01a00e803200a8ae6047a11d812c01a00e803200a911e7f290ee43981d616c89a275880ba1d08e863e1a2cd807c8d6803488b222a4b91bdc2061b88e221bd9df644c46f708186e277d8e2244086f67ac5eef1cc91f684387fe80c91fd7acc73284392297a7c732006803a00c802a8439fc9762c0ba2645cdf16c8ae5736c732006803a06c87696b0c2527379ddd57ecd7257e575f372975d483c9c635ca0f943cd0f2047920d5d7ca7209b9fb957fe0c688a84fe1449ac157eca6a274a0f957ae1f6006a469575c3d28eb55cb81e9f75571cd7229c81fa83e55c328c8a2626355972838a12810558f0c78595562cbe62bd8c26736a125561ca1e88852ab37292a94e2ca4e72852bf32a8cae3249b994aadd8a37d49671c58722255c2aa8a745071af86c225585060b382c64aa89664abce1a4f049672598e1a4ae496781c8e1a4e745074ab895625985064adce1258049674ad92ae25589668719605259e10e3528aca369a4aa1d989654adc9561af86c214193c256995fa932939d141ce1a14192af25592ae4acd5e2047939d4abcf2e38395e604793a1255c6be255959d086c99a0869f9d492d38a4e387424e54f7b070800a8074957423a0e225549931dd87421ffa2ce3de883d255d08e0b39e8a7be86c23cba47a298a02e2648a8a2208956492811e4ab49574ac93a24df938a4e39396357939207580ba1d088f21dd89568b352b34ac958e57f8d5e57295ea07585ba02e975e7ac52b309792b2574958657195c27bb8dbe1ffa03239f52b302e811e5798d86575508f1af86c289582c642392ab4ad95a1423e2560b186be1b0959e42392be8daa04a565508f1c282c61b0958a4aa908e4929e9e4ac558b1b0a51a4df811e562651b26b870a075a1224308d667a793969469fcd567d59e4e052b74ad95914afce124af651b19aa51739ea5133c6988d895c6668955e9f87d9e9d943c8ce17b559f047959d4ace4ca4ac4507141a50b1998721941cbbe3415e9f2719e9d81cce1a84895a5812c1d629d85a681ca049940c19a649604b81295a991ac03a070559738495958dace124e852b74ada1224e6623b6018372694600b0f6a00a0fa60cf2ef8d1171fd06e3e89c7d40cd03240e80dd799c0ba7995f430d89b717b7c99a8395c8735c9c85780cd727d0588f07584d26235c872749f416cee0ce67e49b302e89b20739ede3649b39361c19e29589b27219df23648d86083903e7805c873df8f8a2e4890a7215fe7352a469799c5c27ad494329682521ff889288e9f828b289423aa8e023e35d47234a231733c9b675146f7295819e1a39cce1bda3696cec12e22787760739e66758429b073812a7f9829963adb3a6dc844a1149b0a7cf98e927dc9f68b8638f0c082fe0f749f707689f51b9c6e68e34faf266874222187763eb64ff16c9db18d4c2523fc5d4b01d9d49806c64e097a01a7824ae3094872e2b8828d1fdc99683945ef278984a2ee898236987e617b87f57e2c7e223b4f3b3598dbe7828f3a3825cb307a85921ae8919676cd1e7154a1b2868c1966cd9da0e599b127cc12e8d4a34a27c5c6b35b8b9636c4d0f35b8d6a3434db72629c6a0368db672c4d0f3449f8a3434fe30758fe193ecf1a71c64f70b9992592aca6623da10e3528e663698aca1cc8b0e01d89c225f8d6e35aa3862b59e1e92a5d6b67c9d6a68164f32ad8d7a93bcf4a1635ecb0199ec97f9dc827f964eb19786ba1c65e6f29989c63529e6d939c5c26496383292a381938c5b20758ae77889cd275740530148ae5772ddca75864df6c2838e6bb64db6f09819935c28a3f9893e29e64d36bc98c611b9b296bfc32a6bf5eb70689eb58dac252268a3698c9c9ae7d75fdf075a3257a7e10e3528a6683f9e9d76addaa7f787793afcebe7c35aff13486926bf64cf00c803a09e9fb97d8c8ce7d864cb782825e1938f423a797bd931c0be1ed504306990411edca521ed64c302d9e2d410ca564105f6f7db8701086d03e08664bf02d826272449fb02e89f975fcd6607686821918dbe1349d7d741c25274145f75ef8e923968f1a3cd8f5615685f6112870192eca4a) (ReplayFast.packedGroup 6 0x4790d53d2c13631886b68df4e4b31488a2381a12a2254d7f04b8f492f2cbbe78f4ae719a9f712b8c1369164a3b067a03524ade2a35f488b31886ae641472f2938252228812e7649f0693544c7412911106fcac62b38ad22ae8aae06f84c61cb923e87c90f206f84c61cb923e446888a44f8c522b18aba31ca47a0b389ce4829e8a48c873268d8742488488b06f84c61cb923e2b18ace2b48aba2aba1f244681be131872e48f90f283890ae0859ee91cbc4c644681be43c8a3a1cb90ae36f9eea3ac96fa3e88fe6222923a73697324459221222c9ae22292211cbe0e248e91121a98dbe22882621cb923223c9faa3f99f56488472f293873229989ca24a864e065872e2b88e5a24f9f1528ed11a13181be43c913e29c8dbe2f2a0e2078923a2288ae64648d7e277920a28e908e7e4922128ec2ba2878a392f2c4c606f911a42b8bca361919128eca3a9244d871b0a4112f2c1be131a12244444c738484c644681be43c8e4a8388e0e42a910a1cc801a00e9cda29881b648b9f8e44e82ce2a28a862208bca481819e64c99361e88d85392e3d6131c4c6384921a38484c604791012b9c6c245844c7446a0e2131494b6209185131d14a131894a44690f23928ae6449c01a00a80e21cc803a00c9e8a04790e67f2874202e97f1392d0ee44991f60b380ba2279e8a3619215252ca6a17990f20a19cda48a8dba25291fe392811e43e51ff43b9f8e48551173929d2247f494b252909d3d2c13244544c71cc801a1cd802a27384c62358f49480c12e7db51f31cc801a00e8a6606c8929461c1e235f511b3a581be429d0a63859111429ce16412c11e4884fcb3a58e1687392393d2c0de1fa4ef726e85de92f49eb3578839229ce0e47c484704791d1131c7321cd89ce235a2fd0d4c0ba0d489da47243531cc873602c80ba8d891c909ec1328c6421704b8dbe229827906fc03a1798ace3d288460d4801a2ab82164299eb224189a206881be440825e848864e3bd918634b8d723a29dbe3699c620c8421743c88a20d4873284382164288a46422825e069864e131421743c88a2211821644a89ea72890dd27ac8a21cca10e3f2803a1798ace3d288a20c48fe641789ae27a801a00e803200a9ca287ea34642d904a0728952075a44a4478506909504b34b83123fb8e8226b87327979cce75590be41290e53f2c01a00e803200a9ca27f24e8b57fa0c6140851665244c73a29fa90d4c4c60d482c657aa2011bde10e07043530d4884643c86f6076869a3f2911a44088a28059e9d446d11a1bd51433118d05446df0e3aa9d7a78246f742da4ca1bd4ee387c9109374cac62b38ad22ae8aae87c913927cdbc62269a8a618489b6f1852661844c708583524378732843a4ca4764353278884608590f200c802a0d4917688195c6448813e0b897350d4c9e221185e643c8ac600c8aba00a835237484c68818d725719f4604f840a3218ee223a89f222888993b8c0da2f1a21d27cd7aa5cf977e314847e57b44c72b18ace2b48aba2ab91865fd90f2228866a0068ac600e80322ae802a2ef9c66131917a27c911a0b1a2128ee8c8610b8d05374c35221185e643c801a00e803200a8dd246188a23b89c66458917a44686a627c4ee321185e67378dd32b3803a48043531798ace00e8dd245892022ae802a45083523b8516300c802a0b181e205082bd3b8c84646190f2006803a00c802a04f911a458812e22898e662da34a0de836e3b84dd357e9cb2006803a00c802a3745cb3278801a2ae802a07a8d726169d4e039834e72c824157ec84617995f9737cac62b38ad22ae8aae5fd55fb2b18ace2b48aba2ab95fa5fde1f24f055fb2b3803a2ae802a07a8d720d3a14d480c1ea35ca4ed454c52a67c46f71cc86f544ad12a4408a567ac512b2938a467a74fcb098825e42d484708590f22118fca454912a448515329aa20645d85e61cc8286098812e82e8eba8438a62437a4ce4768dba23c8a5628287fe4744fcb838884721182163a58fca3cb8ae70b38ae5424cd663824fcb21182163a589d291e91253a5d1d204790dd211d0f22118a621cca10e098828629a85e69338dba2528e4a7a78a5a2514e4b0988a52251494b1ff826245490a1251c1ce39248471cca10e09890f2006803a00c802a427a11e0739f8243b8eaa2958e9509eceba41d8eb23e88c521a9894a21142171cc82162518fd60988fca09e9202424a10e57e90a207297f61918eaa39697be422520309e8fca29a801a00e803200aa206374e07a447427b43c89463f58fca15382621b885e61cc801a00e803200a920284386d209e812e487a01e84791f6266a25d09eca6a1798a6200a803204f803a09e867643c88fa2ae8c8a374812e3149905480d2023879c5f0479109480ca6a09885e6717920236e922b298a4cd480e01e0988eaa3ac9eee3e89d213f2c9463f58e2243c8fca7ac8dbe1ff8262454e0323aaa2c13f2ce224864f1f87c9235251ce2208590f2452912a36f8a728819186440825e)))) (q (q (q (ReplayFast.packedGroup 6 0x4fd51bf17481a234d99993add1be7534b0f2c38b0a73e46971a58eb5482c52a6a4520700480e547fca4e74f51f70aa98e146fcb0a36c51ab54684d254a51934649b19469c0728ea51a311b847e6c84ebf17f8ebe3d0519b60e83826e251930e69a51240c9028dc518b2789d4d25dc2aa0b8458f25c897616351872c3a3f5326cc9a2f9882630a48ff0c188fe23e8c02778517b0078c81390ce42866516f0eda17145ac8f6240a2e5459c45e8b6516301ba1d5257c3be85a495b256895d319cee6319515373ca2d273e4a7f14b9bdd218caa22a98c75216c8be23196e5183c02a00c813903fc2aa1c386d6372885a0aa870e21880fe0b5a4320b888d213286da16086d625c8a7e2148a6e28fa0ea18380ca0f8842637d485b0aa870e1b682aa1c380fe0b5a43221882e223484ca2758a7e2169d8229b81ea7b4a19683e898e1b588fe71ea4013ffc9968e04ea72669d752c0cea66c94a8322e88c65b848630aa870e2a0480329b896e2188a3d03fc70e0aa80fe33f8a81089cb020898802653852e66b462318898626f14a8313182e103fc0fe198916127cc02200b8139188dbfa27c43ff31d87ba0ff461f2c28d55089cb02200851e149995503fc70e13283d690c82aa0b582e227580fe0908976027a0ea04e810645440ff1c382aa88fa43208980fe041a3a645442271c382aa0b5822645882e2275a43204e80a6008a23e29b81c28e987d2297a0421888a8229b8852232861e3ff51631c382aa1b551530b88a6e2988a3e37286d5188cd721b6461f188861d392c3be392514b12884b258051431d79f6a91450c7431811e45a513f7518135449ccee81b511b5239581445c9ba901495704089553ebca523eb413f26d813d3cec69a3ce50f31679d7d435c9a292250af26fa3fd428c9a271d504b298a02d373c73a4124d773738d75202e22604d410f0438809249c13624940f316980f1425c5867454f731c98f711d8e2921d8508f2949e8d0bdcbea0bd504b8c8813535dcd768b74fd7298a06530fca6630f4fc3759a48d3c7c3c685c4f1335b8b4e5dd46ef3739f35118c6ee1184e4b025a145380c6ce14186dd185c45203ea199063c6160639ce1374daba0e09a4d35fcd7e37498120e8839e6094dd335f98166bb83a66c24d7f35f8dd20dc83766174dd335f98360e09b7135fc36e0df837a6104adb35f8ada8e4836e0df9a7d35fcd7e93783860e59af535fda4e69183a26974adb0d7836a7d04a8b82f931e22e930d252caf684947532bc8ada1d4494767b89463268ca668e494767a8c8e67949438ef957924ac512454488b07ea2991fccf0612d433312d9d2a0cc472f2aa9e5506fc9e20b19f1d04fc89e3c4413704d81be04f8e12440413f04f813643c872e06f9bcd1cbc9aa29388a229e8fe61cb8e068d241bf412814e06f44c72988a8a2f389d60b541bf22281be04d8e0e47a41bf04d8e12412865e372813e06f9236298a0e237c9cda42a910a34ba00248b41bf383813504fc1be3f5813e13187f246c888a46682ce2988a864259126469488b38581351fcc13e87a8dd23f544c73f58a7204d8d8207884c61fc89d624a47f33f584c688b813e04d8e1647844c73f5813e06f91b206f81361318e1646644c729c89d60b28d822528a1e761413f38481371fc8fd604f8a6204d894204f84c62748a822208d7e476894629a87f243c812e2229df6093a20645d81da38091d135fe1f6131494304f90f27619cda35f90a207390fa250921535fc4c604f89d22a0888276190f235f908a268812e43b8e4a314910a8079d8a4394e4b43c87fe073813e251a2ca0938889380c7fe0a28eaa3aca0323e88e0281a4d7f04f9d86251811e4279fa2800494704d813e29a87f206f90f246690d6094a0e24259cda46a8a56298a4ce36e89464694137131813e04d87f229aa20631cc6e277d488b29a873a23e8a628824137131813e43c801a00e803200a81362228e1e462488b45fa01e45e868e04b9d223e98eba43382930948291053ca6290f4137131813643187328438dee45b413743c81361b8802a2ae80321fc814e43c8ac632186da22246331ac8d6618c9f7504fc13e87a47f304fa1ea1fc84c606f90f235f8e4a0b2914a73689d25718f1e31c91093c7c9d2571a07a3c78dd246f4f1f736a01e42b81d616c8d6623c89a27578e7a3f0877637491a1392ce1e1fc4dd3298975d35fcf2e1314c73807a0491fcc4c61fc89d291e8e951fcc13e06f91b247886be1969efe04f8ac62b38ad22ae8aae3c7413f131908e31c802a00c813e29d90f21cc873637488de2768bba1fc80b235f8fd61cca10e2288e4a7a790af0479215392dfaa3f98ff67c18e76313817a1259141374c732228a00e3f5812e64287328438f4a45b916a1d0916531cca76239802a00c813e43c8ac62ae8c72392812e3744e4b2288a762b18ace2b48aba2ab990e87c8e4a44e508f2b3803a00c802a412826e42386be372865e18d814276884ed423ce223a5504b06f91a6) (ReplayFast.packedGroup 6 0x16970204f82ba508828a53786be88b980a4c281ba58e819a64b86ae576428b01697025089202094805a5c082ba0a2930a576a45e5be8fe647f96de197a4ea7c98aaa1c6428b01697020ae89ae073828a8c9a4ea58e42bb0ae86335ad805a24c42bb0ae86ba17bc05a5c08e1a90497050aec05a5c0963a35995da1ab942238896b617b94de09b86be0ae930a0758dca199863613385a67f1a32517bc05a5c09422384970a7dd96fa3f982860b691fe5b78e1a5c185ee22088ce3d296f504fce225ad405b454930a01694de18c97065cc96de1b9970a88c88d250896f6066813d25bc89e26c46e7454930a01694de18c97065cc96de50881ce1b987533ab8e821749d611b9c25291795d918cc05a53791524c286325b794221b995d918cd1524c2805a53787525ad81ce298921648489ce37e8bce50896f622082527e08c52085a2ca383968227f970a6f39d1a18c8d3e58ea2868ce9c79016d29a5c289d291e96b625b929a5c289d291e96b6016963a35991524c2942288c973223496de92c96f54a6d29a38596b54a6ce0e5c197325b78d5e29882ce25a9dd680b968222096f61dd95da9128c6204ca39d454ddd283894de45496b5480ce1a5c151531d4893338897011d4ce1e5c18e165c29422094868e016963a076a2325cc88d25b796f67b98c62576405b24c9dd24c28e165c28d72274a23250881ba0668e1e5c1973272188d2450955a03b929a5bd84aa5f297d633b8cfa01697e65f88c5e1d44933537868e5088252385970a88c865224c896f387970524cdc86234955a5bd85be12a92011b9c8c204aa2f67209e91160c36a605457f15f85821b9488b6028889200c5664549f0224c40a7029896e28f880279f598b01aa25948ec30a0bf9989486d23a4869255728cec61d25c7f6cd846e638528f71f85c2167928d71fd5161699291144d9926ac85126ed58af112845262b5c77385a1ad719c13629b9fb9551e2ea5515c636d3846662e463f372863d714c7361ce886e04d5c1791191621f95bfb7498db16f7ce125c25bcf1979ef56f2ce827d74ae707390a23ea87165be8ae53a9ca523a95ba31b78715659cd0a2d08d11350ca663708d4237c50274c5970a50b94ea428902681659636e899626595ba3898996365885226e8596365a84f66585bc728da10a7875ba313f9b556dec45a6ba5b5b06e89c26d659cf14c99cd00dc8f691c401700580360705b7371f8e096d6de1e7655b0b2789c6a3b1a31e77a5af7008800a0705abb697a3d96a4dd2636a54a704794a56a2c11e5844f671a99dfd338cbf63388f65390c0f6390a42d6a1ce1a514552f386952d69fc9e269dcd2e7535a7369c9a7665985126d45a7714a84fa6585a7369da1166505a5f003a0c906cc06606c5a4f07aa425691cb963b15a3b5118e1250f5a37386939968bc1a222a5a0f6839269684ce1a50f5a0f386926d67dd3a61ab9381654ce124e6520b654920a65e595313e84fe65448ab1d088aa7c659f34628d21679ce124d359d37268a5e26f88f629a903a0388dfa1f3876a672d2328e1a05166cd9ca66c99d1672d9e6684836267259e70da837e66e599b68197ee0ea9a21518c0ba51852ff544999a1ae870612e8aab1438aaa68392fe004a1192aac50e90e99da2aaa28e679599b544870612e85271438526679891a67b4527666850f14399f267d9a36147852666da2d268059f313e850213d84fe68b99be8b49929143da0667c9d6a142850e649a2d26855a3767c99f61489921683d2fe7c099ed67fd5d636959ef67a9a0666f852a64a59eb67a99ba14d992567ac51e1489911679dd3a679853a14999b9679da1614799cd671d9c668384fa67f599b66692fe73880127c0599b01ca28a2aa8321655dbe66b1995614b852a705891a66759576f99ac613e9bc9544c6661c6488b82081fa0af888a93c831d53de37a84e54f354494f21a694f5544c6a21ab9511652cd663ab8f22623590b079a3050a2ca4e0948e7a3a096fa3fb828a0568a79618caee74258430b181e28ec9e75348c4ea8e88d2277a4f7b5c68f79446d11a17a548f090911b7cb8235162c252162469f523911a1a786921aa94a11a7c69e524583760d98426d884fa6a1584314b850269c58376de9a761459b51609db5a6db85026e8581325c9cb674957f77cc8da55fcdc464158ef15eac65206997be7299f9d5dfc9b63e08e827b587ad5d7c09221796055cfcc8e85f474f2bc805a1d3560704081412fccaea0e69c510fecbf211c83f940dd6a238896e134acd3e34a4e2b56d948257d959237b9399337d0363374e2738995b65808e2a5815737170a50156fcb120f38bd10acc09e0ac4e2738995ba38b9609389ce2638c95bd57fc9da1fa55fb089a28a18855ef26fa09d57ace9224fa465560c00a7b14ef704a8ef555ec19a172a4c12c0cb0247f4c2f0978c2e6c951838c09181464d192606523f0cf859548ec1a606692ed48cc00e7a9522f07a86e6166522b2718b0e3538da1486c1a2)) (q (ReplayFast.packedGroup 6 0x10497e20bd97c5092c11a047819e88c88d222089d25cc8a56092961258a825e19280ba1709e2d092c1d6938966a27e967d023cbba4114007046808e388800609284d735c984a43d42fb125a021092c0064b6a4ca4b240c31929df9001ce2206786520018d2e4288ff23ef825e3d78f1624281d2170854a08387020c380b20e282f9001c00624181ba3118d72268819e29586e27969ee209280c27ff891220382e664e40c359c80c254a42fb125a33254a424b5a196e2786955d001c6522688a56001963e585825e7ff89125ea87fe1cf96325928bba2769045001e4e20019685023c08e38886e276d8ff619481a624181ba092408f38886e276d811e1354007268819e29588f293f81d628e85b23598686414942239e8e7e2428f761c98afa1d18f1a4178e5a158856a0be82827738d1a0238b3e096825638280063f38c5e17e44d758f91ba577424b198998d074c68a19e95a1046ce1e04681d2092868a19484d64f0918a34b8f0e0cd424b58e9485074c11a31c9705046ce1e5c189d229589061b89dd206e81a634e811a1a2865217d93c235c81fa12881d24b78dbe87f8e923968f363d5824a1c084ce16f859236c92a20eea35669c41d31948a5617087023d58f5a3968b923a09e225ef90a24359d5e08391b607445f71a285f646e92dd046d2ba56989a204696b68394d3b387970677481a624181ba29889d229a8dca5d393c234e91ba1db4d3b5c292b9074c25634e81d23dc574f09b8d7207e86c676880a626397521ba974d5c2cdca298a4fe34ba47d5c1ce223879703047970d5bdd7828a09aed46ec5c2194819e1a28d6628e81d639e8e7e3a08f1a4178e5a3d6856a773a07689d4c5b2318179279c11e5a144d737b833704794e5046e4ca1a18d664b791b646e89a228e85b207589e61948e7a39f8e823c68e5a3d6856215a97be5b784d62cf808e096811a12a8c5a0cd563b1a3865258e56df1a1a2755adcd2e75393c158ecdee58e8f0d5a0c98e2a5a4093dcc0ba3dc48af2da88ad58eda7e4f04a3b2688a39414c1d616c905157ac11e53a55db198a055563c11e5a345f7134825e167865217d555b0479711537e48e77b860543ec2de43e54232959d5e40f90d54c3d8c67409b294c2d58686f479300881de1e4530368186fe6785217112814943ec90606e8fdd43dd2da4c0930e41dc25e5ea4ff716792c93f7c19e9394f4b1948f0f09497be57a8ff93bbc99a58c4a0f1348fde1518f0e24f893a93e49ab6c68cb66c749a70659e351dbc11e4c446f337b92c9181c0ba22781790fbc13292342b70d79acd06fc76e48090fa43d83ee4d081e20b186063bb81be01986f25109b0a070802206082b65c68c6a2019f628f4a1751bcd2023fd43ef48090f643e876e016a0e250f930a22d83ee19786066c28c364e59bce3d28a0e2848a1650c86f231a93ba7d8a382269940d181d2021dba0e268e43ef01692021dba0e250f930a22d8a4a43d90fa4f6826226a94466c28dc630d92164eea1a60769f0e1349a3e3aa8eba36f8d668ab9d7a41d8e0a181943231383ee2018c19485d20226a9446098876e838943e4c2805a292985a4e586e650349ab480876e838943e0168a4a26a92154c2d2025108ff71dba0e268449eb101843d1bcc9e271a81ea1ae8d727ed898e9028595091c0661bc80e5079c1e609149b38819841223dd227b0a2c11dbcff61db896a4808ff61db82ce2239efa503805a4f68dbe4e586a23cb904a51189ea50c488f4808ff61db82ce5108f2e26c476f4808ff6223876e05393d91dbd2024d0888e0168ff65cc940e22c926602e90f643e93966c9812a3ac8fa239c9d2205e943212588d21998fd6311a04e1db9bc5223cff629892024999342073805a51093964c29f9a5038eb237e8fa222394314c2c05a22e920249981ce8bd929b39b96fa7e64ff7016929a480943e49989ae1979a3a386944272e8fee3fd8e8239d94221af930a7ed93ba7f7936d508c05a480943e4999cba3f996fa4d081ce7e693954c2c6be76881fa35c812616587161258e4682d8db2276940d071c5ca071487721d88e54a6c05a480943e49993da4a68e1a5109cba3f98f1a36193ba8698d66623529b480943e49989ae0168a4a4f69342485df3a4e552132858a3637c4fe37f79fc23f852030478059454c2168b04fc39128c6204c8fc12c0c19a73349cf1b0871526cce0e51142bb16482ba008834d24cc00e102471f3cd9d591b9dfa691746337d19da21b1958d0aec9e271a9f460ae45ef2c48b2636b42bb0d3a172002a4190a2c87e04d413f388a365016c6320a294de016963a1b085ed016c28a537805a0b1930a0ae9421016c05a5c09bde0a294de48592121b9930a61086c258e8eee065805a5c0a3ce508813e80696811b9c05a5c09bde0a294de50882ba58e813e1a5c1fa1b08d72165a42662082660af871e738a4950aec13e84896810a2c13e5a08dbe01697025088e1a5c19bde1a5963a61696de2c095d904fc05a5c09bde) (ReplayFast.packedGroup 5 0x74823a094868e1948dee3c397be34b8e9246296fa088973288c88d2053823e5ea9f9658b423f584a2c258d423b29588f2069973288c88d208e918a34b814e529825e36f867a739a0e63a4893624e899a088905e3d394ca533967620d8e0908ed73205394a6097a4ca52697aa52541d30928006046823a38881d21a3825224186e21948dee3c397be34b8e9246296fa3cd905e5859f720a48dbe2548602382847e38a423b046800609285f6074ce22074823a4628d2e35c984a1b882ba5e581ea08f84ce8b142bb35c89e22efa30e36b8d1e8a282e261f423b0748e2252aa4ca52741d3241864a0d681d235c984a4628d2e08e84ce388823f29594d2069865216f899a151423b2789c6a07a8d720ae41d31928e220d689e229589061b8913244b81d252781a61949b0a30d95da34b85ae5dd898a25c897e0be899a53482e208f823a8b4a2a266c42fb35986520698a562458ffa3ea8fbe281905e3d78e0a0be96dd16bd49e24186e22ee94d226689163ef8f5e16b8e29192c64a35c9f465e5464b1b882e238881d2527859e18cc6da682454b33c8cfe11144d735b8d6a770424b04680061b8863277d864a0928e22135424b152864a1b89df6092464b1b89df643e4633046800615285f717d85fb34b95d917dc68e3d2454b1b89df624181ba1b882de3f78e224a0424b38886f1074c6861a3949d001c11a0019dd215285f635c918a6129f4634b8e2229581d209281a6279a0e6030899a16f955117dc11a001854a2789c6a77486e234886ce17d834a38881d2194824a1929be66da9a0a6ed9b0610891aa6ac8366615822e069999117dc11a001854a1b886ce3889f467b886327748d2e17d85fa9328eee83946332ef8db517ed616568859e12884be6da454b15285fa3889dd218c864a19881a61949be6681998e0aa822e6388152614464b16785be54646331a2868656445fb388854a77485fa047963d17ec59e77485fa19884be1949b6517edee27d18bbe12584a28e390c63119b0a3438d0636da41517dc68a1a18e22564454b2789c6a0788d7218c42f70ca9b05092c4aa1289505001ca720468006274973288c8a62234824a05382f635c81fa0098d2e04792d67b792f90bdc11e4b5a4ca4b1424b046800688c88d22748a625cc8a72241814e0928d7207e9c8645081ba03b802634b90a23ef8ea2788811e06782f5009c13676e8da22ea8cf237a8a32787802624942f7322966a54980ba19484aa5f597d25f28c46))) (q (q (ReplayFast.packedGroup 4 0x249da32670851667e4913246a2c5241c9c62998d4a35c8dae2c3a30284387323998d761989c964158b9e71e45af16b931d221c13629b920d20dc9c6353a34d1d1c886747471f8a2a30d194c62e8188639030c0060309fe6480464b84893c117dc8f640c455b2979d6e27497f22c38da5030c0061928e227ac80c215691824808d4a387918a17d455b1b882e692a931a06e9735030c6527ac855a3528e66065871e1d1914a03047477b89e6e45384aa030471f46b8e1e79b9695156c68619496923ce9e0a134859e3cf9d7a3c88f5615696de11795f51bcca5a01646db638848a6fd464b001854648045f779b93c1030c59e19ba2760308f5227b871d16bd3c280a9695151cd4a2998dca91f42bb21c8135092cdca92140070ae824a00186e215184c6234814616b86d604781d253a95e65bf95f21288c626328cee64142bb092854616b9dd2001824a5cc82ba4b8930641d93150aec5f606780060ae8a5659e95d212885c203045f700180ba047968e1709e1116bc5460538249151c006387840304797150bec99a22189910aec68a19e95a9092ce22001955908fca1e74d423b10184022b5803e35ea155074c68a1a39489046c25209794b1001c11a001824a) (ReplayFast.packedGroup 3 0x31ccd723ad4c5f0e0a3992fcc04e2fc474f209874d30dcd6a34a4bab06f93f52dccd4a2dc49670408965296c9a29154a3b29b9bb1287c0b262141d3065a1fd030c1aa85e400700192020748a3a287a2b25cc80c22968b3f04795e52bec5c20834a5b0308a5a04796fd296c4a2030811e31881324c594de5ba41d30748a3b38780c210041d32878a625cca2b275c80c20748a3a57c82923ac8fa204795e65ba83ee5bf4a3b03095e9287ce2203095590fbcc620fb4a0729b8d7a7c849fb15984391d1c7fe1d149ef1cd873a0a249936fd9b3611f98e1156cd4a15649377878fd5)) (ReplayFast.packedGroup 1 0xdef1a193c134edeca42b4a4b2929f3934acb3a90a4d1b37293091a5d80a1a54d0f2b7973d))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,10505161318092839),(1,31490589),(5,55658133),(9,603209015174944373011225750),(13,17209721459866),(16,14317711826952),(18,4758338403678032390),(20,22279223282185),(21,39217811493),(22,55617612),(23,6415673073933960),(24,39209685029),(35,8777499089408708),(38,4439367835569164935),(41,8811378326189199),(48,14662395310739),(52,8177644760814215),(58,8775843361131652),(59,26887663753),(60,1089945353048045663257),(63,25682068111),(67,54105771),(70,8738527338576411),(72,14315832778760),(77,105667),(79,16521178956372),(81,54082703),(82,7711229238315),(83,63292091),(98,32530851479),(99,32932980379),(100,12252775786643),(108,20440229001),(110,55652501),(111,55673428),(113,37591724564),(116,19536353981981),(121,14864921989255),(124,8672011197443750),(127,6838365632402564),(131,19248976242696),(133,19737677166111),(134,785376304128700459016),(136,211791),(137,32798492820),(141,21515020424),(142,300133677547977454550548817028),(143,64059547),(145,14595416730249),(146,33476153531),(154,1792762621681473227908),(157,1182384384255812207971460),(158,9575657381843464),(159,40026002959),(162,16382399448718),(164,19662099986958),(166,2038199757657879577),(172,25675243146),(173,1921853866328222618151),(174,14320815146638),(175,13078217174158),(176,13078081645710),(187,17074570515112),(189,3428580590706515497),(190,2996110820121608),(196,24202299088921),(199,30914203279),(200,30645766788),(203,48884406889),(204,1034857392292956229671),(205,16513910193181),(206,10351222039006729),(209,24471752326),(210,30917873831),(211,30914203270),(212,4492459398257455625),(213,30917873286),(251,44849467951),(252,20486200776207),(253,20149867697252),(254,20493313527306),(255,16524812843172),(256,17074673999901),(258,31455794826),(266,32935873173),(275,27952979976),(280,10703760611107368),(292,5444222898795205134),(305,30253613214),(309,8777914769573026),(313,16661569169067),(314,32529542323),(315,32528492178),(316,17143962644659),(321,25954172462),(323,25279680672),(324,6697284814273592),(329,25281777824),(337,65383099),(338,16592721508516),(342,33483506389),(343,15972895377449),(345,15147331832453),(346,10911423485725718),(347,219929),(350,31585291913),(351,2051487105161052909223),(352,2995182450250107400),(353,49901219),(354,8326480936477),(355,28369841842),(363,1135437348317109222928413),(378,17131724417160),(379,17144227410085),(380,8742249091680424),(381,1163753714160272794529929),(382,63272565),(385,9575587857314318),(387,51199119),(388,581386830296207356271087766),(389,20493046666767),(391,17075377132244),(392,32798500004),(393,8460704588861608),(394,199463),(395,13081982624938),(396,6767927902108728),(399,12944407090330),(402,8456771293952537),(404,4512127327398620330),(421,17137101783199),(423,13219151821887),(434,12674428788067368),(438,4294051273442876967),(441,3419216094707226),(443,32812922551),(444,28478580765),(445,17137495516292),(446,8354875116201114),(455,2273315773711436558997),(458,10527422008038922),(459,17075108172456),(465,22962928652814),(466,64084156),(467,43515154501),(468,19738749317654),(469,60140233),(470,15146926027397),(471,30657319109),(472,14596632305833),(473,61180553),(474,30254925972),(475,16513104886296),(478,38400712223),(479,15489718126728),(481,8670639898832007),(484,1163827537165161588667027),(486,8458008256619077),(489,6489307539484996105),(492,11547631627283976),(493,4088545416614408),(494,32275025067),(496,2273154701721233337481),(500,16935246204054),(502,4439755275993715350),(507,4331633838806894728),(508,13799979043019816),(509,7984500733469),(510,8847113526539938),(512,7755433907409061),(514,63014542),(525,17144230562517),(526,2201913813255879727),(529,26222821405),(530,10070300179316238),(534,16519543431756),(536,63037157),(539,16383207118022),(540,14321487285390),(541,8460634656445582),(542,16383207115918),(543,16383071587470),(545,17139789295254),(546,13081306546335),(547,5439192593951),(549,17143413137492),(550,16792832002105),(553,17068653077056),(554,6677217972756),(555,4201336538264774664),(575,16317849118379),(576,55407795),(577,17139787198105),(578,221977),(579,11970670340647492),(580,2273369816906965003413),(581,11970670340647444),(582,32932193941),(585,8598067424084030),(586,23932717589),(587,32805040788),(588,31455794821),(589,4349578144656226466),(592,8742247061315624),(593,8390129538383985),(594,20080727443977),(597,13148413566601),(598,17209454072986),(599,31319215753),(601,6803526741991049),(602,30249678495),(603,8325679037977),(605,15418982744719),(609,15969947823752),(612,4294053208595132463),(617,14868008996885),(618,4259573764133779494),(620,2300625637311062294169),(624,42807445),(627,13288140005535),(633,15418152481821),(634,16249387054768),(635,62490254),(636,41494159),(637,1089945952008353365518),(638,4259153482138866821),(641,8142461599575702),(642,15208044888101914),(643,548644595755258078064148),(646,8390129952855210),(647,4186670233060135433),(654,2309813579994122501775),(658,3418941756825119),(662,2994939759440921),(671,8601228505281061),(672,15420035998280),(673,30256763552),(674,16522779075096),(675,30253596313),(676,25028950543948),(677,8142874722520726),(678,28103232137),(679,7011619336587609122),(682,6803734513930400),(688,33350342356),(690,33484826837),(694,15966584522793),(696,19664385883674),(697,1783503710465117927961),(702,19250184202248),(703,10316036593176070),(704,19251258995222),(707,16042431721685),(710,31865278661),(712,6274233598238249),(714,51728549),(719,33317477405),(721,2301023187597315897506),(731,8458015777018396),(732,8776605330143394),(739,12674635349135400),(740,213845),(745,4367733621030212258),(746,28476211228),(749,8671329508740207),(754,33483477621),(755,59093200),(758,17074703667368),(759,4476028846138249758),(764,39219120649),(766,8354870812833434),(773,53310635),(776,8460291593560743),(779,1659439785963174420),(781,33619830450),(783,17212275796668),(790,9577927540743176),(791,12673878489058825),(793,5318195852086909998),(796,33480356023),(798,16524812852395),(799,63037134),(800,32126883466),(806,12814753958234673),(823,7660102774241140784),(824,62773993),(835,25028816327244),(838,31724762787),(840,17136162006681),(841,7009925527627107332),(842,6597218146253824551),(846,15490523148425),(848,63810236),(861,32670840503),(863,15966584508457),(865,32397160095),(873,65399016),(877,8707407369032345),(883,54625950),(884,4185192337487710217),(891,16517131436607),(894,30256766665),(895,203625),(896,25684438062),(905,17074701303854),(910,8670639898856598),(911,59093152),(912,7496608272421),(913,31319215759),(914,32124522121),(915,25029621634117),(916,8495682662785167),(917,208749),(918,213789),(919,207625),(920,199467),(921,65383060),(922,2092913033848825864),(924,217873),(925,221969),(928,215833),(930,32795871380),(931,32935062162),(933,51216448),(935,219933),(937,23380213668425),(942,221983),(943,1126370396328040087066),(944,201509),(945,8777776389260450),(949,4494256695679222946),(950,14868010840724),(951,203559),(952,1145030521620654243791900),(953,188199),(954,217897),(956,32808217236),(957,4261369790873113),(959,217903),(964,33480855193),(967,31333109385),(968,215863),(971,65389216),(972,204601),(973,211771),(974,14779444765),(977,222011),(979,14539541818414106),(983,222017),(984,7927568107846684),(985,2994802723142169),(986,201541),(987,4512236522647139391),(990,28508236431),(992,215881),(993,217929),(995,14680279306769434),(996,217933),(997,4367592539003115170),(1000,217935),(1003,4088545417140809),(1004,215893),(1006,38400704026),(1008,8119520622127),(1009,215929),(1010,33344816832),(1012,208745),(1013,33617724092),(1014,201581),(1016,6054708269593),(1020,4087236378506265),(1023,3418735597346335),(1026,25012299410),(1028,2301023681623922672802),(1030,19253279076872),(1032,25012299413),(1033,2291220887216281655358),(1034,188269),(1035,17143019446473),(1037,15420056705096),(1038,15147331818117),(1039,174873),(1040,4265431901958173),(1042,32405560992),(1046,65392839),(1047,211839),(1048,24202295917081),(1049,55864221215),(1052,17132664728712),(1059,1948551218563944980),(1060,26267243543607),(1061,1144975072032787807147140),(1065,65111617),(1073,99886),(1084,8739647007),(1093,19257708261908),(1094,8776327622895752),(1095,3283766948358286364),(1097,16454074589839),(1098,33479034461),(1103,33483506371),(1108,15187342879),(1112,31865277065),(1113,20218437193225),(1114,55397013),(1115,30913940105),(1116,8774124707282998),(1118,32126883463),(1121,31328412357),(1122,33484271257),(1123,4186389445971357828),(1124,2143214871364120891942),(1126,2143215221273492738599),(1128,4294052922707957263),(1129,31316855445),(1135,16787448310297),(1148,29046965912),(1149,3447375862455889934),(1150,30115922460),(1151,47270105629),(1152,55617565),(1153,13766482530950),(1154,6697284814273593),(1156,64067260),(1157,3948149370803751),(1158,14594338750485),(1161,11566520275590),(1162,17144227412181),(1163,595841864648240012910748825),(1164,39922315),(1166,32798492308),(1167,8671255282406038),(1170,14595390725148),(1187,6767928974275112),(1190,36653776406),(1194,16243347257010),(1195,32260014646),(1196,62971950),(1197,16522770964526),(1199,16245759992431),(1203,8456776678927384),(1215,50684576),(1216,12942925922876),(1219,2198555455842092605487),(1250,6676542143001),(1264,32260022326),(1304,3608801539461231113),(1309,25012288575),(1315,7896168564861064),(1334,31858448015),(1340,12806294371880),(1341,12804412702248),(1344,14178790465064),(1348,50691232),(1352,2217218724401391112250),(1355,8457053698028584),(1361,8741143254695976),(1363,31316856463),(1366,17072526508061),(1374,3241090911319065),(1375,4476207525516120252),(1376,39922311),(1377,61962395),(1378,3948292176103945),(1379,17067426214941),(1381,16042700419222),(1383,48788526),(1391,8460291861996197),(1392,17281662946454),(1393,17140191948447),(1394,1750392625837128212),(1395,1921853942472090087977),(1397,61164169),(1398,64086715),(1402,17063668104221),(1403,8600478255755410),(1406,16800082392228),(1407,8775229331048584),(1409,27693751942),(1417,8457467893940278),(1424,4512232880514886826),(1440,4439367835573112470),(1449,3826102565609973824),(1460,33349025984),(1462,32266358865),(1467,17075369240229),(1469,2051486117932719693862),(1470,211743),(1472,16522768597021),(1478,54077071),(1483,2092913038010362900),(1484,63292105),(1495,16452051345033),(1496,29980394046),(1498,7984500744212),(1499,32122162831),(1501,33484820633),(1503,7586881547922321928),(1507,1108825958294313782799),(1519,19527755643418),(1526,23380216818196),(1532,16798213057224),(1533,4494186877221950114),(1538,25146769567),(1539,8174203805159465),(1540,1178151740606210692957338),(1544,9857679692672008),(1545,8599304377770032),(1548,9857674860046351),(1549,16791489300528),(1551,8777501774025392),(1554,33484825289),(1558,33483494071),(1560,553570364362977528808482),(1567,17135753573012),(1570,2593897362220654816790),(1571,10915272582786585),(1572,17132664728724),(1579,5850371461504555),(1587,7330463102278665),(1594,2208571672935683616815),(1602,27017947271),(1618,19730826817049),(1620,30096514076),(1621,6697974966025276),(1624,12943198595120),(1625,16593129939120),(1628,12943195449400),(1634,31853726345),(1638,8175715096754217),(1649,14317584990288),(1650,1182753896725525064395396),(1651,8596278273656853),(1652,4511848260949840518),(1654,32931145365),(1657,17063662074908),(1658,22053726269),(1659,25276006548),(1660,17143947683481),(1661,12806266844188),(1663,33484262025),(1667,16522779047960),(1675,6677217972761),(1677,30094416924),(1680,1995748864155709680783),(1681,4494221992884798626),(1683,17136699139225),(1686,2143215012239865051183),(1687,55650955),(1693,33476931189),(1697,17074673992220),(1698,12806265531421),(1700,4494186326666609826),(1710,14593535063701),(1711,16380515141742),(1712,850137609374258180628),(1719,16386965430833),(1720,4088064374488601),(1725,55650951),(1726,4367733418495402661),(1727,3429009950399815209),(1730,8777501501899929),(1737,38401760799),(1742,13080634409022),(1750,2227092307909439729813),(1756,2201915943829148222),(1758,1737062235410834150415),(1768,6803528087068830),(1776,3392558803611570697),(1777,4530109155565733026),(1778,28942725298713),(1779,31733154491),(1780,6768549330758798),(1790,4493834345506768034),(1797,2300897227269826777798),(1808,2199422119911302156368),(1809,32808217284),(1812,62496963),(1813,32528492181),(1814,19662106279450),(1815,32263430221),(1816,2198555242800705986090),(1817,33612203674),(1818,33483509464),(1819,16255839775),(1820,10915272985439766),(1821,17072539075112),(1822,16661983364258),(1823,3392698029271178791),(1825,17143555255977),(1826,25028950542379),(1827,147225),(1828,1587239527471389704),(1830,59091664),(1831,8848421755651234),(1832,4493904851952564386),(1834,29980980287),(1835,13835339641494),(1837,8425243860378778),(1838,47270107673),(1839,17209454042763),(1840,7982882242073),(1841,8738934552300096),(1842,33618510524),(1843,19251257945108),(1844,146201),(1845,16861685962389),(1846,30254925464),(1848,32932193938),(1850,55675557),(1851,28506688165),(1852,52529829),(1853,162603),(1855,8326473333273),(1857,1587452352362983956),(1859,3416946066076180),(1860,9894929287908374),(1862,32806896315),(1864,22962928652831),(1865,8777913827689634),(1867,181017),(1868,11553609112604),(1872,32812422876),(1874,31327619733),(1876,17142330241684),(1886,213819),(1888,32132906127),(1891,14661852410516),(1894,1968078747563299769476),(1895,19528694905369),(1896,25146769038),(1898,4155611591496223),(1899,4258024128515438630),(1900,4087235848452633),(1902,17143962128088),(1903,65398935),(1904,8531211309384866),(1905,45665790493),(1906,674479280155281863190),(1908,59063961),(1910,19257704591894),(1911,9857679023157780),(1913,4494256488447059094),(1914,33484826777),(1916,5912387943879447048),(1920,17143552896681),(1921,11969020535539732),(1922,42159861277),(1923,33481125529),(1925,2300843185038520583330),(1927,17279518606498),(1929,19662107328025),(1931,849633063622406318088),(1932,1876493624525753369),(1934,8460291861991589),(1936,65333865),(1937,2092913037880341012),(1938,7755433907398788),(1939,8777841881485974),(1940,5588619561984085017),(1942,17144231355081),(1944,28391902051359),(1945,5851509457433),(1946,4439684908055106198),(1948,2994802186271258),(1949,13078217176217),(1950,10351428197436934),(1952,3536461789303968276),(1953,8142873914863257),(1954,59091616),(1956,19657938711054),(1957,33479309520),(1958,4403621339513583778),(1960,14321487286926),(1962,13081841052814),(1963,16592989691590),(1965,2995972839846408),(1966,17142341011592),(1967,4087720777363990),(1968,171807),(1971,13764333998724),(1974,15147331783189),(1976,33484300969),(1978,38401752601),(1980,1750392832129249814),(1983,32397163708),(1984,32927468164),(1985,28395928854047),(1986,19662107340319),(1987,38401764895),(1988,6026877340765142554),(1994,47270113357),(1996,4494115958587740834),(1999,32125832847),(2001,17144230531737),(2002,8777846451187913),(2003,33193800340),(2004,8777492768830100),(2006,17133872687239),(2007,19253279078937),(2009,14868010840712),(2010,32939020485),(2012,19662099986966),(2013,38400704029),(2014,13237654558650423),(2015,31862131332),(2017,33472999081),(2018,16524005974665),(2022,38398606870),(2023,23376050819604),(2026,47270111824),(2027,9575656581255694),(2028,6505522369361611780),(2031,30657317513),(2032,159513),(2034,3824198903642761244),(2035,9857682921763350),(2036,15966585245193),(2037,8457453658202665),(2038,4087720777101846),(2040,8777432656093865),(2041,65389269),(2042,61196988),(2043,25953136304),(2044,24204447889496),(2045,3500820990655270020),(2046,2092772301328890390),(2049,33484292791),(2050,6415673073930374),(2052,19257704591892),(2054,6330125138452),(2057,1806263412626905484291134),(2060,14680278365934618),(2061,9857680237408788),(2062,10915478741216793),(2063,17075377121445),(2064,8213862748890262),(2065,11970669802986004),(2067,32395845796),(2070,19662099986969),(2071,12528158519831),(2074,11759150178277902),(2075,16524811281039),(2079,10911423485731862),(2080,25543392915),(2081,2861373216079587585045),(2082,8809381163263135),(2083,185125),(2084,4259506151437727906),(2085,7894724658131481),(2086,8353908740159153),(2087,8600134121500818),(2088,8600134121514648),(2089,15418303788696),(2090,4512130080474495138),(2091,16797807227026),(2092,9859946764315668),(2096,23380216818244),(2099,8777501774012585),(2100,8738530559813148),(2101,4263158246033437),(2102,1750639671550686230),(2103,8742248285567144),(2104,59081369),(2105,7983292773917),(2106,21649759878),(2107,3392910653373043239),(2108,17075377129693),(2109,2217651984758623746088),(2111,60132028),(2112,30659676804),(2113,6696445660651049),(2115,65383108),(2116,4331844943831732422),(2118,32931145362),(2120,7933278745),(2123,32126883471),(2124,32132126375),(2125,10351839440555529),(2127,14177456166025),(2128,62758001),(2130,29980982970),(2132,15415728427036),(2134,30123327649),(2135,15415743107100),(2136,63291068),(2137,31316856454),(2139,24471752329),(2140,30914203273),(2144,7261183391841807),(2145,24471752335),(2146,32125833383),(2147,17074671895068),(2148,17074701262876),(2150,20493045880330),(2151,17072545366044),(2152,33344755740),(2154,32807696572),(2156,31320527015),(2157,5282448598629926952),(2158,11567326368388),(2159,17205151221402),(2160,31733954748),(2162,33349025838),(2164,7895069038256704),(2166,4530145099213014178),(2167,7472512969771584),(2168,15693991201412),(2169,33484804777),(2170,58820192),(2171,1182661663005155988947608),(2172,4367733418503521393),(2175,19528694905364),(2177,17140997254809),(2179,4087238131464730),(2181,8777495992421512),(2182,8176613288129160),(2187,25953123993),(2188,65389264),(2189,17143548964505),(2190,1736990112672209195556),(2191,41492101),(2192,8454709710700056),(2193,3392345773233689127),(2194,7893821484461105),(2195,11565310743172),(2196,11757088458423831),(2197,63275680),(2198,31853726340),(2201,4511883240118263450),(2202,2273281190090261504662),(2203,1107140187307116556260484),(2204,49373347),(2206,16724382278824),(2207,15490523146372),(2208,7825802244214951),(2209,17005571305122),(2210,32529540757),(2213,25953391264),(2215,21243958409),(2217,13766487779977),(2218,3753903960814033468),(2219,2784866206236182),(2220,32405564111),(2221,3970782154280478853),(2222,4169151857939541654),(2223,22455852682),(2224,38407009823),(2227,5911824375046506504),(2228,32927468181),(2229,25550747299),(2232,19662508932622),(2235,7261189985566748),(2236,5912387943877872681),(2238,11443182326026280),(2242,33350330563),(2243,4438310239204883609),(2244,8459669358027328),(2245,4185544539601449621),(2249,19254487038489),(2250,8742242753757760),(2251,55405747),(2253,4438204754808360086),(2254,17144227934409),(2255,12940772145201),(2256,33481150168),(2257,7984500744217),(2260,4087236379032089),(2262,32274994855),(2263,65383095),(2267,33476149947),(2269,16449637537418),(2272,3418941755776543),(2274,3241230900935193),(2277,15693991201417),(2280,32932195507),(2281,55388804),(2282,31316855428),(2285,30917873289),(2286,8178604278108836),(2287,16522783289896),(2288,17074701291560),(2289,31455794831),(2290,23666706056),(2294,12803069782666),(2295,16522789581424),(2296,33483240145),(2297,4494045451200596104),(2298,11016496293518),(2299,1811173830022269007913),(2300,22588495497),(2302,33484298981),(2304,61978811),(2307,32932193927),(2308,63275710),(2311,33479295647),(2312,10915271640109599),(2315,39220170789),(2316,27699004047),(2317,17144220045977),(2318,16656067552917),(2319,63289531),(2320,32275014287),(2321,8776879538801800),(2323,17132664727699),(2327,38398606874),(2328,17144363713698),(2331,33479305881),(2333,13448829772528687),(2336,3876132708717076),(2340,33617721537),(2342,1173121464881394196),(2343,1108825958292836601350),(2344,16797136160921),(2345,16522789576750),(2346,65383064),(2347,2784866206248479),(2349,21381569851926),(2353,4088545416614441),(2354,11424001565),(2356,1737170469836129591343),(2358,1736990112672211292710),(2362,25953136288),(2365,7894513927352340),(2369,8777502049788073),(2370,50684064),(2371,17143550546585),(2372,14539262907936281),(2373,9894925792210457)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26428,get4 s26428 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26428 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x533cbd64e482a686451af854935d217d4ca31b95910a9c43e0b48bd6533874a0a98d4a06f95263448c0e56c9ca2321873243b88ce21791ae1d090e5533c2a60b48bd647e94ce56ccc6e34495931e188dd562d39a3889385554ce2243749337c0893210f42a752982a612794990a9c74a0a98b2611142a710f954e1d282d211195522ad8b522d5a0f20a94e3b1af82d90a9cc0e1d28df66f38a32289840a53483160078d561c5872208a82da03882a638e422b08c822a26355530b48c0e2f58d1232188ce2179cf246b815663898fe63e8d92209942d553e19e54cce22385944d549c2fe0c18435546d3fe38693f9537cb428ea843e00694c947ed1fa43754d384b93052f5c2d22f594bb2d094971ee843d2f5dfea0b48b425258bd652e94cf10f94cb0c18c0e72854bb42f849e4314bd72f59732526849e529d9524e8549b8579379525c2d233984460f48121518cb421ee50ab42a84a274c513b2739e0e0b650ab4e1849e4d7489722590aa6b89139508e1f22e9438f0e3835e0dd9ad10e3da520e39b194fdcb5236c45f32c485f14e4ccc63349c351e1c9da71a40d330396067608c8607d80d229c8b521e19ce94c9dc022099c0d46bc15663c45df32188de2749c69112cd92731417705d98ba11298b105dc4526de416705d986e05997b5119c3de2d6a3b90b4c2d21199b8e6e48c9250a85de111874a3529cea46e4ba747a8e2248d4b9701aa1b9177c2d21199b8e6e48c9211188525148b965128a628388df649b8dc23718ba64dd85de6d94ba744282fe6d98d926e28ba60f490a260e4b970b484666e39b92324a18d1bfc8262089b824539b850b4c44611982d26e38d0a3418bbe4539b822e582fe10f882643b874a728a2d28ea8406658801273845db41d93250b4c5da11984463428d064539b8246b9b8e6d98722209936650b85de49782d23849425176d1ae1118d0a1199b8e6d985da1bf88d64b8dcf246ec8266e046ff46b84666d985da3418d0a6e384461bf88261f29b81176c5da4d946ff73c86fe6e051af1118d062c484666e382fe2e68bc273c9b82209942e43b8e125098a6282446ff209942e4fb8e2e509446746d86fe341846649d9375119c6fe46e8d0610f91b646b91b61bf8d0611191ba0ed84664e751bb1bf8d0646d92e21bf843e46e83e61c587224c1923f040923d4c2c33e1b751bb1bf8d0646e524b040a2bd1bfc44657586fd40ad6be5b296ae22a96cd3b7d3ee12a936534ad9aa20999a1214d3fe3859451119c4666c8845a64046ff1bf84462ca88510acc1020ac4c9b05a987661e986a6068be62bc8d2a40a8c99214c6fe4c1954e05a8ede61d987a61a981a209845e53f46ff46d84462148bbe2f19cf21bf87224c292494c6e4324c1530b0b4942a428930361d882661a524b23b812305a817204846ff46d816a61d985261a86fe20996bd214c4460ee91b6214939e05a987a1179819214c4460ee8b120bf8d0a2f08b9a73c93021c5872256188522348a6204da091214c8de29b930621482aa1839e1e00d816a61e981a61a845e492530705a81565ed53031118bc24c086fe2e68b122da82fe4fb93ea43794023629e1e37d8a662ea816a1ed530305a98514bec16a61e52b74ad96092d9cec67498db22588b65026c0e603b89e202652e34b193753c0c9d236c43a70e983726c64edf3b7981a0dbc36e6144edf0dc84b70e79b01000d82e61e981a11284b63c28f023b78e6200052c74b198720e79bed4b1c3a60e89851115dc62115845264052836e283966d9527f0db9aad49dc49e4e7438b88e838a0d7981948fc2aa8af520f1c893024ff44631189b0d46bc96646b43f72bd83f5119c45e11998b11fcc6fe1fc428b1cd828947dc81a6e0417705d815e63d4c672ce8c6684d51bb46b91b73318cae70f51af4e784a24ff51ab640958a63f518333ba4411bbcec61bb4f1f2d08f1d44cc7e244c51672d68c0e2178c85176d42e17693ed453c7ca73c51333399131452ccf27e2514333f9f89216c8b62164ee74598ee634a51332d083d278e512f49180ba4d850fb4d980be50150a350580ba49b4c7b2178c7919fc0b6428467304c93f119bc67e19c938219b937d19fd3ca4e186924ea467319c867e4e94c533148c564e44c13304a3c543dd2e602f9291435d0d649f80be49d50d702d946142bd0ae04aa18142bd4ba04c947d428c0ba554507704a812e4e4505706889a281150531a386a64f250477f5953540cc7fe3fd4ffb1a386a65944ff73e38eaa3e69f113f7d6ae1d096bd0afda420af4fcf54184a655c4f7714685321584f7302e80b654c4f573158c5256c4e2b35281b91fec7fa38a49b31b0858629c89b13d4c11e54d4f4b35e923d3c9da2a11c99dd35dc2e2763479f60e9b861e79b8130fc1ea37288f62728d7630f8a062b54f1b6d29c0a11a9b193c5d83a3c3c1526314eff7df84453bbdbe647d9a053adcefe3c946f329586f1131c8d21314ea3198a4028b59c79001ce160014e2b3e58639) (ReplayFast.packedGroup 6 0x2769f692f5d8425f896721f588021d28d4a06f96725f897061d28d463528d3e7149672110830634b95860da95ce3018bd65c38996216a0e62e787fa5a247d78f0836a59d8bda1f5949661ad716384970d610d68620057e766f99d60d89a055f8c4c220057cb27189da73b57c7001926d5d3d74e26a57ab562a4a600195b738695b5592d6be388970d40dccc2525903650a480320084c940dc0065af4bd759c903650a4803200840e2f596e140dd496592a0fe7ef4bd72f58cea0da4bd75ea8bd600197c63408bba30195ce40d88be5ae4bd73018bd64fb57ab5ea97c733f83695ead54e0018d025cf94961d9964b5929dae5e583662089ad55e5c82261d57536ba9b360de982d200d6e2110874a58b88015cfd6ba38496c1200d736200973e33a8cee5d4578f31b9ca15d4c3823c6d81a05b9b150e0d74e03f90fa0e08f195d3da220e097ed5cfd7363c98803110874a5cd880258bc06a7c048030b48cea33b9a5a200838258b573756280065c2c11e56b56cf5b3800651257074dd811e55855434bf870e11d950b541950946bd1ae0019542386953d5b8d1ae3d4c0063d44a2f02a86111f6c8ee1f68a2e21d56b73c4914336c89da03b4b132c48625301c36a59d91421d98c0657356af5ab96b55b7da263249a2955ad56a04b946d5addc363249c395abcc9e32d9c3d573d5ce6fa55073869505302cb4231f8c762188c0a7a8862559ac4ba4bf966a542569323b8b9e8f9564b592986d5a1c70e4bf567f5dd9ece0f84a832308a8159dd6769369b0159dd6760d99bc26ab567760183626144cc33309c2e32d9c29330ccc23339c3559cd67270c8c9270b567332a8cc270f5607028960559ac70e3da50fb60b846a619436b43e836a6fb83626b4564b6b383666c5554b55280ba4a5560b61b815a5ed448770f9b1e1219c0d0a9c2a66c551f7364978d321d1f661e4c073018c8511dc476582563b71f9b0158dce4a33a95b158cc82270d4aeb2b78aea6b5562f5ed846e60b447711d98b211a98b911dc48211d9ae958ad6126a384fe653561313e852a65d560b63b9b0e11b9b4157dd84a6c280ed0dac36a43e55f36d2847a70255d361d987a0cb987156cd5b26b498060ea9aad56cd5b20e4839661c54fb53e8e2254155b36fb839a614559370e9b4a11f98f90dac37e0da9aad551dc7655154d30b48f273da80fe3c954973018c8670b531b4c69495533d1a266f549b52e949a0da9ada1219ac552edc3a1219c09526d49a12191a26b6549b4689ac5525cc124b891a32cd8aea2e0a08e015519346891914c6cc120da92e370e848a63e51a3468836a0e09805483d4f66554bf32ba839a86d8bf147dd82e09f97b546ed82e61e847e5ed51a36b498720d99b193c9cf266754f6b4688f6a6c8846a6d351a36d09c1211c9b0d43edb1a69483966c04f6b121847a6ba4f0f2f98c260cb8af66b44c872079c21304dada12298a9301c8228aa41633918b4e85c98fe0589875200db16606816262c42d30b49b226ba847e62c42d30b491a211c99010b4db4e12298b90a9dc3212298f5034c2a60b480d22988df61d284462c995262009b8e3708c066e28c1237e8c7d304ccb64b89429301e1da1bf90ed200c0d22988df637282a60b497323018d12234844673c9b826e3843e209a12e2004c070b482a60348a6237d8dc26e395263399fea8769b861cc91f643b4803507938e04c98c51e1c9be20040d31e180d20a99b8e0b48c066e28cb6512874a3528e222ea8c125dd8b525254c1349b81ba0689969301c78652e82d11e1c0d20a99b8e54982d21d28c0610f8c0e1119f022ca801a01a9b82728983a209878643e4c07034874a34f8d4a35182a66e395260b48bbe1118d1210f8c0e56c87c62b59cee46e90ed2f5ce2250947c787988ce04d9d2510dcb362e040d30a99b8e0b480d210d94a68648cb63309b8a6e18b4217ca4421ee8bd510dc2d20a980d210d9b8e86487c61ee4bd70eea4d12e1c36660e47c72d0874f32d9b89034c0d20a982d2526843e303874e321a1322d09af26e2837e6d9474f11182a66e38c066e1882286840d31118c8a0a99b8e0b4843e3038bd63448c063218b2e6e28ade0d688de1e58b864018f6a1d39b822a687c660e80d23c34c070a99b8e2339cf26e088268684bd70b482a633983d2255db8605b9839177c16263142a754982d21d28bd64e482a62988df6301895635189d2177910a6fe45df0a9895688c8a6237d82d2301973223485dd255cbd64e489560a98852838926e5148a6237d8dca10f815630485d263849570a98bd6344973225588d242aa0e203b87164c68721255c2a62f58d122988df623497323708dca0b48c061d284463218b5a10f8b2632094d20c5801e355a27e038a3167a242a72f593921d282d20a9910a53389564dd843e5328b5a0e39f0201a92c5255c2a62f593921d294ce3528d4651295260b48e22546843e1c5920e510910a30387ba749939e2d697760f9926e06e8956068989a116995d)) (q (ReplayFast.packedGroup 6 0x36483322e2423332d82310f2d6ae4318e265328b2e0f29c3663f9ad62ba808a2bf80550f2ccb663e9ad20228afe90b43830218486013804a0d696ce103838270d9ad64688d8238b87ba214438302184860e0840e096804e012835a1ba88560f280fe0b980da03588ea5b486da59f48eb8f79499215c04a013808610383e11bac40e096835a6b49a222bda42e03f8ed252e8e564609c2a58c8c310e0c486021804e012825a10382320d683820f282e61ba88521f5c0061eec11e5af46eb5dd86db35b87b9155c85200196d50f2d4ce3649a050e0d31a36486d908cd79a5e798fa4b8815a688815270a82e60b8987203681e208c88ea215898e2d487b9021c04e021855601284ba121808601284420f2825a3c983821ba80fe449874e11a816e6d1474f05b9c051bad1261f5408701284ba01284420f2804e1ba80c611083ca32d808605498f91bac04a11083ca031848601284420f2804e0d680860969a5a58e8b362b78d922e090063f6815272298b9178cb824018fda30c455733091265ab408761c8cb6021448712f804911dc0fe68843770dd98650a8cb865824257122a49d031d8fe0549875021d87260b97b60959851013c04e01283d602184be11d80c62f58f19031c04a013808612f9b1e03182a111dc04a0f38441031cc926c8408701283d6013981a05498b1013c04a0f3844212f9462012804e0f598766fc84ba0219a2603f8486703958a1ba9709021c15263f404f01283d60f384be12e874e324844211d808601380c62f59ada2f59bf612e835a2528eca3cc9a2a03f82e670482065b486ea1558d821784bd72d08c79031c3ce12f84425189671013cb862f682e6013815262a404f081804a0d6804e2528ece39780c51d3c04a12e84be0f583ce1d382a30d683ce0f584ba2f582a27f896d10fdc35a68a99be2f983f690b42a312e83d61f582e60b882a25b48bc617a874a10a94965924bd76018af690b8ed23958bd661b8c262f9918261e4bd790b8ed23958af65e58c311d3c442096804a0d6874e5188bd52f6c1526284bd7304815246a4b8705b815263d474f09697b6122847751898790e0d0fa0ddc0fe5fb40c703183331e588ed096d39e00195b905dc176934404b0e0804a1d2962e11142572b791f5012c38211d83320dd804a1d3820a55c915a45580d21d28d4a2f68d2e55b8d6e06997764a881ba3fc995e5f499a666a976a09682560218c5e0119fb11d3c942082d3921d39b8d012c3760cc83820828049217d9e263189766df420b344843e111846e006885d012c33211d8382551804a6069af205799d662c8e5290c8715012c38211d833201295461c887164c18e5290c404b034874a5518c8a6e3983a6e28ade111a2d265a8b3602187226d98d9208295762e0a49e4a98a4e40382c639794722e180490ddc33211d838234196ae2f5847625043330cc83826bc816a606433311d83820cc83762f58b422f6d5261d28d3e351843e30385f25324bd71f080d2200c74a34b8d4a55c8a4e83d43770e083320dd94de11143770dd833211d838220083823428bba3228b2a237882e326480320096e12e1c2521b94803034874a352a2d206f81a665a433311d83820cc89421f08b4283747c346d88026e343330cc816a1f043331f0837632284760e080d200198520cc8ce6048433361e845e2ce843e0cc854e155855261998461868e011f0c3820dd84766e386fe5578e1255943770e08445026cd9a36780990d7c35e69e409b1f080990dcd19a0dd837261c48033249b9112ddaf212d981911dc80211d8b8660683826bc9b020e895d66c64b870e0847612d9af111dc8020e084760dbcb860dc836d2e1d83a0de9b65200c3822009af269483866c048030e0835e49f9a790d7c3620d79b651fec38a2e19a7917ce1f2457447701a846f7c087490ffc70e66643830ff88021d28b268e583825f8880223983fe1d28b2a1038b260bf958611ba3c24bf8d3e8f996921c383223669afa0068dc620187fa30681f244994f211d932653f446f11b83825f8880223983fe1d28b2a103a2d22c985f234f8d4a5a481be6be8dc62018c1a4498bd611d9a362f68e1a5774bdb0698d292f5c70e675a24668145f317c870e2f58f6a44984752f5d4a60478e0e57945f35b785f25d3446f0ff874a2008b268e583fe2ca88020e097e25c188e6103874a2c997522c48d3e5a49afa4ac8dc62018c1a44984761c399d611b98a12c4d86a047a1910ffcb120e097e223b8bd61f887de5ab836a0ff93f68f04bd72c488020e097e223b874a5a196768f08d3e351a3e22f596ae36c8d6e0ff4bd711083062e78d9a87c840607c94f26554b130e097e223b8b121f8836a5c14b1359d97051fad7ee1f5c16e68743835f888021d298421f58b261038bd631f8b2a525838233085f23028626367886a8e587e90e0cb2a31f8b26558986a57884768e5886a3c695fe2c483812f5d6723da92b11f5c74a5f88bd60ff8b522d08cc20da87d65588d4a36c9496) (ReplayFast.packedGroup 6 0x70f8c8a01181221039ad65e897a60589c363408b320209876013809685c857a2d88b5e08281fa08c968200387de10280ee08a9809082c2e2689404b0118122012a35a012820a045d6ae0118122132811610382f256ca1722d78b1278391410bcd6ae0458046048840e85b95b1082c046048a1b2859801e02a80ae2578b4e01284ca0bc82090ccdfea18442f3011a1b285980aa3918b860958d721f68a2221d42572d3a0dd082d87a5c9972a38186126198aa61ae8409012c046048840e130804a58d8b5a551834e00a94c9012c04a02c8122130816210395b25b8404b04884c205880460c0804e012924a0c796062a88ab22ad8aba8f1980a0b99e0e1d28c3e355404b04881623228046103820a85c8049082c4c204881620138d02011840e2ac8b622d78342082823200380661029da20b899ed08cc0e603787de07a95c237da162284a2b9082c1220588c8a103804b601987a082804a3b4420b048816210395b290b404f0118122103a18685b83465ca987a5c997b602aa282013848e6199bd20b989e256c9545058c046391895e33f82a1048c04611083b209582320118442048820a5ab9c3605898760ec84ca0bc8115058d7a25e983b285ba17201a80962e59e86039412301184420ec8256130823201184420489c365e897a60ec8d0205898765b882f30ea9bf1058c0962e5806a05880e5048c3b20484233011823211083b2095cb5a0d3800a11b40eb03a8db108cc04611083b208296ae08c8256132811602c804611083b213282f20ea96ae4ac9bf66cd847a0ff9be50bcd6ae70e804611083b213292b20ff95f1095c04611083b20828232130825604980b25b897360bc83aa6fd9b3611e999a3bb82e10bcdc3a11d95f1095d6e25cd95920ea899108cc04611083b20958232132916e2a8a39508cc25608296ae61c982e03d823260b95d24058e62022a19908cd87a32191ba3be939e3958231095c04611083b2095806a45b8aa20c8425713082560229735095d1ba5cd42330478d0d082c04611083b2859800a8ea416385ca16e07a87de2a5412333f816270b411712e9376200a3c1040de0e3c48355022d82e61e847a0dd40832fc839a3609545013d5b253e404b3958f0d011c04a01380466bc808204083e6045843d020c08a36080466c7804e6bc8cc6012835a10f84460209b1a04881720559b1662c816a60699d65d789761189b21048cade0824083011804e111808a6c79af233180d2001804a2ef8bc602096bd022c0460139af2048843e02281172598115082cf0a3c18dfe3f68b8e2e087960208a91048c04e0119af2012808a10f84465b483d23448d065d7811705598b1040c04e012808a0f48445022c046606804e05a9af1020c82673c9b11011c04e10f808208c804e01280461c58722111843e549810201a83d2259913a369808a2c981164f081566388552636861a8e841171c8913a25987160348d123418c0e1f181160b686de7d1861a74990c6116811e63898da154917d045c2c61af917a038410308c804e0128046111a2160f98bc623b9cf252581221e796e5011c04e10f8046020cc8a1f094620824047013843e08c80462598101011c082011804e0bc408b0d69b8e6d99b8a63181163648ade02282566e442f303482f2055811e63e98e236497150bcdb666e28d92100411710f835a6e39b666e298c62cd8d922b7808a2e0900218a9e7a15385526d5a376186802e40241030118331020c04e10f80463418d1201280825d783e5020c0460138d1211180d2012835a0f98a9a020811e05598fa63f98e22cd8d922b785e1020c35a6e39b666e29b822cd8d922b7882617840472c4804e10f844a0408232111804a1c887160aa813a020a43220b89f22f083d20349cf201181223398c99011cbc21119cf20f482f20d69b8e60e9b821bf80461c9816e2bc9b863399b922ce8be60458c2a405862a3498a9e0ce8d16136854e13b9b55112c04a01384460f483cb4c18f1508cc04e034804a08c84460f283d208287d50f2c2325b4804e10f9526012844a1f0820a3038b422ec83c9112c2325b4804e01283e603480065af844610f95262e88bc673c94964c088da20b80d200191ea1d28d4a5329ca25b28be23f79b823b99c250f2e1f22b39ca108cc04e01283ca08c84461129ee22c98d0610f8c0e034800654984862119d25121d84a121444b341843e344975e11180d20018a9a112815604798fa6388d925b0444b6e39b666e2844a6e0423301383ca08c448710f8d063038d12034800654988de3a5978d0f2c04e0128bc211183d20f28ce6322835a73c88de20b8c9a6e3983a6e48be63198e06122885d0f2c4460e0c122255433301382330f98049021c5de6e1404f01284ba013405717a898a5dd40531e8a2fa014404f013805626a84866c6804a1d29b026758d920b985565dd8d4a36d9f6a23b9035015c04a12e8086121804e012838233096ae460840e330835a0f2823270d9ad62cd8aea0158ed23f49bf2))) (q (q (ReplayFast.packedGroup 6 0x8bf60bb81160ad8ce201b809203a8d6e31d406f011800208c82ee01b81160a782b63388b1e0bf8bf60dca25a2ca801a8439d2606f977691080460a282b255c95624a89a2e55542b70a7811601b82ee3608232000804633882f210ca12e31fa4428db886a0a282b62769c150add56255b95562c687420cc42b32fd89da40ba4462d582b10a7c06e08c800201191ae0a7835e33880450a7d1ae33882f10a2c28a3368cce6e2428b6e18cd270a411701b8046045998a0f241170e2828a01b82ee08c80460008bf60bc83ca0a7888231288e68f888ee29b884e1f3a10e89c843204582b22d48c8236897763728d2e37781be0ec9506129978a87b99e10acc3a63688d3e17c8ec50a7c06e018428b01b823201191ae0f3806e000828a0f29132018428b011823246b806e0b4914a0ad82b2336833901bc00208c80462fd828a31d8b5231f88661e2a4420e282ee13284265dd968601b91924bf8da636c8dd6377895a0a7a0a6483406f03ba24e276806e1f9428b01182320e2828a109836a10595410a2c38a08c80460a291ad0e2c04633880010bbc04600082ee08ca3c20e283cf0bc835f2c7835d0e2e3c20bb828b1098369018c28a018435f0bc83720c8c06a0c843336c49aca4689c1d0aec006477414307ba3e902bc7361ce82b9018d8c60569b85000c046000841e05080620f7806205082f2018814201e82328f080460008306300915e03480ad0a9d73e3858e225c4411700c81168fc40af2d98da5018c046000841e02b87660118b0608c80023008142018833225989ee1c587220c1914a0e2835e2f18ba27498ec636a9dea258887a0b696da0a985050d7d86a0a284490ccc0ae1d980462c182320008c020188142452838a0cc9c520c19d2625987220d789da2e78ed50d7cbd203b8b4a0b1887a5b682b655a98f50cce3c261a82b6207a3ed0a2c17205598f5018c0ae0a280461d98002105914a0e282b20ad9ace6e19c326c59c1a018845e3b087f26fa42b359288b65b3428b0a280ae000804630083062c18cf27149d262ef8046300830657d428b0118c465b440af05083da0d7833205082d20a280020ac80ad0ecd5728d192a10acc0462c18c020c183ca23b88e68f88b9e1ef8a6e23f83a626382b21c5436f2b394210d7c1420cc82d20f691ad0ccc1420118cf202b428b08c81420b483da8f04143011841600040af02b9b8605a986d02bc16e05c983901ec3f60ff400302b804601e842601a83320008b1e0bf8c46050a25a30e8716369905a34b8dd63778d3e2d99c662ae873a04d828a0aba1f284492367e180da22593c1050c0ae575807b08c8332000804602b8b1e0bf836e0ec8da641683e68788d3e002800e006807a0d79eba2ff88ee21b81420a843b30db80022f180ae0f38232100436f08c800202b80460db8b2a109a3e60e0436f0ec804602b82320008c3a0118b1e0bf836e0e0914e8f896920e98daa896801a3b143a735a85f274940eb01a80e9039cbbe2ee80e50ccc00201180ae2c782fe0cc8c463698d3e30e8b662ae94210dcc3720e99af10ccc0020ec80ae08c83320f48bc6100433302b95d608c8331112db822079b85100c8ee0e043330ec836e46b40030ec800208c83320fd8b110ffdb923279b89000c00257580ad0fdccae3349c390e9c3720e940030fd835a08c83fe4be8cae5b486e205a80010ffc3b208c83330cca1c90fdc2320ec836e8ef894254384a60cc43a70e998190dbc36e12d43b302b838f109804502bc0ae10c438b0e28caa3369b910e2db8632b9c310ddcbbe0f7435f5fd9f322d940af02b835e12e94d25ea43633338caa70e435f12f80af02b8431034cb168fe40af03480ae0d792fe59a870e3da95050d7c4c202b40d310c80ae5f9870e0d78e06034435f6f99b0e0d89ac502bc0ae10c433b0d79af10ccdaf26ca84726e442b76e182b66c542f30e39af283b9b890b4c7fa0e29af102bc0ae08c8f265ea4233311804508acec67a640af0b480ae5ea420b38795b502bc0ae53e40d36c89ada0d89bf502bc04633d8369013c7e203b404b8cf99e1011c04a111843e01380d2011a35a1f080ae08a804a034804e011843e8d687c20828802111846e002806a859812108ac3b60f2872248f8715082c04e012804610fa35a1f08b11059c4564c341634ad8942127930d048d2c66e29b660ea9839031d2b6250849e4a09a7902bc11e592404f01280ae3448046013812245980c605883b60f241630128445048c04a10f41177499775031c046013976e0128b5a85c83c902bc0ae01280460ee844502bc04e01280465db8f1e0f24087059808660e404f0128d06011804a11183ba11b800a859404b0118122013a35a01284ba011804a0f096ae048840e02b83f668940af013804601283c21d282e65b48d4a04080ab6bd9f59013c4be012c046048804e8d68049020cb4e85980ae28b404b013804a5e897a601181162d3a16686c80ae02a8331013c04a011804e392976e031404f130804a) (ReplayFast.packedGroup 6 0x8a83320ce80060db9446774934e1a3942e5cca2b2506943a748812e3e98eba01288490dbc006774934e1a389d62f3888250b822a4d389d65cc84c6506943a1dd812e798a2ae0be8faa07680b27e789a64f14333385833a0db8332047833a385836e0cc8e0e77494b65af82525cca2b25a896b20ae95ad0ccc9d638f93ee3d883820cca2b24fc9d223e98eba8b086624f2436f0ce89d62f3888238f9dd238586420db811e016858a52d436f4fb8baa3d883820cc8d363a984c63ea828a4fc420323588ca080433b0db83620db833a0dc836e198811e4f283320e085d202e9eb6017a2b24fc820a4e143830cc97324fa43730db866219093ee594825e38396be5cc96a202e83728ac96b208295ad0dcc05e1bc819e3fc8d8a78b436f385800619886424f9927250b867a36f8e1e155973250685c279994468ac943a0db84a24e8436f0019dca254883a4e8436b23d8a6229a95ee3bc8dea0048c3a67243635b0835f04794010ced2ea04792550ccce0e4ff42f335c82d307a85910aec3ee7b08ae10adc2624f242af38393490a8dd12406428b7c18e06798425738392dd08ccb765f7422b3878555082cd5e3f042038bb93fd059cdbe1804163473800643a412352f80064d041071699619040c25252840eb16a9329031d3e61a9934d027c6a61a8947d025d45e1a9951d022c09e080407b5fa8152627406b4b486a649e40633589e51017d2022ea404b4e88c6250e4047054816e6434037054816e62f4003011800200d804a0ef805e31184c9017c0361308002018803601283be021a1722d8a16e39280461058e46872806a01e86c201783622c4405f0179c0501ec1468af810621b406b000806200d804a0ef8086011a3c2028a16e01ea1721098e4623988ee1f7806a281407b07e81ea88f80dd01ad79a5dc83965e4404b0118c460128036132804a5b4800201a833e00d804a0188046391830236980d234f8dde30e822901ac00200d804a018804639180a27cf83562d796d236c96d227697aa105a3e2082808a1d3805e0d88dee8c4405f70c847a6d1404b00d84c2012806200d8002391805e0bc800200d8062017831e2d7976e861804a01184163919e0e36c95b2276950a022954a047912d017c4ba00d404b0e380370118c4600080360188046012805e0c78aba15e80a285980ea5b4405f662805d012c00200d8062028a1660128036011812231191ad012c232000806200d80a2011831e861a1662d782b636989ce36c8dd63779cbe04e40370008062011804a00d8c460ed805e5b440370118c4601296d20188002011803610c94da0289fee802403708c804a5b4804600080620ee8b1e02883021c8871690ca0ea0aa8a6e88f813a18381060e0806a1d8a10223d8d4200d86fa2b58dca4c2406b0e088ee0b487ed012c046311800201283c6011825601e80620ed805e2e98da635280d202881020c084323009d2601a405f2598431012c062012805e000833e0fa804603180d20c0809610c404b000806202883ba04080c60b98049031c0a21c5872248f82aa10c83ba04082d9025cc02536828a0db86ed021e1722d78096859810245040630118c46000808601883be39289ee025a16615e8046109841603aa3c287282ba56483962644063000808602580460a8806285ca1662d68c4601e816210780c5018c04631182a25b480861c887160ab82a28728166018887623b8c160368e390a8c002021809601182a285c857a8598aba03a42a30118c460218002011825627b80d20ed830210c806230088ee749a1e5095c0960f1810236983b60c08bf62d684663b19f8600680e1021c0860a88045021c08600080460ce82560f283328f0433b021833a5b442d327782d9021c04602182a30f28cfa0a840870b4808613283c9021c2a202180020c0835e01142d30a88046000833a0b483020d7cc4a30ea3e68f887326fe42d32c1a16600a8c3a0b4433b12e83c90ccc42656c40eb0c080d203a9d265ad408700083c60f08bc623b80850bcd5b28f042ef16b94490aec2ba6b642d30c08b4e2f489da0a742bb62a847e69a406b36c89da01a42b7048a3c10abc0460008b5a0ab42b339996d10abcbf631d4117001953103acec6369406f0ae90fd01ad6ce388921a40a400303a811601b823201180022fd8ce231d8b520ab83e60f78db25dd806a2769ecd0abc04600080ea01b811608c8bf631d8b5287988ee018429f3b19a9103ac06e12e80e9082c0fe1fa40eb08c8046000829e1098bf631d8b5231f88669108ce2105811601b8da636c83e23758dde2769cbe256a29e0ab82b20828a8203a42b309696ce21680e90a7c06e12e800208c80462fd8c762d48abe2028862338811601b84260118b7236c977627683e223b91620b99a1e6869a222a0879908ad42208a428b5089f31045c04608c81160a78002338a4420a28b110a7c11608c80460a7a1ca10781750a7c38a04583de01b411708c96d212e806d03adb166d1846a701406f08c8046)) (q (ReplayFast.packedGroup 6 0x26b8006028838e5899f5e3a08fee72e846d0e3c32e29d80a20b98a4e001980a3869662097938a193a31255e9f8646b432f028838d05cddba7509b59028c48a028832e09b86be1978dca18ea4121978a7626b8a4e05ca36e4ab9f5e3a08fee0c49cba231986905cca76000819a29381be06e92ae07585a67af9ef234b853a1d284161078172650432f028848a26b8a4e29d832e1998c4613080021d2864e34b84a20759f5e1698e822429ebe3fb904e06f83122998d4a35488829248d126598b6a7de91c64709e1d128c66629d80021939a890cbc48a02889ae293832e76792ae7d78e823fb831272e88c65a2432f26b8a4e3a68e5a3a08fea7d7831223193c1049c88283340a3361848a06686c229d84b609b865e3729da218d863a04984de12880a2872a3c212781c602d8e860478e723169869028c4a207e86c235ca35e273859606e8e460c7840e028808636c8aa22ae832e276875e01f44b729d84b619980020edc64e38683b512dc48a06681fa1b08a7635ca35e16581ba199800219384a2021952e12ac5ca02d97cd128c4ba273448b12286be09b865e372a2d618e8406128a49231184c25768a6634b81be069811e5da909e2208e126599ca24c544a3386876d122c48a123c11e4b5448b29d864e1998001121cc6e31a9ca111dc9ae00190624e28fee6f2960d11ccd661aba47511bca76386964911adcf23bf44673108445118c6be904445f862a1b234143b312983b1018c5ba01844572978785112c51e584412306f8121100c0263f543ff3708c3508ec30608e43f712f83e50f6c64628343cf00989350f2c97e60443bf35b9de5029c97a02943b7384969d0ecc4ae4a241f7861834607d9ea90e9c6be1c5436b0da9f2a47f96a10e3ce1a0db42bf07882be79d438b4408006478438358880064ef409f19e809d0dcd4c200193450dbd7c64bd436b26596a50d8db066958392607433b89987910cbc3067fd82690a2c8be22d96a1081c6f200192ea586805a59489a27d79cd276740271998025012c33a44b80be49640270128026081828a0478f2e0b5800619094b65a8a46e094805a5efa20e3a48d2e5be918a7dd96190a2c20600980065cc8a6237e866204794b659496be45496b1081c04a0099dd292a9dd2047800627492ea01689a21989652848a0e669d9619080df8654d4027012a2322208f2e0a289d219082060099dd291b8f622ea88f229486624f2905236f826240c93f223293ea08093aa1348ebd080de0e4628d7207a8b6a34b8d3e1ed80b21c78241009c02608193fe012a2320a2925619893ca36f82fa0cb93aa19b8d66075988e3ca8f2215b906a7338e0a08093e90cbc2fa495a2322748d720d893ea02e832d0d8c8822329f864fc935e02d85ca0838e8639c827a4e1432f92a8db222b8ba90bec1963999219081c026012a232220828a2748206387926e774a46e4d2944223c8a5219893e236f826243c93c2783918a35c81ea2da8d2e40c943623294161ed80b22448241081c026012a232298828a08182fa387943623290a250586624f885c2799867a5108d4a39997f2065922a0838d5a35c8e7a94493c10bec206009804a88c89d2190882e04d88e2387910619893e20be94428438d4a1d5836a1f29c9e36842fb19e85c226881a292693767e1836e4f04027009804a88c88d25cc8f2e0a282fa4958f624fa93f21569d222ea8f9a3e783622e48f224ea8ea67e78d661ac81da3dd42fb009804a88c88d2220828a0cb8382774855a0be933e50c86624f590f24ed9e0e4629c862da8d2e93193690bec64219882fa4d0888e4f642fb1dd874226682fa05487463e68f9e2e48f823a99e421ea42fb0be812e4cb867a0dc43830cba23223486424988662494867a36f8c460e0924602f837292a92650e0c9d27808bbe12f924e3418d663139b710dcc99a1d082fa8b381563df8f8a2e48f5e3a99f9e14c87010cbe2322349732220925a5029dd291b87fe4cd940e23c8a5219893ce36f82623fd4027012820688c88d25cc8c8a220828a3608a760098e364fa93f241e8fda92a87761ff82062ea921a78ca4820cb908d009c04a081828a1908662009a4aa02e89b60dc866e79993da4ee8d666239fc2406437388c88d27219e6650c93da4db85c219e8dbe12a9dca254883a4e54027012828a3cb82060b586625cc93ce009a4aa5034027170867a5cc89a229481a200993ae0dbcd66945a035009c9a288c88d25cc8a622748a6a35c81fa72180260ce8d2e083903e2454363783918a2da8d2e3eb433b08180b644b428b012833a88c888227493ee4978e1e91b9dd250a805a4ce97322349406507899a04b828a39b9fae4d99e027d193b235689f50cec04a88c888227486424fb8e1e50a9732234940650789b602e85c219893d2311867a36f833a08381960688e66016433b4fb8e7a3a18e824178f863d69df21c08b6a1258ede3419e0231390924ec43334c594ea7ba968d08ac9ba06685d2741404b19983320d88332) (ReplayFast.packedGroup 6 0x38693491c9c7261de9f0e4e0475f0b1832e4a7475b3698d7e58b8ad916dc5a276a42f716d82f51d5c932111474f35b89da8ce44af12b93c11cbd5a204a94a91c9d3a66c9937d1c7d2fe1c846ab0ca86aa6c1470730e9c7a7499f491c0c7025a544670c684651c0ce0e5a646ff38393c11bec64e34d99ad031d34e031994a7c346f771b82ad197c65e4f946ef16b92711bacd5e36546db26b89ba513410723d89c62998d4a8438e6635091f237c874a82789c201d9c7a2899f7e05f81051acc1a6193a0d65f4839a669448b35790420d684891a4c35a03b8b6e16b80b606897dd115d7323118456111462b16b865e3838629197ce0e4f846373ba8e8518ad34a3bd939d187c61e1a8937d187c6ae1a69381184d3be4e69afe4f7460f12b9275180c8b6231942917ec72e187446b01d846917cc49e12b960117ac11e3839869138cc4a1058d56138862d178c19a82c8e7a5be811e7e69465177d37a383937516ed2a638392a116bce0e49b458b1969d1a826874915ed62e813455b4dd8e1a4dc45531e0878a23845474e68c56512453b7779c8e7a4417b07380b6127812a4a6817914cc3b212792b9007c11e4a5400f00c801e003802e09d45271499a8651345273848e0e512451f383928513fc60e20244ef138a27909de2d609d44df2469ce208f8241136c1ce2c044a366d84fe66e448b2de9521049ce1252c40f304980f206f848a128865e136812a31184c2576a30a2b081a634b95863468dca5da97da2208faa34499665be9fea2b58f6e0a444db3848b3d128c0f229d86660008e12193958d122c0f238480a257a412702880f20c0825206f8e1a29da1ca0c0899691796fa3f99f2a61a40f306f80f2122865e12881a631195da1308d1a34b84b6049976912dcc4610f84066c2801a7c08445128ca7602880f20b6a255122c1be0698a7602880f219980021938c46130874a34b976a22088be2288dce60f8d0a467848659b424b278985a35c918a07a9e0209080861649ce208fc02248140f303c81be04781a6122865e26580a2107824a08f9a5e6bd801604e880a4ab81da0ba8d2e5da9ffa23186aa57842eb77aa4621d2423f092848a03c841e06f811e06989962938a7608f8d2e245976a3ea88c64ab96fa1de95e1092c11e02884a103cc1be069848a19780a229d82da06ea4ea64a80f2092423f278865e3729d1a77a9dbe369874a08f95967d382427faa1be575914a0ba829e2fe8c021c38431128ce1a539448b06f80a2128848a1368d2e12d44db09481a62658a4e83989165da8faa23196fa91795a5128c1be02884a234b848a12dd18a77a99f236986de35b8d6a199874a1889fea1c58c3a6be44a30698996028a0e65da88c652b448b0288a760b6866611ce296149446f2469189067cfee3a08fe65be819e07398327a4441f27886ba35c9fee07a9e0e31ca41212e85962d3a1662f49af664240f309481a62658e1a4f086b235995ca03c93110c0ce1238694ed092c0a238694864f08d661ab81a60288a4e4a181d6169a326622972d074e2d258b823504fc52e64440a304f832e0018e120748a660c080a20748a66092875a0cb813e38689ca0788a721518006465841e598424b00180a20cb813e3848e1a0748a660928303599a43e8ca424b092919611d9661074c11e384832e00196c201683020cb80a2001847288d961a56b81d294396b10c0c11e0c0805a386832e001846e0a281a617e97690c0c13e0cb8006596964e0c0965111cce1a0cb846f29d96490c0c1a622a42eb2ae8ac631d9c51074c8a204c8c627ea8fe6088905e21089fe11c413f0cb800604f81d238491ed074c0a2001813e0cb9172134825e2938e1a36f9e0a3ce91e63cf8f423d18c463ec8e9e0ba81d239942eb00190820ba83020c28a4e475801623c899606997da7818a0a656998634c88122fb8b3a618413f028813e29d832e11b817211dca66352a10e75087326c2446f028813e29d832e29380065b48e663528196462a01a589413f29d832e05c80a2278813e11b92021938bba0978a4e265a0e606997be34b8e9a3969e5a3ec8fea2609e067ea873e22087e511bc32e097864e48080065ef8e5a3fa836904fc32e028800604f846e34b918a932962511bc7f604f441f1d58a6623d8bba3998d4a041838e7509e150e3c03a1cc86f50bdc6920bd432f0cb84ba02882c6942432f028a22e0b1832e9428706149432f02882c654442071938001080cc8e6e7410735b9e69028c10629d80a205cc11e0a941070cb80a205c820208185465768d2e0478006016961a0419db1081c47622da4aa081420300180a204792e905cc32e29d80a20b981fa6028d72311838e08089c622188362998d4a05c8e65080c0060be8d7206e9746080965a10790625da8fee34b8e827b881c6547441f22f88a25939e4e59542032938006097938a193957a04788be08096a10e3c0060be8a4e4b4a1fe3a68e5a3ec8fea47f92e67968d2e35297da4bb432f29d80a25b4832e)))) (q (q (q (ReplayFast.packedGroup 6 0x4e8175095c6661c5866a298a05a3ab8e82136811e5a397165ba821637e96fd08ac0c6018811a838815d089c0c601886661c5866a04687220b38a628389fee90f815e57aa05a3ab8e8204784da57996465c596ea04a85a61298dfa05198c1057c11e4c540eb0479025031c062199871604687220b380ea1b7811a03184023708c4606a86661c5a0e205740c7046a0e219987220b3871619a806206a8d2e03a8a6208784fe031851e26e819a1748e0e44d94ae521864e839998e6d981be48c95821278d42354813a51b87be638833e1169b01031c6661c5866a83880c5087e0e2087851e383864a52b421f838822a4b39c6e09540eb19987161c882ce298a0e290f866a0318e0e0cd40c708a8e0e1db4063199871619a811a1c882ce298a0e206a8d2e01880ea4f9934e49c9e260318eaa4f18b924e8812651497320fd941a50b84561e64127098829a085941a37e943903ac6661c5811a83881aa0498c461008dc203a815f0fd8446115a03d03ac11a0498062199871619a87220b381aa34b8d5e5cca0e205792424ca932e03a9336817a4b6623415f5cca0e205793a649393ae789a05e1d4415f5cca0e271b92524f39cc225b81be8ac93d5049c062199871619a811a1c882ce298a0e206a8d2e197822618a85ae0ab826217781ce26e85d27898a5a13f8eae06f8fc63a08d42354821e02ca3ca1ef833e0f98b6a1ba4063199871619a811a1c882ce298a0e206a8d2e7fba43e01893c651493a24d3942e49c85a631584a604a88ba6db87aa630406335785ae81785d21bf80623ab82ae1de8e0e4e7406326e8fc63a08f223659dda08780622da9fd2177411b199800204684c212e81268f083b6057955a872832e03c830213f833293a87ba0b6433316d92ad057c11a13085ea049c11a1308525046c666057848e04680a20498666057848e04680a21c882c61f0871614189ce0cc81aa35789ba199a272311871619a800234b864e1d9819a825961676c91163f881be39e952a2998d42354905e37da0261ef411b123815e199833289ca1621c5872200081aa0b686de158811a049c2065a6411b04681ea19980f229388f62998d4235489ca193812656a91c61b987be8ae9679158c66612387161b7815e0cc81aa38486661c882da07a8c4689ca1621c5866a000864e1cb91b252a82923aa8b9277186f5123c15e0cc86661c5866a0e99fee90f8a6606f80f2556848e04794e1123ddc63ea96fa094811e716963d057c6661c5866a1c8800206a848e0b186be27382aa8e885aa49c93c683486da16981d63599b5263585620578f2a15b982116ac6661c5848e1af81aa273a3a21c882aa0b1866a38487c24ef93de1b685d280e84d23ca9b52635856e0579019123c33219987161c881aa0b685aa12386de1bc81ea1998c4689ca1624f993a251391121be86f706f88f62998d4235489ca1bd46fb2658a4a50b46f3199848e1c882da1c586de07a8332311a27285881aa1bc88f62998d4235489ca38491021bdc7be28199668ae88dd1bcc66612385aa0cc8c4600081aa34b81be23c899e1118b265bb8d56370a4922908e124e693de5098dbe0989b263aa8b923e38916243880e148850a6ef448f16a8332199871619a800206a8d2e7fba43e2908a6612381bd16ad9e64d1448f12393c64e8942e3ff944d123c99e3578e124ef939a16a81da1de8eaa3ab8b923c8a0862454333149833238687c90ccc11e61a4227197822649c80c64f142271bd86fd06ac6661f38a6237c8dc2746874a06a842657e41ab19987ce2988df23709d1a838874a3128c461c8871689c82ce1b784fe8a187be0899c9a15481a9089c7ce19987220b38a6237c8dba746a0e21d28c4606f81ba0899cea1c086f2069848e87f86fa3a4811e5be8331123d58e46f848d1c0c1ba197870249c94524e8934e50b81a21299066098a032204996d1c0d1be16b43b70ed864e1c047cf19980021d28c461f385260ed82061c047cf199874a3119d1a1498a6603c97021f2ce0e556457371a88d204d83cd0c2c30a15c89020ef87bd022ca36570887e27c8089163c6666e8457f7fa8c2102bcc4634280ae6599ca2303843d0bac32e18040170ba801648e429f2788dca19987168b5858a5908d461018416749829e6f392aa36c9596119c1de84640831c581f212e8082240858d0fdca6a31184025cca272119874a28c8dc235589be736a2b215f83ce34e8b9a0fd47c349a82064b647bf787a0a917cc5f23f345672728b2a1599f0292847bb1ae86668b58dca07a88f629989ca7fb84ba37da286105859618e8a2a5a047ab7609b751e8d24e02892c91e7d31e0cb926d1e6cea606f46531c5841619447933c483491e2c85a2a096f222c970d124c12a9088eb612445b735985b51e1ca1e010453b06689ba174853913cc4ea8e884f1188c62240882251e0cba28d041e71cd87321f941ab82b8ef205f87d1032c0ca079419306a81911d9d61616a9699196e24a4f043a719683a51d8d346) (ReplayFast.packedGroup 6 0x2028002369874a4849fea3388c3a21da2727498daa276878a013900a008802e004840a038804200d804611f98cd01fc70e143404f01385221429bb9013d97e13d9995005d972112852213d9945003c0168388666002810606f81ba3cb8a627a589d229a84fe01f800e0228d728018c7236c8d2e34f80821c3830a0468782658804e031815e2688ae68399459057c3b24a840c706984aa14c408b003807e005a0e2199800a04181be06e89d213c86de0699476007d99e65e84f6664400f00584fe8388666002810606e8a627a589d23cb8dca7469bce34f8d4630e800e0058a626f3800a7468d4634f8d2e372807e13fa0e2199810606f81ba3cb89d2194870e89c87be05e815e29581a6658808a0078ae651b84a6515408b12b9e4614c407f00584fe8388666002810606e89d23cb8a6229a807e0228d728018c7236c8d3e020830a1c399620318782046e2721ef40c718393761299351022c07e00584fe8388666002810606e89d229886de16384f212e83fe0318d46022834a1ef908643290d243082f642e408b1b78d6e1d38db203b862615f8b4a046808a37d842665c9abe3819209046c6de051812a04694f64dd9502641411b1b7947662d97ba0de98e501fc01613fa0e2199800a04181ba2989e962748f2e3729d1a6f38d3e3518c3a046800f35c9fee1ae8db212e8426018800e461804e01f8272425411b0058a626f38c3a0029d1a3518d3e34b8dca13fa0e2199810606f81ba2748f2e194870e89c87be05e9d261d38db22da815e046860e658415f2748a6a062a32e0ef413387c80f248d40eb2ab8aba2b48ac63b8401719980160b6871d005c666002801603a81328d780f208189e504cc666000800a1b7871612e879204c80f23528a6603141331b7864e568961652a952a16886a903ac01600289e219980021d880ea8d7918a07a9e0e06f8d2e2da81324f7944a509939a36f826222e8c5641984a66c9a0323ac88163374133180976a065853614882425759f8a6ad40eb19980161d8800a1b78d221c987165be84ba3f98792156861203a8d4a299856618840eb03a81bd005c00a27884fe199a36e06f841e0a7813203c801634b81761c3a27205e879217c815e51a9482527832a168977a5bd415f05781a905ecd3e05e41ab047955d057c15e04795dd057c1a60948a569178eaa3ab8b923c8811e245963e24ea42104cc00a13fa36e107829e06f89e2199801634f81321d881761c3815e156817b1e09c7a27a8ec5057cd2e19a80020d6860e1e4875a366817a05793bd05ec6025da819614899625e09b6e5e1818a89a4177199a2962aa415f151939a359849104cd0fe43290c243a8ffe42c412b176907604c933d046d36644b87b64d840eb1809fa9031c74a37c842637095f9018c4161c38639002c666046817604a815e19981aa046806213084ba00280c611c870e03a948a52c94721a8864e1729be503ac22a17280ea563412b199811a04a81770b3871d04ac11a8388062130800a19981aa12e80c613f815e2988a6a06685d205d88f67a289be3508d521c3812a05e85861ef8d7a02081f217d968208794f6516864e6f9421f02d985e12a8bde248898505ed476087412b14e812a047822505dc5d206681be06e9dc673f998e3ef864e242a012516415f19981aa046806213084ba00280c6838815e01884ba130811a83885ba19981aa00280c629885ce05d82ce7a28a8606f81ba17e80ee1ac848905dc06212e84c2046a0e216e85ce19981aa00280c614784721c38e0e4b780eb19386a66f940c7298a0e219785de1bb80c651493a203a82ce7a28a8606f81ba03b812706884a903ac6a24d38262049a45d031e0e21778a6203182ce7a28a8606f81ba55f8691031c62a177400b01884ba130811a2988666372896a6f384fe3128c3a10580ea05d800a03186ba003862e89ba23e57a817a172822b047956505ecb3e04a86b663940c7018811a2989bce1058dca12e81aa19980c5002c17603a80620468a626f3841630e8c4a130896a13f8dca12ea0e206a866605ea2d6003862e590a286347a26e1389c7a0029c9a67485521f481ca15da23e174811e08985e202d97b26158482605422738395e105ed686018417703a80620468a626f384261058c3a31284c225a84fe37284ba83881aa199815e16e851e17380c61ae84ee8b5800e18b8ea2138a28689b89be726903a15487d215d81766ac98560d9836105dce0e89040eb046896a01884ba130a0e217786ee03a934e51493a250b88ba05e40eb01884c212e85de046a0e21bb80b61728a626f3841630e8c4a25a84fe37285e606a86661b882ae26e80c61ae800e18b84e218ea26e26f9c9a093903a2209c92614982a05e865673d83f1031d6421c38aa9018c11a83881aa34b86661c887160b3866a01880c6089817603a84560fd86dd05dc666046a0e229887220b38062031822608a8a6a066825652294ee52c8c56129864e5e2996a6e49232560a3da72d8c762d6840a)) (q (ReplayFast.packedGroup 6 0x3a08fee0389cda1df81b64398bd208c40e30e2912a26b9ff102cc02a006808e00c80de0028ac62b38ad22ae8aae00191ea45180b60394033002808e04d8a6e00688fa1cd802a00c80b203889da2f181e622088ca0e2912a26b8a7a3fb8e8208481ca075898e35c90ce001917500cc00a2b18ace2b48aba2ab803200191ea0d480e787c800a02381361cc801a00e9cda1df81b6472a1de5f54033002808e04d8732006803a00c802a43780e60b982d673689d21df95c67f290e643380ba16c81d608690ed039c08e04d8732006803a00c802a03a9cda1df81b67f290ee7a090e5023c10a3cb808e1cca10e042801a00a838e7d382365dd80e603a8ac62b38ad22ae8aae04c408f0428f2e1cca10e278813629ba2062b18ace2b48aba2ab838a0438112001912245d9f7687c96fa47a8fe60238369044c10a3cb91f9043c10a3cb810d042c10a0b282c6043c38a0289551042c00a0b881361ce8ac61cd80322ae802a04e8dce21f88d231d40eb2b380e9041c10651e868e56641071ad868a52840f30759fcd018c496018807d031c37e10d40af031800602b40c35ae8006509408b59980064f9404f479800644140470c18f9500dc04e00d88f627281ea8ae800a0118a6a198a1625b4404f002803623d89ca07aa2ba2818a721b5814672a973a5d890ad011c03635e89ca3529f4900dc9ca07a8ab6022804603c8106011800a299808a159804e00d81ea27288f6030810a18684ca3118441042cdca35e8aba09d878e263a1621324107011808a27281ea2ad866203ce28a137892d011c04e27288f607a8a0635e8abe2ae803603c922e1668a722888a2a0d08146064803e01184120444047022804e00281ea35e80f21328c4623d89ca281804648b40f30028d7a2ae8ab62a8803607a89ca23d85922a58a2a8528192198823a18f408b0138d7a2ad81ea0cf8f4a164808a1c3a43a763408b01381ea03c8ab635e833e164808a12f8d768a289065b440f30138ab607a8f4a35e833e164808a12f86c68a282b1022c04e12f81ea27288f628189ca2388bcd021d45e0019321013c04e35e81ea2728a6623d80862a58b5a0cf8b4e159855e0228dae009800a551408b0098d4a3788d068f04087013802607a8d7a2ad8596164860a8a29d8e1c2a15a0138d7a07a85962ad8592182a28a022404f0138a66870804e0218445031d35e191935902bc64e54740872998086159408b23d89ca8ae80362999e49021c9ca07a88f62a58d7a1648f4a0138ab62ac843e18684e5020c0826e59ba63259ba9020c08232e8ca26eb40830809b9901fdc4232c8cca71340633298cd6712404f00289ca23d81ea00d8a66311804e159833e0188d4a01fa2ba8109e4a8c59e8a5b4407f002807d013cc46002803629984320188d4a375804e01fca6a5b4406307a89ca29988f624ba4a211aa1aa8ae404f27288f607a8a060438d7a2af8aba8ae898e28f9e4a1e3810a766403707a8a6600d40472898a6637d404304f992500dc9ca06ba2b5007d39a4dc93de2c893bd003c61e67d400b199800e1308c46007846200280322b1840a10f400b00d800e1308666007800a2ef89ce3118d060d6a25689c9efe0aa80ae1d28d4a0b181ba06fa41e00084628e885063518c8a36086e212180421f08e3641f8dfe23787961f18b8e30398ea06884f66604043199800e1308c4600280362ef8d06895801e89c84867bf82aa02b88821d28d4a0b181ba06fa41e00089ce118a3a21418d4634b9faa5da8fea2e4a0c21cf88de1d387c67ae8c0e8ed9962148850a62b9b2d00dc00a00384c231186661d2843e00784621d58c0e3418bba273845e895a2727bf82aa02b888235282c606e81be907a3a21418d2e15e996200d87c219f81a205597ad00dc32e8d192521e88b22491401f007800a199800e311874a351a256130a27201080360b64043002800e1309fee35c8666311874a0929f468b4a04d007c00a199800e311874a35184c289c801e00dca6227485727a5401f00286660038c461d28d4a130a2727bfa2560b689e21b7801e02a817a431a1ea006803a00c81be03c899644790b68e090ed007e27212d400f00d84ba002800e9078666007a35e35c89b21b081fa06f81ba1658086010800202080a219381a61f084aa54a40430028d7200386c207e85961a584ba9078666372826e768806237d863a0c7976e28596061d38b62844401f00d84ba003800a1998002011810606f81ba010804e351a3a2005a39601f808a1f081a212a94f2007408b0cb80836838126156404f1d284261884043011803612e800e29c800a1998dca1af826e82281f61c6a2d616296428cb806284684061038022004803a07b9ca2037874e0ef88ee1e28d9e1e1804215680a219f875d011c66600382c61c74037003800a19987221c583a627382ce0b182aa141810606f81ba00d8d2e8e8871614187220b182ce273804e2a282ea65884a60118659013d962129879e4f0a346011c5a60bb403704181ba) (ReplayFast.packedGroup 6 0x2803e05f826a04286421988d4a06e993664e8cb609694c630b9661014c03e009800a546403f020841a002803e12f8c8a05f826a0d68d8234b810a34488820329e0227197ca06e8106486993664e991e64699320528826114805262597c23798dda72f8e5284f4107009800602a8372490a34604840cb009800a00f826a1988d3e35281061b584ea06e992e67e82fa0018e2207f408300f84be05f826a0fa808206c866207e408312f817e0428d0634483de02088ce84c8439020c4be05f803e004918d00fc4be05f803e0dd977635c808100fc03e09a81de624818212f817e0428b2601b8de67d1817a341403f09a89e203284be05f806e07683ea035803d076c26a27880ca01b831600fc03e01b84766979f51061c17e09a810a00281861088b260769d52084894600a421301b86623528de66ae817a5dd41db38a802a35282724869936334991d061c26a0618d4a09b418709a811205f8026002818608481d9061dcae03681de3a3a21905fc00a2f18bbe05f82120098ba256f826a06181db23b99c5061c17e0f08d9a002866234784ea1b581f105fcbbe367826a042800a05f81da061a4aa09c921a00a993a331991d061c10a01b81ba48c9582735818624789fa00f41db3668d9e08d99da01381ea7d983c6076423736798923b6846505fc26a002827605f8236575824d05fc26a09d8bc610a8296843817d0a5c276366826a00286628c3823105fc31657581c205f907109dcbc609d81ba10aa10d09dc00a2ef8bc609a810a044841a0ee8e6673b8272486993a6479932645991a331921509cc02600180aa4d18e324d2426f06e811109ac00a00982e1020c9e201b847671a8081098c22e0b942575ae955e12695dd042cc46042424f00982e204441070278105084c0268c480aa0848371092d32202a935d042c42e01b80260028c4a3788c3a5b4818a77a810a01080260b9423b0c49d2e03c42331a786d26ce42276ee9ab61459bfd084c8c622f94d5080c0aa4fe41ab009946a54f80ab388820206a85e602a82861b880260e08d721b5822607a9a4e1658232387821108ccd724629e0e7d1a40e859422706a85e60a186e21b5802619d800649a82de1709a09080ce16001802651341ab19881a9076e33616441ab388800600993dd02ac59e1a0854e0a186e200982e218c408302a835501fd65e00193dd018c0820188cbe01f41333888ba9013c46e408402b002823a388821200a804e5af802a013823104bc02600e404f0a1804e0018e161558f2e07b82d6089942a88c88822748a62001802604b941604c93c2783918a2da8b0a34b8d3e1ed80be4dd878200641331d08a5200190f24f88dca37c8df634b8c1e3a98faa3ed96fa3e48fba280882904be2322208a621a3800600988ca50d87fe04b81aa3c8824a4f08d66076859e71c82028b8856a8ab93e21338eb20c9877290083fe3e8813281a8d6e2e78bb5092de0e462874e2c2821b34f801906ac12e3ab8f9e894829500ac04e08e8e1615581ee0898006086836e00a824a505402b08e8006086836e38585560098a6206a8df21708d2e01381ee089a232220802a50a943629490561ff9ebe3ea8fbe2538222242883e054803106ac04e2748026371824e081874e06a42073708dd6081424f01381ee0019416089836e092de6650a41ef26f80263998d4a8438d4208a874a01d81ee7df423b5af823304793fd08ac02683f8d52711422751080065b2421f0098d4a843a0fe5fc421b7749349084d702512420731281ed080c68681f41ff4f784d24ef41fb0109ce204440eb03a9a6269b850269941f7820888a402401b00687bd011c01a01141ef0068705079c01a0af41b700683cd06bc01a13541ab0069ca1067c01a691419b0069bc5064c01a6c2418b0069d2505ec01a0f241770069dc1057c01a07f41570069e1d04fc01a404413b0068ec504dc01a09a41330069c7900fc01a00f41274a385a216f85ca4b0411b52d80064ce4043010811a14a99cd046da1615099b9044c11224a84a1044d92264984fa6444043010993d043c10e4d785a24ea410f16f859e4d5410b2b29dea06e40eb03a9b3e13e9b3103ac52e1459b2d039c9ae6b040e36a69ae61409ab5034c02673240b335c86cd01bc08e388806d023c00a023406f002806e023d0da04791cd01bc06e0238006385910e2748bce00180260c182fe387910633e8441023c06e009a271005c01658a406f002806d00ec01a1d280d229889d22d1402b2988df9006c01a0028039006c02a04d904a006808e0b38e95023c1362348dcd006c01a429403b0068fc900ac02a4878e0e006922100ac01a717800a00a8006229401b002803a0e2913e006403b388803a002912202890dd00ec03a26b800a1cc8e2284391da4749f2a06790dd00ec00a0238039006c00a023801a00ed09a001908900cc1a22be401b002801a066910a00ace1e437401b002808e04d8732006803a2ae8aae00a803203780b2437910a42f85d602d820e))) (q (q (ReplayFast.packedGroup 6 0x25c89e27809f527d680ae01b8de604e866272d86ce83a8135013c06201380267b88da676f802a0f590721c480c101cc00a06940630188d4a0609af6070807201980ca7d18091036c02606940cb02b8d7236683560f840630188bbe024c02a002802603040633798d4a2788dda02b806e04e9e0e36c898a25c897e28f8806002866200f86ce3de82c1013c0ae01380920328d9a0fa807236d8061032cda62f1804e35a9ee20248d72715802623b878a609816a11340930138d6a35c9c5602b802603680d60189ee236983d207688ee024406325f897201b80263668d4a379813a37881c20609cb634188ee018404f90d89e236a842a8438dda02b806e04e8de67d18026198814a0138a7223b80ca01c916a07082660ce40cb2788daa378843a30380ca00a40ab02a9755080c0260808371077d80e0e581dd02ad7661459759025c09602a867a516417349580a24bc410305c825e04041730ad9331044c00a009817255340e300982e604440931e2809213e80e1081c0261b4869e0b88925043c10e4eaa1064e141db00988ee1e28225071d6c2001942d018c06200a408b009812e4d5935e4d6936e2918089069c02a030ce1e38680c104bd53e0019371030c03a4fe40af278878100ec11e00e405b0949e7100ec03a38680c100ec24e00e81a6480403b0718236093811e076805a7748006295899a00e8dca0348d2e2458b9252d906656b403b2668a5601b802602b8e9a3ec803a24540af2959dd200180ae87f94a102bc99a295806e88c888229889d200982520a0812e34b8d3e35189160068faa3ed96fa3e182061e080ad081cb7602f87b23fe9f7104bc06e04b41db0818006072c11e5a841c704781c500ecd2e00e41c708d81c6093826206e820601680065a880064ba899a295806e88c8a62274802629a800632280ba0969652372a40203495ae30e8c4a34b84a604e818a39a8552072898e5c7974a07680ed096ca56097864e8399e2e14b994d071c2060c382360988006322825a012811e5a892ea54d904607185ca2dd86360eb426300182f9096c06e0c6821b29889d200987820868039081ca6200982360968bae2e7806e0868205096c2361d38a62274802601b8db23698d6a3518019081c9d200980d20818749093dfe608dce0e08d800604796c108dce1e3839401075cd2e0759fd908ccd2e415422b22d93ed05bc16e02a90d5088cd723c0421f2858a19054c15254f42130a2a1d107fc1a207141df0df83aa5fe40170059971076c3d636c41bf3038d0506cc7120b9418706f92ee001926505dc9e271a416331b8c6a04e40ff31184be94140f3387803200a40eb26880f1022c59e0f64037314802900cd732385800600980322979c9a234808a058910e50e8d4208a818603f803649c80ea02e800672688d250e888206c820e065876a1cf977e3e7817506cc00639e822205dc3ee4e840ff1dd800650b93c61a18d6603f9dd292b934d03fc00603f93c649c8d3a26d80ba07597220a841630878031022c21e50640333858006009803250690e227481b100cce16001808a50b805a88c88d2507816249780ba00c8e7a08883ee4e341630098a620018e1650b86e205881763518d3e0618ab2064408b38580061b881d25118a627999272774934e131943a223a43e02241d301b89d200981b3298817634f8d4671a818505dc9d200980d21d29dba3708175061c17605fc15637d417b19c9385012c16e001804905bcf7243d415b2348bce2589eae056887228d8401056c14e8f14153028935d03fc00616793c503dd62202893a903ac00617185c249c40c716f85a2524409303f889a0429aa206180ea10e80926a780c66a98c8e00a8b32226810a6a88c8e6aa8d8e03d8aee3a284be72290164078e6237f83fa1b28b7e69283aa5ff87968a940c703f9aaa0249a9e363889a042818610e80ea6a88aee0548c8a33b80e20319c89054c15200a40c74078dfe1e980c65ff8e4a692415303f80926a7889a0428cb66a84093226810a03f9aa20098e8a05e8c8a0248c926a9800a81b98a6054817d024c0fe226810a061843a3a280e205b815a5ff99b662983d6024922505ec0fe226810a6a8818603a80f62fa843a05e81b26a98cea00a417b6aa8aee3a28efa3958c2a393817906cc27e0fe98a63919a49061c0fe226800a0098e8a104983605a817f66d82625ff417b2089a9675280e103fc89a0428a7e00284fa14b8e8a05f9b6210480ea05e98de13e852e00980fe0b99a0103fda0203f822e6f5984e0e4816e3909bda11e91266f8417b14b84fa0028026054817905fc00a009816a05eda02098984d052c03e09a81d2020a3a20028231048c24a06a800654787f654e41074828511020c03e1988d3e352826a02040cb4af9ade6dd9a8213e9b5d020de0e35c987e8a29af685982d1014e2d258b824100fc26a05f803e0148186783a11a676a44d014c03e09c8d2e0098642002805202083724bca35235296c5020c0520028a4e0be8052) (ReplayFast.packedGroup 6 0x2c9dd2011806a3e98062082889e39d827a0229c8601e40bf02f82520ae8085033c8d601a40cb00e8029025c03a001800200a8052025809b0478099025c00200e802a001811e0258d661ab80ca3188e0a41b8fa202c40cb36e840102cd73202c403700d802902cc3ee01a40ab232806900cc03200040a703c800101cce825df9eda083400301c8002029811e02a403700d800602c406302e806101fd42a001807d014c15a0328c4601440cb0bf8c4623480261008b26066400b002810100ec00a00e40c70028235030c00a05e40bf0028119027c00a02740b30028f5502ac00a0a940a7002954d028c00a132409b00296b1025c00a586407f00296bd019c00a4fc406300292e9012c00a4f240470029651010c00a4ea403f00293ed008c00a495401f00295ad005c00a4e140130029331000c00a0048c460098d4a06e801607482e6000801e00897c258b99e9008c00a01e804a2ee99360ea9925007c00a486826201081a200f401731184be01b802603f81622ef8d123518076086984a23740130078c4600480263518d3e58b8052005a2360184017311802658b8015007c00a00489e231180263518d3e01b9c6a007802252380028b486460148046388807d007cc460098d4601b801e05d81b5007c00a00489e23118096014809a005948e00280120258c46014809a005807a01a80be27880263529af60849c6a113834e019801d005cc460098d4a08f82462788c460098d4634f9c6a0058046738409b31180263518d3e2eea236026806303380621d38016011a3a1018d9da4898061026c07a7838d4a0269af60d1801d026c00a446409700280122788c46009a2d258b948d004c06e3118bbe06484be00440932998d4a015408b022811603c808b022800a0d7408b00281c5021d73201ac08603c806a021c00a07293e901ace22002806a5aa40832dd88c28bc407b01e800a5b8407b0028f5200280f24d7407706b8012062406b001941100bc1560154013004802d019c012152401b0048019018c01214340170048015016c0127fa40570048df1014c01211040030048001009c74a004c00a0048111007c1de603801e1609801007c39a37440130148026004801e0288055007c026069806200f805a4fe801e004817201993ea22f8bca8d1406700993fa29189a27e193aa08a8239018c026016801e486801205c81ba05485ca93d405b009801e01085c2001803e06881ba007802693d40430018e2249a403f04c943d004c66200f801e0098642004812e021824a0258a4e388a38a4a44013014803e00781ba009864201880060108262004807e4b494a229380e5004c01e0148062001802619080124bc83723d996c5004c01e01481ba00982de00f805a004991e042993a5d0806200181021908a4e0a08e923a68e5a5be8f363ec8fea019818649e806a2659e067ea8dbe0a481662068f4e03e8bea18588321ca4067293864255e40630808e2248692564cc85ca74393c900fc02600f81a5016c69e1b4992d014c01e92a4043014804100fc03e7b84057001811e5ae4043001812601680560b78062010801234b82fa92a991264783861988121015c00601540630b799ed016c03a0748029014c06e014812635c805a274803a17b802a71a81b5016c0520498b2a001800200482fa843805a54e9292054945e06a8a5626582de09481ce836991d016c00617281720b7991e0e8839e64d95d65f040532ca8062014898a078805a16880c6094801e001800277a876a34b803a587802a883811e61296a1016c0620078b2a001945e54580021da805a54e4053278824201499fd018c9e235c81ea17b8322090405705c85ca054404f00982227fa821900bc1be10f40230098a6205f401335c801e009804e198800a04284220188e6601081fa34b8d3e008802e00480de01981221b581f28af81a601e984a16f8055019c6620028422007804e009810a01880e2010818e3768de624081fa01b81f605081a65c680a60588a3a7ab819e340406335c801e01b81ba48c88f6271a10e3528a6601d8da282880aa37a8b0e057a042055405706e80ee05b921a5f0404f00981b1007c056007804e020401f0078062015404f00280da013805600781e2278806288d86621374063198a3a1007c66201889e20249c6a0158d2e0138026002809a352948e6bd81960d382f2030808a1b3801e388810d018c9e20249c6a013a17201386620028056026806658b80260bc80621b38105026c14a01540670788a72015804e278806e08b80668e981e602680b236c40c3009800602880f601fa4ca5b1406319b800602880f61a6807d015c00a01b802677a8da635a80c200a813e0648056042841233a821d015ddea35a918a278804e3699dbe0159c5646998360028662081802642a80a20478255015c2425758061013c9e201380564629dea3699dbe35a82420f480633a2866213a405700280da199804e2ef9f5200982e212f810a341804e2ef80560359f46262897e)) (q (ReplayFast.packedGroup 4 0x2e4823236840270098029007c0a6007402b3cb8089001c00600a806a05198d1004c012013806200b400700d8005016c086001403f00f8005012c082001403b085800500cd066001402b8508005009ce0e001401b0318005004c05a34f8062006400700c800200e8006000802a00c8072008806e004800200e80520078746009805e297888e012406f000803a00c805200782860198a8e7a2806e01780261d14073000802a000803a00c8052007808e01f87761d180ba26d8f9e3e980263e08e760179df21eb89be2978b6a1cf9c4618180721258d920228d4e01d8db1009cf9a2e48ea634b802500dcc8a00d408732280a100ac08600a403300c802901dc07600a40270098029002c5e6002404b012a43e00a400f179800d026e4020124097372804901fc01e224805101bc0ce00a400700180c101ac00604a400f001800d019c0063d840530018065010c00601040230018021005c0060054013001801100fc00612c84a600540070478006007403b0148029007c01e00e803d012c0a6012803a56740273118025018cb9e01a404f2eb806900ec00200e8052032403b00e8006026403b00e8001011c06e013403b047804600e807d011c09600180be0539732) (ReplayFast.packedGroup 3 0x800e008800627580260b28066027800a00480520079f0a0a3804224f894e0068bce005804602a8f7e0128079007ceaa005c01e2e49d7a00180260038022019801201482ca002809e275808e36f801a2f381ee02a805e7e78ea6146853e17f401300ea2c1001c0020078a62025800e008808e00589d600f8e3e0068bce02680560249dd20198c3a34b805e00c813a2e480ae3a9805a02a8005003c01e000808e00681ee0178a520048042003809607580d1003c08e000801a07b805e0048042359800e6239fc203a401300789d2298804635c807a02d85ca07f9eb639f8012))))) (ReplayFast.packedGroup 0 0xa6))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z830:=m.sepC 16 (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u70 := (R u6 (m.sepC 5 (by decide)) 6)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26428 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 51 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u86 Z1076 86),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1913,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z1913,Z1913⟩,⟨bk113.2.2.1.1.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1311 26),(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,29,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 55 1 [54,53,51,63,39] (by decide)) u128 128)⟩,⟨⟨Z559,(zp true [35,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1490,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z1490,Z1490⟩,⟨bk45.1.2.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (R u63 (zu 62 0 [63,60,54] (by decide)) 63) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1646 u16 16),(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 59 1 (by decide)),Z35,Z35⟩,⟨(R u86 (R Z1146 u70 70) 86),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u86 (R Z1146 u70 70) 86),(R u86 (R Z1146 u70 70) 86)⟩,⟨(R Z2020 u47 47),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u86 Z2773 86),(zp false [39,51,53] [] 0 0 (by decide)),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zp true [19,26] [32] 0 1 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1327 26),(zp true [19,31,55] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨(R Z615 u92 92),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1519,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1519,Z1519⟩,⟨Z2329,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,(m.conC 1 (by decide))⟩,⟨⟨Z982,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1742,(R (zp false [9,15] [40] 0 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.2.1.2.1.2.2,(zp false [20,29,30] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zp true [31] [16,32] 1 0 (by decide)),Z88,Z88⟩,⟨Z1165,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z2049,(zp false [3,33,39] [] 0 0 (by decide)),Z2049,Z2049⟩,(R (R (zl 54 1 [55,50,62,38,22] (by decide)) u87 87) u127 127)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,47] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1404,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1404,Z1404⟩,⟨bk107.1.2.1.2.2.2,(zp false [9,24,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R Z694 u16 16),(zp true [11,14,47] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1578,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1578,Z1578⟩,⟨(R Z2482 u128 128),(zp false [17,23,54] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 11 2 (by decide))⟩,⟨⟨Z999,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z999,Z999⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2650,(zp false [23,29,33] [] 0 0 (by decide)),Z2650,Z2650⟩,(zb 35 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),Z161,Z161⟩,⟨(R u86 Z1242 86),(zp true [14,31,47] [] 0 0 (by decide)),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u8 Z2068 8),(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R u64 (zu 55 0 [53,63,39] (by decide)) 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [28,59] [16] 1 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1425 26),(R (R (zp true [22,35,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u126 bk109.2.2.2.1.2.1 126)⟩,⟨⟨Z776,(zp true [11,26,31] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1604,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1604,Z1604⟩,⟨bk113.1.2.1.1.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1022,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨Z1873,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z1873,Z1873⟩,⟨Z2673,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z2673,Z2673⟩,(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 51 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u86 Z1123 86),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u6 Z1950 6),(zp false [3,18,23] [] 0 0 (by decide)),(R u6 Z1950 6),(R u6 Z1950 6)⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,30,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z244 u70 70),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u26 Z1315 26),(zp true [19,26,28] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2177,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨(R Z587 u16 16),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1497,(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),Z1497,Z1497⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u64 (R u63 (zu 63 0 [62,59,47] (by decide)) 63) 64)⟩,⟨⟨(R Z906 u22 22),(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1665,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1665,Z1665⟩,⟨bk113.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1151,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z2026,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2026,Z2026⟩,(R u63 (zu 54 0 [55,62,38] (by decide)) 63)⟩,⟨⟨(R u8 (R u6 Z354 6) 8),(zp true [19,47] [32] 0 1 (by decide)),(R u8 (R u6 Z354 6) 8),(R u8 (R u6 Z354 6) 8)⟩,⟨Z1362,(zp true [19,35,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.1.2.1.2,(zp false [9,17,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u26 Z1531 26),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨bk45.2.1.2.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 0 5 (by decide))⟩,⟨⟨Z986,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z986,Z986⟩,⟨Z1756,(zp false [9,30] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1173,(zp true [14,26,31] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨(R u8 Z2053 8),(zp false [3,39,57] [] 0 0 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u64 (zu 55 0 [54,53,63] (by decide)) 64)⟩,⟨⟨Z455,(zp true [26,59] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R Z1410 u92 92),(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2242,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2242,Z2242⟩,(R u64 (zu 59 0 [63,51,27] (by decide)) 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1583,(zp true [28,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk49.1.1.1.1.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 13 0 (by decide))⟩,⟨⟨Z1003,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1003,Z1003⟩,⟨Z1833,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1833,Z1833⟩,⟨Z2654,(zp false [23,29,54] [] 0 0 (by decide)),Z2654,Z2654⟩,(zb 37 3 (by decide))⟩⟩,⟨⟨⟨Z177,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),Z177,Z177⟩,⟨(R u26 Z1255 26),(zp true [14,35,47] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,(zp false [6,23,54] [] 0 0 (by decide)),Z2083,Z2083⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u26 Z1429 26),(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,bk109.2.2.1.2.1⟩,⟨⟨Z822,(zp true [11,28,31] [] 0 0 (by decide)),Z822,Z822⟩,⟨(R Z1621 u127 127),(zp true [31,47,59] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.1.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1031,Z1031⟩,⟨Z1877,(zp false [3,9,29] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2677,(zp false [24,29,57] [] 0 0 (by decide)),Z2677,Z2677⟩,(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 53 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u86 Z1132 86),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u6 Z1959 6),(zp false [3,18,39] [] 0 0 (by decide)),(R u6 Z1959 6),(R u6 Z1959 6)⟩,⟨(R Z2755 u62 62),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R u6 Z272 6) u22 22),(zp true [14,31] [32] 0 1 (by decide)),(R (R u6 Z272 6) u22 22),(R (R u6 Z272 6) u22 22)⟩,⟨(R u26 Z1319 26),(zp true [19,28,35] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2201,Z2201⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R Z591 u16 16),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(zp true [26,31,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.1.2.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u64 (R u63 (zu 63 0 [62,47,31] (by decide)) 63) 64)⟩,⟨⟨(R Z933 u90 90),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.2.1.1.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 6 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1157,(zp true [14,19,35] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2035,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2035,Z2035⟩,(R u63 (zu 54 0 [62,38,22] (by decide)) 63)⟩,⟨⟨(R u8 Z360 8),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1383,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(zp false [9,23,24] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u126 (R u86 Z1554 86) 126),(zp true [28,31,55] [] 0 0 (by decide)),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [17,20,24] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 5 0 (by decide))⟩,⟨⟨Z991,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R Z1779 u102 102),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,24,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u8 Z1209 8),(zp true [14,28,31] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2058 8),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨(R u26 Z475 26),(zp true [28,35] [32] 0 1 (by decide)),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1415 26),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.1.1,(zp false [9,29,33] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨Z755,(zp true [11,19,55] [] 0 0 (by decide)),Z755,Z755⟩,⟨(R u63 Z1587 63),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.1.1.1.2.1,(zp false [17,24,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z1007,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1007,Z1007⟩,⟨Z1853,(zp false [29,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨Z2663,(zp false [23,39,57] [] 0 0 (by decide)),Z2663,Z2663⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1293,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u102 102),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1438,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z1438,Z1438⟩,⟨bk107.2.2.1.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp true [11,28,59] [] 0 0 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1625,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1625,Z1625⟩,⟨bk49.1.2.2.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R Z1039 u92 92),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1882,(zp false [3,9,53] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2681,(zp false [24,54,57] [] 0 0 (by decide)),Z2681,Z2681⟩,(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 54 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u86 (R Z1142 u70 70) 86),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R u86 (R Z1142 u70 70) 86),(R u86 (R Z1142 u70 70) 86)⟩,⟨Z2000,(zp false [3,20,39] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨(R (R Z2760 u22 22) u62 62),(zp false [29,39,54] [] 0 0 (by decide)),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z310 8),(zp true [14,47] [32] 0 1 (by decide)),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1323 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2206,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2206,Z2206⟩,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨Z609,(zp true [41,59] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1514,(zp true [26,35,47] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk109.1.2.2.1.1,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(R u64 (zu 63 0 [55,47,31] (by decide)) 64)⟩,⟨⟨Z958,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,39] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 62 4 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1161,(zp true [14,19,59] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2044,(zp false [3,29,51] [] 0 0 (by decide)),Z2044,Z2044⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u127 127)⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(zp true [26,31] [16] 1 0 (by decide)),(R u8 (R u6 Z369 6) 8),(R u8 (R u6 Z369 6) 8)⟩,⟨Z1398,(zp true [19,47,55] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.2.1.2.1⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1574,(zp true [28,35,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [17,23,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 7 3 (by decide))⟩,⟨⟨Z995,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨Z1784,(zp false [17,29] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2646,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z2646,Z2646⟩,(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z141,Z141⟩,⟨(R u8 Z1221 8),(zp true [14,28,59] [] 0 0 (by decide)),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),(zp false [6,18,29] [] 0 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [28,47] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1419,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z767,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨(R u63 Z1591 63),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 14 3 (by decide))⟩,⟨⟨Z1016,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),Z1016,Z1016⟩,⟨Z1862,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z1862,Z1862⟩,⟨Z2669,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z2669,Z2669⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1305 u90 90),(R (zp true [19,22,26] [] 0 0 (by decide)) u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [6,29,33] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1477,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1477,Z1477⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (R u126 (zl 61 1 [60,63,57,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,31,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1636,(zp true [35,47,55] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.1.2.2,(zp false [18,23,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨(R Z1063 u22 22),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1887,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨bk49.2.2.1.2.1,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 51 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1077 86),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1312 26),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2155,(zp false [6,30,54] [] 0 0 (by decide)),Z2155,Z2155⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u128 128)⟩,⟨⟨Z565,(zp true [35,55] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1492,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1492,Z1492⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u64 (R u63 (zu 62 0 [63,54,30] (by decide)) 63) 64)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,35,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1653,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),Z1653,Z1653⟩,⟨bk113.1.2.2.1.1,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨(R u6 bk1.1.2.1.2.1.2 6),(zb 59 2 (by decide)),(R u6 bk1.1.2.1.2.1.2 6),(R u6 bk1.1.2.1.2.1.2 6)⟩,⟨(R u86 (R Z1147 u70 70) 86),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u86 (R Z1147 u70 70) 86),(R u86 (R Z1147 u70 70) 86)⟩,⟨(R Z2021 u47 47),(zp false [3,24,29] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u126 (R u86 Z2775 86) 126),(zp false [39,51,54] [] 0 0 (by decide)),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(zp true [19,31] [32] 0 1 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1330 26),(zp true [19,31,59] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk43.1.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨(R Z616 u92 92),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u26 Z1520 26),(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨(R Z983 u87 87),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1749,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1749,Z1749⟩,⟨bk113.2.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 28 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1166,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z2050,(zp false [3,39,51] [] 0 0 (by decide)),Z2050,Z2050⟩,(R (R (zl 54 1 [52,50,62,38,22] (by decide)) u87 87) u127 127)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1407 u92 92),(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z724,(zp true [11,14,55] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R u63 Z1579 63),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R Z2484 u128 128),(zp false [17,23,57] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 11 3 (by decide))⟩,⟨⟨Z1000,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1000,Z1000⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2651,(zp false [23,29,39] [] 0 0 (by decide)),Z2651,Z2651⟩,(zb 35 3 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),Z165,Z165⟩,⟨Z1245,(zp true [14,31,55] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨(R u8 Z2069 8),(zp false [6,23,29] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u64 (zu 55 0 [53,63,23] (by decide)) 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(zp true [28,59] [32] 0 1 (by decide)),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u126 bk109.2.2.2.1.1 126)⟩,⟨⟨Z809,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z809,Z809⟩,⟨Z1610,(zp true [31,41,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 17 2 (by decide))⟩,⟨⟨Z1025,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨Z1874,(zp false [3,9,20] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨Z2674,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩,(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u86 Z1125 86),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u6 Z1953 6),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u6 Z1953 6),(R u6 Z1953 6)⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u8 (R u6 Z249 6) 8),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u8 (R u6 Z249 6) 8),(R u8 (R u6 Z249 6) 8)⟩,⟨(R u26 Z1316 26),(zp true [19,26,31] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2178,Z2178⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R Z588 u16 16),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1498,(zp true [26,28,47] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (R u63 (zu 63 0 [62,59,31] (by decide)) 63) 64)⟩,⟨⟨(R u86 Z921 86),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨(R u6 bk1.1.2.1.2.2.2 6),(m.conC 1 (by decide)),(R u6 bk1.1.2.1.2.2.2 6),(R u6 bk1.1.2.1.2.2.2 6)⟩,⟨Z1152,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1152,Z1152⟩,⟨Z2028,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),Z2028,Z2028⟩,(R u63 (zu 54 0 [55,62,22] (by decide)) 63)⟩,⟨⟨(R u8 (R u6 Z356 6) 8),(zp true [19,55] [16] 0 0 (by decide)),(R u8 (R u6 Z356 6) 8),(R u8 (R u6 Z356 6) 8)⟩,⟨Z1365,(zp true [19,35,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R (R u43 Z2225 43) u47 47),(zp false [9,17,57] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R (R Z1543 u22 22) u62 62),(zp true [28,31,38] [] 0 0 (by decide)),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,18,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1771,Z1771⟩,⟨bk113.2.1.1.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1201,(zp true [14,26,35] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2054,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2054,Z2054⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z459,(zp true [28,31] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R Z1411 u92 92),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1584,(zp true [28,47,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk49.1.1.1.2.1,(zp false [17,24,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z1004,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1004,Z1004⟩,⟨Z1837,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z1837,Z1837⟩,⟨Z2659,(zp false [23,39,51] [] 0 0 (by decide)),Z2659,Z2659⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z181,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z181,Z181⟩,⟨(R u26 Z1257 26),(zp true [14,35,55] [] 0 0 (by decide)),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2092,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),Z2092,Z2092⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [31,41] [16] 1 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1430,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u87 87) u102 102),Z1430,Z1430⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u126 (zu 61 1 [60,57,53] (by decide)) 126)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R Z1622 u87 87) u127 127),(zp true [31,55,59] [] 0 0 (by decide)),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(zp false [17,29,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1034,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1879,(zp false [3,9,33] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2678,(zp false [24,30,57] [] 0 0 (by decide)),Z2678,Z2678⟩,(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 53 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u86 Z1134 86),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u6 Z1962 6),(zp false [3,18,51] [] 0 0 (by decide)),(R u6 Z1962 6),(R u6 Z1962 6)⟩,⟨(R (R Z2756 u22 22) u62 62),(zp false [29,33,54] [] 0 0 (by decide)),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z300,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z300,Z300⟩,⟨(R u26 Z1320 26),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2202,Z2202⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z592,(zp true [38,47] [32] 0 1 (by decide)),Z592,Z592⟩,⟨Z1509,(zp true [26,31,55] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z936,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z936,Z936⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,29] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.2,(zp false [18,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 62 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1158,(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),Z1158,Z1158⟩,⟨Z2038,(zp false [3,29,30] [] 0 0 (by decide)),Z2038,Z2038⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨(R u8 Z363 8),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1384,(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),Z1384,Z1384⟩,⟨bk107.2.1.1.1.1,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R u63 bk43.2.2.2.2.2.1 63)⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u126 (R u86 Z1560 86) 126),(zp true [28,31,59] [] 0 0 (by decide)),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 5 2 (by decide))⟩,⟨⟨Z992,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z992,Z992⟩,⟨(R Z1780 u102 102),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u8 Z1211 8),(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),(zp false [6,17,24] [] 0 0 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨(R u26 Z478 26),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1416 26),(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z756,(zp true [11,19,59] [] 0 0 (by decide)),Z756,Z756⟩,⟨(R u63 Z1588 63),(zp true [31,35,41] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨Z1008,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1856,(zp false [29,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2664,(zp false [23,51,53] [] 0 0 (by decide)),Z2664,Z2664⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1301 u90 90),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,55] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1466,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1466,Z1466⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(zp true [11,31,35] [] 0 0 (by decide)),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1630,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨(R Z1040 u92 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1884,(zp false [3,9,54] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 47 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 55 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u86 Z1143 86),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2012,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),Z2012,Z2012⟩,⟨(R u126 Z2762 126),(zp false [29,51,53] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z320,(zp true [14,55] [16] 1 0 (by decide)),Z320,Z320⟩,⟨(R u26 Z1324 26),(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨(R Z612 u92 92),(zp true [47,55] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1515,(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),Z1515,Z1515⟩,⟨bk109.1.2.1.2.1,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u62 62) 64)⟩,⟨⟨Z959,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1162,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨Z2046,(zp false [3,29,53] [] 0 0 (by decide)),Z2046,Z2046⟩,(R (R (zl 54 1 [55,52,50,62,22] (by decide)) u87 87) u127 127)⟩,⟨⟨(R u8 Z372 8),(zp true [26,31] [32] 0 1 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1400,(zp true [19,47,59] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk107.1.2.2.1.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,14,19] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1575,(zp true [28,35,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2435,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2435,Z2435⟩,(zb 7 5 (by decide))⟩,⟨⟨Z996,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2647,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z2647,Z2647⟩,(zb 34 5 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1223 u22 22),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u8 Z2064 8),(zp false [6,18,30] [] 0 0 (by decide)),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u64 (zu 55 0 [53,51,63] (by decide)) 64)⟩,⟨⟨(R Z507 u78 78),(zp true [28,55] [16] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1421,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1421,Z1421⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z772,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z772,Z772⟩,⟨(R u63 Z1592 63),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.1.2.2.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z1018,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1863,(zp false [3,6,29] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2670,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z2670,Z2670⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨(R u6 bk1.2.2.1.1.2.2 6),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u6 bk1.2.2.1.1.2.2 6),(R u6 bk1.2.2.1.1.2.2 6)⟩,⟨(R u26 Z1308 26),(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [6,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1487,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1487,Z1487⟩,⟨bk45.1.2.2.1.1,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (R u126 (zl 61 1 [60,63,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,31,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u64 Z1638 64),(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨(R Z1064 u22 22),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1888,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z1094 u87 87),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1939 u102 102),(zp false [3,17,39] [] 0 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk113.2.2.1.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1313 26),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2175,(zp false [6,33,39] [] 0 0 (by decide)),Z2175,Z2175⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u128 128)⟩,⟨⟨Z579,(zp true [35,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1493,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1493,Z1493⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,(R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1654,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1654,Z1654⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 8 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1149,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨(R Z2022 u47 47),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u126 (R u86 Z2778 86) 126),(zp false [39,53,54] [] 0 0 (by decide)),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(zp true [19,35] [32] 0 1 (by decide)),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1333 26),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1522,(zp true [26,38,47] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk45.2.2.1.1.1,(zp false [17,18,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 0 4 (by decide))⟩,⟨⟨(R Z984 u87 87),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1753,(zp false [9,23] [40] 1 0 (by decide)),Z1753,Z1753⟩,⟨bk113.2.1.2.1.2.1,(zp false [20,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 29 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1167,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z2051,(zp false [3,39,53] [] 0 0 (by decide)),Z2051,Z2051⟩,(m.sepC 55 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,55] [16] 1 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1408 u92 92),(R (R (zp true [22,26,37] [] 0 0 (by decide)) u87 87) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u64 (zu 59 0 [57,63,27] (by decide)) 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R Z2485 u128 128),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 11 4 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1001,Z1001⟩,⟨bk107.1.1.2.2.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2652,(zp false [23,29,51] [] 0 0 (by decide)),Z2652,Z2652⟩,(zb 35 5 (by decide))⟩⟩,⟨⟨⟨Z175,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z175,Z175⟩,⟨(R (R Z1252 u72 72) u87 87),(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2080,(zp false [6,23,30] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨Z512,(zp true [31,35] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u26 Z1427 26),(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.1.1,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u126 bk109.2.2.1.2.2.2 126)⟩,⟨⟨Z810,(zp true [11,26,47] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R Z1619 u87 87),(zp true [31,41,55] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 17 3 (by decide))⟩,⟨⟨Z1027,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1875,(zp false [3,9,23] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2675,(zp false [24,29,30] [] 0 0 (by decide)),Z2675,Z2675⟩,(zb 42 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 53 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u86 Z1126 86),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1955,(zp false [3,18,29] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2731,(zp false [29,33,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u8 (R u6 Z258 6) 8),(zp true [14,26] [16] 1 0 (by decide)),(R u8 (R u6 Z258 6) 8),(R u8 (R u6 Z258 6) 8)⟩,⟨(R u26 Z1317 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,bk49.2.2.2.1.1⟩,⟨⟨Z589,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z589,Z589⟩,⟨Z1503,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk109.2.1.1.1.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (R u63 (zu 63 0 [62,55,47] (by decide)) 63) 64)⟩,⟨⟨(R u86 Z922 86),(zp true [11,41,47] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [47,55,59] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk113.1.2.2.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨(R u6 bk1.1.2.2.1.1 6),(m.conC 7 (by decide)),(R u6 bk1.1.2.2.1.1 6),(R u6 bk1.1.2.2.1.1 6)⟩,⟨Z1154,(zp true [14,19,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2029,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2029,Z2029⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨(R u8 (R u6 Z357 6) 8),(zp true [19,55] [32] 0 0 (by decide)),(R u8 (R u6 Z357 6) 8),(R u8 (R u6 Z357 6) 8)⟩,⟨Z1381,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),Z1381,Z1381⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,18,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R u86 Z1547 86),(zp true [28,31,41] [] 0 0 (by decide)),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨bk45.2.1.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z989,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1772,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1772,Z1772⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,24,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1206,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1206,Z1206⟩,⟨Z2055,(zp false [6,9,29] [] 0 0 (by decide)),Z2055,Z2055⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R u26 Z471 26),(zp true [28,31] [32] 0 1 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1412,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1412,Z1412⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R Z750 u47 47),(zp true [11,19,41] [] 0 0 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 Z1585 63),(zp true [28,47,59] [] 0 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨Z1005,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1005,Z1005⟩,⟨Z1849,(zp false [29,51] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨Z2661,(zp false [23,39,53] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨Z187,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z187,Z187⟩,⟨Z1270,(zp true [14,35,59] [] 0 0 (by decide)),Z1270,Z1270⟩,⟨(R Z2096 u102 102),(zp false [6,24,29] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1431,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),Z1431,Z1431⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u126 (zu 61 1 [60,57,29] (by decide)) 126)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(zp true [11,28,47] [] 0 0 (by decide)),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2522,(zp false [17,29,54] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 18 1 (by decide))⟩,⟨⟨(R Z1036 u92 92),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1880,(zp false [3,9,39] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2679,(zp false [24,39,57] [] 0 0 (by decide)),Z2679,Z2679⟩,(zb 44 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 54 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u86 Z1136 86),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1964,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z1964,Z1964⟩,⟨(R Z2757 u22 22),(zp false [29,39,51] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u8 Z308 8),(zp true [14,41] [32] 0 1 (by decide)),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1321 26),(zp true [19,28,47] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2203,Z2203⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z596,(zp true [41,47] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1510,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1510,Z1510⟩,⟨bk109.2.1.1.1.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(R u64 (zu 63 0 [59,55,31] (by decide)) 64)⟩,⟨⟨Z941,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z941,Z941⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,29] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.2.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1159,(zp true [14,19,47] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2041,(zp false [3,29,33] [] 0 0 (by decide)),Z2041,Z2041⟩,(zu 54 1 [55,52,38] (by decide))⟩,⟨⟨(R u8 (R u6 Z365 6) 8),(R (R (zp true [22,37] [32] 0 1 (by decide)) u87 87) u102 102),(R u8 (R u6 Z365 6) 8),(R u8 (R u6 Z365 6) 8)⟩,⟨Z1385,(zp true [19,38,55] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1572,(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [17,20,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 5 4 (by decide))⟩,⟨⟨Z993,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Z993,Z993⟩,⟨Z1781,(zp false [17,23] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2628,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z2628,Z2628⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [11,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u8 Z1218 8),(zp true [14,28,47] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2060,(zp false [6,17,29] [] 0 0 (by decide)),Z2060,Z2060⟩,(R u64 (zu 55 0 [54,63,39] (by decide)) 64)⟩,⟨⟨Z489,(zp true [28,41] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u26 Z1417 26),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z758,(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),Z758,Z758⟩,⟨Z1589,(zp true [31,35,47] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨Z1009,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1858,(zp false [39,54] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2665,(zp false [23,51,54] [] 0 0 (by decide)),Z2665,Z2665⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z191,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),Z191,Z191⟩,⟨(R Z1302 u90 90),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1468,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (R u126 (zl 61 1 [60,63,57,53,45] (by decide)) 126) u128 128)⟩,⟨⟨Z830,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z830,Z830⟩,⟨(R u64 Z1632 64),(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.1.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 19 3 (by decide))⟩,⟨⟨(R Z1041 u92 92),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1885,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 47 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 9 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u86 (R Z1144 u70 70) 86),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u86 (R Z1144 u70 70) 86),(R u86 (R Z1144 u70 70) 86)⟩,⟨(R Z2017 u47 47),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u126 (R u86 Z2769 86) 126),(zp false [29,51,54] [] 0 0 (by decide)),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zp true [14,55] [32] 0 1 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1325 26),(zp true [19,31,41] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.2.1.1.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u26 (zu 57 0 [49,41,25] (by decide)) 26)⟩,⟨⟨Z613,(zp true [47,59] [32] 0 1 (by decide)),Z613,Z613⟩,⟨Z1516,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1516,Z1516⟩,⟨bk109.2.1.2.1.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z960,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z960,Z960⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,30] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 63 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1163,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1163,Z1163⟩,⟨Z2047,(zp false [3,29,54] [] 0 0 (by decide)),Z2047,Z2047⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u87 87)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1401,(zp true [19,55,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.2,(zp false [9,24,30] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z665 u78 78),(zp true [11,14,31] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u63 Z1576 63),(zp true [28,35,59] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R (R Z2457 u16 16) u47 47),(zp false [17,23,29] [] 0 0 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,(zb 11 0 (by decide))⟩,⟨⟨Z997,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨Z1807,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1807,Z1807⟩,⟨Z2648,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z2648,Z2648⟩,(zb 35 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1238 86),(zp true [14,31,38] [] 0 0 (by decide)),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u8 Z2065 8),(zp false [6,20,29] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [28,55] [32] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1423,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1423,Z1423⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z773,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z773,Z773⟩,⟨Z1599,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1599,Z1599⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 14 5 (by decide))⟩,⟨⟨Z1019,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨Z1866,(zp false [3,6,30] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2671,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1309 26),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [6,29,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1488,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1488,Z1488⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R u126 (zl 61 1 [60,57,53,45,29] (by decide)) 126)⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u64 Z1640 64),(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨(R Z1065 u22 22),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1889,(zp false [3,17,18] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u86 Z1122 86),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1949,(zp false [3,17,51] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1314 26),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2176,(zp false [6,39,54] [] 0 0 (by decide)),Z2176,Z2176⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u128 128)⟩,⟨⟨(R Z586 u16 16),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1495,(zp true [26,28,31] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk109.1.2.2.2.2.2,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u64 (R u63 (zu 63 0 [62,59,55] (by decide)) 63) 64)⟩,⟨⟨Z883,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),Z883,Z883⟩,⟨Z1659,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1659,Z1659⟩,⟨bk113.1.2.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 25 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 59 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1150,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z2025,(zp false [3,24,57] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2787,(zp false [51,53,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z352 u87 87),(zp true [19,47] [16] 1 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,(zp true [19,35,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨Z618,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R u26 Z1525 26),(zp true [28,31,35] [] 0 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z985 u87 87),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1754,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1754,Z1754⟩,⟨bk113.2.1.2.1.1,(zp false [20,29,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1168,(zp true [14,26,28] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2052,(zp false [3,39,54] [] 0 0 (by decide)),Z2052,Z2052⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2241 107),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [11,19,26] [] 0 0 (by decide)),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R Z2486 u128 128),(zp false [17,24,29] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 11 5 (by decide))⟩,⟨⟨Z1002,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),Z1002,Z1002⟩,⟨bk107.1.2.1.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2653,(zp false [23,29,53] [] 0 0 (by decide)),Z2653,Z2653⟩,(zb 36 5 (by decide))⟩⟩,⟨⟨⟨Z176,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z176,Z176⟩,⟨Z1254,(zp true [14,35,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2081,(zp false [6,23,39] [] 0 0 (by decide)),Z2081,Z2081⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u26 Z1428 26),(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z813,(zp true [11,26,55] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R (R Z1620 u87 87) u127 127),(zp true [31,47,55] [] 0 0 (by decide)),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1028,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1876,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z1876,Z1876⟩,⟨Z2676,(zp false [24,29,54] [] 0 0 (by decide)),Z2676,Z2676⟩,(zb 42 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 53 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u86 Z1128 86),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u6 Z1956 6),(zp false [3,18,30] [] 0 0 (by decide)),(R u6 Z1956 6),(R u6 Z1956 6)⟩,⟨Z2734,(zp false [29,33,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u8 (R u6 Z262 6) 8),(zp true [14,26] [32] 0 1 (by decide)),(R u8 (R u6 Z262 6) 8),(R u8 (R u6 Z262 6) 8)⟩,⟨(R u26 Z1318 26),(zp true [19,28,31] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R Z590 u16 16),(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(zp true [26,31,41] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.2.1.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u64 (R u63 (zu 63 0 [62,55,31] (by decide)) 63) 64)⟩,⟨⟨(R u86 Z928 86),(zp true [11,47,55] [] 0 0 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R (R Z1676 u92 92) u128 128),(zp false [3,9] [40] 1 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 62 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1155,(zp true [14,19,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2032,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2032,Z2032⟩,(R u63 (zu 54 0 [52,62,38] (by decide)) 63)⟩,⟨⟨(R u8 Z359 8),(zp true [19,55] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1382,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1382,Z1382⟩,⟨bk107.1.2.2.2.2.2,(zp false [9,18,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R u63 bk43.2.2.2.2.1.2 63)⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u126 Z1549 126),(zp true [28,31,47] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk109.2.2.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z990,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R Z1778 u102 102),(R (R (zp false [15,27] [40] 0 0 (by decide)) u16 16) u92 92),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,24,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u8 Z1207 8),(zp true [14,26,47] [] 0 0 (by decide)),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u8 Z2056 8),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u64 (zu 55 0 [54,51,63] (by decide)) 64)⟩,⟨⟨Z472,(zp true [28,35] [16] 1 0 (by decide)),Z472,Z472⟩,⟨(R u26 Z1414 26),(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.2.1.1,(zp false [9,29,30] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z752,(zp true [11,19,47] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1586,(zp true [28,55,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(zp false [17,24,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 13 4 (by decide))⟩,⟨⟨Z1006,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1006,Z1006⟩,⟨Z1850,(zp false [29,51] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2662,(zp false [23,39,54] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1292,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1292,Z1292⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [6,24,57] [] 0 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,(zl 55 0 [54,53,51,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [31,47] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1433,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨(R Z826 u78 78),(zp true [11,28,55] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 18 2 (by decide))⟩,⟨⟨(R Z1037 u92 92),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1881,(zp false [3,9,51] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2680,(zp false [24,53,57] [] 0 0 (by decide)),Z2680,Z2680⟩,(zb 44 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u86 Z1139 86),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1996,(zp false [3,20,29] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R (R Z2759 u22 22) u62 62),(zp false [29,39,53] [] 0 0 (by decide)),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u8 Z309 8),(zp true [14,47] [16] 1 0 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1322 26),(zp true [19,28,55] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2204,Z2204⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z602,(zp true [41,55] [32] 0 1 (by decide)),Z602,Z602⟩,⟨Z1513,(zp true [26,35,38] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩,⟨⟨Z957,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [3,39] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2575,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 62 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1160,(zp true [14,19,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2043,(zp false [3,29,39] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u8 (R u6 Z366 6) 8),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(R u8 (R u6 Z366 6) 8),(R u8 (R u6 Z366 6) 8)⟩,⟨Z1397,(zp true [19,41,55] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.1,(zp false [9,23,33] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk107.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1573,(zp true [28,35,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [17,20,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 7 0 (by decide))⟩,⟨⟨Z994,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R Z1782 u102 102),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2645,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z2645,Z2645⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u8 Z1220 8),(zp true [14,28,55] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),Z2061,Z2061⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩,⟨⟨Z500,(zp true [28,47] [16] 1 0 (by decide)),Z500,Z500⟩,⟨Z1418,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(zp false [9,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨Z764,(R (R (zp true [11,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z764,Z764⟩,⟨(R u63 Z1590 63),(zp true [31,35,55] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 14 2 (by decide))⟩,⟨⟨Z1015,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z1859,(zp false [3,6,9] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2668,(zp false [23,53,54] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1304 u90 90),(zp true [14,55,59] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2101 u72 72) u102 102),(zp false [6,29,30] [] 0 0 (by decide)),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,59] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1471,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (R u126 (zl 61 1 [60,63,57,53,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u64 Z1634 64),(zp true [35,38,55] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.1,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),Z1042,Z1042⟩,⟨Z1886,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 47 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(m.conC 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 (R Z1145 u70 70) 86),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u86 (R Z1145 u70 70) 86),(R u86 (R Z1145 u70 70) 86)⟩,⟨(R Z2018 u47 47),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u126 Z2771 126),(zp false [29,53,54] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [14,59] [32] 0 1 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1326 26),(zp true [19,31,47] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨(R Z614 u92 92),(zp true [55,59] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1517,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1517,Z1517⟩,⟨(R u109 Z2328 109),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(m.conC 0 (by decide))⟩,⟨⟨Z971,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1731,(zp false [6,39] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.1.1.1,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(zb 63 2 (by decide)),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1164,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z2048,(zp false [3,30,39] [] 0 0 (by decide)),Z2048,Z2048⟩,(R (R (zl 54 1 [55,52,62,38,22] (by decide)) u87 87) u127 127)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1403,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.1,(zp false [9,24,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127)⟩,⟨⟨(R u6 Z688 6),(zp true [11,14,35] [] 0 0 (by decide)),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1577,(R (zp true [28,37,38] [] 0 0 (by decide)) u102 102),Z1577,Z1577⟩,⟨Z2476,(zp false [17,23,51] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 11 1 (by decide))⟩,⟨⟨Z998,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z998,Z998⟩,⟨bk107.1.1.2.1.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2649,(zp false [23,29,30] [] 0 0 (by decide)),Z2649,Z2649⟩,(zb 35 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1240 86),(zp true [14,31,41] [] 0 0 (by decide)),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2067 8),(zp false [6,20,39] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨(R Z509 u90 90),(zp true [28,55] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1424 26),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩,⟨⟨Z775,(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),Z775,Z775⟩,⟨Z1601,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1601,Z1601⟩,⟨bk113.1.1.2.1.1,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1021,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1021,Z1021⟩,⟨Z1869,(zp false [3,6,39] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2672,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2672,Z2672⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1310 26),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,29,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1489,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1489,Z1489⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (R u126 (zl 61 1 [63,57,53,45,29] (by decide)) 126) u128 128)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,35,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u64 Z1643 64),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 22 3 (by decide))⟩,⟨⟨(R Z1067 u22 22),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk45.1.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 48 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
