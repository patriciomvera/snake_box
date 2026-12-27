import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s17136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552290934862) (lf 57349) (lf 57349)) (node (lf 103915460059301) (lf 140748629737510) (lf 103915460059301) (lf 103915460059301)) (lf 2056395) (lf 3473785)) (node (node (lf 7379454317793767399558) (lf 16913268948) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 104465551376534) (lf 15638257865) (lf 112163072270400)) (node (node (lf 12013707411) (lf 1004393987374891044) (lf 12013707411) (lf 12013707411)) (lf 1153027620231151776) (lf 139104664461525) (lf 138552693358608)) (node (node (lf 1008894837821472912) (lf 140753462091886) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8781650092016033906830) (lf 3440913) (lf 954873082769113118))) (node (node (node (lf 1089541) (lf 9371846811632964010042) (lf 1089541) (lf 1089541)) (node (lf 11476983951) (lf 130854501482606) (lf 11476983951) (lf 11476983951)) (lf 843877) (lf 116561319952400)) (node (node (lf 95117487743109) (lf 1099000913752653832) (lf 95117487743109) (lf 95117487743109)) (lf 9224227824150620029098) (lf 200118431989860) (lf 116562058567758)) (node (node (lf 10671562903) (lf 1004417077253636134) (lf 10671562903) (lf 10671562903)) (lf 8412670170696942895236) (lf 1693418338057388088) (lf 837764098891923480)) (node (node (lf 10773348921001831055364) (lf 140748226887688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14027432081) (lf 3326245) (lf 138550009200680))) (node (node (node (lf 1105927) (lf 123158994092096) (lf 1105927) (lf 1105927)) (node (lf 167130062790696) (lf 104466221613112) (lf 167130062790696) (lf 167130062790696)) (lf 1597603) (lf 878307491057238046)) (node (node (lf 10671480967) (lf 122606285078542) (lf 10671480967) (lf 10671480967)) (lf 1564735) (lf 17114718443) (lf 7084234350616960499728)) (node (node (lf 972865490711134356) (lf 122608297689136) (lf 972865490711134356) (lf 972865490711134356)) (lf 128107132035269) (lf 1153060609606910140) (lf 954873082366459928)) (node (node (lf 1892519) (lf 8707800026287440527368) (lf 1892519) (lf 1892519)) (lf 974919) (lf 3359035) (lf 123158993895464))) (node (node (node (lf 79791760605869320014209030) (lf 1144037464077221960) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 12685041813) (lf 16443547845) (lf 109964250415176)) (node (node (lf 79724190736521) (lf 140752454844436) (lf 79724190736521) (lf 79724190736521)) (lf 12819325087) (lf 15906709713) (lf 116559776448528)) (node (node (lf 88521357582479) (lf 122609506680912) (lf 88521357582479) (lf 88521357582479)) (lf 130306155323589) (lf 17249067201) (lf 1134999475677626398)) (node (node (lf 128104447402121) (lf 1044923084010487822) (lf 128104447402121) (lf 128104447402121)) (lf 9076798002143725928598) (lf 3457353) (lf 1144016571477246010)))) (node (node (node (node (lf 155655) (lf 139652205215870) (lf 155655) (lf 155655)) (node (lf 130304812884139) (lf 12617777200) (lf 130304812884139) (lf 130304812884139)) (lf 1843423) (lf 3416479)) (node (node (lf 2885787659) (lf 1004379691844468744) (lf 2885787659) (lf 2885787659)) (lf 135252682260630) (lf 15638012073) (lf 123158188548160)) (node (node (lf 10268876947) (lf 122606552809508) (lf 10268876947) (lf 10268876947)) (lf 1630403) (lf 1135041812513980628) (lf 1144052853481914384)) (node (node (lf 303139) (lf 7674476113383164837896) (lf 303139) (lf 303139)) (lf 14027448525) (lf 3490073) (lf 1144026466142371870))) (node (node (node (lf 2483200005) (lf 1135020368277913658) (lf 2483200005) (lf 2483200005)) (node (lf 16040419471) (lf 936852087592583204) (lf 16040419471) (lf 16040419471)) (lf 942183) (lf 878307490654584856)) (node (node (lf 774698310208405636) (lf 1004392886252634124) (lf 774698310208405636) (lf 774698310208405636)) (lf 9224227823600260169882) (lf 139104127639725) (lf 15034122403)) (node (node (lf 1237139) (lf 122606955397162) (lf 1237139) (lf 1237139)) (lf 15503794375) (lf 16980599019) (lf 123156846280728)) (node (node (lf 125905692598437) (lf 7674611221371986198536) (lf 125905692598437) (lf 125905692598437)) (lf 15101206673) (lf 3162411) (lf 1008908582387138600))) (node (node (node (lf 9597689991) (lf 1008919579114192960) (lf 9597689991) (lf 9597689991)) (node (lf 1378133375235407890) (lf 140750239547448) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 7047258149) (lf 123156242350110)) (node (node (lf 1187857) (lf 122608164126734) (lf 1187857) (lf 1187857)) (lf 69823216705567) (lf 16040911055) (lf 954849992085061648)) (node (node (lf 10671579283) (lf 134155384815664) (lf 10671579283) (lf 10671579283)) (lf 128107668906121) (lf 210015244697710) (lf 1144026465739718680)) (node (node (lf 31338833174565) (lf 1153049057083326472) (lf 31338833174565) (lf 31338833174565)) (lf 1777875) (lf 3350935) (lf 1135020367069954088))) (node (node (node (lf 110512261111943) (lf 1144027568741007438) (lf 110512261111943) (lf 110512261111943)) (lf 16443138197) (lf 7047274535) (lf 16912842915)) (node (node (lf 88520417976457) (lf 122606956314666) (lf 88520417976457) (lf 88520417976457)) (lf 17114325151) (lf 130857723298000) (lf 954865385248079888)) (node (node (lf 8191210140077751713934) (lf 17181696188) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1062963875027697860) (lf 141304224555201) (lf 116559776563230)) (node (node (lf 127554691580040) (lf 846767998940528654) (lf 127554691580040) (lf 127554691580040)) (lf 15101272277) (lf 3318163) (lf 116561118855232)))) (node (node (node (node (lf 1597573) (lf 7379562422871689527354) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 103366039699506) (lf 130303739076749) (lf 130303739076749)) (lf 123709622460577) (lf 3441023)) (node (node (lf 10403045515) (lf 1004396184519131144) (lf 10403045515) (lf 10403045515)) (lf 4362543129) (lf 7449960491) (lf 1144021520621748288)) (node (node (lf 14295441557) (lf 1044957720103157796) (lf 14295441557) (lf 14295441557)) (lf 11953940559313576148996) (lf 17114783975) (lf 1134993977716752408)) (node (node (lf 1351843) (lf 1152999579059339272) (lf 1351843) (lf 1351843)) (lf 15101206735) (lf 3440927) (lf 1144030864188882974))) (node (node (node (lf 11074084997) (lf 138553499009082) (lf 11074084997) (lf 11074084997)) (node (lf 16040583311) (lf 103366038798384) (lf 16040583311) (lf 16040583311)) (lf 1876131) (lf 116561320017944)) (node (node (lf 9961593089371192508422) (lf 122608164110348) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685107373) (lf 16980484301) (lf 139652205404286)) (node (node (lf 1253401) (lf 1004410480452206634) (lf 1253401) (lf 1253401)) (lf 8486430125394151096454) (lf 17114816699) (lf 1008908581313396760)) (node (node (lf 125905692565637) (lf 7674647250169005228040) (lf 125905692565637) (lf 125905692565637)) (lf 1990867) (lf 3326251) (lf 918839888374661160))) (node (node (node (lf 11208351879) (lf 1144030866470584384) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 140751448539216) (lf 1466515) (lf 1466515)) (lf 7852564517) (lf 107213927809064)) (node (node (lf 26939175854089) (lf 140752454795278) (lf 26939175854089) (lf 26939175854089)) (lf 1581247) (lf 1958095) (lf 6862945479326081286160)) (node (node (lf 12550627467) (lf 122608297689144) (lf 12550627467) (lf 12550627467)) (lf 8560262138234951729288) (lf 9445881521099733975230) (lf 1144030863786229784)) (node (node (lf 57727649128485) (lf 103364831576076) (lf 57727649128485) (lf 57727649128485)) (lf 1777815) (lf 3522881) (lf 1144037461929738280))) (node (node (node (lf 92919001391241) (lf 16913268940) (lf 92919001391241) (lf 92919001391241)) (lf 16443023509) (lf 15638257863) (lf 112163273785402)) (node (node (lf 720655664502898824) (lf 14966587448) (lf 720655664502898824) (lf 720655664502898824)) (lf 175926223028280) (lf 16846332147) (lf 7379562399781945344016)) (node (node (lf 106113677910161) (lf 140752455188542) (lf 106113677910161) (lf 106113677910161)) (lf 1062963875027648652) (lf 3219847) (lf 918836589168640030)) (node (node (lf 1342130965958639626) (lf 1062952875682791438) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 15101272217) (lf 3244397) (lf 927851485944463432)))) (node (node (node (node (lf 1335435) (lf 1135012671696404538) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 104466222415934) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1013431976446263456) (lf 878304191582781456)) (node (node (lf 1206973497100812292) (lf 1004407179635572744) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 34638576115755) (lf 16846250155) (lf 14228750531)) (node (node (lf 2080579607) (lf 140752454975524) (lf 2080579607) (lf 2080579607)) (lf 112713432342661) (lf 7852597305) (lf 7379454317788934766616)) (node (node (lf 1351717) (lf 87970057420808) (lf 1351717) (lf 1351717)) (lf 14027432137) (lf 3178789) (lf 864785697729937448))) (node (node (node (lf 13221601413) (lf 954873085050814528) (lf 13221601413) (lf 13221601413)) (node (lf 130854635782286) (lf 114361826410544) (lf 130854635782286) (lf 130854635782286)) (lf 1990891) (lf 138551552573464)) (node (node (lf 10671497359) (lf 1044957718492545036) (lf 10671497359) (lf 10671497359)) (lf 16980123837) (lf 130307497500845) (lf 139653010710654)) (node (node (lf 10330573028832560971784) (lf 1099000916034355242) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57729796874249) (lf 141304224719037) (lf 954868684319883288)) (node (node (lf 10847144904496058220550) (lf 936852085713534984) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 972894631594852500) (lf 3162419) (lf 9371810772940340330536))) (node (node (node (lf 40133852274697) (lf 116561924390984) (lf 40133852274697) (lf 40133852274697)) (lf 12550824083) (lf 15638241477) (lf 900827139132686376)) (node (node (lf 44531361882121) (lf 122605479002132) (lf 44531361882121) (lf 44531361882121)) (lf 17114341567) (lf 16040960209) (lf 9371702673355143708688)) (node (node (lf 157232243326990) (lf 134155384815672) (lf 157232243326990) (lf 157232243326990)) (lf 15772262603) (lf 17249067261) (lf 774711505487986718)) (node (node (lf 31339370061833) (lf 87970460073998) (lf 31339370061833) (lf 31339370061833)) (lf 1826967) (lf 3293509) (lf 927843789363068986))) (node (node (node (lf 6198790635083801870468) (lf 138552693866574) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 134152365310100) (lf 9076870068535266164902) (lf 123158390063162)) (node (node (lf 936836693155217544) (lf 127558315409512) (lf 936836693155217544) (lf 936836693155217544)) (lf 141300197744801) (lf 9224480056519836713138) (lf 954873081829589008)) (node (node (lf 123705863905425) (lf 1099005867393450088) (lf 123705863905425) (lf 123705863905425)) (lf 8781650092566125297862) (lf 3227913) (lf 7379562407478526738462)) (node (node (lf 129205167038635) (lf 103365100175396) (lf 129205167038635) (lf 129205167038635)) (lf 1826971) (lf 3252619) (lf 113263389278286))))) (node (node (node (node (node (lf 90117) (lf 1144027566593523790) (lf 90117) (lf 90117)) (node (lf 95119232770189) (lf 93469226237994) (lf 95119232770189) (lf 95119232770189)) (lf 1663131) (lf 3506553)) (node (node (lf 7379454317793767399556) (lf 139653010849918) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 135252682358950) (lf 15638257833) (lf 112163273834560)) (node (node (lf 7748434236364146507923) (lf 1004396186398179364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140750441922720) (lf 16980549861) (lf 1144030863249358864)) (node (node (lf 1008911880453079192) (lf 140753864745076) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1712209) (lf 3375385) (lf 1135017067863932958))) (node (node (node (lf 2483101701) (lf 116561924276282) (lf 2483101701) (lf 2483101701)) (node (lf 16040419495) (lf 17181409440) (lf 16040419495) (lf 16040419495)) (lf 876645) (lf 123158389719056)) (node (node (lf 112709673787525) (lf 1004380791624548364) (lf 112709673787525) (lf 112709673787525)) (lf 9224227824150620029082) (lf 16980484331) (lf 123159128334414)) (node (node (lf 10268893319) (lf 1062972118746890278) (lf 10268893319) (lf 10268893319)) (lf 8412670172895966150788) (lf 1693417238545760312) (lf 864785696656195608)) (node (node (lf 1315106069256880132) (lf 7674584199774221926408) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15101206729) (lf 3162407) (lf 1144008874627416104))) (node (node (node (lf 1006706695) (lf 138552156880960) (lf 1006706695) (lf 1006706695)) (node (lf 167129056083984) (lf 114361826410552) (lf 167129056083984) (lf 167129056083984)) (lf 8929278100447367282850) (lf 112163273555998)) (node (node (lf 13892706439) (lf 1004392886386851854) (lf 13892706439) (lf 13892706439)) (lf 35738356244511) (lf 16040943823) (lf 954846693550129168)) (node (node (lf 972861642219094152) (lf 127558314950704) (lf 972861642219094152) (lf 972861642219094152)) (lf 128107668906181) (lf 1139548161054703804) (lf 1008916277894905880)) (node (node (lf 15503515783) (lf 8781587002582412951560) (lf 15503515783) (lf 15503515783)) (lf 581655) (lf 3391803) (lf 138552156684328))) (node (node (node (lf 79791760605869320014209028) (lf 1144052857240010824) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 16443220147) (lf 16443547813) (lf 13691805868)) (node (node (lf 88520417992845) (lf 122606553661476) (lf 88520417992845) (lf 88520417992845)) (lf 17114325179) (lf 17248919761) (lf 123156846215184)) (node (node (lf 105014166282383) (lf 127558315638888) (lf 105014166282383) (lf 105014166282383)) (lf 114912724033677) (lf 141304358772929) (lf 9371702681051725103134)) (node (node (lf 128104447385737) (lf 1062937482520002574) (lf 128104447385737) (lf 128104447385737)) (lf 729161) (lf 3359055) (lf 900825490133680192)))) (node (node (node (node (lf 1106053) (lf 16913268908) (lf 1106053) (lf 1106053)) (node (lf 130303739125901) (lf 114359947362352) (lf 130303739125901) (lf 130303739125901)) (lf 1827023) (lf 3359103)) (node (node (lf 2885804043) (lf 1004384089891045384) (lf 2885804043) (lf 2885804043)) (lf 1107989973884518550) (lf 1049465172316979368) (lf 123158390112320)) (node (node (lf 117108257235091) (lf 122608164306980) (lf 117108257235091) (lf 117108257235091)) (lf 1663171) (lf 1040503) (lf 774706007527112728)) (node (node (lf 319523) (lf 720654014831771656) (lf 319523) (lf 319523)) (lf 114912858316945) (lf 3391773) (lf 954876381304045598))) (node (node (node (lf 4630814725) (lf 123159530913850) (lf 4630814725) (lf 4630814725)) (node (lf 12819161231) (lf 103365233475622) (lf 12819161231) (lf 12819161231)) (lf 1925349) (lf 112163273506840)) (node (node (lf 918813498284261508) (lf 1004393985764278284) (lf 918813498284261508) (lf 918813498284261508)) (lf 12953559227) (lf 16980484325) (lf 15034122435)) (node (node (lf 10671546503) (lf 122606955462698) (lf 10671546503) (lf 10671546503)) (lf 13490512007) (lf 16980598971) (lf 138550009069592)) (node (node (lf 15369314469) (lf 103363220209672) (lf 15369314469) (lf 15369314469)) (lf 8265082710607389065360) (lf 3195179) (lf 1135009371953512488))) (node (node (node (lf 10134560903) (lf 1135020368680566848) (lf 10134560903) (lf 10134560903)) (node (lf 1378164162030886946) (lf 936853188714823742) (lf 1378164162030886946) (lf 1378164162030886946)) (lf 7852630117) (lf 123158389833758)) (node (node (lf 9346855575561) (lf 1004417075643023374) (lf 9346855575561) (lf 9346855575561)) (lf 1432179870104240158) (lf 1958119) (lf 1134993977179881488)) (node (node (lf 10671579275) (lf 17181696048) (lf 10671579275) (lf 10671579275)) (lf 8560262142083443769540) (lf 210015244697662) (lf 1135020365996212248)) (node (node (lf 31339370061863) (lf 720654015100207116) (lf 31339370061863) (lf 31339370061863)) (lf 1827033) (lf 3375425) (lf 123159530766376))) (node (node (node (lf 84122371432581) (lf 15034122444) (lf 84122371432581) (lf 84122371432581)) (lf 12684927125) (lf 7449927719) (lf 16913031340)) (node (node (lf 114908697043081) (lf 14161281072) (lf 114908697043081) (lf 114908697043081)) (lf 17114325151) (lf 140753462198480) (lf 1008908580776525840)) (node (node (lf 88521357598865) (lf 1062972120357503038) (lf 88521357598865) (lf 88521357598865)) (lf 936861435992506508) (lf 17248821441) (lf 123156846329886)) (node (node (lf 127554691563656) (lf 103363622862862) (lf 127554691563656) (lf 127554691563656)) (lf 14564368585) (lf 3514795) (lf 123158188621888)))) (node (node (node (node (lf 1138823) (lf 918839889582620730) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 12617777208) (lf 130304812884109) (lf 130304812884109)) (lf 141302345441441) (lf 3473791)) (node (node (lf 11476787339) (lf 122604673695752) (lf 11476787339) (lf 11476787339)) (lf 3825541145) (lf 15906726059) (lf 112163609403464)) (node (node (lf 14295408773) (lf 1062972118612672548) (lf 14295408773) (lf 14295408773)) (lf 1459221259480481796) (lf 2089207) (lf 9371657641756916432920)) (node (node (lf 1368227) (lf 7674512142180183867400) (lf 1368227) (lf 1368227)) (lf 123709085573265) (lf 3473695) (lf 138553498779678))) (node (node (node (lf 13221568645) (lf 1144037463137697850) (lf 13221568645) (lf 13221568645)) (node (lf 104465014505614) (lf 12616925232) (lf 104465014505614) (lf 104465014505614)) (lf 1925351) (lf 123156242300952)) (node (node (lf 9731956875) (lf 950363984375562252) (lf 9731956875) (lf 9731956875)) (lf 16980091067) (lf 16980484269) (lf 16913268899)) (node (node (lf 10330428896601853558792) (lf 1004417077522071594) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1646665) (lf 16846315707) (lf 1135009370879770648)) (node (node (lf 8412490009117514285188) (lf 103363220275208) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728659) (lf 3178801) (lf 954868685393625128))) (node (node (node (lf 7305658333200028598407) (lf 138553499058240) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1990835) (lf 6778560549) (lf 878304193193394216)) (node (node (lf 44531361898505) (lf 122606285127700) (lf 44531361898505) (lf 44531361898505)) (lf 12953575583) (lf 17114718415) (lf 7084306408210998558736)) (node (node (lf 837756402512576650) (lf 127558314950712) (lf 837756402512576650) (lf 837756402512576650)) (lf 8560262142083443769480) (lf 9445881521099197104318) (lf 138553498730520)) (node (node (lf 31338833158153) (lf 936836692819181580) (lf 31338833158153) (lf 31338833158153)) (lf 1728663) (lf 3547567) (lf 1144052855092527144))) (node (node (node (lf 110511187435657) (lf 139653010784382) (lf 110511187435657) (lf 110511187435657)) (lf 103366039732372) (lf 15638257831) (lf 927848738104918074)) (node (node (lf 936828446616682632) (lf 14966816928) (lf 936828446616682632) (lf 936828446616682632)) (lf 175926223028272) (lf 16443662515) (lf 954868683783012368)) (node (node (lf 123705863954577) (lf 1062972120760156228) (lf 123705863954577) (lf 123705863954577)) (lf 61028331806735) (lf 3252619) (lf 954865386187603998)) (node (node (lf 12550774955) (lf 103364831641620) (lf 12550774955) (lf 12550774955)) (lf 14564270233) (lf 3342701) (lf 123158725492808)))) (node (node (node (node (lf 1597579) (lf 954873084648161338) (lf 1597579) (lf 1597579)) (node (lf 1062952877763674252) (lf 107764757299268) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1153045214564909216) (lf 878307490117713936)) (node (node (lf 95117487743115) (lf 1004417075240370184) (lf 95117487743115) (lf 95117487743115)) (lf 172627486793778) (lf 9224444023324234301610) (lf 15034056899)) (node (node (lf 2080563219) (lf 122606686961702) (lf 2080563219) (lf 2080563219)) (lf 125908377247941) (lf 1693418338862825560) (lf 954855490180153368)) (node (node (lf 1315073083908046852) (lf 103364831543304) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 114912724066449) (lf 3195173) (lf 927836092513239080))) (node (node (node (lf 11074183301) (lf 1008916280579260480) (lf 11074183301) (lf 11074183301)) (node (lf 130854635749518) (lf 129754989428784) (lf 130854635749518) (lf 130854635749518)) (lf 1925315) (lf 878294296917508126)) (node (node (lf 13892722831) (lf 1071979316256817164) (lf 13892722831) (lf 13892722831)) (lf 139101174472877) (lf 139104127393965) (lf 139654889496702)) (node (node (lf 88520954912905) (lf 122607492284464) (lf 88520954912905) (lf 88520954912905)) (lf 99135754527523827993837576) (lf 141304224653501) (lf 1008911879848329240)) (node (node (lf 10847144904496058220550) (lf 7674701293364533772296) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1098997070630109332) (lf 3195187) (lf 918844286421237800))) (node (node (node (lf 40134926016521) (lf 1144026468960944200) (lf 40134926016521) (lf 40134926016521)) (lf 16308986035) (lf 15638241445) (lf 112163273637928)) (node (node (lf 44533509398541) (lf 122605479067668) (lf 44533509398541) (lf 44533509398541)) (lf 1564859) (lf 17248936169) (lf 837764098355052560)) (node (node (lf 157234323775510) (lf 17181696056) (lf 157234323775510) (lf 157234323775510)) (lf 13758980235) (lf 141304359002337) (lf 6862945487022662680606)) (node (node (lf 57728186064937) (lf 103364831592462) (lf 57728186064937) (lf 57728186064937)) (lf 2023623) (lf 3342661) (lf 116560716202042))) (node (node (node (lf 7379382255801213173892) (lf 1144030867410108494) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 134153036398740) (lf 1908841) (lf 138550948683834)) (node (node (lf 1204243) (lf 129757338665068) (lf 1204243) (lf 1204243)) (lf 141300197728417) (lf 2007157) (lf 116561923932176)) (node (node (lf 123708011454617) (lf 140753059438696) (lf 123708011454617) (lf 123708011454617)) (lf 8191291231262545068174) (lf 3293449) (lf 954868684722536478)) (node (node (lf 12550758539) (lf 1044925284241702948) (lf 12550758539) (lf 12550758539)) (lf 1728715) (lf 3375481) (lf 14228750508))))) (node (node (node (node (node (lf 155653) (lf 15034122412) (lf 155653) (lf 155653)) (node (lf 130303739125925) (lf 103365502828586) (lf 130303739125925) (lf 130303739125925)) (lf 2056347) (lf 3187075)) (node (node (lf 1138699) (lf 139654889898110) (lf 1138699) (lf 1138699)) (lf 135252682358934) (lf 15638241481) (lf 927848738507571264)) (node (node (lf 1220629) (lf 122606552743972) (lf 1220629) (lf 1220629)) (lf 565315) (lf 16980549845) (lf 138553498664976)) (node (node (lf 1008911880453079184) (lf 720652915320127496) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 44535523123217) (lf 3424537) (lf 116561924046878))) (node (node (node (lf 1409392645) (lf 138552156831802) (lf 1409392645) (lf 1409392645)) (node (lf 12819193999) (lf 140753864228980) (lf 12819193999) (lf 12819193999)) (lf 942181) (lf 138549405024272)) (node (node (lf 112711552868493) (lf 1004384090159480844) (lf 112711552868493) (lf 112711552868493)) (lf 9224227824150619963546) (lf 15906726093) (lf 138552291123278)) (node (node (lf 1253527) (lf 1099000915765919782) (lf 1253527) (lf 1253527)) (lf 5302198343) (lf 17114833147) (lf 112161730002968)) (node (node (lf 11611218085) (lf 7674593206973476683784) (lf 11611218085) (lf 11611218085)) (lf 123709085524113) (lf 3211559) (lf 7084387486198430908456))) (node (node (node (lf 2617319431) (lf 1144026468424073280) (lf 2617319431) (lf 2617319431)) (node (lf 167130062790672) (lf 130854501072952) (lf 167130062790672) (lf 167130062790672)) (lf 1876069) (lf 927848736225869854)) (node (node (lf 13892837519) (lf 122605076348942) (lf 13892837519) (lf 13892837519)) (lf 69823350956091) (lf 1958123) (lf 1134990678644949008)) (node (node (lf 972865490711134344) (lf 129757338239024) (lf 972865490711134344) (lf 972865490711134344)) (lf 128106595131529) (lf 1153060609204256956) (lf 9371846792941266337816)) (node (node (lf 1384489) (lf 9002947931467330224136) (lf 1384489) (lf 1384489)) (lf 974871) (lf 3506491) (lf 1144026466813460520))) (node (node (node (lf 84122371432583) (lf 116562058641486) (lf 84122371432583) (lf 84122371432583)) (lf 12013838485) (lf 15369543845) (lf 15033794723)) (node (node (lf 114908697059469) (lf 116009618112550) (lf 114908697059469) (lf 114908697059469)) (lf 1564831) (lf 17248886993) (lf 138550009004048)) (node (node (lf 8191210140627843104918) (lf 129757338894444) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130306155323533) (lf 17249050849) (lf 837764099294576670)) (node (node (lf 92919873962120) (lf 140748226936846) (lf 92919873962120) (lf 92919873962120)) (lf 5973286937) (lf 3457359) (lf 112163072344128)))) (node (node (node (node (lf 1138821) (lf 139653010522238) (lf 1138821) (lf 1138821)) (node (lf 103915460010125) (lf 127554087092272) (lf 103915460010125) (lf 103915460010125)) (lf 2089183) (lf 3383707)) (node (node (lf 9597722763) (lf 122606285029384) (lf 9597722763) (lf 9597722763)) (lf 35737953443865) (lf 1925227) (lf 138551351337024)) (node (node (lf 14295408787) (lf 1004407181514620964) (lf 14295408787) (lf 14295408787)) (lf 1613893) (lf 17114783987) (lf 6862900447727854010392)) (node (node (lf 352291) (lf 846754804398145544) (lf 352291) (lf 352291)) (lf 123709085573321) (lf 3359007) (lf 123159530684446))) (node (node (node (lf 9463472261) (lf 138552693702714) (lf 9463472261) (lf 9463472261)) (node (lf 16040583335) (lf 936852087726800934) (lf 16040583335) (lf 16040583335)) (lf 1990885) (lf 927848735823216664)) (node (node (lf 1171471) (lf 122604942131212) (lf 1171471) (lf 1171471)) (lf 106115557187757) (lf 15906676941) (lf 16913170627)) (node (node (lf 1302679) (lf 122608164356138) (lf 1302679) (lf 1302679)) (lf 15503843527) (lf 17114816755) (lf 7379535382582227583000)) (node (node (lf 11611185285) (lf 936823494652854280) (lf 11611185285) (lf 11611185285)) (lf 1745107) (lf 3244331) (lf 9371783751342576058408))) (node (node (node (lf 11208302727) (lf 123159530963008) (lf 11208302727) (lf 11208302727)) (node (lf 1378164161560985618) (lf 140750240579646) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 7315693605) (lf 1144021518340046878)) (node (node (lf 26939175854093) (lf 1044957718626762766) (lf 26939175854093) (lf 26939175854093)) (lf 12953575611) (lf 17114718415) (lf 9371657637358869921808)) (node (node (lf 12550660251) (lf 122607492333618) (lf 12550660251) (lf 12550660251)) (lf 7969930299079227113608) (lf 210015244632126) (lf 123159530635288)) (node (node (lf 31339370061861) (lf 846754804666581004) (lf 31339370061861) (lf 31339370061861)) (lf 1777863) (lf 3408193) (lf 138552693555240))) (node (node (node (lf 92919001325701) (lf 16913170636) (lf 92919001325701) (lf 92919001325701)) (lf 16443220133) (lf 16040927463) (lf 878307492936286266)) (node (node (lf 114909770817677) (lf 14966587440) (lf 114909770817677) (lf 114909770817677)) (lf 1581121) (lf 140753327947984) (lf 1135009370342899728)) (node (node (lf 106113677910169) (lf 1071979319612260414) (lf 106113677910169) (lf 106113677910169)) (lf 1062963875027697804) (lf 1157564759124213952) (lf 138550009118750)) (node (node (lf 1400875) (lf 103363622928398) (lf 1400875) (lf 1400875)) (lf 14564368537) (lf 3342697) (lf 138551351410752)))) (node (node (node (node (lf 1597575) (lf 954868686601584698) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 104464342564920) (lf 846771849111306380) (lf 846771849111306380)) (lf 141302345375905) (lf 3506559)) (node (node (lf 7453250302387237781643) (lf 122604673761288) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1405158271937216536) (lf 16846282987) (lf 123158725681224)) (node (node (lf 954846693886673028) (lf 1071979317867429924) (lf 954846693886673028) (lf 954846693886673028)) (lf 117111747322053) (lf 2023655) (lf 774711505085333528)) (node (node (lf 1400995) (lf 738678308946083848) (lf 1400995) (lf 1400995)) (lf 14027448465) (lf 3490079) (lf 1144052854421438494))) (node (node (node (lf 10000375941) (lf 1144052856300486714) (lf 10000375941) (lf 10000375941)) (node (lf 130854635782310) (lf 17180327984) (lf 130854635782310) (lf 130854635782310)) (lf 1990887) (lf 123158389784600)) (node (node (lf 9731956871) (lf 1004407179904008204) (lf 9731956871) (lf 9731956871)) (lf 139100906021037) (lf 15906480301) (lf 16913268931)) (node (node (lf 10330573028832560988180) (lf 1044957720505810986) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 57729796874309) (lf 16846250171) (lf 9371783742546483036184)) (node (node (lf 1324080283297005574) (lf 936823494652919816) (lf 1324080283297005574) (lf 1324080283297005574)) (lf 134704470204565) (lf 3211569) (lf 1008911880922071080))) (node (node (node (lf 1122313) (lf 1144037463540351040) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 15906709733) (lf 878307491728326696)) (node (node (lf 44533509398543) (lf 1004392886789505044) (lf 44533509398543) (lf 44533509398543)) (lf 17114341567) (lf 16040960233) (lf 954855489643282448)) (node (node (lf 19059081228) (lf 129757338239032) (lf 19059081228) (lf 19059081228)) (lf 8560262142083443753096) (lf 9445881518900173848766) (lf 1144037460855996440)) (node (node (lf 57728185999397) (lf 103363488645132) (lf 57728185999397) (lf 57728185999397)) (lf 1827015) (lf 3178821) (lf 900822191598796858))) (node (node (node (lf 110512261177481) (lf 139654889832574) (lf 110512261177481) (lf 110512261177481)) (lf 134153036513444) (lf 16577781927) (lf 116560716128314)) (node (node (lf 936836693155233932) (lf 122608298491966) (lf 936836693155233932) (lf 936836693155233932)) (lf 1441187619047669808) (lf 16846348531) (lf 1008911879311458320)) (node (node (lf 123708011454623) (lf 1099000917779185732) (lf 123708011454623) (lf 123708011454623)) (lf 1504262754050629702) (lf 3350935) (lf 1008908581716049950)) (node (node (lf 11611234443) (lf 765702107344224292) (lf 11611234443) (lf 11611234443)) (lf 1827019) (lf 3342703) (lf 138551888281672)))) (node (node (node (node (lf 1597587) (lf 1008916280176607290) (lf 1597587) (lf 1597587)) (node (lf 1062952877763625100) (lf 114361827065936) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1153045214564843680) (lf 112163273441296)) (node (node (lf 112709673787531) (lf 1044957718224109576) (lf 112709673787531) (lf 112709673787531)) (lf 172627486793770) (lf 1941613) (lf 16913105091)) (node (node (lf 2080563207) (lf 122606687027238) (lf 2080563207) (lf 2080563207)) (lf 117111747289221) (lf 1693418338862825528) (lf 1008898685708599320)) (node (node (lf 1315106069458231330) (lf 936836692550746120) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 15101206733) (lf 3227941) (lf 116559776645160))) (node (node (node (lf 13221666949) (lf 1135017070145634368) (lf 13221666949) (lf 13221666949)) (node (lf 35737416572945) (lf 130854501072944) (lf 35737416572945) (lf 35737416572945)) (lf 1925283) (lf 107213927727134)) (node (node (lf 10671480971) (lf 1099000914021089292) (lf 10671480971) (lf 10671480971)) (lf 16980091053) (lf 1957999) (lf 139654889758846)) (node (node (lf 119307280490633) (lf 14965735472) (lf 119307280490633) (lf 119307280490633)) (lf 99135754527527676485877768) (lf 1153060609606975724) (lf 1135012669414703128)) (node (node (lf 1384615) (lf 7674728314962298044424) (lf 1384615) (lf 1384615)) (lf 974937) (lf 3227955) (lf 954873083440201768))) (node (node (node (lf 40134926082057) (lf 123159531028552) (lf 40134926082057) (lf 40134926082057)) (lf 16308920467) (lf 15906676933) (lf 123158389915688)) (node (node (lf 44533509398537) (lf 1044957719029415956) (lf 44533509398537) (lf 44533509398537)) (lf 12819325087) (lf 17248936145) (lf 900814493138354192)) (node (node (lf 157234323775502) (lf 122608298721342) (lf 157234323775502) (lf 157234323775502)) (lf 15772278987) (lf 141304359002305) (lf 7084306415907579953182)) (node (node (lf 57727649128457) (lf 882793497424855054) (lf 57727649128457) (lf 57727649128457)) (lf 1630359) (lf 3375433) (lf 123157785968698))) (node (node (node (lf 7379454313395251101828) (lf 138553499172942) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819259559) (lf 7047028777) (lf 138551552852026)) (node (node (lf 3422724115) (lf 130856850292846) (lf 3422724115) (lf 3422724115)) (lf 106115624304800) (lf 16980549875) (lf 1144026465202847760)) (node (node (lf 123708011454609) (lf 1071986468652433516) (lf 123708011454609) (lf 123708011454609)) (lf 8781650092566125297806) (lf 3293453) (lf 1008911880250982430)) (node (node (lf 15772115115) (lf 140748495519780) (lf 15772115115) (lf 15772115115)) (lf 2056403) (lf 3424633) (lf 16913105068))))) (node (node (node (node (node (lf 90119) (lf 16913170604) (lf 90119) (lf 90119)) (node (lf 103915460059277) (lf 10737877040) (lf 103915460059277) (lf 103915460059277)) (lf 1126021966727823514) (lf 3219847)) (node (node (lf 1006739467) (lf 139654889996414) (lf 1006739467) (lf 1006739467)) (lf 135251876954262) (lf 15638241449) (lf 116561320345664)) (node (node (lf 1677893637) (lf 1004400584444756004) (lf 1677893637) (lf 1677893637)) (lf 1614019) (lf 16443547861) (lf 1144037460319125520)) (node (node (lf 1008911880453030032) (lf 846753704886501384) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 123709085573325) (lf 3473689) (lf 123158993813534))) (node (node (node (lf 2483134469) (lf 1144026468021420090) (lf 2483134469) (lf 2483134469)) (node (lf 16040583339) (lf 103365099257892) (lf 16040583339) (lf 16040583339)) (lf 876647) (lf 878304192119652376)) (node (node (lf 112711552835717) (lf 122606285062156) (lf 112711552835717) (lf 112711552835717)) (lf 9224218816401005428890) (lf 15906726061) (lf 1144027568137027662)) (node (node (lf 10671546515) (lf 140752454991910) (lf 10671546515) (lf 10671546515)) (lf 13893181639) (lf 16980599027) (lf 116559776514072)) (node (node (lf 95119098552453) (lf 846770197561163784) (lf 95119098552453) (lf 95119098552453)) (lf 14027399313) (lf 3227943) (lf 954865386858692648))) (node (node (node (lf 2617368583) (lf 954876383585747008) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 17181409336) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 116561320067102)) (node (node (lf 7600770206283894702214) (lf 122605076414478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 69823350956063) (lf 17114718439) (lf 6198817656675055681552)) (node (node (lf 972865490711117960) (lf 130856849883184) (lf 972865490711117960) (lf 972865490711117960)) (lf 128107132035209) (lf 2089087) (lf 116561923997720)) (node (node (lf 26940786663461) (lf 1153035862943596552) (lf 26940786663461) (lf 26940786663461)) (lf 1540295949652901910) (lf 3162431) (lf 1008919577503580200))) (node (node (node (lf 92919001325703) (lf 123159128408142) (lf 92919001325703) (lf 92919001325703)) (lf 16443138213) (lf 7449944167) (lf 15033983148)) (node (node (lf 88520417992841) (lf 122606687879206) (lf 88520417992841) (lf 88520417992841)) (lf 2089151) (lf 140753462198504) (lf 1144008873016803344)) (node (node (lf 8191210140627843072142) (lf 130856850522222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 130305886822541) (lf 17249050817) (lf 112161730052126)) (node (node (lf 127554691580068) (lf 846766899428884494) (lf 127554691580068) (lf 127554691580068)) (lf 729113) (lf 3424599) (lf 927847087897952320)))) (node (node (node (node (lf 1335429) (lf 139654889570430) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 17181179952) (lf 130304812884133) (lf 130304812884133)) (lf 1826975) (lf 3408255)) (node (node (lf 11476770955) (lf 1004392885984198664) (lf 11476770955) (lf 11476770955)) (lf 4362543145) (lf 7315742763) (lf 138551552901184)) (node (node (lf 10268876933) (lf 1004417077119418404) (lf 10268876933) (lf 10268876933)) (lf 1459221259681833026) (lf 2023667) (lf 954849992621932568)) (node (node (lf 417827) (lf 7674485120582419595272) (lf 417827) (lf 417827)) (lf 14027448521) (lf 3408159) (lf 138552693473310))) (node (node (node (lf 10000343173) (lf 1144030866067931194) (lf 10000343173) (lf 10000343173)) (node (lf 16040386703) (lf 103365501911082) (lf 16040386703) (lf 16040386703)) (lf 1876163) (lf 116559172534296)) (node (node (lf 43432789811215) (lf 122604942196748) (lf 43432789811215) (lf 43432789811215)) (lf 139101174472891) (lf 15906676909) (lf 139652205142142)) (node (node (lf 1237127) (lf 1004407181917274154) (lf 1237127) (lf 1237127)) (lf 13893165191) (lf 17114816747) (lf 954865385784950808)) (node (node (lf 15369347237) (lf 846774595607740424) (lf 15369347237) (lf 15369347237)) (lf 1728707) (lf 3309867) (lf 7379562412976084877352))) (node (node (node (lf 13355786375) (lf 138552693751872) (lf 13355786375) (lf 13355786375)) (node (lf 1532083) (lf 1062963873886077008) (lf 1532083) (lf 1532083)) (lf 7852564549) (lf 94569275613224)) (node (node (lf 44531361898509) (lf 1062972117136277518) (lf 44531361898509) (lf 44531361898509)) (lf 12953575611) (lf 2089199) (lf 774711504548462608)) (node (node (lf 12550627475) (lf 14966816824) (lf 12550627475) (lf 12550627475)) (lf 8560226109437932765320) (lf 9445881521099734106334) (lf 138552693424152)) (node (node (lf 26940786647049) (lf 87970325856268) (lf 26940786647049) (lf 26940786647049)) (lf 2023641) (lf 3440961) (lf 138553498861608))) (node (node (node (lf 110511187370117) (lf 139652205478014) (lf 110511187370117) (lf 110511187370117)) (lf 16443220117) (lf 16577798375) (lf 900827140340645946)) (node (node (lf 114909770817673) (lf 14161281080) (lf 114909770817673) (lf 114909770817673)) (lf 35738356228145) (lf 7852679219) (lf 9371783738148436525072)) (node (node (lf 123705863954585) (lf 1099000917376532542) (lf 123705863954585) (lf 123705863954585)) (lf 1062962225558880396) (lf 3187075) (lf 1144008873956327454)) (node (node (lf 1342130966965346338) (lf 936852086116188174) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 15101272265) (lf 3178861) (lf 1144019870012129344)))) (node (node (node (node (lf 1204363) (lf 1008911882130030650) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674276) (lf 17181179960) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1153045214564909264) (lf 3539327)) (node (node (lf 1155085) (lf 122608164077576) (lf 1155085) (lf 1155085)) (lf 1531963) (lf 16040943819) (lf 14228750499)) (node (node (lf 1237015) (lf 1099000915631702052) (lf 1237015) (lf 1237015)) (lf 125907840344261) (lf 7986815033) (lf 7084306412609045069848)) (node (node (lf 1466531) (lf 747685508200841224) (lf 1466531) (lf 1466531)) (lf 123709085556937) (lf 3522847) (lf 837764099965665320))) (node (node (node (lf 11074117765) (lf 918844288031850560) (lf 11074117765) (lf 11074117765)) (node (lf 130853293572238) (lf 104466221613104) (lf 130853293572238) (lf 130853293572238)) (lf 1892547) (lf 138549405089816)) (node (node (lf 113809185431687) (lf 1004410478438940684) (lf 113809185431687) (lf 113809185431687)) (lf 12953559213) (lf 139104127590573) (lf 139653010448510)) (node (node (lf 10330573028832560988168) (lf 1062972119015325738) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 44535120437257) (lf 9372081034555501134010) (lf 7379562404179991855128)) (node (node (lf 1324114368224616482) (lf 855787292420718600) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 1098997070630109380) (lf 3244337) (lf 1135012670488444968))) (node (node (node (lf 22541666230281) (lf 1144052856703139904) (lf 22541666230281) (lf 22541666230281)) (lf 16308986035) (lf 16443580645) (lf 900812295390167080)) (node (node (lf 26939175837705) (lf 1004396185324437524) (lf 26939175837705) (lf 26939175837705)) (lf 12953575583) (lf 17248936173) (lf 1134999474738102288)) (node (node (lf 1302559) (lf 130856849883192) (lf 1302559) (lf 1302559)) (lf 13893214411) (lf 9408965512754617893054) (lf 1144052854018785304)) (node (node (lf 57727112224777) (lf 936852085981970444) (lf 57727112224777) (lf 57727112224777)) (lf 2023647) (lf 3227973) (lf 112162669690938))) (node (node (node (lf 110512261243017) (lf 123159531077710) (lf 110512261243017) (lf 110512261243017)) (lf 134153036513428) (lf 15503777959) (lf 116561320296506)) (node (node (lf 936836693155233928) (lf 122609506451536) (lf 936836693155233928) (lf 936836693155233928)) (lf 175926222979120) (lf 16846315699) (lf 1135012668877832208)) (node (node (lf 106113677861009) (lf 1062977070374420584) (lf 106113677861009) (lf 106113677861009)) (lf 1504246261309030414) (lf 3178761) (lf 1135009371282423838)) (node (node (lf 15772000427) (lf 90170691289124) (lf 15772000427) (lf 15772000427)) (lf 2056415) (lf 3482023) (lf 1144024268058640456)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135017069742981178) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819194023) (lf 127555966599272) (lf 12819194023) (lf 12819194023)) (lf 9445746397715736690848) (lf 116559172468752)) (node (node (lf 112711552835723) (lf 1062972116733624328) (lf 112711552835723) (lf 112711552835723)) (lf 7010609527555859234970) (lf 200118431989860) (lf 139651668533374)) (node (node (lf 10268893331) (lf 122608164323366) (lf 10268893331) (lf 10268893331)) (lf 8412634141899923931268) (lf 1693418338862694456) (lf 1134999475274973208)) (node (node (lf 10773348921001831055364) (lf 1044923083607834632) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 123709085556881) (lf 3309861) (lf 123156846411816))) (node (node (node (lf 13221798021) (lf 116561924325440) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381381648) (lf 134153036005424) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 1990851) (lf 878304192522305566)) (node (node (lf 13892706443) (lf 140752454778892) (lf 13892706443) (lf 13892706443)) (lf 1135012671898730668) (lf 1648378493627318350) (lf 774702708455309328)) (node (node (lf 720660063086346376) (lf 14966816816) (lf 720660063086346376) (lf 720660063086346376)) (lf 128106595147973) (lf 1153060609606975676) (lf 918844285347495960)) (node (node (lf 1368199) (lf 8560226073697495678984) (lf 1368199) (lf 1368199)) (lf 729111) (lf 3211577) (lf 1008916278968647720))) (node (node (node (lf 79790579942186610048679940) (lf 1144030867007455304) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685041829) (lf 15906676901) (lf 1144021519011135528)) (node (node (lf 10035389090457605750792) (lf 1062972117538930708) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 17114325179) (lf 17248919785) (lf 112161729937424)) (node (node (lf 88521357615247) (lf 122608701374532) (lf 88521357615247) (lf 88521357615247)) (lf 112713566560397) (lf 17249067233) (lf 1008898686111252510)) (node (node (lf 128104447402149) (lf 936836692953399310) (lf 128104447402149) (lf 128104447402149)) (lf 2023575) (lf 3424585) (lf 138550948757562))) (node (node (node (lf 7379454317793297612932) (lf 1144052857642664014) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16577355943) (lf 13282128667113555558440) (lf 900827140743299136)) (node (node (lf 10403094675) (lf 17181696160) (lf 10403094675) (lf 10403094675)) (lf 140750441922748) (lf 16443662549) (lf 123159530569744)) (node (node (lf 864779649745617040) (lf 1099008066416705644) (lf 864779649745617040) (lf 864779649745617040)) (lf 8781650092566125265038) (lf 3293455) (lf 1135012669817356318)) (node (node (lf 8633913990596238000266) (lf 103365234393126) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1728667) (lf 3449251) (lf 139651668344958))))))
set_option maxRecDepth 524288 in
private def p17136 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x174c2e84abf8c2617962fb85e4957b14942a84abb80b204da55cc5050a7d2ade1d4841c956b15a420d4ab38ab6106a558c11107752abe1688300955b0e7420b4aab8172061a2cbc5d30b2d2a8616d8284953f0e7c20c45858bfe16122e3c5c702b516a62d4860a8ae70b842b9452d8a5e14b42214a85875a0eea53cc315076d29b61d683b6938f297409a408382560cac1f040818102002c04149c5881a133c17585549387172c17945f1849e17c24e0c223053d26fe267854e937b093c14f44c7849e0a8a260c4c1098e110a4ddc60d0c1526d61278284936312c42a049ad85ba103c0968a589353070414549a58a96182c30689a38b960bc24c9c32706a5263e161815a9313098c1424605824a05022cac5eb0b29162e304858a8be30b8c2ce45c785e216fe2c685a98c1a172a2cec1250a260a122b9c12114b115c62048a788297052c0b2419f8056067a249c315077111de14883e7026d11d623b847507c10b2e29882958a261542124c1f7088506860d089b8848b180c0dbc5eb0b1106860d080c9036e26b42b889bb0012268c4da81cd05de15cc2cc859b0c0a181c2e385bf05960a540ab8131133a271c17d817e834306842b889bb135a0bbc4da41a1938e09142fc81a0848b26b42db8244834306dc4d68009134616742de857303a226fc0d089b10012268c26f89c1089a09220dbc9ad0012268c2d48573135a15c44dd81a113620a644d481b70442263c2498989019a168e2cd86070b6a090a249c571137606844d88299135206544dc82970012268c24989931382123422685a3093f16742fc85f1093d168e4d68009134616a42b941b78ae226ec0d089b1053226a44d68009134606244d281c7137a263c11489c308d6168c0db49bd935a00244d189a5038e062402385a30369264e0ca808f040e07fa124c189049200140d145718ae200244d189ad0b5307344da45718012268c0c48571134a087c116822b1352270c4c785ab0b5a17e42ce85728ae316a44d48009134615cc0dc8599131e181411885708b53089c4e1846b1512168e2d186050b3215ce00489a30312066c0ce8021005600a4013844d08a226f44c98989138227141b38a6c834315cc4d281a10b3218142d485a3136a00244d189ad039a062455081b7036a26a42138a848ae715cc4dd81a10b3218142d480091346062410f822d04562a7c4d444938926023c10581fe8ae726d44d682ef0012268c0e68573034326e44da8009134626b40e68009134606241318261138a264c228802903412a7e4e1898f0b57124454f41b9808e06242d581b90842109c0ce8a95153d16ae0c485a30b4a181430385990b5606742118a9e94e30f341e78a70953f022c0f84a95950e16622ecc5e90bb12a4654d85988be711bc22145bb8656007a2b9c59b0be609022b8c9c308d612445484519894e110a227c03d14d900264dc826d138a113c00489b503be14622b7c151029e007a004c56f134a26a40c6844f038a00242b989b1036e16942b885bb137215bc4d4818d04d6264c07e824d09de2a7a548c18d0b4616a40dc8a85800e07c22b9c25f13710026214844f0ade26944d4818d038a26e412f826b1362264c00480fd000e2a12004c56f134a26a40c6844f038a109c21481f10b5616b42b885730b4a16f400481b4950b093454281b48adf113c0e289ad136a15bc17789b9137609ac136825f132627144d880fd09de063c54a89a5049a16ec2b885a5152206da54ac9b5135a15bc177821f137515be555856f0b46113c0e28aa115292aae22781c5135a2aa62d98240954f033411f4aa5837a07a2551c14f05452a462358a909543062c0db81b508d6011c4e18229131d092e0c784ef04950c8e183836706452a7e13689c4953b0fac1dd444f889e26e22dcc6050b712a4611389c2951f10041b64a7f8b7a17e42d645d5860e0c8a227ca8f138a06444da844f006e0834548444f93122a7453f89bd151e2714227826b13260094182825f13620c4c07e84ef031e17542b785b904992a76135899304be26c407e8a8f138a13bc0c78201041e26a44e0848f011207c42d685730b7a09322f7c48f031a17ba2f9c6070b6917be04484a10bde15bc2d481f08aeb15d42f94a9b8c0a168a2d3c5730b4d2a661778240952f168c30285b28387110c00f81c30886007c28a812f05112a560de89a49527181c2d54a918366116c28c4a8f84da26e2546c307007e119418f4a8b860e00fc23283209513062c0db4a878c0a16a2542c5a51507181c2dd4a81831e002228cc519137d0026004824c8afb17a42be45d78bf2175a53fc191007e11940d94a7d8bf2167253dc44d0052068a53cc3e9083129de306858c8a7b117429e4a7589e6115c2844a738a16148417a85fd0bfe173a538c409082610442a7840106f122d62fb85e0868710241f783a508310cfe1a1833f07c122ce45988b507c129be29a853308850d5625b81690296007a1a7c355079a0d3a536c307076a11841914497892e12542034a6b87e6050a534c3f30289299e088814294cb0f142a54a638a5607cc15a82a494c310241cb841694bf0d5c1b44a5d8b1a18342c142a182ba051e2a585950bd6185209fc14707a204fa14fc2a1080a0a7a52dc48f093d12de093814902d112a625484b7088529660a6816494af01dc1a84a558312067a529c0350155) (ReplayFast.packedGroup 6 0xb940b4c40f02d10ca619483e08a1b00b403c43b788fa0eda251c4a30a19178625585030a891626205832707c10e5e20483970831161e2048aac876f0eb402e83e705261e8c1e283c1026e161c2c485f70bd61784301833b0a460c3427d83b68f470eb41f3829308fa091429083c30c02180c2fb85eb0bc2162419d8133061a04141dc424587ce0a4c02e847d026e091429046e7870e0da2332c1111579182e08c815a8a5314a429384428bbf17fc2ef45818956200a1d2c665074a0b2c2c083cb079e2b8430583ef0fe1182e373860b07d20a3c56888088dcf1f741f487da8b0319941d282cb0b022b9c3d146dd95a21f722c0c2cb0cca16041d287f315ce1b9c3fb86dd0c151fde3f087210c9e1d923f9c7e70cca0e9416587f70dcf159437387f28fef0b2c1d28665081e0a3c3fb860b082e0e7456887fe8c17182c3f947f7881e1f7420b839d0fad160633283a50b022b9c3fb48038946110a3fbc2cb0f471fdc14785650f451fde2e987f1851e1e8e3ee8ad11019160657382cb074a19942c087f70faa0a3c56845818cca0e9416585810aca1b9e30587dc8b030b2c1d286650fe2182c20484170b020e0c1d483910f460a3c56886e7100608f405780de8fe31f843ee87f1051e11f41f18409082e0b1c53983a9047a1b6a305c80d08fa0f8c147850b058a14842fd860d0c16152a3f8c7dd0eca1f8e2b285808b7b17e42de46658fd6159433284090fc6105a3f7c40902e62ada3f3c5250ab20a5206fc05b01bd1e7e292840d0a2626fa263c12102d6103c17484c68f2f149414a472387da2ac214ac40f05d20a5238ac5650fd5028e051801e8b03103c1f8816f0835131e05c8166874b160438a84c702ae159436e83e9074a2b9440443a5898e1c540ab85810aca0e9436ec4090836105c2c6c3a902fd0e9626383e90b021c541d282cb0c9e1c9a2c0c4c70aca131c1f884090e2a0e9420d81790b0216341f187ee8b1b0efc16582c702b6163430685cb058e174c14783e305ea08f436e4581898e0fc4204841b02f2105c3918383098e0e4426385d30e2a0e9420482cb0f2e1f9c11e805b0f3e02bc06fc79901be177c2ff85808fdf131c2e987e795ca1fda3cfcad310051e5e57286e68e471c541d284c70596102420b85d307220e74163828f0dbe08f453982f508fa172c3f8860d15c50e96263871505962b2439181570f3e0f9c14987970b0e16242fb85eb0bc2180c1d2855b0a42142c3f743a58e460f9c3cf83a50fc70fa43f443a58e46102420d841702fe0e0c1d283930fc61f9c02e8acb864a0cf2564c4c70aca0fc420484170ccb0e743f244c795ca0b2c38a87eb051e199c3328157101a0b1c3278729049e0b6c263814f02a22b22327c2c70a160a3c08c83e70c9e2b5a564cadf14292ac62828650953b046409a4a7980ae04da534c40d15a5296616d84c68f2f04641498796949b049453447a1824a0f8238ac7150aca1c5423a84090f4629340bf87a10839293638a847508120ea420b83e90ed127162048ab68f4710241f884170f430e743b345e38c1a178a263c52b0566131a09cc23d146904ce09c83bf026511d615984748f3f11f43f1879d8aca174a2b9c40902de15ca38ac2b30e291e6e1d68a7889270eb4249479988fa0f8c02d8325070a0cf23cbc135026e041402e87e90fc60eb42828a9c8eb30b74096814d081e296455581688e2b0b6c3b5852b15b5193e30685cb0bf6160c17a852103ba04da23ac14d0a560b8426342cb8f4211d415c82ca88eb1e64165879f081211d43cb82bf0c9e1e8c289855b0a4a26fa367c1190b8d19461d68ab088eb1e8415982cb88ea1e8c16582d50aba1e82165c2cb0f2e1e64328871505221b3c3ac85bf8586046417885bf131d1b3e23a87a30f3e157c23a87a30a262712328c79905961e5c23a87a30f3e2b2c0b7875905860b9c2af8a4c859711d43d1879f08120b7c2af82ca88eb1e7c565850b08ea05ec0ba87150eb204643288797028f0b240a346518f3e11d4166856b05fd0a0e1f3828288eb1e6423a87970c9f142c162879f08122b2c56882910e2a05bc0bc83f10eb21b3c15080af0f360e44564841688eb1e643d0824f0f3e2b2c29582db054605343ac82c708ea1c541f382910232292456b84130f3911d612782810a560a8c0a8814f07fe0a7c3cf84090c9e194409283f1050a11d428781fd037e110c00f8503021e09da3cec60d0f3a160c09a4af385aa10342b082ca95e32bbc13b84ff0a0e110a577c113021a007a576c40f025a05340b44aeb8ace0bfa563c513081a2b1a574c357080d2b1e16f8ac695cf144c2068ae18a4a0b9c5704ae5881a0b7c2ac82ca95c71634057815c95c315642a84adf95b2061256ec29f04420a0256dc14d098d2b660928281050a0f3c30481bf0286043c00f4ad78b1a056a141c135048a147a140c28107be0a0a0a3c14702b51576289855c957b04941f681408abb10342ae8abc86030b4c15c830095ab0b3415582fc8f3b04143ce83bb875a14141dd4ad385be0b2a565cacb0f412b4628582c513492b2e3cf84090f3a0fa45654acf82b616fc17a4acd88122b2e2b2841a959315943d045a98b520bca563c531099e155a562c4b106dd2b0e204856b156d18260358065003d170e30485c29583023400f450d8a1a144422145d388120e8c1f784168ba3)) (q (ReplayFast.packedGroup 6 0xc003808b00be2dbc46140ed8812103c076818101d207aa076c91107aa102420783cb11c6060407680e9121e0d4c44783390f7d2de615388a91226084c4854b77830a238a5bac2a71152081c4854b7389b624625b7c0e1111d2db607188e2854f0a9c100820311611eee2358426854f0a9c45887bb054e2db40d281ad03220fe41fa840907b2103c15b820f04be09ac0c181850206019407380ef012a0db432d801e8f772db420483d9081e0f2c3dd82b704d60cda3ddc2a711610cde0a18182854f083449f8337034a1eec1538b6f16e3142c1264b6f881a10243e842a7841a06941fc83f708120a9c3d447c787f20fdc153c24f054d1eee20781a516e10cde5b78b6d034a0cdc07487bb0f8e103c5b8c4090ebd1f1e2058409015e1f1a554c409081e06123ddc20d0422102420787bb03090cde5b68b6f066e0bb4045820d04221eec068889f091e06345438aa88f770bb40458a93091e259219bc409081e061410681a5035e102420780ed014a060c1ea83d90796050c088803d069a225c4b0895f066e1eea5b7c20d125925f602480c6924725f4116892295272a4c11f4b6d914e08344794b6b8922102c20483d9081e0f2c5b380890192033406b818d030a230444685ad009229f4063800d16d2238c13581a5028201e25b4c0270335250e204840f0192061447e41d583aa254c49e81d1121107565b4894303aa24125b4c1cd03b624425b3c08916cb12441218a93952606325b1c04708d2109e1218a9703751086210842709412d86044818c96bf0fc40bc88028d2f1a6434b801e899305dc17e403f805a038401f44ad89920cb41bc40ff86ae0e24256831b06d100ce1a2845900660c82048c0ff0122007a5aec03308b20d1418f47db81d203bc1b5453d82f61f6a280c5010a7a29b25adc3e908352d66082849296af00e401fc08d015500ee01d803f07712d5625884ec826b0f9c09a4511899e15542a983cf0a220ee454284610a59124e1f58492806b00d401c83b88bcf02cc05a801e80eb01d407b447f88fe179c2d04b5388020da205bc32f016e0dea4d8c5671361049e0a4812702c9299e0a48a6696a307cc10d4b4f805a02aa5a6c4b30a812ac60f9829e825704ac5584b4b855a2d0a5a4c5e90a41271e1cf841c8bab12cc10b44718232271c305403d807a1752237c47108de0f825a3c3e70bd2161429083c502692d161c8841c96870b3c5a0c1f305492cfe0f98214967b0e7420e4b3b87de106a549ca930b692ce64e5898b01ae276259bc281166b09940f247fb900a201c38a856b057217843fd8ad78f3a0e742588ad713612cce2858b318232051a575c2b915d52cbe149805702652cb616982fe965712c41b44b29855e1fb2593c093003d2c96062838096470b4c15587a3049e2b72590c513162d2c7e2b582cc95d70b445754a79852629e258ec38906f92c6e1858406859b0b3415582fe9633118c2844b17899e155258ac1bf003d26d61e883cf059a26d2589c1bd05952c460de81e6961f06ac0f347ed859a0bfa3f5c2d105fd176e2ed85a086630cc41f047e987e2106a3f2c39d08311c563f287e90fd61c541ce84c28e2b1c543f6407780ee06d2550c24f154112ae25884ab063d14c62988556961b04940a24b0b864e0de2251c4ab09452c261ef8140960f100c1b64b05864211741b64b0382d202f605e80c1003d2c060568ab387120d5c5594aff8a560acc2a14a5f8712297a57ec071027d2bee1e683dd028529d61398a7504f52be61ef81448f2f156c3cb4af78802150a57ac0af04992afe164860a8a930d5c268837886eb0dd455f854895db04b4172816495c704141dc4ae1809201ea56fc3c50a3d2b6e019802d06e12b5e200836d06d200e41904ad385ca0a02564c35908852b0e287825309f11e7e2ad879e89870fa420b435d88860d742618378957b098c1404a9f82522a7a55bc59102b10c46285854a825f04bc1884ab581760df2559c4d106f92ac6093801e955b100c1c04a9f84a2040a53dc461063d29a61ab837894cf049c08143bb87d20eea530c55b14d118360de823a8c0f06f414445ff8a4a15422fec24f050117e65368a8502260c7a2fac0b90f4517b60de828086ab00bc01983b8809f04bc02783e0862304a400f40df870a037a150c40f06a9093616482a0833f114c0cf4083881e020a0f8c18914f506d61f68a668317062c0da418f831e09320c6c18d03e107be0c681ee860b0c14188430f860a0c3a189c305062506760c4819c834706240d1419b8312066a2bcc5f90af1166e303859a878f17fc1e345e98bfe17f22e0c60d0b8117262e485f48bcf17242f645db8b92176a2bfc5e90afd15ee2f4857a878f179c1e349bf8a16051a0ddc18b03751e6e1f5879a9007102454f47f78aca1fba0a5c40f02951fce0be8ac28fe3103455947db88122ad22d5c18d0b550c86183832089f30ec427c41038766040a0d9c19103651076204841c8837102420d44198812106220bc409082d0ee61d683b8863f0c1c18f437b88160dea20fc409083d0cc6184833083ff06540ff437d88160df21bcc40b06f10dfe205837e8703102c1c04557881a155a2a7c40d0a9d154e206855282cf103c0b34165881e05922a8c40d0aa115562068554872f0fbc1cb47a385ba2bb22aec2d50ab917de1f78a60896f103c25b45eb825a) (ReplayFast.packedGroup 6 0x82104c40907b2103c1e58183030a01940a1405f88121ed2010c1a50046001c4ae8003012e001c0d681a5004606441fc83f508120f6420783cb00be2a7c01088f3030606140a1806501ce06e604a81998cba007a010c0070006089401083ab127e2324023846b031a109a042c0e70c1207d404a405f8006025c00383d707b20994143821f0382086c1eb83f704ca09c427c81a50322102432e84a90f9d014620487a880471034207875b081a103c011875d05921ee2011c40d081e0142003c3d707b2008c003825f00860a12028c2c3058a1d8a021c3d707b208ac143403d8b4e2a22011c0070006025c1fc83f5032206b40d2820104be09ac04a83d907f2040c1eb840907b2197400f81bf050d001e00382bd056e1034204856d1231001e021800700062da42cd85b503320adc04b821900a2008c01e405180aa2da42cc85b9150e2a6c20483d9081e0f2c494836503720cdc4764043800e000c5b4859f0af6166454d8027056e014404289470412246c02182211189010e204840f0086032c02f8131030623b2104c0450671021611187ad12350146003800316d2035c2d1400780062da42cd85b5056e102c2078007041201440428243019225f40c642098b46021e204840f0192061444640518006025c0cc8051093a0adc10c800703ea021a0c6c409081e063204cc409081e02640c6c0c9019a0614460408796d2167c2be8027081610242078099019203340c2897d1181001e00182b7004e2da42cf857d00a208242cc8a9b125206340038087118a08a41108b75128d08265b48599150e123c5b0405180060144076808916d2167c2be8027056e06360c68098837309bc130894912760a64125418d8812103c064818511d903b64a28209125101460018b690b3616d415b8409081e008c01e85a30192061447d403d84120632011c00316d2166c2da8199056e025c204840f03da08645b582430192036c4a1818509b223da001c0ed00060adc011803d0426081c153859915362a1c028836506a2227c49b896b0682233c0dc85ab12450d964948b7712810d4610982a70b3616d42d08575040e0634247844d09410636204840f06a10146153859b0b6a1024207818d00a20d4612180c9030a23a2028c2a70b3616d42cc8a8700a20d0454c889480a3014454c88c6854f06240cf819b033a00a4224845106cd01460288423091e06742cd85b5153225520c6c893128a24a41a0844d091e23140ce8a9500a100f6444859b0b6a00f4456405181160632011c051115a014407680030426081c4a28929091e1134011849f0335082e2ba84a080a303b4011819b0b3616d400182b7007a008c0cd859b0b6a166454d82430816102420780c901a20614460808d018e0104028818b11cd00f61218409081e03240c288a680070a9c076893f000600f4011819b0b3616d4105824301a2232411489668417085c4b3824301ba13644b0403d800624fc07682a7007a085c10a820b12cd0d06205840f0681082e10584d512c5082e44b840b081e13641058341811a113a105c449033a166c2da8351048500f600180ed007a082c45d84d5117211240ce859915360d0411188aa868311a40dd80470452228a01ec003127e03b41a0859b0b6a00f21a0c19d089a259201ec241060a00864b3822712b9000e49f80ed0816103c45880030042023c01e834106ca031c024889686cb03b449f88b100060084105824106ca0c141d5c91f043e25721b3c44d11490d964b288c9089a2dcc548819c86a3232406a8960860b0bbc4a7403d811e000c1a080230336166454d840b081e090c06888c9018e08840208b6c804303b449f88b100060a9c10b80210b32167c54d8a870bb200f418283510816103c1b282430192034406e88cb011a031c0208051067224821b2c34106c90d4602a83d507960d342708350860b257c015845300060d9c182840b0812090c064836508ce0e1425a886686cb102c20483650755119e205840f1266226c24885ab031a232c042897c889f03844be436792be0ccc182403d804200e41b3845d063e0ccc227803c8043066c010819c807b117401c8367063e00f42488599150e063404280ab06830324121403d926a0d0401e444f8892119c23f819c86830d0449980dd04850d1606480aa807b22441a28934804311442248453088a0084011802912be0d9c18f803d089e25e45ae88a0807b222c1a288dc800706242db85b314fa2a1c0cf819b033a000c0118029088a108c2248451089a2294105818d1262235c49c8367076a00f2452c8df12ed22260cd819d08a222f422488b908a622dc011802911122dbc4524b7796ee251c1168231123606e44624b77892216ac0c688c5000e08ac5bac33912352dce023833892e7011c0c547ad9512062c2358047128e08a4462475b8f4a1d6c16387ac91bf227c46f897f12e62dbe1da803296db0ce448f4b65808e06ea488c5990af32a6c0c540ed854e22a45ba80ed0af22dcc48a45798af2244425e840b081e08e411a808d00a22db40634911920624145b7822b1186022c204840f12222d925b7c9050812103c480846b15122a6c2d98243122303245bb433988d606ea076c339054e22a407688e286730a9c204840f06722ddc2bcc2b712150ce615388a916ea04c4481890516f2032424782430b6e16cc2bc8a87031a))) (q (q (ReplayFast.packedGroup 6 0x9c07a88ed0192000c27288f904860b2c5b181bd11cd02160e682ca80fb1034204856c804f229c47680cd000610243714005928225440ec88988007009c0028003038a0fd41eb83d9010a07540e4819303a60134168828505fe0bf412884df042e08740fa802d01d2007c03e8307068e0da405541d383e2080448281d3112508060ec81cd111d07c649e8909039e22520e1c34700f902264ad81db12f502160d781ad000a009c00183d707b20b44153828505fe06fc1298251067224fc04280890436253c0ed81d912c6225c26d8341047102260028027035a06bc16882a7037e0f5c1ec828504a6094419c82ff010a24fc0e082fd0322000c28c8307038a0f541e584e309be135c044834b0472039c03e4085832207dc0fa8203040a070c18383f506cd009e00288f300be000c013828f0109025e0738aa8810b00144a74027812e07c400183d707b208040cb8251004e254414481cd037e243419c8687010908061eb840907b20f2c1438193037e081c0a181090401081e1ec83d7050e06fc0c983f9081204ec54f82018d160212013c00307b20f2c0cb827d04a2092c19c8265004e050a0f8c005127d009e3438027155103f60c280e9028503b61a888ec812f00141fc83f705822d0400280870582025c07e80ec834707d458a418d8966150a07ec00507ee0f5c1ec8289050a064c0e082530952150c13385030492085a076c005081a10242b68968810b0fe41fa840907b2103c1e58183030a009c0a1810f003e07d4059809b0129009e1fc83f501d20212002c00307ae10341ec83cb056e0ac415e80050582009c142826304c22a1407e80ed10a103f6207877a81db0b2440a4097881a103c336869105921902013c2c107ae10241ec840f0796009c0c1828504be098c13081d5150a050c0198021058e0b143ba402187960f64204840f0306050c1fa80210fb60f2c542840d10dd009e20684090ada23fa010c40d0812103c0c288ed047a1b3416186ee800b0adc1b282bd000608040138097120a22b41098207128a24a422680ed004208ac116827d118a251c002893a81db009c45682071252084c4a28201120a000c1068949045608b413788c5128e236407e85aa812f0d940138003012e0734076820d0456087c116892b12b222bc463895704de084c2d588db12aa03f62d68a7d03e103b600181cd04020adc15e802108a208ac10f822d04fa24ac4a688c712ae001627785ab0b5a29f42de81a3000a063a04bc365004e080415b82bd000622a410982071226240c247809708960084115822d118624542d5820b0b61026613e8278812f0d9410080271152084c48982071206000c1068917045608b413e826f1186245448388d50b5603f42d685b10b7a15d40c7842514b5009e10082b70006083c04b820d0456087c116827d01da009c48b88c312062454137808b0b5623542d780250afa0262013c003004e07344a68959118e255c495826f0b56063446d40ed920a24ec4a480ed118a251c013826f0b5623640c6c5ad01fa29f42de81a3084a063a04bc201056e000c04b81d5039208ac10f822d04fa0864136818d06de230c48a89071206022c27785ab0b5a16bc2de857f150202c41b984e1121d0dbe0138451039a068c49588c712ae166454385aa84db241449488c5128e009c22885ab152a068a0e4c24b127a24140e4891a8497092c48081cd1239092e0e581c71211083e04b8201056e0af4001849d0432087c010420d87ae0f64143826304962522010c40d081215b4010420187f20fd41eb83d9079606440d68201041e097c136826b041a0a1c0218103150a06fc04a801f060e0d9e1b7869686cb0f541eb83d907960d944868201041e09b4106892f12d625bc459844b0bdd0d960018951039a25021a8c8e7039623c2153c3d707b20a22125c95903962492121c8f903b623c2044c24301122272121c1dd03b2254a044c1db03ba225202fc409081e060a010c9271296071c48c40078126090a001c365000e000c04b802100be08540d281af035a064410d83f707f22d0c176893f12ba24b404482ff0496036c271896084970fe41fa8a93049612341a882a686cb001c010836505f223ca1b2c00712d10d46059809480bf017c003802105da000c4ae8225043e089c1a882f911da230447388fd019a011c3dd435192962604468892716e62a5c553433987960c1613282671509017e0fa81f707ee0fe400380211686000c04b805f06720c1410e43398582017c0fb819507ae0f6420783510c760ce21a8c3510582017c0fb819507ae10341ec82c90cbe0ce21a8c0210582001c1fb83f91686017c0fb819507ae0f643298339850a0a2412981c1095e110a182c195035a06bc153c2c107ae0f642078305067218ec153433985820f5c20683d90592197c153430585820f5c1ec8653054f0a1412882530385092e206840f0d8e1b6416486d080bf0b040fa80070042069417e805f0487102c207822103ca039c4be405f8006001c0d28097043a06f40f384d504750086003805f010e00840038003012e08541218227044a259c48588c907562da45488b728487001c4ae4087860a24fa02fc05f0042001c00180970812103c10a81f5010e2aa40c18071037a0792043c40b081e238c4768b690b3616d411f80c901ae06344be80868043008400387c703e6) (ReplayFast.packedGroup 6 0xb540e44367835a0872188c2c9062108ee16882fc834708ec0d1823886cb069458842ff85aa1584590420f871e083a16cc2d905fd07a61f381370a42015423d81e8835706ac588435187de0e344c94337858e0cdc1df8a7284bf097c5094339858e0ce4191c9bb06450d0616385c686730a444d14337858e2b3a191c2c706210a9e16181190c16297423b428d94ee057213cc2db0bf909b61f382910a41097e5218415148d092e2ad85fe8487133c173823a826b06940f2411f86120ebc1f040a18136028400f410384aa047c0814123879e2c22029c12300a5018e0cb8193050d0186092813502890006030800100c508c628e83bd0a45083e2688b0a841b0494038814484170b9c28981250c0d082609682e502cd081e1e6841880eb0e9c03a42018aca2b5a0cfc3e714f106260c4819e83ff0fa41dc41f187e214f20f7c2c50621075629582b31571074e14d85c50b86165430780888393158417f41b982f62d6a03bc12500ed066652582ef148504d61e7828681fb0c1c18586e681df0fa453640ed860e0c2c1cf836881d30c1c04cc3ed02220ee204bc4050a81011e1d3804681130b242a583c502b5021e1d08050810b0fcc18383090912295a03ec5130f41017e295840680a30c1c1858b2a808f0c1c184807307e60d32021c30706162b1201ec4b3057a151201bc12d0511009e1488134800b11b424a84428007000c00287148047132c2628442800f06f41434005800a0f5c1ec8aa0800b0bb400388f31552001c4798969004e008c0de800501c603a411b802989b607a2013c02707b20f5c01181bd050e09440cb8007000a000c1ea808f044a07fc479843b01de03a402981e5006e007a011c0030596001c47982ed000e001400189690052008c0e980e9155100a60ea80370366117c2318200804f001c001802712b9001e00282ed000e00f4135802903a6083447888e3039a23b2014c2ed07b20f5c0028007007a098414381bd00060b2a003c007000a0bb41e5804300a2097c1318261150a017c47a827d11a6238c473802900fa29542cc8a9b03160114023888d0682230203ec44508a61144226897512fe00e419140518086000c1eb83d916260a1a021c2ed0812103c0c1828f11e1008e22d80370365001e00282ed07ae10241ec840f05820a2414281bd04c2008c01e8007051a060c478403d88120f6420783cb01fa0502003c40d000e008616382c30e69001e206840f0e1a0b1438940058042014400288c1114e23d4003822b01d9001e1128231045623a447e88e7092211ac5b0803d0b590016043805100420bb400288c511a2001c10388c70006102420781830132082c04288c2800f23144638003119a0a9c0ed82ca800b0bb4204840f000a25040c280e7000d00161768409081e00140738184800b0bb4001840907b2103c1e580050306050c135807c800f000c021827d04be07240f282ca800b0bb41ea83d708120f6420783cb11660cdc44c80d700060014165826b000e0794497822f16ce25b2043c05100420bb44648097041e257404382650085021e04b800300fb074c165822b03c901460438003004e0bb42068409056615b403e4027881a103c013876f05861f82013c2c7058a1d92012c49103dd0086013800300a202241658969011200841eb83d9037a0a1c130802481df0bb4554402584be098c13e88bf11c2260c48c8927004a114452a8047122102264b4802105da02240e28409081e06140c180990392074c239827d041a01cc13c84570915026600183d9079609ac1098142811302244a54051804e0084176840d0812103c0f8824b030a060c02881d50ada14ec1214051815a009c01081f1049602641768409054e1034136805081330bb4204840f03060614153800307f20fd41eb83d907960a5c15f853b0a72090c0ea8099050e065c13082510412050c077806b09d2089c04a819881330fe41fa8409032602640df821f021e04240dc424387ae0f641e5825f04d60a1c0a1822d0485082e204840f04150a9e204840f030a060c0388aa48497009c05682ed0812103c103824b0417082c0c2424b85da009c01081f1015a081c10680030426092c206840904db0acc2b6424b85da000c15f853901320724165421388b6084a0ccc40903310836204840f0419081e55484e501e507c60138021015a0bb410381f108be2aa40018409081e092c018820b0365092e55484e301e5083e20483d9081e0f2c19b41f1804e253c05682ed1552000c204840f121624fc0e682cb030601c40f8420785da083c103824a8427078c109424b87ae0f641008267050d090e07784e8840f2aa4001840907b2103c1e58243045a13a407782070401090e272845b03be03cc109c0310365083e1768aa9000607c41078aa900061024207827d0392082c165420f85da2aa400181f10812103c139820d8276060a0f8c0f303a613940f582ca804300844b8807d92960bbc4ad402185da0fd41eb840907b2103c0f88087041a01f4159853b030a060c39182a7050a06f412f82610046074c0ea80ef00660db401082c7058a1dc203ec2ed00f9083604383d707b226220f8c2ed081a10244ae81f10ad9082e038818283e32aa400181f10812103c0c180710749081e138833684030fdc2a1807c83e310241ec840f07960cdc1eb83d904c20a12013c8ff015a)) (q (ReplayFast.packedGroup 6 0xda4116803309d101ae03584cd0616100c1ad80650c1204f454f418b80c204fc0878109024a092c0318b0d079a09ac01083a100a2062c04e801f016a014e0df805285e70184179844c80cb2c34302806b00ca042400f835b013a1332226c001004201845af883a84970f3c57c410385b626a2030c26b0496000439d826b04960004426853d02320084000826b00c2141408141ab858206aa010c26b049600821fcc0ad07f1108e1718714878b0af438a41d596ba2c420d5c5590aa10186211881680432104000c00100c209ac125853d0002075414880210eaa0f1428586330c6a07bc4df824d0c1e074c08b80ad0b86091c14e81ed037a08dc143850f0046121c0d543f9897a12a20cec44d03390086228802083ab14f400081d50d9e1d5456883c588a21cc20eac45107f104de1dc8a7b15090006135824b000204dc39187ca800309ac000828f074a0ad4509400183aa0a3c000847d00020f8c24683c505e11236135824b07f10f162e383c50b9d07561358559051e285a09bc26b049604dc38e81370a7a09ac147875515a21cc417183a4826f0ce429e87d1000214f414885bf02320f8c327805d106604dc2c18a7703aa056a081c4b115fd0006000824b04d501d60848102800300041798074846707cc119400184d6000403a848d00d6019403882b314260a3c32b86590ade2962246c075024a00042818b0c83cb065c0c9828a800301d41798075091a0a3c3df8071026203240de81e5000101860388afd037a2cd4030448d84d62b9c40e8ad110c1092e2b289c480eb01d413584f906861234159824b0e8a0b1c26c448d86861cb42a1879f0e8a2b444df848d03a6045c0de8247050e0f3c401873e89f301d42b0854a85c7093c27c424b85c6092a2b0c26b05661594511424b8fe20f3c125454b85220f9c03a826b0686150c2a585bf08e2208408283d91036153e27d846a8a9709ac3cf80748a870b0c163879f104101d603a826b05662b940ea84d985b628620eac2c1058e093c26c880c80eb075413585430e622b9c3aa850b15a2093414780ad00ea1c722a1c119052214f41fb8341106514f6573826a8003266c00089fe8a6314142a141d584d61d0c42e8119052216fc40e81d50ab20d04430448d851e0a4438c426b8136213c04d826b0cca1cf21e0c5fb0a350cee1e0833a85e701cc526426b8136214c179826b0abe271a135c09b10ae142c04d885305e60e5c41e8119137e0914135881885e7026c421426b88a21eda0f4c6110bd2146a0c5c3a101f1048e18e836a823b13fc561411b83da08da04dc09b091a07a4332811b07e21814106810508a20b1c380882d03de185c2e882f30a1620b412681ef019a183c2c581548237026c228848d0a8e0bb42b6809b058e06f450081e9024a07145118831137e046c08e81d30316091c2d282871506048c0c7826f09de28920f2cafd00e209ac0f244cb8b5207ba0f4c1e90522026c26584510e65132e0f484cb0522026c24682c70a1609340f780ad0c1e170c14e81ed037a08dc29886c5015e13443a54531852210943a744cb83d20a443a941e983d20bb424685470136285c2b683f10fca2b44228882483d3026c228848d013606f40f4832395a21cca0f4c50b02320c8c2fd858303d1040e0a781028137132c503809b09970a3c148871f0cca1f3204dc48d15a21234265853d058e2854298848d07e2181408482c7142a2c3411e82db0cfa19ec3ef86ed0c120ea4059809b01e9132e2468ad10a7a123426583e707b2193c19184fb0b062a74082846b0f99132e38f87330996093c26c872a8a7b14f414787ce8a7b12342a382ed0a7715b450b44cb8c9e132a298c2db0f551336582836a891b1334148848d0a621d5a291c0d506791336266848d0a4614c633288848a4716fc3ab448d8a26123429d44cd899a0a441478523106a11443e945238a621ccc228871e899b14ec2668835049e0b6c291453b910e14ec14782910f9e082c3a9453b910e2b1c41882c30b7e0bc43a985cb0b820b9c2ce8539848e0a6a298c5f104161eaa291c4d9101d1486202844e88ef11dc178451d800e1c6a281c3cf154113e616d84d985622ac226ac035015513362af8a1689970b6c39944a5852211c2103c387040e29a218dc31b01dd126e22184a506b207f424d444f899e113a225c513089513161df8ade88ef11dc2e343c5878a2d22260ca0f1342073c4fe44778b9e0efc23b42f5851e08f417a44a985b61832194c51506511286391888285bf144c16f8530893f04940a1449d8a0613f4221448f8a261236173844a88ff29bc20344778bd22b7a235c3e915090e361f78327071a0d32234c1af042d119e18485ba88c715945a64451837a09e2227c51305ce155a1ecc29107ce142c16383d88897157c58b44498abe13341c88b4514e2105a121c1bd0485111623d8364872713042af854e816f0e4c05b442b8abe174a213c48909d110961d48570808b06f409a4001800201142bc8576884726fc42a43f987f2205c163883287f30b0c164885487ef0a442df43f58e36016c36143e180b226821ecc51f0bf629dc30543d7885610b429b43d587d22a1453d81fe879706440ca8214877b0f3c1e882868507046428582828757012403c4395885610e4284432b86560d4a1c7c39509a22ad21b7c1f304690b56061801e8393) (ReplayFast.packedGroup 6 0x114419c8764828b075417280cb03fa05140cf871515a211d436d41fd85221c542b48175060505160a287150ad205d450b41458f3a07542b284750a7a142c3ea8145070a1f643eb81b7818a2aca0a2c7d5028a11ec3eb839d16a9051602c826d0c02180c45a81b70289067e0ab8569033d07560ea81fd06861afc065872706a3159413243438aca07540fe871501920e940de834302fe0b941a884510e410d4616281ef0c1e0a042e1853886872d6c39341fd83aa15a43f986bf03fa067c38541fd82ae15a40ea80c903fa0e7439241fd883a130c2bd41f18aca161a0eac1f1074a0d0c0fe850b08a20fc42b28587082e1f5c12680af03a907ce27e81f286871f8c1f885650b0e1d9a13bc2e504ed07f61f885650b0e0d0c36f419f86a20c02044c80b033e1c54044872b0786203c28581fd0fbe2cc43b6817507f215ac20d43f990160fa440341fd833e07f438a419f8786203c044872b0522067c3b6834182320d020cfc3f90fbe114440583f90fbe26b40b986e501121cac165819f100d0fe6044872b05220f0c568880e8787123c40541fd8cd619a40fe433785fe08e6174812d0a421132044c80b011205e42cd40898ffa167c2d180890fea17dc11c855f101d08e63b686e50e2a0b1c2858239049a0a341e187de8113168c3b686e50b3e1c541f8839d082e157c407850b011211f41658239049a160a11cc0ad015e2acc4004089901e1b9404482cb041e0a3c19b4089901e0b1c372823901121f7c1e1846107f20a321e1c5cb0af9022628583e3137e022412683c30bba03442914239901e0b1c22882388b470fc40b787e48b3f05ec2cdc3f10fca1ff22c6c9c10bf907f616782ed049e0aac14f82810ff607f40fd81bf03822bc22c1c4510fbd08e611c87de8afb0bd422882ca8af705fc17687fa83cf064c0c881e6898b0b4418142a983fa0aa222ec08d14a5054e00d801d02a60df220fc43509150d4617687fb02ea117219ec179083d09965ad858d098507561c887f882670ccc03d4027804e21ba000c1790001009e01387490e4621d2013c26510e6032c01386fc819705cc05c402786a213143a48291004e0bdc11e81d50f89009e43a84c50e9215ec14885cb0b9a173c2f1858b0b0a2d1c0aa8027026611ec06580d90786015402c833c86a321d41a886fd0fee21ca1a8c873098a1d2414888750af60bc42e78585026601643ce885a867b216c1bb835110d1051619e8144898b131443942a1817a0a82262c7e310e9067e148823d00ae0bdc2e785e90b0a067c0998485098905ae0b580b884cb15f43c441d590ea0b040de828104ca0754282886e84cb2cdc1dd886e83ab21bc1dd80ef04ca07522bec3f7104e0b8c3ff4027804e15ee43781050775118616384608af3183c2c78a65131d15de0bd83028313176c0c440b98172082211cc089138507ce2938ac281c707cc5a880e304710f5608983d48ac30adc17e43d5821a02f209fc3f102220f5409f455780da050a2a8c36316ad09de09082768a9f065c0c982808a970c541b4451785d603142ab8401080a0e041ee816888bb1dac15c85050ad20eec26180ef0a8a044c22e83610ba60c7a281c10508d510364e780cb133101f6206807c8947064c0ca823686230164153420d87e205e410641e98a1607a4188448187c60e142ef85851596145c0a243938a4a12042a085e109fa128c1c943d387a61bcc2a582cd0a05152e1e986f30ad61bfa2a1c56b1675140e37485030e060f4c37986ff0a8605d40bd86c916661b0a2a1c6e107a61bcc11dc2b70475140e37f83d30de6158c37082b705b1112e2b58b3c85c3053417043d38dfe112c1e986c90e020fdc36183f10a062b32225c6e90e020f4c364856515ca1c0c22587e906721b0a225c3d30a061b22170c2e114c509ae1c3826a87a7112c09686210c3e0b9413bc16f07e20f4c13b444b8d860a442a186e915a21c0c174844a8a870b8c37043d3805e05921dac1a503da08621d9c3d307660fec0b4836906da00e405e4201873a12c42b285410a8a080420083b48a7b0a44568450385da15940ab817f07e2161c37d413786aa04da1eac35507a913e60d784b90432027c053801e88b304b4226c165155605a21fac3f5089a017402b86f887eb0fd43a0432188b20c8220fc3f1083d13be50c82991409084e25a8370840b081410944d993f228240e389fe8027033c4e7400d8026003403c418f89de063a256c40502d1102e1f78416868705e43f4414587ca2aea0a0c2cf081502460b98342805f05140a08049005e0242254caef08d50cf61df83c3067912361f68650890b04142a744818a4a156c29f447f8046139a205c2ad05f90b5626882d484ef04840b7816684e709cc13b42af855e102a044c9bb14ee0222230c9bb0a99113636a80590f79102e29589b0812b07ec04a43b588c20da21c4c48507110e2e1e8828a87131204221437d875e2c6a18ec4b506d909ce58c827285e7019c24f42d581760e2c135c35706f9092e1b8836d076a2bda107c23d0595062e1cc84e8827b12241a540ff86ae2c72010c3ad08160d5c1c484ad004102fe2058ae880d70c741dc406586ae083a030cb5910c500ce05f82d4804303fc23f400184d6018401082f306662d7c000818b0d161a240928723074212c40358065013a0f3c09e860904a22a7c14382850806)))) (q (q (q (ReplayFast.packedGroup 6 0xae0c4802a854f10b420f42978b021502141c20d046909a6184830b06f2004212ac2551545090e0ca820c842b0834273421389d611b4276420d89a2004401141c988de122a01cc039064106e612781bf050106ce09682e5160506a60d480d501ba262a0d4c99901a627620d1c5071509061e4db89a7053226ba0adc4ef1421054e0c98195046904f611e8a32822b06a410a8217097202aa081c3b1075a142207ec2b10e29039e07383aa804f009c42240ef8a1e17ca015c453005503b60728550818f03f400840b98946068a048c515020500ae015831280fb283c50b81cb1401017e0df80a0803b0704144401b879e0e2a00ac4d302420bac062851702d20f6c556401180be006c0088015003a01f434786ad0c720f9c18381ff01de041413784fb04d212941ec82c10d7a163416f407d82ae026c345401d80361ad402f801b0022000417a869c8023005400d801d0556004421f842f049e03a4284827508a20b8c0d9401d80be005400d8091017218d400e8307136a0ee40828a6d09f61ae403e828281732bcc00a401d8022007408a843f04e501f603e863481232c7c00a407d8526114432e401b802a006c03cc14500a314ac15a84628087107420b83f102fd006e03e80158086005433c85650cf900560218679002a017c00d805f0086005433c8157012205fc1f885870ce1006e0ab800104ca19da00ac0430cf2010c00a80510ced005603c805f02ae010c0ad801b002a031c05c81b90ced02e63378619015e004400a862700f60c0a048c05f02ae010c0ad801b002a031c30c80af13c9017e021805f0cf2024404386768123017c021867c80bf02442fa8091135a017c05c8b23030d017e048814d060e017c16e87a30d5a07fc077826f04d22b7205cc091017215cc03e80b98122010c33c804307e205bc566867c815329b413883b88123010c31f82e30c7901e61f7830700220c2400a8543027a0e8c1a6817d02f601e202fc40906160ebc02f407d85c6199a039c07314d501460be8b5a808f0b4c17e404380a2011c008801b00fa1a6c02180a9096a1ad42b382bb0a8a1414355404380861ad203ec0510d6a011c02880b900a2011c03e86350aba2ccc35c4085856e072203ec051008e01f41688177010901f6028804700fa05b416b80858ac2199a03ec0510c46011c0ad864b015e0bfc5b886b880a3011c2b5805102f6112c02381b90d31014602387f305ea18ac0428011002a01ec17a8051008e15ac32186930c3a05d41f04051808e01440be82f505fe18ac599869e80a3011c2b584c4808f0144106804700fa10ac03e85130c6a02441f586aa81230a4418085bf0c9502161838011061200541f7813d07460daa03ec30700220c2400a808507de04f41d1807d06d5021635c853d0c6901f61d3830706120fbc3ce834d0c72015429e82a701221932023c3af06120fcc03e8085008e03b4568828f0cba0bd432d40ed8d721e7435e4087860e14140774051841a021c1218319076a01442b280ed0c722d7c34e40ed887e0a5c21d85650a6e0ea4204830702620d0c10980ed02a60afc26f81731436287c19a8a1c80a30ed41d4833d06fa01441a1c3430d3d0ed620482970abe0df43fb852502a50df61d484c3067a18e414887ef0b7e191a18cc48f0022006c17a80ab06321a7c16281ef15a2183c14785c30cb6198c1da829c86330c640a243438a7a18aa18cc2f509661a7217ac30700220c2c00d83188487021c183830b0cc20d0c34940878d2a1a6c12180870d69084e1d080a50425090e0ad820d0c46090c1be815b0c4610dc222864b0586057417a85970cba185c0f7820b0d71111622286b90fce1ad2222c437070a0c940f7861306ef17941bb4437870a0f8c05680af0c9604841be82e502d2101422786b9058a07bc26582f50c22034432e86670bbe1114565437d8b96173c4dd85df03de1e6435c820b0cb9090e31a8059054e192c1be85cb0b9e10dc4dd85df015a07bc3cc86b9048619721bec63505220bc4162837c886f0e1419285cb0bc60dda1e1c3af06120fb403e437d84721ae21b5c07906990836106868a86a70e6425a854a841b0d4c106868b06d6032c320837d0cfe1e74347437d800218a432a8011086e10bc00a833308fa0174245807f1392156c347436b8d161a44065850b0c8200045988628841b0dac30d837d0c520834345437d86d6186c1e1837c87f30ea40b985708787032c345437d8c8204644df868b091e1a421b5c68b01920d4e18380110616006c3418319873a0da418c836a827b0c1c18483ef074604f218cc4b5015102e605c864a860701644c8415b860619140ad86a70d461e5c35243038d4a055c0ad86a70d461024292815302b61a9c53086a282b71a8c0ad85fb06a618b41818685060e0a4428583e70a3e13ec07786a082b71a9418186851376056c322831903de19ca18cc52b0631056e53b83530c5a0c0c3428119058e056a04dc183013501461ce805086a71a8439186a486870e7425a83688633103c0a6837c84e70aac127827286072bac35240b982e202e2180c40f025a047a136c4af0a31067e0668984828b02240a2819e83fb0d4c1a7831908cd067e3cf819f0aca20241f48417073a009a0eac56902ea0c020a2c08903aa0514148819e828b05140cfc7150ad20ae43f54145828a07541768ad1074a) (ReplayFast.packedGroup 6 0x13ec28384ff03fe0c340a788350586008c24f805506aa11dc14787d300ee218c53d83e302fa05742c885e90bbe02241b2847b0676146a0bec0ad015e03fc43f4173896a0aa20a7c02701d20fa4092848d0222141c27f849f06aa093c16d81b9012205f42a7856e804f0bb415a8027029e09940038291022f04dc29e8776800f142c399871115a20b144df857903a6093414781170b86091c056871f053a001c2f681bd03da079a0a7c027056a0fa420483ad029e14f433e867b025a0b940a282970f560edc40f8329104a04343cd835309fe2b220a7c6370e6618e4568828f0e3e0224030c2e5052d009e15a80970eae20d401383f70f29009e04b81730e121d5c14882ed05ca053c17b85cf00c2009a0a7c6bd0d7608f404482970fa5018638482910b0a053c030847b0fa60d940a24261892609bc3cd406187d20edc0308b2e84630b1c28589a483cf143c11b84db03cd0476097809114de04740d9ca6f0046126a0bcc533023905361918756826f0f9c1ec82c709f6140c23840cb84520aa2051c3db0a1e0d72010c021080a0534051817e812f10ac1f480cb012e044409b849e812f157c17682650abe11240088097099e0bac0a9414f8bd22d1c2428230812f0bac267851107aa025a091c26104c611aa086c507063502fe0bc842480d7044c03540b787d214141dd85f9022604342188501080a06ca051c39f075a0d5c05f80b7029e028c091856e85d3068c221409d806a00ec10c407382220fb4092809d028601cc09b42cd885e10fc16642df895e0b7a16ec30906160b720bec24f04f20b6c0c9817c85c3070413641e783ce08341168b0e85bf06bc10c42cf8536170c2e682f0805f0fc4090816f05ca2bb4104854f018a004401742b389a20aca0c6c40503190b36106830b164a0042164c12105770b94142828904a206fc15042b3870e29a2155c09f014e04ac581416585ca1162065c55f0b0d02ce0878556806f144c1748036812f15542a983df095901b61ce831c80a301b42478097019601b401c816502fe02cc3a78acd079e0f4415580510e4d059604b80cb00da0ea4059862f0c621d3c2b28417079e0f440b282ab8ea21c3c163872f15a2074c14782470a3902ce0658291012e00e415580b3056620ba059c0cb012e00e414882ab05760d0405942bb86821dca14bc1bd06ca17b4241848704a6110c0fb8282812f01b414b82bb0c6218bc2b280970e4d0aee036829705760b840a242bb80da0a5c2b282c90d621abc15d42c9819601b414b85650a7a19d433b82bb812e051214bc06d052e0ad6171814485670b8c40442a989d2105427342978e9e032c416853d1109059629581f3049e0acc0488296812f12cc172812d081207cc15e8463012e17841fe8165056a14a2065c03900da123c42880cb05510ad623f8213082211ba065c0cb07a600e4427879d0aca142c38a84b300f220e41ce81b709d6211c25e8325070a0dd2154c03910a200e439c877b1666108c40a406d855e0ad403680390e9a1d6415442b580da00e411c406d8072060c15d806d109a20ac05982c90e9e0ad43a842c98672220a036c84d059201b438742c987ee1d3215dc2af099e0b7c573878d0e9e0fdc41642af80722132135c26b00f10aae2df806c855320ac29e888284e7029c10c41818a1e0a120beca6f0552110a0b8c2ad0fd9011e15b8046807300e403c41678ad61faa023c171008d00e60b3856b00720e744da841682ef10042018b4a8073059c0bb803902ce112c0ba87730e5e04642b585f710360e7420b83d1079e0bfc168882f0512142c0de82450f4d059e01c882b02ce0abc03a82ab0d561aa41678125049e26f40dc827282cf00e44158ad5007220ac591803910561d340c083a1059a0bec17c8451137a17f416a87cb0446088443b829314860aec522403982ce00e40bbc3f102f61f9201cc1670896059c0ba817d07a605dc2b585f7073a0bb417e82010ff612d401c84eb06ae12f416487810f160e1452842c98592153430a8595157e1d3a0bbc16702fa0f4c17f839d0ad6105c2fb83cd10be0bf452883850a9221ea0b3c2ff1106059c1808303155e05b40bb878d07a62dc405680af156621da0b3c1670607159c440416786020bfc4418b2d02cd0c0615b8804807313b41b4803906d90bf617682b70ff5059e3a68b330f19049e09380bd02cd0546038804480db1e4429e877a80cf17b4022825100da019c15040b385c61da204ec09505b601d41278ad8812b02741ad81510166025217ac0a706cd09ce14281fb0a1e007c087827285bb0e0400842d38732109a160c443097211a215dc37313d90ad616d82c705662862051c09d01450a561b1821c80f301e443541d58ad60b442bb407980f221b20c4c0af02320f9402c8325156e12041e3407983121e1415a883f0ad201e43a3829510de04644df8b291045062614a886f03aa062203cc29500f221ba0c4c189107d0a562ae85250ab620fc15d82950f090aee43582b5856a123c43742b586720b020c4c18907a60aec15a8746857705e415d42b583120f4c19c80cb0f09062615a8785028a1e740c4805110b21d1c1888822856b0ad43a3853d08ea208a160c747031321b403cc2bb02f20f4c15a878507e201e40c4882285770fc4566886c856b1f8c43641898aca105c1c8850b15ea2192054ca8d0151)) (q (ReplayFast.packedGroup 6 0x8639e8261107a01641ce85710d1a008405b40cf800e15ac2b280cf108502ce42b850b0e7a03f405940cf800e157c2b5856510ae15942b5855f000e033a06cc111093d033e067850b16be1dfc37b80d381a603f440c40d395ea0934580884a819f215c39e839d00a215c40bf80cf01a60fa41ce82610ef20edc3ae82bf096a02940d280f30432088409a40cf8e7a01441ce857102fe098406980ce818f0e7406384d704d1034e16a809500220b6c1f4806b021a153c127811c819f2ccc08c850b057e204412280450f4902de0d08385109502ce3bf8b3110310276199848a8137027404d80b2813b02744e640b393d6033c51c409d93aa03544eb409b81b603344f74009801226ac4ea80d91471021e02989ab010e28e202ec05d1411021e06989ea8013002406e80d713ad01e614580738a1e0832029c053137203544c6405d80ba276a038c12f050d00264c380db0011019e06e8a1c80bb03444cd405b86660c7a029c0dd01a227ba01bc04d03c200b407581c2805f00b41d540238d821cdc02d8716803b145400e40158ad6161a005c00b0da60174378400b80b2015c3d74007800e144c01785250016008c08c82910356171a003c0070016008c08c80150522171c163880c805f008c003800b02620bb40ab809a804700bc5738007001604c4176802303060a4400a802f158e0afc509402f805e008c00a800b05da1dbc1d2853d08a21d92017c007001604c4176802303060a4429d402385da001c005813104720bb4003800b02621d6400a800b000e203429e87dc802b005415e8007001604c4176802303060a445094023802a002c098800705da12cc0b28405057a14c40284015801604c400382ed05c6005411c883107ee1e4a00ac0070016005429e8886802b001c17188308017001c01780150046002c0388125036a2012017c023002a0544005c0150046002c00382ed030a19940178037000e201201bc1f3057a06941b28a2309ca120c26d84870baa09a40ca8248805f001c4404015802a00bc0118007006e1c8c029828f0f95014e00a8231005d00de1638547000e0bb43e7856d051e2b4452482db106100be003800b00a61dd400a82c503de183c2e1829d03da00dc3c3876b0f2612ec017405388a200de003800b0f1a001c005875f051e192c324801500460bb4332818515a201cc3ba4015806e2b9c00a80378046001c01b88870be2082c17388310f9e1674161828f048e0b3a01bc00b000e1e4a00ac0070942008a005c00b00460b94090800700a6153c03c828f010e181c03383cf0cce02cc00a8036810f0b942a780070cba0b2c17187a903de0b1430785c305360a743e0824703da12d414081bf054206b413940798a8e001c03c80870dba019e172854f01d2019a043c0070a8e01e40b582e505da021c1d282bd14820b14375813d0f51021e003854700f20b940b582ed0ada292416286eb02721ea203cc16b05da11d422882e30ada1b8c1078a3480a704241288a66806f0bcc150401585ca048408781090592021c05e82a107b604ec029400b8046048405b84c705d6144c0f2859d006e094c0e0844f001601e41e9400b841600dc0e082eb0242144c0f2801500220aec087800b0b3a094c1288007089e101403c852d02d208840568011100a1f2c43b809d05be08f406f803f14d6217208bc4b5031502de0118007101a1adc35c816b0e0e019c3e8828f047a221c15e8a3280cf0b94090806680f314bc1e183ed02220ba2011c00700461ca2017c1a5057a085a011c2e30046001c39881ef058a2b44307828f0b861c7414e81a503da1d4c15e85d48047008c57380070ea9008e3a98007816e0fc4011800703e201e2011c00705da00bc011800100a1008e011802f0a16001c1e98117051e1f34228882d15ea093443c80ad09a209aa08bc00700462b4415a882c805f001c017878e820705cc3f2402f805e02de00380508047123c4428007800e1c8c011408782420b94093407787d207c2011c007010e0fa417685650ba6161c05b8350800f008c332802316b615c403b80070752157c36286ed0a7a1c22074c309059902fe22b8102813b10c427c40978ab20e4a03bc0230cca008c003857100ee0a441d486c480ef008c4d6800700462d6c2b883a90abe1b2c36281370e11015659c840d01a2067a003c0230ae20fa43f283a3027e015401180c907d21f945ad857109c60e8c0548145004e0ac42af80770522001c3ab407780aa008c06483e90fca2d6c2b884e3074602a40a280270562157c0a68117106a16fc3ca4055804603241f487e516b615c427183a30152051401383910022137409683e905ca08240a981270296030404e84a904422af2013c3e9043a085c04784d48047009c07480bf02de0154285848d09f6141c27f80770c4a1b2c163814f0dda11dc1268579051e02b42e186d700460a740de811a80ef009c08881ff091a141c27d80550a160fa404b82c7029e0574147849f06aa05f403b831f01120d9423d81b9028e0efc0f441b98a16207c0dc83e3051a0f020dcc0ad015e2acc414417d8a161eac57a824d0f9202b455987c282bb025c1188054814714540514097804e123427d80550a1605bc0a7877715a207bc14786110ec202242f4807706ca1e0c23d83e30a350156013816f017e03a404b83e90d761c243ca848d0222) (ReplayFast.packedGroup 6 0x5842048537034a13d419f8079055101b651980dd01c1010e0b7839d008614cc5a98535025e0c5c10682a88087011400082a5054604ec0bd804280cb2b6c073404384ae010a02fc06502de0e7400d805f030a06440368359151e00040508229017a045c08d8ac3025d019600d805f02ce01b41fd816f073a0dc40b0800108122a2c1f481c90196028202fc16f000205b2021c39d07de04bc0fe400b8192001c005403382ea112a00dc05f0192006c0328001001a05bc02180e3015601bc1ab806d014e0e7406383ad02de297c23283f108120acc55984d107ba00cc081810b0392078c57d4043873a0324021406f8ad613440bf820680bf00ec037805f019d01be01d805f0166027c057805f0192123c01d80a300420e5c5b8817f000e1a3440c82db00ea01bc13c8135037e07ec00f40a3800e20f204fc09f00be00ec059409f800e02bc01d809f03aa123c42b8b710286206204fc03b0666032402f8007013d02462b580d28047048c048400b8016008a027c34f069614341ed804e8113012404440138342004c4e580db13b1004e06a8012812706a450589df01a22672023c18902d9006e268801b01fe0e4405b81aa8037065400d8225029d006e0068093018a088411280bb018613440ca8047017e05fc1c8816b0146037c0a682530036106206fc32d08f2137c5a240bf872205ac05181a6808f0e440008409032a13ac274816d0aca06341f88125008e02fc06f41a7824a0a2205fc457017e069c0518588808f049422e804714d1037e23580de831b00340bf800102da14341c8800d0ae2081c5ab838d031a0fd44cb8999038e26520c6c0070f65024e1c884d10126063411082250186065405181850112048c128828a831b117c0c641ab86fe0f3420b41a788ae07220d2c4f70a6d01fe199807e80f308bc03c41a19416274c06689de833f001c40b418d88b613a208dc27104ce299a03bc19102360c145334035806a01da063c0c700ed02ae0558076823f047c03b413f827e01da0a2c14500ed04f609e807680c3018403b4045808a01da0c5c18d00ed045e08b8076804f009c03b4103820601da0a8c15100ed01b60368076829f053c03b4115822a01da0a6c14d00ed04860908076817302e403b403d807a01da0c4c1a700ed06160d680768303080c03b40a7814e01da0bec1f700ed05ee0fc807682ef07d403b4173834a01da0b8c4a700ed05be25a807682db087403b416b895e01da0b3c1af00ed057625d8076814b029403b4011802201da0a1c2e300ed0046008814280670044019413f802204fa09ec011027901c60088070814700440514153802206ca0a8c0110555018e0088062829f004414b40ef802203ba0a6c01104d9052e0088580828f004424e412b802204aa04bc011012d050600884a8825f00441c44123802204ba002c0110009047600885288237004457741018022110a00fc011003d03ce259807681d30f2c03b40e3842e01da044c011032a2c9a008c01101e600360068076802300441c880888143086c03b408989a209a2042c0fd143901de044800715d61c5202fc00102cd015e0038840808f0f6c144400d801a2bac02b80fd008e021402f8793110e20c416884c916661d4a02fc2d10a9e00341568171028205dc558838f04b2096c0088077041a135c0508b5100be08ca03bcab104b60dbc17080e280af1fcc006403b80ee048a006caeb001900d601d80350439003607e87eb0ad6003435a86b300ad031e545836904221332034c0690655015e168829680730474080811a801b08ec006803902f605d43b0871f0002051c3e98b3305c61eaa01cc7cf001b03f40b3814b047605b416b80ab01d21c143a98057052604b400e813704da050c01c89b3010200340178b4f018e05a20a5c08505c61c1444387931062142c57a824d10fa02b45598870828f158c16c40ab8032003c0c88195079602ac25a8216818f100c1a940b5818e02d44ca81dd13f505161b08294816b031c0e881cf133d028605a85e7014206c459f4143843a086c0d78248827f03f4160413d84da03f40d781ad041a110c05c81f70506086c0df8ac0827703f412a413981fa288a08fc0fd05e9020e207811f017a0a840b483ff01050186074854f00c104de1298180812f03f404b40e18002097a017c0e1005d04d607e89bc824f03f42f0412380020802090c00108c5047607e827a823703f413a40e9888203a2031c0630575043e1d783b281730b7405c40df81be29d205ec0c5002202f207ec00701f901be1f9806e81fb037c15c83c481bf000406f82b7011103ce003868a81d7001c3be40df800e214a04fc83d0dee027c39e406f824a043c037814281a7130c01c4021800e215a000c001056e0512000c001057a001c38a4001800e210c000802107e2161a067c007109502ce003877e813f212c0c4877e804300041ce84c300a10006003856b0aca0004059809f07f2008442140b38002014204fc5650ad600042af80b2800315ac2b280010d1a1a3c13b40018ad6157c2b288570a161dfc00086f7013e157c2b5856501a6215a010c12307d200841aa826100f6013456940c7933228340eb89f68043008405bc007013f15ac2b288428043031c06785650ad6001c010404586b6027c03640218b461cf402883f907d2098437b883d076e1edc0108045057d))) (q (q (ReplayFast.packedGroup 6 0x60407080cf011208140ca81290076000c00d846f002e004200dc03b0036008401b84730062064c0c08205043e05dc04a8010806f00ec00d8039006e013a01cc4730326094c128827d02790086028805e801b050c006401b80be00ec239801b008211540c980df0202008412980368043280c0e689f4803700ec110801b0042033a00dc221003602a4034401b832605f4111821f011e088401680b9024600ec23981930072115c00d80ef050901a604980f6807700ec02f405180a6010e0ec8042806f0144115822d00be01a4021804d007601bc0ec808b092216ac02985ad0b5e16c42de857f0b9200dc03c80c500c900de0378037010a0dcc06a84bf016210a4540403b8086076c01d405180ee014400640c5819a138407a40a7814e0312050c357018d00360068009014103661f680d881f3029401340c7818e0dea064c0c9026502fe06480be804f03e401340f581ea009a07bc0f7004d03a60748026814b029401340f18742009a072c0e5004d03ae1d48026817702ec013400b887a002a03ac15d00e900162788004804b03cc012408d862a0232074c39b0119039e244808c81c70d2404640e1868e023205ac3eb0119028600380a0802300a4008406185ca0182054c4c109ca02d2053c3a30119005621a84fd002901c600380a90012029a00bc50f0062005c12e807081bb03cc0b9848301ba051a06fc171008103760be804081a7035c03240cf81ea004c013405581e2015401340cb8212181412883bc818f0c9c04640c588160232006c00d033d030e00680ea818300340c140bf801a05fa05ec00d108902de00688408167003434040ab801a2122054c00d10a5029e00688428147003439d40a1801a204a04fc00d0ad9026e006877a804f00340134095824604da001c00d000502460068164811b001c006808d001220da046c00d000e20ea019c00d0066002400680070f61015e0068056808b06440ca8044805303f4014402181fa0082005c0fd0015005607e8014810f03f4074403581fa00d2008c0fd0021020e07e84d8810303f40a2405d81fa0172033c0fd00cd01ee07e818a80f303f4050407781fa056a03ac0fd049501ce07e8a1a80df03f4510406d81fa27e2035c0fd13e501a607e8a1080cb03f44e8406381fa27fa02fc0fd1411014e07e899a80a303f414f404f81fa2812026c0fd13b5011e07e8a46808b12c4020404381fa284a013c007004d010607e80e28037115c00d403b81fa287a012c0fd0049007e016808d003d001622b80048067001c3da40298322065407140278dee1bd41e980fd07d214141dd8a6d0226009a000c0010ae1009e3ce84ab004b15942a2401f8092007a011c32f01860dea010c4e102d9002e219800a802b14fc00a8544801710e4005401b832e13cc08040158a4e052a005c14b023a1502000c3e9001200041d484e3074602a401340098042006c003800b001200ec37b801500661b2c59989b50dd90086005813100a21fcc01d80070016006c011868d07d22ccc40c8095021a093c0bc806b0041008e3f9800b026200ec02883f901650086011815280370024247803b0e121fcc010400b8036001c005401b873a0242005c0090076002c5af86f6801700ec39e400980120e742b880428013006c01985a3004a00a40648001073a0024043807b0082013400581c5008a026c0c0816f009e014c4f489e7008e27c2029c0d5149e28a4516819d0b32168454d857508422d92027c041009a05bc0008a27147628ac023c19d0b32168454d8575084206ea005c0c9001501160b780250012006c01985a301920e7400080e302e6002e040800b00a626aa014c16f023d009600d816f023e17dc004802509b60b9425b80b8804b006c0b7811f008a032400080ab025600241ce82a9004a2c1c050822702d100960b782a90036168c012811f008a032400080ab02560fbc004839d081217ac17283ff0292013c041831700e50096022816f00120fbc00d80c9073a000424480690156011c00f82e5096d002600d80c9073a00040b0816302de011401280ab008e00241f7848900d20b4c00f822f04520454141825d00f1002600d80c9000205bc01280ab02c6057c0b0839d021e002420984eb045205cc07140098036168c064800102de011c5708587001208bc0144009803603040db85a3019200040b7804715c20e7420484e90012120c1984047814e011a004c16f073a13a424380c9000202ac00480e302fa03ba004c1df046a06040044025803605bc0af80c9073a000420480ab004a105c2fb84eb042613b41e4849704520a9c09f40258192006c00080ab073a05bc02f80a7008a058c0af81610812104c01280c1017a043c021810d028201dc0e484ff01c6090c15440438036168c02840258826032400d800101560e742d1816f00ca017c053816302be0584012801b073a10240878063080e0f6c1af834c804b032400d815f02c60004055805f02a205bc1ce84010a962d4c01d80c90036057c0b1848f0066168c03280010156010c1eb83fd02c2102407d806f0872126424a8395022e0cfc141827f004a26cc4d589b7030e0bbc40a4025800201b403a8a31146e28bc51e8a3f031e0a6453f802480eb03740ec81990f6501b6000806c80df05bc1ce8b530076032400d815f02c6123c2d18065000202ac02183d707fa) (ReplayFast.packedGroup 4 0x4e00880610185004600382af0262055c0608011002601ac05b8071014a03c403a40138262055c0608003000e017c008823f0b6e29f40198107033605cc03640118262055c060805f000e00441578119002e021400980d501b601240ac80650b1e00b401f858b0192055405a808d15c5005e09881570182000c0198007016e05cc001806d010200ac03940118262055c0608119000e014c02f801700220164068805d00ce035c0ac80ed0b1e162c0aa82af020a02d41dc4017800e04c40ab80c1002e009c05280b6802f04c40ab80c10232001c00180170066017c11f85b70b4e0e0c00d80e5009a06f44b980628037015405680bb02b202ac2c9832506ed005e00380b701d203e2009c0570262055c06081a90706004c01680030066001c00b80ab070a02bc07389d913c205bc12082af13c616dc04684470bae0c3c4ee401781420d5c01180c88023017c06980528007017c0218053038a000c00d803b0272137c26d8079002200bc11b40118076000c26f80790052136c00d82370196007a001c0210006006c04140038036004400188e511d6072c4774011838a00ec0c080310036038c00884e5019e012404480cb00fd004600d807c800700ec0018031038a116c0088037024a005a01bc03b038a01fc025801788de0272008c03b0062)) (q (ReplayFast.packedGroup 3 0x3c01a8355029a120c0f54003800a004400383e9001600cc00180bf013204440d1801700b60d5406c40078016001c04d80710022002400a803308fa004401280070022004c04b80bd07c613ec0f4800c802b0014008800f0aca03cc0128015024e037410a4013808a02ca002c00501e601c2002c071002200a407580250aca004c27580050241005e0048010802703cc00a81270429003e00c800f068a021a005c2e5025a00440388565007a049c079800b005200740a340118022001c0518007055e1c8c0384011802600cc14980170022030c0988337013e011a00bc011018604c400b807b0121005e0038505055d) (ReplayFast.packedGroup 1 0x200440388565014d0006008800707d200140058003022202fc000841a8007001c008846b09fe07fc1f481a3000605cc002800900b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17136 : (runProg 6 (evenMask 217) (s17136,get4 s17136 0) p17136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h46 h60 h64 h78 h87 h88 h90 h91 h92 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u46 (R u45 (R u14 Z2333 14) 45) 46)
  have u42 := (R u46 (R u45 (R u14 Z2336 14) 45) 46)
  have u38 := (R u46 (R u45 (R u14 Z2338 14) 45) 46)
  have u62 := (R u46 (R u45 (R u14 Z2339 14) 45) 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s17136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5492 u22 22) u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,(R (R Z7319 u16 16) u64 64),Z1126,Z1126⟩,(R u109 Z2325 109),Z3862⟩,⟨⟨Z192,(R (R (R Z5855 u42 42) u48 48) u62 62),Z192,Z192⟩,(R (R u91 Z1407 91) u92 92),(R u120 Z2660 120),(R Z4558 u38 38)⟩,⟨⟨(R u65 Z440 65),Z6296,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1674 u92 92),Z2989,(R (R Z4892 u42 42) u62 62)⟩,⟨⟨(R Z825 u78 78),(R Z6708 u64 64),(R Z825 u78 78),(R Z825 u78 78)⟩,Z2048,Z3394,(R Z5279 u42 42)⟩⟩,⟨⟨⟨Z35,Z5724,Z35,Z35⟩,⟨(R u87 Z1186 87),(R (R Z7367 u16 16) u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u49 Z2490 49),(R Z4028 u42 42)⟩,⟨⟨Z285,Z6024,Z285,Z285⟩,Z1514,(R (R (R Z2757 u22 22) u38 38) u56 56),(R Z4652 u42 42)⟩,⟨⟨(R u107 Z545 107),Z6380,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1781,(R (R u60 Z3077 60) u64 64),(R Z4955 u22 22)⟩,⟨⟨(R Z907 u26 26),(R (R Z6778 u16 16) u64 64),(R Z907 u26 26),(R Z907 u26 26)⟩,(R u120 Z2091 120),Z3496,(R (R Z5325 u22 22) u62 62)⟩⟩,⟨⟨⟨Z88,(R (R Z5763 u38 38) u48 48),Z88,Z88⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R Z7733 u30 30) u92 92),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,(R u113 Z2520 113),Z4216⟩,⟨⟨(R u87 Z343 87),(R Z6108 u16 16),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1572,(R u120 Z2815 120),Z4741⟩,⟨⟨(R Z614 u92 92),(R Z6464 u88 88),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1875,(R Z3208 u110 110),(R Z5023 u42 42)⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z6870,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,(R u43 Z2222 43),Z3589,(R (R Z5392 u38 38) u48 48)⟩⟩,⟨⟨⟨Z166,(R Z5810 u48 48),Z166,Z166⟩,(R u90 Z1339 90),(R u113 Z2556 113),(R Z4336 u22 22)⟩,⟨⟨Z380,(R Z6232 u64 64),Z380,Z380⟩,(R u87 Z1612 87),(R u120 Z2878 120),(R (R Z4807 u22 22) u42 42)⟩,⟨⟨Z755,(R Z6580 u30 30),Z755,Z755⟩,Z1981,(R u120 Z3299 120),(R Z5206 u62 62)⟩,⟨⟨Z1025,(R Z7063 u16 16),Z1025,Z1025⟩,(R u107 Z2241 107),Z3656,(R Z5463 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5498 u22 22) u42 42),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1130,Z1130⟩,(R u109 (R u107 Z2409 107) 109),Z3875⟩,⟨⟨(R u1 Z200 1),Z5956,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R u91 Z1411 91) u92 92),(R u120 Z2673 120),(R Z4570 u48 48)⟩,⟨⟨(R u90 Z488 90),(R Z6312 u92 92),(R u90 Z488 90),(R u90 Z488 90)⟩,(R u113 (R u65 Z1720 65) 113),(R Z2993 u124 124),(R Z4903 u62 62)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6725,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u120 Z2078 120),Z3437,(R Z5291 u38 38)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5736 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1190 87),(R Z7455 u30 30),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2496 49),Z4084⟩,⟨⟨(R Z294 u78 78),Z6044,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1518,Z2769,(R (R Z4674 u42 42) u48 48)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z6404 u88 88),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R u107 Z1818 107),(R u109 Z3139 109),(R (R Z4961 u22 22) u48 48)⟩,⟨⟨Z922,Z6812,Z922,Z922⟩,(R u120 Z2095 120),Z3517,(R Z5368 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5769 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z7747 u64 64) u92 92),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,(R u49 Z2526 49),(R Z4234 u48 48)⟩,⟨⟨Z353,(R Z6136 u30 30),Z353,Z353⟩,Z1588,(R u120 Z2819 120),(R Z4778 u42 42)⟩,⟨⟨(R u109 Z657 109),(R Z6488 u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1883,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5035 u38 38)⟩,⟨⟨Z991,(R Z6877 u64 64),Z991,Z991⟩,(R u107 Z2226 107),Z3613,(R Z5401 u62 62)⟩⟩,⟨⟨⟨Z177,(R Z5822 u38 38),Z177,Z177⟩,(R u90 Z1343 90),(R u49 Z2579 49),(R (R Z4362 u22 22) u62 62)⟩,⟨⟨Z390,(R Z6244 u16 16),Z390,Z390⟩,(R u91 Z1617 91),(R u120 (R Z2889 u88 88) 120),(R Z4853 u42 42)⟩,⟨⟨Z776,(R (R Z6600 u30 30) u64 64),Z776,Z776⟩,(R Z1990 u110 110),Z3306,(R (R Z5216 u22 22) u42 42)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z7086 u30 30),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u107 Z2269 107),Z3756,(R (R Z5467 u22 22) u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R (R Z7344 u16 16) u30 30),Z1140,Z1140⟩,Z2479,Z3883⟩,⟨⟨(R u65 Z231 65),Z5980,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u60 Z1432 60),(R u49 Z2694 49),Z4588⟩,⟨⟨(R u90 Z501 90),Z6332,(R u90 Z501 90),(R u90 Z501 90)⟩,(R Z1755 u42 42),(R u107 Z3042 107),(R Z4935 u62 62)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6747 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u120 Z2083 120),Z3463,(R Z5302 u42 42)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5745 u48 48) u62 62),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1194 87),(R (R Z7634 u30 30) u88 88),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u113 Z2510 113),(R Z4100 u42 42)⟩,⟨⟨(R Z323 u23 23),(R Z6068 u30 30),(R Z323 u23 23),(R Z323 u23 23)⟩,(R u90 Z1550 90),(R u120 Z2774 120),(R Z4692 u42 42)⟩,⟨⟨Z565,Z6424,Z565,Z565⟩,Z1833,(R u109 Z3147 109),(R Z5007 u48 48)⟩,⟨⟨Z928,Z6833,Z928,Z928⟩,(R u109 (R u107 Z2140 107) 109),Z3525,(R Z5374 u38 38)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5778 u42 42),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z7786 u30 30) u64 64),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,(R u49 Z2531 49),(R Z4256 u22 22)⟩,⟨⟨Z359,(R Z6168 u64 64),Z359,Z359⟩,(R u91 (R u87 Z1603 87) 91),(R u120 (R u87 Z2823 87) 120),Z4788⟩,⟨⟨(R u109 Z664 109),(R Z6540 u92 92),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1887,Z3260,(R Z5046 u42 42)⟩,⟨⟨Z1002,(R (R Z6923 u16 16) u30 30),Z1002,Z1002⟩,(R u107 Z2230 107),Z3619,(R Z5411 u48 48)⟩⟩,⟨⟨⟨Z184,(R (R (R Z5830 u38 38) u48 48) u62 62),Z184,Z184⟩,(R u90 Z1353 90),(R u113 Z2604 113),(R Z4524 u38 38)⟩,⟨⟨(R Z400 u88 88),(R (R Z6256 u16 16) u92 92),(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2924 113),Z4859⟩,⟨⟨Z811,(R Z6628 u64 64),Z811,Z811⟩,(R Z1995 u110 110),Z3320,(R Z5260 u38 38)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z7141 u30 30),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2275 107),Z3813,(R Z5474 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5715 u62 62),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1144 u88 88),(R (R Z7362 u16 16) u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z2483 u110 110),Z4008⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6000,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1477,(R u113 Z2725 113),(R (R Z4628 u38 38) u42 42)⟩,⟨⟨(R u43 Z519 43),(R Z6348 u64 64),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1770,(R u60 Z3067 60),Z4943⟩,⟨⟨Z883,(R (R Z6767 u16 16) u88 88),Z883,Z883⟩,(R u120 Z2087 120),Z3488,(R Z5317 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5755 u42 42),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z7654 u30 30) u88 88),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u113 Z2515 113),(R Z4116 u62 62)⟩,⟨⟨(R u87 Z334 87),Z6084,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u90 Z1558 90),Z2779,(R Z4708 u48 48)⟩,⟨⟨(R Z591 u16 16),Z6444,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1856,Z3197,(R Z5015 u42 42)⟩,⟨⟨(R Z959 u23 23),(R Z6850 u30 30),(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z2203 u110 110),Z3553,Z5381⟩⟩,⟨⟨⟨Z159,(R (R Z5790 u38 38) u42 42),Z159,Z159⟩,(R u91 Z1292 91),(R u113 Z2551 113),Z4280⟩,⟨⟨Z366,(R Z6188 u88 88),Z366,Z366⟩,(R u87 Z1607 87),(R u120 Z2869 120),Z4798⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R Z6564 u92 92),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R u109 Z1924 109),(R u120 Z3292 120),(R Z5193 u22 22)⟩,⟨⟨Z1006,(R (R Z7056 u16 16) u88 88),Z1006,Z1006⟩,(R u107 Z2237 107),Z3639,(R Z5457 u22 22)⟩⟩,⟨⟨⟨Z188,(R (R Z5841 u42 42) u62 62),Z188,Z188⟩,(R (R u90 Z1357 90) u92 92),Z2626,(R Z4536 u48 48)⟩,⟨⟨(R Z405 u88 88),(R Z6276 u16 16),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1661,Z2942,(R Z4870 u42 42)⟩,⟨⟨Z821,Z6684,Z821,Z821⟩,Z2043,Z3353,Z5268⟩,⟨⟨Z1077,(R (R Z7298 u16 16) u30 30),Z1077,Z1077⟩,(R u109 Z2321 109),Z3854,(R (R Z5481 u22 22) u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5493 u22 22),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1127,(R (R Z7322 u16 16) u92 92),Z1127,Z1127⟩,(R u109 Z2326 109),Z3863⟩,⟨⟨Z193,(R (R Z5856 u42 42) u48 48),Z193,Z193⟩,(R (R u91 Z1408 91) u92 92),(R u120 Z2661 120),(R Z4560 u38 38)⟩,⟨⟨Z455,Z6300,Z455,Z455⟩,(R (R Z1676 u88 88) u92 92),(R u90 Z2990 90),(R Z4893 u42 42)⟩,⟨⟨(R Z826 u78 78),(R Z6712 u64 64),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2049,Z3432,(R Z5283 u62 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5726 u38 38) u42 42),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1187 87),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u49 Z2491 49),(R Z4032 u48 48)⟩,⟨⟨Z286,Z6032,Z286,Z286⟩,Z1515,(R u120 Z2762 120),(R Z4656 u48 48)⟩,⟨⟨(R u107 Z547 107),Z6388,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1782,(R (R u60 Z3078 60) u64 64),(R Z4956 u22 22)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z6787,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u120 Z2092 120),Z3498,(R Z5326 u22 22)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5766 u38 38) u62 62),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R Z7735 u30 30) u92 92),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,(R u113 Z2521 113),(R Z4224 u38 38)⟩,⟨⟨(R u87 Z345 87),Z6112,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1575,(R u120 Z2816 120),(R Z4745 u42 42)⟩,⟨⟨(R Z615 u92 92),(R Z6476 u88 88),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1877,(R Z3209 u110 110),(R Z5024 u48 48)⟩,⟨⟨(R u91 Z982 91),Z6871,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u43 Z2223 43),Z3591,(R (R Z5395 u38 38) u62 62)⟩⟩,⟨⟨⟨Z167,(R Z5816 u62 62),Z167,Z167⟩,(R u90 Z1340 90),(R u113 Z2557 113),(R (R Z4340 u22 22) u38 38)⟩,⟨⟨Z381,(R Z6236 u16 16),Z381,Z381⟩,(R u87 Z1613 87),(R u120 Z2880 120),(R (R Z4808 u22 22) u48 48)⟩,⟨⟨Z758,(R Z6584 u30 30),Z758,Z758⟩,Z1982,Z3300,Z5207⟩,⟨⟨Z1031,(R Z7064 u16 16),Z1031,Z1031⟩,(R u60 (R u43 Z2250 43) 60),Z3680,(R Z5464 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5501 u22 22) u48 48) u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1131,(R (R Z7337 u16 16) u88 88),Z1131,Z1131⟩,(R u109 (R u107 Z2419 107) 109),Z3880⟩,⟨⟨(R u1 Z206 1),Z5964,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1412 91),(R Z2678 u124 124),(R Z4572 u48 48)⟩,⟨⟨Z489,(R Z6316 u30 30),Z489,Z489⟩,(R u113 (R u65 Z1723 65) 113),(R u60 (R u43 Z3005 43) 60),(R Z4922 u22 22)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6732 u16 16),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2079,Z3452,(R Z5292 u42 42)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5738 u42 42) u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1191 87),(R (R Z7503 u30 30) u88 88),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u113 Z2507 113),(R Z4092 u38 38)⟩,⟨⟨(R Z295 u78 78),Z6048,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u90 Z1546 90),(R u120 Z2771 120),(R (R Z4676 u42 42) u48 48)⟩,⟨⟨(R u107 Z556 107),(R Z6412 u92 92),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1819 107),(R u109 Z3141 109),(R (R Z4964 u22 22) u62 62)⟩,⟨⟨(R u90 Z924 90),(R (R Z6820 u30 30) u88 88),(R u90 Z924 90),(R u90 Z924 90)⟩,Z2097,Z3519,(R Z5371 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5772 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z7770 u30 30),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,(R u49 Z2527 49),(R Z4236 u48 48)⟩,⟨⟨Z354,Z6148,Z354,Z354⟩,(R (R Z1593 u23 23) u27 27),(R u120 (R u87 Z2820 87) 120),(R Z4782 u62 62)⟩,⟨⟨(R u109 Z659 109),(R (R Z6492 u64 64) u88 88),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1884,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5040 u62 62)⟩,⟨⟨Z994,(R Z6885 u16 16),Z994,Z994⟩,(R u107 Z2227 107),Z3614,(R (R Z5403 u42 42) u48 48)⟩⟩,⟨⟨⟨Z178,(R (R (R Z5823 u38 38) u42 42) u48 48),Z178,Z178⟩,(R u90 Z1350 90),(R u49 Z2588 49),(R (R Z4364 u22 22) u62 62)⟩,⟨⟨Z392,(R (R Z6246 u16 16) u88 88),Z392,Z392⟩,(R u87 Z1618 87),(R u120 (R Z2890 u88 88) 120),(R Z4854 u48 48)⟩,⟨⟨Z808,Z6616,Z808,Z808⟩,(R Z1991 u110 110),(R u120 Z3310 120),(R (R Z5217 u22 22) u48 48)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z7109 u30 30) u88 88),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u107 Z2270 107),Z3763,(R (R Z5468 u22 22) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5709 u38 38),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1141,Z1141⟩,Z2480,Z3884⟩,⟨⟨(R u65 Z232 65),(R Z5984 u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u60 Z1433 60),(R u113 Z2714 113),(R Z4592 u38 38)⟩,⟨⟨(R u90 Z505 90),Z6336,(R u90 Z505 90),(R u90 Z505 90)⟩,(R (R Z1756 u38 38) u42 42),(R u107 (R u91 Z3044 91) 107),Z4936⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6758,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2084,Z3464,(R (R Z5305 u48 48) u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5746 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z7643 u30 30) u88 88) u92 92),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u113 Z2511 113),(R Z4102 u48 48)⟩,⟨⟨(R u87 Z329 87),Z6070,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u90 Z1552 90),(R u120 Z2775 120),(R (R Z4702 u48 48) u62 62)⟩,⟨⟨(R Z586 u16 16),Z6428,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1837,(R u109 Z3150 109),(R Z5010 u62 62)⟩,⟨⟨Z932,(R (R Z6839 u30 30) u92 92),Z932,Z932⟩,(R u109 (R u107 Z2141 107) 109),Z3545,(R Z5376 u42 42)⟩⟩,⟨⟨⟨Z139,(R (R Z5781 u48 48) u62 62),Z139,Z139⟩,(R u91 (R u90 Z1284 90) 91),(R u49 Z2532 49),Z4272⟩,⟨⟨Z360,(R Z6172 u16 16),Z360,Z360⟩,(R u91 Z1604 91),(R u87 Z2833 87),Z4789⟩,⟨⟨(R Z665 u78 78),(R Z6552 u92 92),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1888,Z3261,(R (R Z5049 u48 48) u62 62)⟩,⟨⟨Z1003,(R Z6926 u16 16),Z1003,Z1003⟩,(R u107 Z2234 107),Z3620,(R Z5417 u62 62)⟩⟩,⟨⟨⟨Z185,(R (R Z5831 u38 38) u48 48),Z185,Z185⟩,(R (R u90 Z1354 90) u92 92),(R u113 Z2605 113),Z4528⟩,⟨⟨(R Z402 u88 88),(R (R Z6260 u16 16) u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2928 113),(R Z4862 u42 42)⟩,⟨⟨Z812,Z6640,Z812,Z812⟩,Z2006,Z3322,(R Z5262 u42 42)⟩,⟨⟨(R u87 Z1070 87),(R (R Z7179 u16 16) u30 30),(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2277 107),Z3817,(R (R Z5476 u22 22) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5719 u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),(R (R Z7363 u16 16) u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R Z2484 u110 110),Z4012⟩,⟨⟨Z276,Z6008,Z276,Z276⟩,(R (R (R Z1489 u13 13) u30 30) u61 61),Z2731,(R (R Z4632 u38 38) u48 48)⟩,⟨⟨(R u43 Z525 43),(R Z6356 u88 88),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1774,(R (R u60 Z3073 60) u64 64),(R Z4946 u42 42)⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z6770 u16 16) u30 30),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2088,Z3489,(R Z5320 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5756 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z7656 u30 30) u88 88),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u113 Z2516 113),Z4192⟩,⟨⟨(R u87 Z336 87),Z6092,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1560,Z2780,(R Z4730 u62 62)⟩,⟨⟨Z602,(R Z6452 u88 88),Z602,Z602⟩,Z1861,Z3199,(R Z5016 u48 48)⟩,⟨⟨(R Z960 u27 27),Z6857,(R Z960 u27 27),(R Z960 u27 27)⟩,(R Z2204 u110 110),Z3555,(R Z5382 u38 38)⟩⟩,⟨⟨⟨Z160,(R Z5795 u38 38),Z160,Z160⟩,(R u91 Z1293 91),(R u113 Z2552 113),(R Z4284 u38 38)⟩,⟨⟨Z369,(R Z6196 u92 92),Z369,Z369⟩,(R u91 (R u87 Z1609 87) 91),(R u120 Z2871 120),(R Z4802 u22 22)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z6568 u64 64) u92 92),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R u109 Z1925 109),Z3293,Z5197⟩,⟨⟨Z1007,(R (R Z7059 u16 16) u30 30),Z1007,Z1007⟩,(R u107 Z2238 107),Z3641,(R (R Z5458 u22 22) u42 42)⟩⟩,⟨⟨⟨Z189,(R Z5842 u42 42),Z189,Z189⟩,(R (R u90 Z1359 90) u92 92),Z2628,(R Z4546 u62 62)⟩,⟨⟨Z406,(R Z6280 u16 16),Z406,Z406⟩,Z1667,Z2946,(R (R Z4877 u38 38) u42 42)⟩,⟨⟨Z822,(R Z6688 u64 64),Z822,Z822⟩,Z2044,Z3357,(R Z5271 u42 42)⟩,⟨⟨(R u87 Z1082 87),(R Z7302 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u109 Z2322 109),Z3858,(R (R (R Z5482 u22 22) u38 38) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5494 u22 22) u42 42) u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1128,(R (R Z7323 u16 16) u30 30),Z1128,Z1128⟩,(R u109 Z2327 109),Z3866⟩,⟨⟨Z194,(R (R Z5862 u42 42) u62 62),Z194,Z194⟩,(R (R u91 Z1409 91) u92 92),(R u120 Z2666 120),Z4564⟩,⟨⟨Z459,(R Z6304 u88 88),Z459,Z459⟩,(R u49 (R u1 Z1688 1) 49),(R u90 Z2991 90),(R (R Z4896 u48 48) u62 62)⟩,⟨⟨(R Z827 u78 78),(R Z6715 u16 16),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2056,Z3434,(R (R Z5286 u38 38) u42 42)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5730 u38 38) u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1188 87),(R (R Z7397 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u49 Z2492 49),(R Z4042 u62 62)⟩,⟨⟨Z289,Z6036,Z289,Z289⟩,Z1516,(R u120 Z2763 120),(R Z4668 u62 62)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z6396,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,(R u43 Z1789 43),(R u109 Z3134 109),(R (R Z4958 u22 22) u38 38)⟩,⟨⟨(R u90 Z920 90),Z6800,(R u90 Z920 90),(R u90 Z920 90)⟩,Z2093,Z3500,Z5363⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5767 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R Z7738 u30 30) u92 92),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,Z2522,Z4228⟩,⟨⟨(R u87 Z346 87),(R Z6124 u88 88),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1576,(R u120 (R u87 Z2817 87) 120),(R Z4749 u62 62)⟩,⟨⟨(R Z616 u92 92),(R Z6480 u88 88),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1879,(R Z3210 u110 110),Z5028⟩,⟨⟨Z989,Z6872,Z989,Z989⟩,(R u43 Z2224 43),Z3595,(R Z5396 u38 38)⟩⟩,⟨⟨⟨Z172,(R (R Z5817 u38 38) u42 42),Z172,Z172⟩,(R u90 Z1341 90),(R u113 Z2558 113),(R (R Z4350 u22 22) u48 48)⟩,⟨⟨Z383,(R Z6238 u16 16),Z383,Z383⟩,(R u91 (R u87 Z1615 87) 91),(R u120 Z2883 120),(R (R Z4811 u22 22) u62 62)⟩,⟨⟨Z773,(R Z6588 u30 30),Z773,Z773⟩,Z1985,(R u120 Z3304 120),(R Z5211 u22 22)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z7067 u16 16) u64 64),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2251 43),Z3684,(R (R Z5465 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5502 u22 22) u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1138,(R (R Z7338 u16 16) u88 88),Z1138,Z1138⟩,(R u109 (R u107 Z2420 107) 109),Z3881⟩,⟨⟨(R u65 Z221 65),(R Z5968 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1430,Z2681,(R Z4582 u62 62)⟩,⟨⟨(R u90 Z495 90),Z6320,(R u90 Z495 90),(R u90 Z495 90)⟩,Z1731,(R u107 Z3037 107),Z4926⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6739 u30 30),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2080,Z3460,(R (R Z5298 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5741 u42 42) u62 62),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1192 87),(R Z7533 u30 30),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u113 Z2508 113),Z4096⟩,⟨⟨Z300,(R Z6056 u88 88),Z300,Z300⟩,Z1547,(R u120 Z2772 120),(R (R Z4688 u42 42) u62 62)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z6416 u30 30),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u107 Z1827 107),(R u109 Z3143 109),Z5003⟩,⟨⟨(R u90 Z926 90),(R Z6823 u88 88),(R u90 Z926 90),(R u90 Z926 90)⟩,(R u109 (R u107 Z2129 107) 109),Z3521,Z5372⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5774 u42 42) u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z7775 u30 30) u64 64),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,(R u49 Z2529 49),Z4252⟩,⟨⟨Z356,Z6152,Z356,Z356⟩,(R u91 Z1599 91),(R u120 Z2821 120),Z4783⟩,⟨⟨(R u109 Z660 109),(R Z6496 u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1885,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z5042 u42 42) u48 48)⟩,⟨⟨Z1000,(R Z6892 u30 30),Z1000,Z1000⟩,(R u107 Z2228 107),Z3615,(R (R Z5406 u42 42) u62 62)⟩⟩,⟨⟨⟨Z181,(R (R (R Z5826 u38 38) u42 42) u62 62),Z181,Z181⟩,(R u90 Z1351 90),(R u113 Z2602 113),Z4516⟩,⟨⟨Z394,(R (R Z6248 u16 16) u88 88),Z394,Z394⟩,Z1625,(R u120 (R Z2892 u88 88) 120),(R Z4857 u62 62)⟩,⟨⟨Z809,Z6620,Z809,Z809⟩,(R Z1993 u110 110),(R Z3313 u124 124),(R (R Z5220 u22 22) u62 62)⟩,⟨⟨Z1042,(R (R Z7128 u30 30) u92 92),Z1042,Z1042⟩,(R u107 Z2272 107),Z3800,(R (R Z5471 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5711 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1142 u88 88),(R (R Z7354 u16 16) u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2481,Z3885⟩,⟨⟨Z244,(R Z5992 u92 92),Z244,Z244⟩,(R (R Z1434 u26 26) u27 27),(R u113 Z2718 113),(R Z4604 u48 48)⟩,⟨⟨(R Z507 u78 78),Z6340,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1768,(R u107 (R u91 Z3045 91) 107),(R Z4937 u22 22)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6764 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u120 Z2085 120),Z3465,(R Z5312 u62 62)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5752 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z7651 u64 64) u88 88) u92 92),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u113 Z2512 113),(R Z4104 u48 48)⟩,⟨⟨(R u87 Z332 87),Z6072,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1554,(R u120 Z2776 120),(R (R Z4704 u48 48) u62 62)⟩,⟨⟨(R Z588 u16 16),Z6432,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1849,(R u109 Z3151 109),Z5011⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z6842 u92 92),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,Z2201,Z3546,(R Z5377 u48 48)⟩⟩,⟨⟨⟨Z141,(R Z5782 u48 48),Z141,Z141⟩,(R u90 Z1286 90),(R u113 Z2549 113),Z4276⟩,⟨⟨Z363,Z6176,Z363,Z363⟩,(R u91 Z1605 91),(R u120 Z2867 120),(R Z4793 u42 42)⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z6556 u92 92),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,Z1889,Z3262,(R Z5050 u48 48)⟩,⟨⟨Z1004,(R (R Z6973 u30 30) u88 88),Z1004,Z1004⟩,(R u107 Z2235 107),Z3632,(R Z5455 u22 22)⟩⟩,⟨⟨⟨Z186,(R (R Z5837 u38 38) u62 62),Z186,Z186⟩,(R (R u90 Z1355 90) u92 92),(R u113 Z2616 113),(R Z4530 u42 42)⟩,⟨⟨(R Z403 u88 88),(R Z6264 u16 16),(R Z403 u88 88),(R Z403 u88 88)⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2930 113),(R Z4863 u48 48)⟩,⟨⟨Z813,Z6648,Z813,Z813⟩,(R (R Z2017 u37 37) u47 47),Z3328,(R Z5263 u48 48)⟩,⟨⟨(R u87 Z1071 87),(R Z7294 u16 16),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u109 Z2319 109),Z3825,(R (R Z5479 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5720 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),(R (R Z7364 u16 16) u30 30),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R Z2485 u110 110),(R Z4020 u38 38)⟩,⟨⟨Z277,Z6012,Z277,Z277⟩,(R (R (R Z1490 u13 13) u30 30) u61 61),Z2734,(R (R Z4644 u38 38) u62 62)⟩,⟨⟨(R u43 Z530 43),(R Z6364 u92 92),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1775,(R (R u60 Z3074 60) u64 64),(R Z4947 u48 48)⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z6773 u16 16),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u120 Z2089 120),Z3491,(R (R Z5321 u22 22) u42 42)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5759 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1218,(R (R Z7657 u30 30) u88 88),Z1218,Z1218⟩,(R u113 Z2517 113),(R Z4196 u22 22)⟩,⟨⟨(R u87 Z340 87),Z6096,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u90 Z1563 90),Z2787,(R Z4732 u62 62)⟩,⟨⟨Z606,(R (R Z6456 u88 88) u92 92),Z606,Z606⟩,Z1862,(R Z3205 u110 110),(R Z5019 u62 62)⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z6863,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,(R u43 Z2213 43),Z3557,(R Z5384 u42 42)⟩⟩,⟨⟨⟨Z161,(R (R Z5802 u42 42) u48 48),Z161,Z161⟩,(R u91 Z1296 91),(R u113 Z2554 113),(R Z4296 u48 48)⟩,⟨⟨Z372,Z6216,Z372,Z372⟩,(R u91 Z1610 91),(R u120 Z2874 120),(R Z4804 u22 22)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z6572 u30 30),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R u109 Z1930 109),Z3294,Z5198⟩,⟨⟨Z1008,(R Z7061 u16 16),Z1008,Z1008⟩,(R u107 Z2239 107),Z3652,(R (R Z5459 u22 22) u48 48)⟩⟩,⟨⟨⟨Z190,(R (R Z5845 u48 48) u62 62),Z190,Z190⟩,(R u91 Z1397 91),(R u60 Z2648 60),(R Z4548 u62 62)⟩,⟨⟨(R u1 Z414 1),(R Z6284 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1672 u88 88) u92 92),(R u90 Z2979 90),(R Z4882 u38 38)⟩,⟨⟨Z823,Z6692,Z823,Z823⟩,Z2046,Z3378,(R Z5272 u48 48)⟩,⟨⟨(R u87 Z1083 87),(R (R Z7306 u16 16) u64 64),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u109 Z2323 109),Z3860,(R (R (R Z5486 u22 22) u38 38) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5497 u22 22) u42 42) u62 62),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1129,Z1129⟩,(R (R u109 Z2328 109) u110 110),Z3868⟩,⟨⟨(R u1 Z195 1),(R (R Z5868 u48 48) u62 62),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R u91 Z1410 91) u92 92),(R u120 Z2667 120),(R Z4568 u42 42)⟩,⟨⟨(R u14 Z470 14),Z6308,(R u14 Z470 14),(R u14 Z470 14)⟩,(R u113 (R u65 Z1714 65) 113),(R u90 Z2992 90),(R Z4897 u48 48)⟩,⟨⟨(R Z829 u78 78),(R Z6722 u30 30),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2077,Z3436,(R (R Z5287 u38 38) u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5731 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1189 87),(R (R Z7425 u30 30) u88 88),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2495 49),Z4080⟩,⟨⟨Z292,(R Z6040 u16 16),Z292,Z292⟩,Z1517,(R u120 Z2764 120),Z4672⟩,⟨⟨(R u107 Z551 107),(R Z6400 u64 64),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1815 107),(R u109 Z3137 109),(R (R Z4960 u22 22) u42 42)⟩,⟨⟨Z921,(R Z6809 u30 30),Z921,Z921⟩,(R u120 Z2094 120),Z3501,(R Z5367 u42 42)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5768 u42 42),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,(R (R (R Z7740 u30 30) u64 64) u92 92),Z1254,Z1254⟩,(R u49 Z2523 49),(R Z4232 u42 42)⟩,⟨⟨Z348,(R Z6132 u92 92),Z348,Z348⟩,Z1582,(R u120 Z2818 120),Z4768⟩,⟨⟨(R Z617 u92 92),(R Z6484 u88 88),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1882,Z3211,(R (R Z5030 u38 38) u42 42)⟩,⟨⟨Z990,(R Z6873 u64 64),Z990,Z990⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3606,(R Z5398 u48 48)⟩⟩,⟨⟨⟨Z175,(R (R Z5818 u38 38) u48 48),Z175,Z175⟩,(R u90 Z1342 90),(R u49 Z2576 49),(R (R Z4352 u22 22) u48 48)⟩,⟨⟨Z384,(R Z6240 u16 16),Z384,Z384⟩,(R u91 (R u87 Z1616 87) 91),(R u120 (R Z2888 u88 88) 120),(R Z4812 u22 22)⟩,⟨⟨Z775,(R Z6592 u30 30),Z775,Z775⟩,Z1988,(R u120 Z3305 120),(R (R Z5214 u22 22) u38 38)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z7073 u30 30),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u60 (R u43 Z2252 43) 60),Z3719,(R Z5466 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5508 u22 22) u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R (R (R Z7342 u16 16) u64 64) u88 88),Z1139,Z1139⟩,(R u109 (R u107 Z2421 107) 109),Z3882⟩,⟨⟨(R u65 Z226 65),Z5972,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u60 Z1431 60),(R u49 Z2688 49),(R Z4584 u62 62)⟩,⟨⟨(R u90 Z499 90),Z6328,(R u90 Z499 90),(R u90 Z499 90)⟩,(R (R Z1752 u38 38) u42 42),(R u107 (R u91 Z3041 91) 107),(R Z4931 u42 42)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6742,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u120 Z2081 120),Z3462,(R (R Z5301 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5742 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1193 87),(R (R Z7569 u30 30) u88 88),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u113 Z2509 113),(R Z4098 u42 42)⟩,⟨⟨Z309,(R Z6064 u92 92),Z309,Z309⟩,Z1549,(R u120 Z2773 120),(R Z4690 u42 42)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z6420,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R u107 Z1828 107),(R u109 Z3145 109),(R Z5006 u42 42)⟩,⟨⟨(R u90 Z927 90),(R Z6830 u30 30),(R u90 Z927 90),(R u90 Z927 90)⟩,(R u109 (R u107 Z2139 107) 109),Z3524,Z5373⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5777 u42 42) u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z7783 u30 30),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,(R u49 Z2530 49),(R Z4254 u22 22)⟩,⟨⟨Z357,Z6156,Z357,Z357⟩,(R u87 Z1600 87),(R u120 (R u87 Z2822 87) 120),(R Z4784 u22 22)⟩,⟨⟨(R u109 Z663 109),(R (R Z6536 u30 30) u92 92),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1886,Z3258,(R (R Z5045 u42 42) u62 62)⟩,⟨⟨Z1001,(R (R Z6920 u16 16) u88 88),Z1001,Z1001⟩,(R u107 Z2229 107),Z3616,(R (R Z5410 u48 48) u62 62)⟩⟩,⟨⟨⟨Z182,(R (R Z5827 u38 38) u42 42),Z182,Z182⟩,(R u90 Z1352 90),(R u113 Z2603 113),Z4520⟩,⟨⟨Z397,(R (R Z6254 u16 16) u92 92),Z397,Z397⟩,Z1630,(R u49 Z2902 49),Z4858⟩,⟨⟨Z810,Z6624,Z810,Z810⟩,(R Z1994 u110 110),Z3318,(R Z5221 u22 22)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z7139 u30 30),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u107 Z2273 107),Z3810,(R Z5472 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5712 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z7361 u16 16) u64 64) u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R Z2482 u110 110),Z3886⟩,⟨⟨Z247,(R Z5996 u30 30),Z247,Z247⟩,Z1466,(R u113 Z2719 113),(R (R Z4626 u38 38) u42 42)⟩,⟨⟨Z512,Z6344,Z512,Z512⟩,Z1769,(R u60 Z3061 60),Z4942⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6765 u16 16),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2086,Z3467,(R Z5316 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5753 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z7652 u30 30) u88 88),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u113 Z2513 113),(R Z4114 u62 62)⟩,⟨⟨Z333,Z6076,Z333,Z333⟩,(R u90 Z1556 90),Z2778,(R Z4706 u48 48)⟩,⟨⟨(R Z590 u16 16),Z6436,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1850,Z3153,Z5012⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z6848 u30 30),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,(R Z2202 u110 110),Z3547,(R Z5380 u62 62)⟩⟩,⟨⟨⟨Z158,(R Z5788 u62 62),Z158,Z158⟩,(R u90 Z1287 90),(R u113 Z2550 113),Z4278⟩,⟨⟨Z365,Z6184,Z365,Z365⟩,(R u87 Z1606 87),(R u120 Z2868 120),(R Z4797 u62 62)⟩,⟨⟨Z724,(R Z6560 u92 92),Z724,Z724⟩,(R u109 Z1918 109),Z3263,(R Z5056 u62 62)⟩,⟨⟨Z1005,(R Z7003 u30 30),Z1005,Z1005⟩,(R u107 Z2236 107),Z3635,(R (R Z5456 u22 22) u38 38)⟩⟩,⟨⟨⟨Z187,(R (R Z5838 u42 42) u48 48),Z187,Z187⟩,(R (R u90 Z1356 90) u92 92),(R u113 Z2617 113),(R Z4532 u42 42)⟩,⟨⟨(R Z404 u88 88),(R Z6272 u16 16),(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2937 113),(R Z4866 u62 62)⟩,⟨⟨Z820,Z6676,Z820,Z820⟩,(R (R Z2018 u37 37) u47 47),Z3351,(R Z5266 u62 62)⟩,⟨⟨(R u87 Z1072 87),(R (R Z7295 u16 16) u88 88),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u109 Z2320 109),Z3830,(R Z5480 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5723 u62 62),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1185 87),(R (R Z7365 u16 16) u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2486,(R Z4026 u42 42)⟩,⟨⟨Z283,Z6016,Z283,Z283⟩,Z1513,(R (R (R Z2756 u22 22) u56 56) u62 62),(R Z4648 u38 38)⟩,⟨⟨(R u107 Z542 107),(R Z6368 u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1780,(R (R u60 Z3075 60) u64 64),(R Z4950 u62 62)⟩,⟨⟨(R Z906 u22 22),(R Z6774 u16 16),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2090,Z3495,(R (R Z5322 u22 22) u48 48)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5762 u38 38) u42 42),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z7658 u30 30) u88 88),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u113 Z2518 113),Z4212⟩,⟨⟨(R u87 Z342 87),(R Z6100 u64 64),(R u87 Z342 87),(R u87 Z342 87)⟩,(R Z1569 u78 78),(R (R Z2810 u23 23) u56 56),(R Z4736 u22 22)⟩,⟨⟨(R Z612 u92 92),(R (R Z6460 u30 30) u88 88),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1866,(R Z3207 u110 110),(R Z5021 u38 38)⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z6869,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,(R u43 Z2214 43),Z3582,(R Z5385 u48 48)⟩⟩,⟨⟨⟨Z162,(R Z5806 u42 42),Z162,Z162⟩,(R u90 Z1338 90),(R u113 Z2555 113),Z4312⟩,⟨⟨(R Z378 u16 16),Z6220,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u91 Z1611 91),(R u120 Z2877 120),(R (R Z4805 u22 22) u38 38)⟩,⟨⟨Z752,(R Z6576 u30 30),Z752,Z752⟩,Z1976,(R u120 Z3298 120),(R Z5203 u48 48)⟩,⟨⟨Z1019,(R Z7062 u16 16),Z1019,Z1019⟩,(R u107 Z2240 107),Z3654,(R (R Z5462 u22 22) u62 62)⟩⟩,⟨⟨⟨Z191,(R Z5852 u62 62),Z191,Z191⟩,(R u91 Z1401 91),(R Z2651 u56 56),Z4556⟩,⟨⟨(R u65 Z437 65),(R (R Z6292 u16 16) u64 64),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1673 u88 88) u92 92),(R u90 Z2982 90),(R (R Z4889 u42 42) u48 48)⟩,⟨⟨(R Z824 u78 78),Z6696,(R Z824 u78 78),(R Z824 u78 78)⟩,Z2047,Z3388,(R Z5275 u62 62)⟩,⟨⟨Z1093,(R (R Z7311 u16 16) u30 30),Z1093,Z1093⟩,(R u109 Z2324 109),Z3861,(R (R Z5487 u22 22) u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17136 ok17136)
