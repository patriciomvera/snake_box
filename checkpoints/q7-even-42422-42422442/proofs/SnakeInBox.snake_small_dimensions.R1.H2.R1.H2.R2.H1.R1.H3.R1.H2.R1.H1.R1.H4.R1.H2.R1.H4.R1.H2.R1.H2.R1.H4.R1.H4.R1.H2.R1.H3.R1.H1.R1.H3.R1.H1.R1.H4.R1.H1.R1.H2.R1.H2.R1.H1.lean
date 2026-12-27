import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s28500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 1044931881915957384) (lf 7822176175558769311768) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194347) (lf 11006312484) (lf 16175194347) (lf 16175194347))) (node (node (lf 92919001325701) (lf 900809545872900120) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176731369638) (lf 8855247890182446678046) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 2023641) (lf 882808890453426188) (lf 2023641) (lf 2023641)) (node (lf 139104664461493) (lf 8781695110963702595632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 810731505810817156) (lf 1135014321366990912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1098981675319459988) (lf 9372026947921477763116) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2089183) (lf 1098959680723943444) (lf 2089183) (lf 2089183)) (lf 3227907)) (node (node (lf 303139) (lf 123156845821996) (lf 303139) (lf 303139)) (node (lf 869299194305052832) (lf 122606285127700) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040911015) (lf 1044932980823097394) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 9297969744653746339864) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 846758103201513484) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 11140530214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 810737553727979550) (lf 11476770955) (lf 11476770955)) (node (lf 11879686313) (lf 8855446048566051340318) (lf 11879686313) (lf 11879686313)) (node (lf 6510288969) (lf 855771899660582926) (lf 6510288969) (lf 6510288969)) (node (lf 135256306680024) (lf 8707800049377184710706) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1253401) (lf 1135023667417153620) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8855446060660679245876) (lf 3825541145) (lf 3825541145)) (node (lf 843843) (lf 765702107344224292) (lf 843843) (lf 843843)) (lf 3211535)) (node (node (lf 125906229469349) (lf 116561118134336) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 1062972118612672548) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241449) (lf 1062953976402378814) (lf 15638241449) (lf 15638241449)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 12080021539) (lf 11074084997) (lf 11074084997)) (node (lf 130304812916909) (lf 9298086838244058185752) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 10738565132) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 1062942977796014122) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1171471) (lf 1008898686447255592) (lf 1171471) (lf 1171471)) (node (lf 98968060313746) (lf 9298023796645367906344) (lf 98968060313746) (lf 98968060313746)) (node (lf 1810643) (lf 6567779561946705330196) (lf 1810643) (lf 1810643)) (node (lf 1711436586065756268) (lf 1071984262045827128) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 972865490711134344) (lf 113259898847256) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105565801316524) (lf 8855392024062220468288) (lf 105565801316524) (lf 105565801316524)) (node (lf 1597603) (lf 91270202982438) (lf 1597603) (lf 1597603)) (lf 3359007)) (node (node (lf 22542605918217) (lf 16912449612) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1099000916571226162) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6494001601647080685604) (lf 16040943787) (lf 16040943787)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (node (lf 11879637135) (lf 8855193846986918133790) (lf 11879637135) (lf 11879637135)) (node (lf 9003002018649834406036) (lf 93467883945996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 1044931877552980016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 11363446580124630417428) (lf 810742496027377708) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6241820749) (lf 846773496901402644) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 8707800055974254477374) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 105014166282391) (lf 139648580960286) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575583) (lf 8855446074954330406990) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 1098971778305130538) (lf 15638241445) (lf 15638241445)) (lf 3195179)) (node (node (lf 57727649128457) (lf 139654889193596) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 76974940848136) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 7674638258362913259556) (lf 139104396091621) (lf 139104396091621)) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 6641602569237720039448) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114734831) (lf 8707718976887310499876) (lf 17114734831) (lf 17114734831))) (node (node (lf 900803497552822404) (lf 927831143637172248) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176328683662) (lf 7822284265248361283614) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1728663) (lf 12617613324) (lf 1728663) (lf 1728663)) (node (lf 2023543) (lf 130853695766576) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813060) (lf 927851487487967304) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228325415) (lf 7822284277342989189172) (lf 4228325415) (lf 4228325415)) (node (lf 1585320401457348696) (lf 12617678868) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 1351843) (lf 105565196386356) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 122607358967856) (lf 106115624206496) (lf 106115624206496)) (node (lf 13282160193960349040712) (lf 12617777208) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 103915728511147) (lf 7600923333064909127704) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192781) (lf 738678309214519308) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 129753513033766) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11476885643) (lf 954852741804097566) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 9372026940224896368670) (lf 16174686377) (lf 16174686377)) (node (lf 14564368585) (lf 765699907515662356) (lf 14564368585) (lf 14564368585)) (node (lf 8523849851) (lf 9003074055346641010738) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330573011789929414664) (lf 1135030264486920288) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 7822320312737077985344) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 103365100175396) (lf 1990885) (lf 1990885)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 122606955462698) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638012073) (lf 13154648132) (lf 15638012073) (lf 15638012073)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 8855446045267516456984) (lf 130303739076749) (lf 130303739076749)) (node (lf 1990867) (lf 738667308461096972) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 12617859114) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1216014782356905990) (lf 1135014319756378152) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 133052920774802) (lf 1080956277062467624) (lf 133052920774802) (lf 133052920774802)) (node (lf 2056415) (lf 7674584206371291693076) (lf 2056415) (lf 2056415)) (node (lf 1711436585663037532) (lf 16375513144) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 86871821664394) (lf 138548666662936) (lf 86871821664394) (lf 86871821664394)) (node (lf 1135012671898681516) (lf 9298167925027583557696) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 1062940782262845478) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 57727649128487) (lf 131955220676686) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147913) (lf 134154579509304) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 91270471270436) (lf 1941613) (lf 1941613)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (node (lf 16040468623) (lf 7379472335485979164702) (lf 16040468623) (lf 16040468623)) (node (lf 974937) (lf 7010555458514021908492) (lf 974937) (lf 974937)) (node (lf 13724936101521842143284) (lf 11811618864) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3556974613) (lf 1008913530995081268) (lf 3556974613) (lf 3556974613)) (node (lf 134702859460787) (lf 9371756731943835041836) (lf 134702859460787) (lf 134702859460787)) (node (lf 761933) (lf 96766955749396) (lf 761933) (lf 761933)) (node (lf 115457101795695841518534718) (lf 8707908152260916215888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104910) (lf 11274911784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139650863194270) (lf 9298240000213807661152) (lf 139650863194270) (lf 139650863194270)) (node (lf 16443547845) (lf 103365905481776) (lf 16443547845) (lf 16443547845)) (lf 3178801)) (node (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 747685508200841224) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399416036) (lf 96768029491236) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855211858086892765208) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 9127264264) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 129753378816036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1138699) (lf 1080971123154092056) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 9371810767442782191646) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023623) (lf 114358605185036) (lf 2023623) (lf 2023623)) (node (lf 2023655) (lf 1062947375842525234) (lf 2023655) (lf 2023655))) (node (node (lf 253975) (lf 113262784528460) (lf 253975) (lf 253975)) (node (lf 11437512784544570687526) (lf 9371810779537410097204) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1013431976714764496) (lf 114359142055956) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211529)) (node (node (lf 29140078370853) (lf 116560312827956) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 1826976) (lf 1614019) (lf 1614019)) (node (lf 13282160193960348811304) (lf 129753110380600) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 9298023787849274884120) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 801728703997820940) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 7010555475006696325162) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5167751181) (lf 1080971123556745246) (lf 5167751181) (lf 5167751181)) (node (lf 132504104607917) (lf 8264952085320225423400) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843417) (lf 103364831641620) (lf 1843417) (lf 1843417)) (node (lf 17114833147) (lf 1540152) (lf 17114833147) (lf 17114833147))) (node (node (lf 88520954929301) (lf 1144052856904466556) (lf 88520954929301) (lf 88520954929301)) (node (lf 172631513350194) (lf 9371846814931498893376) (lf 172631513350194) (lf 172631513350194)) (node (lf 1990887) (lf 1044925284241702948) (lf 1990887) (lf 1990887)) (lf 3408153)) (node (node (lf 8412526040113556504708) (lf 123158724870216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302198343) (lf 116011094638640) (lf 5302198343) (lf 5302198343)) (node (lf 7315742763) (lf 1071984265401319528) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 1105927) (lf 1597516) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 9372026936926361485336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 9002749775282748817420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 801737494453698608) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892837519) (lf 954857689941966892) (lf 13892837519) (lf 13892837519)) (node (lf 64325255864371) (lf 8265096200508301541416) (lf 64325255864371) (lf 64325255864371)) (node (lf 1663131) (lf 7010510426915794632724) (lf 1663131) (lf 1663131)) (node (lf 139104664395965) (lf 1062957276816310340) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 19059671052) (lf 98966650126366) (lf 19059671052) (lf 19059671052)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 801734202898137130) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 31339370061861) (lf 131955623329876) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035209) (lf 1540179) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 846770199440212004) (lf 68727060930605) (lf 68727060930605)) (lf 3490139))) (node (node (node (lf 9740061028098481635332) (lf 756694357796782104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819193999) (lf 8855211861385427648542) (lf 12819193999) (lf 12819193999)) (node (lf 679959) (lf 801717703244398604) (lf 679959) (lf 679959)) (node (lf 139104664576213) (lf 1098981674983522352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 105564055633984) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 1008900880974053420) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353237) (lf 7674647256766074994708) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443547838) (lf 129757942218856) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028280) (lf 1004392886252634124) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 1062946279820984368) (lf 7047274535) (lf 7047274535)) (lf 3375413)) (node (node (lf 97318121808009) (lf 8264852997332330070040) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551710733) (lf 1044923083607834632) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135037413930598572) (lf 8707664933691781955620) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 810731500911099928) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523156041) (lf 6272559594774731063308) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 2885804043) (lf 756694358199435294) (lf 2885804043) (lf 2885804043)) (node (lf 1369155862660481064) (lf 1144001175227039774) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1777753) (lf 738678309348737038) (lf 1777753) (lf 1777753)) (node (lf 16443580633) (lf 12617924658) (lf 16443580633) (lf 16443580633))) (node (node (lf 10268893319) (lf 139651063988300) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 1144013269854945332) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 9003074038853966594068) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 139650057355316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1004400584444756004) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 114361827065936) (lf 15638257865) (lf 15638257865)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 1008889885857775640) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422773448) (lf 882793497290637324) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192074449) (lf 7010564482205951082538) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 94567463469188) (lf 1144021518340046878) (lf 94567463469188) (lf 94567463469188)) (node (lf 434227) (lf 864783492532666408) (lf 434227) (lf 434227)) (node (lf 1777817) (lf 1071944682177413140) (lf 1777817) (lf 1777817)) (node (lf 17114816747) (lf 12751192120) (lf 17114816747) (lf 17114816747))) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557138605) (lf 8265069192104676802624) (lf 106115557138605) (lf 106115557138605)) (node (lf 1925315) (lf 11007164452) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 1035920284480454790) (lf 13825065036) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490512007) (lf 116010422566962) (lf 13490512007) (lf 13490512007)) (node (lf 15906726091) (lf 1099008062188847212) (lf 15906726091) (lf 15906726091)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (node (lf 12819243179) (lf 7379454321087469649950) (lf 12819243179) (lf 12819243179)) (node (lf 121510330671253) (lf 765688906225369100) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 8781451916583824146480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10109185075051545919507) (lf 1080958479508570156) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339638464533) (lf 9371954888128416448552) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321749) (lf 8707628896098669903892) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 1099008064067895404) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1288081174635470870) (lf 116558836432926) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 516127) (lf 1135030259721961548) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 882798996190953514) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 57728185999397) (lf 138553498501216) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 14966833214) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 6567833613938326896676) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408225))) (node (node (node (lf 9740205152083657170950) (lf 810737553325326360) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040583335) (lf 810734799445983262) (lf 16040583335) (lf 16040583335)) (node (lf 103367511432038938879508502) (lf 97865930522636) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549813) (lf 8560226095687728234544) (lf 16980549813) (lf 16980549813))) (node (node (lf 99516071190661) (lf 1008913531800387648) (lf 99516071190661) (lf 99516071190661)) (node (lf 846776247694688404) (lf 8855392013067104190508) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1040479) (lf 103364025581588) (lf 1040479) (lf 1040479)) (lf 3162371)) (node (node (lf 123156108132504) (lf 109962706092076) (lf 123156108132504) (lf 123156108132504)) (node (lf 106115691421873) (lf 9395920908) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040927463) (lf 97867272749106) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 792726454291169416) (lf 6641584554839210524696) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827939109294114947140) (lf 90169080578056) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584177088541573222) (lf 936838887815708708) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3342701))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1044931881915941000) (lf 8264898033328603856920) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 61028197556239) (lf 765686707202113544) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 1062952877159186468) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 110511187370117) (lf 900827138058944536) (lf 110511187370117) (lf 110511187370117)) (node (lf 1071953479747289230) (lf 9297969747952281223198) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1777815) (lf 936852085981970444) (lf 1777815) (lf 1777815)) (node (lf 139104664330421) (lf 127555160834096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954846693886673028) (lf 1144019869408149568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228325427) (lf 9372080991117006307372) (lf 4228325427) (lf 4228325427)) (node (lf 1826975) (lf 9932570644) (lf 1826975) (lf 1826975)) (lf 3252619)) (node (node (lf 319523) (lf 131952938975276) (lf 319523) (lf 319523)) (node (lf 106115624304816) (lf 116008409301012) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577781927) (lf 1062947379332612146) (lf 16577781927) (lf 16577781927)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 9371756720948718764056) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 8707529812508821061644) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 12617826342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13624254603) (lf 878300893987373086) (lf 13624254603) (lf 13624254603)) (node (lf 12953460909) (lf 9298167906335885885470) (lf 12953460909) (lf 12953460909)) (node (lf 6510288921) (lf 12617629710) (lf 6510288921) (lf 6510288921)) (node (lf 16510681304) (lf 8707908135768241799218) (lf 16510681304) (lf 16510681304))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 9298167918430513791028) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 792723705108496420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293455)) (node (node (lf 99517413499013) (lf 123158187999296) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1098994318561935396) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145161) (lf 1098982773421408318) (lf 16175145161) (lf 16175145161)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 12080930868) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 8265096191712208519192) (lf 130304007577741) (lf 130304007577741)) (node (lf 679955) (lf 6272631652368769122316) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 1098971775351849002) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 43432789794823) (lf 1008913530189774888) (lf 43432789794823) (lf 43432789794823)) (node (lf 133052988022946) (lf 9371810772940340330536) (lf 133052988022946) (lf 133052988022946)) (node (lf 1810635) (lf 738671706507608084) (lf 1810635) (lf 1810635)) (node (lf 1711436586065756252) (lf 1071986461069115448) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 972865490711117960) (lf 116558433779736) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 138551351550132) (lf 9298113881832055013440) (lf 138551351550132) (lf 138551351550132)) (node (lf 8929278100447367282850) (lf 103365234393126) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 57727112241189) (lf 17046683724) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 14161428530) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 747687701855387684) (lf 16846250155) (lf 16846250155)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 16107724912) (lf 11208351879) (lf 11208351879)) (node (lf 16040468647) (lf 9297915704756752678942) (lf 16040468647) (lf 16040468647)) (node (lf 9002984002601856041108) (lf 6567833600744187363340) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936101522781798452) (lf 1062946276330897456) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 954862087988478004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 7822230229749414133804) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8389369941) (lf 8560081965106489327636) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 129755123646526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105014166282383) (lf 94569274638376) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 9298167932724164952142) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 11409817642) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 57728185999369) (lf 6198817661073102192664) (lf 57728185999369) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 720654014831771656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823917) (lf 8560081973902582349860) (lf 132507057823917) (lf 132507057823917)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 774702703892070424) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967695) (lf 96766150443016) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 104464611000356) (lf 16175194319) (lf 16175194319))) (node (node (lf 900812293645844612) (lf 954870333587488792) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1450033) (lf 8265006123018195828766) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 7231979437793722482700) (lf 1827015) (lf 1827015)) (node (lf 1040503) (lf 134152230699056) (lf 1040503) (lf 1040503))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 7986470969) (lf 8265006135112823734324) (lf 7986470969) (lf 7986470969)) (node (lf 1585320401457348688) (lf 8707718968091217477652) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 1368227) (lf 109963242962996) (lf 1368227) (lf 1368227)) (node (lf 106115489988768) (lf 116012436684880) (lf 106115489988768) (lf 106115489988768)) (node (lf 13282160193960349040680) (lf 104464342564920) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 7822284261949826400280) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 747685508469276684) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 6567833617236861780010) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624500363) (lf 954870333990141982) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 9372080983420424912926) (lf 16174817457) (lf 16174817457)) (node (lf 1777877) (lf 792721505279934484) (lf 1777877) (lf 1777877)) (node (lf 8389615731) (lf 129754318340146) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573028832560988180) (lf 1144037461594194016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11511056563710483300376) (lf 8265042170506912530496) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1876163) (lf 855774099891798052) (lf 1876163) (lf 1876163)) (lf 3293461)) (node (node (lf 8412526040113757855906) (lf 13422395464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 14161362986) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8855486620552901755048) (lf 1071971071261786192) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (node (lf 6936768500368374268044) (lf 9298167903037351002136) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 846766899294666764) (lf 1728659) (lf 1728659)) (node (lf 1085498367919390896) (lf 8707718980185845383210) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671480971) (lf 1144021519011135528) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 1134999473396219944) (lf 1482805) (lf 1482805)) (node (lf 2056403) (lf 9002749779680795328532) (lf 2056403) (lf 2056403)) (node (lf 139105067245757) (lf 936853188714823742) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 19059081228) (lf 139648178307096) (lf 19059081228) (lf 19059081228)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1098969579281874982) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 31338833174537) (lf 138552290541646) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035269) (lf 1728568) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930667) (lf 6494019616045590200356) (lf 68727060930667) (lf 68727060930667)) (lf 3359067))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (node (lf 12819194023) (lf 774706002426953758) (lf 12819194023) (lf 12819194023)) (node (lf 729111) (lf 8707655913298387664908) (lf 729111) (lf 729111)) (node (lf 16980549875) (lf 882808892869345328) (lf 16980549875) (lf 16980549875))) (node (node (lf 5704458261) (lf 1135014320561684532) (lf 5704458261) (lf 5704458261)) (node (lf 99517816152213) (lf 8265042159511796252716) (lf 99517816152213) (lf 99517816152213)) (node (lf 1024093) (lf 801722101290909716) (lf 1024093) (lf 1024093)) (node (lf 140204578889967) (lf 8781695128555888640080) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843072142) (lf 116559507521576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 9372026976508780085344) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 855780696961564720) (lf 16443547813) (lf 16443547813)) (lf 3211569)) (node (node (lf 97318121824393) (lf 711652309108768792) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162635) (lf 765699906710355976) (lf 59928820162635) (lf 59928820162635)) (node (lf 9298240007368016167084) (lf 801730897383931940) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 9371720692151699734552) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 12617580552) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 134151425392676) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 1134996726496591896) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 9371846796239801221150) (lf 62126769446953) (lf 62126769446953)) (node (lf 1630359) (lf 129751768203276) (lf 1630359) (lf 1630359)) (node (lf 17114783987) (lf 1098976173398360114) (lf 17114783987) (lf 17114783987))) (node (node (lf 188423) (lf 123158389325900) (lf 188423) (lf 188423)) (node (lf 11437512784544570687510) (lf 900818886621462580) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1013431976714764448) (lf 8707908119275567382548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227913)) (node (node (lf 88253503491431971867082756) (lf 123157382692916) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630403) (lf 950356289404665892) (lf 1630403) (lf 1630403)) (node (lf 13282160193960214593576) (lf 134151156957240) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 9371810764144247308312) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353737) (lf 87970325921804) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 8707655929791062081578) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797121270128132100) (lf 1134996726899245086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607913) (lf 8855247895680004816936) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272217) (lf 855771900063236116) (lf 15101272217) (lf 15101272217)) (node (lf 16980599027) (lf 882809985133166648) (lf 16980599027) (lf 16980599027))) (node (node (lf 88520954929289) (lf 86871619387416) (lf 88520954929289) (lf 88520954929289)) (node (lf 172631513350186) (lf 1008911876090331200) (lf 172631513350186) (lf 172631513350186)) (node (lf 1892547) (lf 1062939682751217700) (lf 1892547) (lf 1892547)) (lf 3424537)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (node (lf 6912794631) (lf 950363986791481392) (lf 6912794631) (lf 6912794631)) (node (lf 7449960491) (lf 1099005863165591656) (lf 7449960491) (lf 7449960491)) (lf 3408207))) (node (node (node (lf 1006706695) (lf 13826023502) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 9372080980121890029592) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 90169349013516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 7010564485504485965872) (lf 16443662515) (lf 16443662515))) (node (node (lf 927828394254614662) (lf 954870334929666092) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 29140480991253) (lf 9371900844932887904296) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056347) (lf 6494019607249497178132) (lf 2056347) (lf 2056347)) (node (lf 139104127525053) (lf 13154877508) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 156136825323532) (lf 105563719991326) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592287) (lf 927851479636213832) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 93469226237994) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 26940786647049) (lf 138552693194836) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 1728700) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722466349) (lf 7010528450110397169700) (lf 62129722466349) (lf 62129722466349)) (lf 3539291))) (node (node (node (lf 9740205143286557491204) (lf 878294296514854936) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040583339) (lf 9297933719155262193694) (lf 16040583339) (lf 16040583339)) (node (lf 778263) (lf 7010564465713276665868) (lf 778263) (lf 778263)) (node (lf 139104664576181) (lf 12617908272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 927847087293972544) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 1080958476085723180) (lf 134702859460773) (lf 134702859460773)) (node (lf 138553499295956) (lf 8707664924895688933396) (lf 138553499295956) (lf 138553499295956)) (node (lf 1148555359906676926) (lf 130857453863016) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123708011454623) (lf 139649252048936) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 116007872430092) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449927719) (lf 1071953479075741744) (lf 7449927719) (lf 7449927719)) (lf 3424565)) (node (node (lf 128104984289445) (lf 8855148807692109463576) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162629) (lf 1062937482117349384) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399366828) (lf 9002812838871671652388) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 7600869289869380583448) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412365) (lf 6493920523659648335884) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 96768163708966) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 878294296917508126) (lf 5033517067) (lf 5033517067)) (node (lf 1369155863667154988) (lf 8265096195010743402526) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 6510288981) (lf 747685508603494414) (lf 6510288981) (lf 6510288981)) (node (lf 135256306680024) (lf 8707718984583891894322) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10671546515) (lf 1008919579315667022) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 8265096207105371308084) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 129752305074196) (lf 876645) (lf 876645)) (lf 3195149)) (node (node (lf 99517413531813) (lf 109964048269376) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 116009483042852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 129754989854828) (lf 15638257833) (lf 15638257833)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 1080947480969445400) (lf 103915728511141) (lf 103915728511141)) (node (lf 131956429430990) (lf 1044923083876270092) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074417) (lf 8707664936990316838954) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11543879818) (lf 864783498371137576) (lf 11543879818) (lf 11543879818)) (node (lf 417811) (lf 7822284270745919422504) (lf 417811) (lf 417811)) (node (lf 1007709) (lf 1098966279941685268) (lf 1007709) (lf 1007709)) (node (lf 1144052860663513322) (lf 1062963868517138488) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 7969714099905612644488) (lf 105563317338136) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 139101174472885) (lf 8855365002464456196160) (lf 139101174472885) (lf 139101174472885)) (node (lf 1925283) (lf 765703206855852070) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 1384489) (lf 14227767372) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 855781791305809970) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 15839002732) (lf 15906726059) (lf 15906726059)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (node (lf 11879669903) (lf 756691603917439006) (lf 11879669903) (lf 11879669903)) (node (lf 134704470204565) (lf 846770197829599244) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 9002812845468741419056) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 9372026945722454507560) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321741) (lf 9002776801278559600660) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 15839232108) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1288081174635470862) (lf 123155906297886) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1040447) (lf 1144037459110920268) (lf 1040447) (lf 1040447)) (node (lf 15906709733) (lf 936842191719497770) (lf 15906709733) (lf 15906709733)) (lf 3309863)) (node (node (lf 57727112224777) (lf 139653010145376) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 720652915320127496) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091627) (lf 792723698129174564) (lf 139104396091627) (lf 139104396091627)) (lf 3440993))) (node (node (node (lf 9740205152083657170948) (lf 878300893584719896) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16040386703) (lf 7600869293167915466782) (lf 16040386703) (lf 16040386703)) (node (lf 1777875) (lf 1062926485121597452) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 8707800048277673082928) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 1080969474624847936) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319574692) (lf 9298113870836938735660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778271) (lf 855765297222058004) (lf 778271) (lf 778271)) (lf 3187075)) (node (node (lf 1008911880453079192) (lf 11543347244) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9396019212) (lf 106115691421857) (lf 106115691421857)) (node (lf 16577798375) (lf 103366039699506) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 1044931881915957412) (lf 7084306412609045069848) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 6494001586253917896712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13503521126143666995278) (lf 1044925280483213348) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3162479))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9297915701458217795608) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 792708304966385672) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 1098981674178215972) (lf 16175194343) (lf 16175194343))) (node (node (lf 110512261243017) (lf 89620398833688) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731369614) (lf 9371756724247253647390) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1728711) (lf 1062952875548573708) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 8781713125362212110384) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 954862087250813074) (lf 1144021520621748288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825623079) (lf 864790089602433076) (lf 3825623079) (lf 3825623079)) (node (lf 1843297) (lf 1062952876085444628) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 352291) (lf 138550008840236) (lf 352291) (lf 352291)) (node (lf 106115624304800) (lf 116009483894820) (lf 106115624304800) (lf 106115624304800)) (node (lf 15503777959) (lf 1098976176351641650) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7379562404179991855128) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 9002677717688710758412) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 8707718977986822127654) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403045515) (lf 864780749256523806) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 9371954882630858309662) (lf 16174686381) (lf 16174686381)) (node (lf 5973286937) (lf 738678309751390228) (lf 5973286937) (lf 5973286937)) (node (lf 16376463576) (lf 8781695112063214223410) (lf 16376463576) (lf 16376463576))) (node (node (lf 48932092846089) (lf 1080987068958376032) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 9371954894725486215220) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 801730904363253796) (lf 1892581) (lf 1892581)) (lf 3391763)) (node (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 1099000915631702052) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175145129) (lf 12751994942) (lf 16175145129) (lf 16175145129)) (lf 3408201))) (node (node (node (lf 10000375941) (lf 12080144436) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 9298113859841822457880) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 11408965674) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1215988393071165446) (lf 1080956277062393896) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1089970077883973778) (lf 8855337967672552390696) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056413) (lf 846766899831537684) (lf 2056413) (lf 2056413)) (node (lf 1711436586065690716) (lf 1099008059235991608) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10671579283) (lf 123155503644696) (lf 10671579283) (lf 10671579283)) (node (lf 138551351550124) (lf 9371900858127027437632) (lf 138551351550124) (lf 138551351550124)) (node (lf 1876069) (lf 855775199403425830) (lf 1876069) (lf 1876069)) (lf 3440927)) (node (node (lf 31339370061863) (lf 116562057658446) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 14966734898) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 7674593222366639472676) (lf 15772246187) (lf 15772246187)) (lf 3408215))) (node (node (node (lf 13355835527) (lf 16912769148) (lf 13355835527) (lf 13355835527)) (node (lf 12819243151) (lf 9371702681051725103134) (lf 12819243151) (lf 12819243151)) (node (lf 9003002017000365523092) (lf 792710503989641228) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 1071953475719856176) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1220629) (lf 954870335466537012) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 8264952087519248678956) (lf 103915996995749) (lf 103915996995749)) (node (lf 761941) (lf 8707655917696434176020) (lf 761941) (lf 761941)) (node (lf 14093884496544365527102) (lf 134153170223166) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191075032088930599054) (lf 98967321215016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117023) (lf 8855446078252865290324) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676933) (lf 801737501433020464) (lf 15906676933) (lf 15906676933)) (lf 3309867)) (node (node (lf 97318121824421) (lf 6346391613663047041048) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772278987) (lf 720657313366704136) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091565) (lf 8707655926492527198244) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 129204227498123) (lf 7822194189957278826520) (lf 129204227498123) (lf 129204227498123)) (node (lf 8781650092566125297862) (lf 7010564463514253410312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 114360215797796) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 900812294652502150) (lf 1008895936929988632) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416605737) (lf 8855301933377975222302) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023647) (lf 8707718963693170966540) (lf 2023647) (lf 2023647)) (node (lf 2023667) (lf 855781789896474674) (lf 2023667) (lf 2023667))) (node (node (lf 2080579607) (lf 1080973874818842696) (lf 2080579607) (lf 2080579607)) (node (lf 4228276263) (lf 8855301945472603127860) (lf 4228276263) (lf 4228276263)) (node (lf 1585320401457315920) (lf 104463537258516) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3514795)) (node (node (lf 1400995) (lf 12080218164) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 122609506451536) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 114359947362360) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 8265006119719660945432) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 765699906978791436) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 792726996664057898) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 6641602578033813061672) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564368537) (lf 801728704534691860) (lf 14564368537) (lf 14564368537)) (node (lf 1024123) (lf 134152364916786) (lf 1024123) (lf 1024123))) (node (node (lf 10330573028832560988168) (lf 1144037463741677664) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228276267) (lf 8855337980866691924032) (lf 4228276267) (lf 4228276267)) (node (lf 1876131) (lf 882795697656070180) (lf 1876131) (lf 1876131)) (lf 3326229)) (node (node (lf 8412490009117514285188) (lf 113263120072776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 1004400585250062384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 13959954512) (lf 1925227) (lf 1925227)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486564) (lf 9371954879332323426328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 7010501415318493364236) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 104465013653546) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892706443) (lf 810742501865848876) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 1144006672785178664) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728667) (lf 90169885884436) (lf 1728667) (lf 1728667)) (node (lf 139105067180221) (lf 12752224318) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 156136825323532) (lf 92369580261406) (lf 156136825323532) (lf 156136825323532)) (node (lf 532543) (lf 9298239982621621616704) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 11141382182) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 57728185999399) (lf 139651802185806) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912455598217) (lf 1826872) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930661) (lf 6567806592340562624548) (lf 68727060930661) (lf 68727060930661)) (lf 3391835))) (node (node (node (lf 22541666164743) (lf 734173610880778264) (lf 22541666164743) (lf 22541666164743)) (node (lf 11476983951) (lf 7822194193255813709854) (lf 11476983951) (lf 11476983951)) (node (lf 680007) (lf 9002803818478277361676) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 936852088397889584) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 1144021519816441908) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573477) (lf 8855337969871575646252) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101305045) (lf 846774596413046804) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 8781713142954398154832) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 9372081019704308629600) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369543845) (lf 882802294725836848) (lf 15369543845) (lf 15369543845)) (lf 3244337)) (node (node (lf 128104984289447) (lf 7600770210677578252312) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921869) (lf 792721504474628104) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994218402152620) (lf 7010564478907416199204) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 7084360455804573614104) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 104462731952136) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 792724797640802342) (lf 17114718415) (lf 17114718415))) (node (node (lf 2885787659) (lf 1135014318682636312) (lf 2885787659) (lf 2885787659)) (node (lf 1369129474381414440) (lf 1080950779504328734) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023575) (lf 130851279847436) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 11945836594) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 131954482479180) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544570589206) (lf 954862082686812212) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1013431976714698912) (lf 8781695095570539806740) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 131953475846196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 1004399484933111844) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 1310776) (lf 16175145191) (lf 16175145191)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 10939990040) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 9371846792941266337816) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069898670280) (lf 103364831576076) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107217) (lf 96768432144426) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 94567463469188) (lf 1135014319085289502) (lf 94567463469188) (lf 94567463469188)) (node (lf 1080969475564863656) (lf 9297969753449839362088) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1777865) (lf 1044923084413141012) (lf 1777865) (lf 1777865)) (node (lf 16980599019) (lf 936853181466918968) (lf 16980599019) (lf 16980599019))) (node (node (lf 88520954912905) (lf 92369177608216) (lf 88520954912905) (lf 88520954912905)) (node (lf 172631513251882) (lf 1135012667535753280) (lf 172631513251882) (lf 172631513251882)) (node (lf 1892515) (lf 1071946882005975076) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 10847144904496058220550) (lf 138551887888456) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 14161412144) (lf 13893181639) (lf 13893181639)) (node (lf 16040960235) (lf 15570567272) (lf 16040960235) (lf 16040960235)) (lf 3490127))) (node (node (node (lf 2617319431) (lf 14227767331) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 6641584558137745408030) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 6494019602851450667020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 8560090987698906873904) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 1008900885470511148) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 8855446054063609479208) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 6567806583544469602324) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 13960183888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 156136825323532) (lf 109961766567966) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 8855446071655795523656) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 103365502828586) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 1540191) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 8707628904894762926116) (lf 68726792233005) (lf 68726792233005)) (lf 3318163))) (node (node (node (lf 9740205152082650513412) (lf 774708756306296856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040419471) (lf 9371720695450234617886) (lf 16040419471) (lf 16040419471)) (node (lf 974919) (lf 8707664920497642422284) (lf 974919) (lf 974919)) (node (lf 16980549861) (lf 8707718983484380266544) (lf 16980549861) (lf 16980549861))) (node (node (lf 99516071190675) (lf 954868685058244672) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 1144008871808434220) (lf 134702859460757) (lf 134702859460757)) (node (lf 794719) (lf 9002812830075578630164) (lf 794719) (lf 794719)) (node (lf 1148553160883421374) (lf 130857722298476) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454617) (lf 98967589650476) (lf 123708011454617) (lf 123708011454617)) (node (lf 1441187619047669808) (lf 122604942196748) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986798631) (lf 1098975076840013872) (lf 7986798631) (lf 7986798631)) (lf 3522869)) (node (node (lf 128104447385737) (lf 9297870665461944008728) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 1098966279136378888) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 97867541135396) (lf 1957999) (lf 1957999)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 7822230218754297856024) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434573) (lf 6567707499954620760076) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 936839987327336486) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154984) (lf 9298113863140357341214) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5973385289) (lf 765699907113009166) (lf 5973385289) (lf 5973385289)) (node (lf 16510779624) (lf 9002866889763781591090) (lf 16510779624) (lf 16510779624))) (node (node (lf 10671546503) (lf 1008922877850550356) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 8855392017465150701620) (lf 4362543145) (lf 4362543145)) (node (lf 876647) (lf 134150351650836) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 95119098552453) (lf 12885524544) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 122606552809508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145189) (lf 1540256) (lf 16175145189) (lf 16175145189)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 11544059948) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 1134990677303197720) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670280) (lf 1062937482385784844) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 9002812842170206535722) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94567463469188) (lf 878307491728326696) (lf 94567463469188) (lf 94567463469188)) (node (lf 942131) (lf 8265006128515753967656) (lf 942131) (lf 942131)) (node (lf 1007691) (lf 10738630676) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 13959299128) (lf 2072701) (lf 2072701))) (node (node (lf 972865490711134356) (lf 109961363914776) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 139101174472877) (lf 9298086860234290741312) (lf 139101174472877) (lf 139101174472877)) (node (lf 1990851) (lf 792724804620124198) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 26940786663461) (lf 15033172044) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1062972119552196658) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 15973220462) (lf 16846282987) (lf 16846282987)) (lf 3473749))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 16040468651) (lf 7822176178857304195102) (lf 16040468651) (lf 16040468651)) (node (lf 9003002018649834406084) (lf 7010528436916257636364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415253) (lf 97868346441776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10403094675) (lf 1135014320024813612) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 9372080988917983051816) (lf 64325255864341) (lf 64325255864341)) (node (lf 8389402717) (lf 6567833605142233874452) (lf 8389402717) (lf 8389402717)) (node (lf 1139544861982818492) (lf 15973449838) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10551960982613777367054) (lf 131951999451166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 1144046255204073548) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 1044928582776586282) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 31339370061833) (lf 138554572243056) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 6051162634893771505672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 846773497975144484) (lf 132507057873069) (lf 132507057873069)) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 864780748853870616) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040583311) (lf 7822230222052832739358) (lf 16040583311) (lf 16040583311)) (node (lf 1827033) (lf 1098955282677432332) (lf 1827033) (lf 1827033)) (node (lf 16443547829) (lf 8781587024572645507120) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 1080971125838446656) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098981675319574676) (lf 9371900847131911159852) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843423) (lf 936830091722686484) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 123158188531870) (lf 113261241024556) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691323553) (lf 116009215361044) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638257863) (lf 855781796473192498) (lf 15638257863) (lf 15638257863)) (lf 3178809)) (node (node (lf 8560081976655523119240) (lf 7379454317788934766616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114897932) (lf 747672308692598792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203907735787) (lf 1062939679261130788) (lf 140203907735787) (lf 140203907735787)) (lf 3244399))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 9371702677753190219800) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 7010555456314998652936) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 12617809956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 756688309476966532) (lf 107212584878104) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176731336846) (lf 864777994974527518) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 2023635) (lf 1098981672567603212) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 129754184122416) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087049461892) (lf 109964249628744) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7986421811) (lf 7600923348458071916596) (lf 7986421811) (lf 7986421811)) (node (lf 12986944728738600517712) (lf 1098981673104474132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293443)) (node (node (lf 417827) (lf 139649520484396) (lf 417827) (lf 417827)) (node (lf 869299194305052832) (lf 122606553661476) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1908841) (lf 11946688562) (lf 1908841) (lf 1908841)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 864774696439644184) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 81373255860236) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 104464745218086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 107212987531294) (lf 11476787339) (lf 11476787339)) (node (lf 12953460905) (lf 9298239963929923944478) (lf 12953460905) (lf 12953460905)) (node (lf 15101272277) (lf 747685509006147604) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 8781713126461723738162) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1135030262339436640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339638497305) (lf 9372080995515052818484) (lf 31339638497305) (lf 31339638497305)) (node (lf 1925349) (lf 90170691354660) (lf 1925349) (lf 1925349)) (lf 3227925)) (node (node (lf 125905692565637) (lf 138551351017536) (lf 125905692565637) (lf 125905692565637)) (node (lf 954873085387358340) (lf 14966620196) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789159081) (lf 1062957274937262148) (lf 132506789159081) (lf 132506789159081)) (lf 3424585))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 9371900836136794882072) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728707) (lf 6567779557548658819084) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587504) (lf 1062952877561839658) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1216014781350232070) (lf 1134999476013858856) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1089970077883973778) (lf 1008898681950797864) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1810587) (lf 7010501419716539875348) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 15838576696) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 131951596797976) (lf 10671579275) (lf 10671579275)) (node (lf 138551150149804) (lf 8855446067257749012544) (lf 138551150149804) (lf 138551150149804)) (node (lf 7315726437) (lf 1044926383753330726) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 26940786663433) (lf 123159127523406) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 129757338239032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9224444023324234301610) (lf 8560036937906308562980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 11208417415) (lf 16913031292) (lf 11208417415) (lf 11208417415)) (node (lf 16040583345) (lf 6641602572536254922782) (lf 16040583345) (lf 16040583345)) (node (lf 729171) (lf 846773496364531724) (lf 729171) (lf 729171)) (node (lf 112434676543674628493180980) (lf 1098975073886732336) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677893651) (lf 1008905283517022260) (lf 1677893651) (lf 1677893651)) (node (lf 103915996995733) (lf 9297969755648862617644) (lf 103915996995733) (lf 103915996995733)) (node (lf 8389369933) (lf 8781442893991406600212) (lf 8389369933) (lf 8389369933)) (node (lf 14093884494345342271550) (lf 130855037943876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9371954912317672259668) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 96767761121328) (lf 15906676901) (lf 15906676901)) (lf 3326251)) (node (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893197963) (lf 738678308946083848) (lf 13893197963) (lf 13893197963)) (node (lf 139104127590573) (lf 9002803831672416895012) (lf 139104127590573) (lf 139104127590573)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3228021) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 8264916047727113371672) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8191291231262545068174) (lf 1044909887320424456) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 9003074047650059616292) (lf 17114718443) (lf 17114718443))) (node (node (lf 900812294652502148) (lf 1008913529116033048) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695672361) (lf 9298023791147809767454) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826967) (lf 104463000387596) (lf 1826967) (lf 1826967)) (node (lf 2089207) (lf 936846584397103154) (lf 2089207) (lf 2089207))) (node (node (lf 204823) (lf 1135017070347386952) (lf 204823) (lf 204823)) (node (lf 11437260579666500304918) (lf 9298023803242437673012) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 123709622460577) (lf 107762072190996) (lf 123709622460577) (lf 123709622460577)) (lf 3178761)) (node (node (lf 1466531) (lf 113261777895476) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 129757338665068) (lf 614467) (lf 614467)) (node (lf 13282128667113555558440) (lf 127554087092280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059301) (lf 8855301930079440338968) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 792721504743063564) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 846773498377797674) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5167489035) (lf 1008913529518686238) (lf 5167489035) (lf 5167489035)) (node (lf 132503030833321) (lf 7084360464600666636328) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272265) (lf 87970862792724) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 134153036005432) (lf 1040507) (lf 1040507))) (node (node (lf 10330573028832560971784) (lf 1135039060579942512) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8254906411) (lf 9298059838636526469184) (lf 8254906411) (lf 8254906411)) (node (lf 1925351) (lf 936838893184614436) (lf 1925351) (lf 1925351)) (lf 3375385)) (node (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 122607358115888) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 1062977066146562152) (lf 7449976939) (lf 7449976939)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 1335372) (lf 13221798021) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 9298239960631389061144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085497268139327664) (lf 129753781469226) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671480967) (lf 107213927055404) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 8855364989270316662824) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056395) (lf 6567788569145960087572) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 936856487249707076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 19059671060) (lf 94568603549726) (lf 19059671060) (lf 19059671060)) (node (lf 4362592287) (lf 9372026958916594040896) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 792727003643379754) (lf 7852630117) (lf 7852630117)) (lf 3227941)) (node (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 129756533588076) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 765702100364902436) (lf 68727060930637) (lf 68727060930637)) (lf 3440987))) (node (node (node (lf 40134926082057) (lf 878288798956634136) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040419495) (lf 8264916051025648255006) (lf 16040419495) (lf 16040419495)) (node (lf 974931) (lf 96766418878476) (lf 974931) (lf 974931)) (node (lf 16443662517) (lf 1062952877964492848) (lf 16443662517) (lf 16443662517))) (node (node (lf 5704425477) (lf 900825489529700416) (lf 5704425477) (lf 5704425477)) (node (lf 134702322573461) (lf 9371846803936382615596) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 7010564470111323176980) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678942) (lf 8781713156148537688168) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047669808) (lf 950349690724188172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 1044931881311469616) (lf 7449944167) (lf 7449944167)) (lf 3309873)) (node (node (lf 128104447402121) (lf 7822131139562495524888) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 87970057486344) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399415980) (lf 7674647265562168016932) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 59926672416811) (lf 7379508360984463310872) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712209) (lf 720657313635139596) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017742) (lf 7674638259462424887334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5033271307) (lf 1144021517937393688) (lf 5033271307) (lf 5033271307)) (node (lf 11216124835161333661736) (lf 1134993975838081054) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9076798002143725928598) (lf 134149814779916) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577896681) (lf 855787295239290930) (lf 16577896681) (lf 16577896681))) (node (node (lf 10671562903) (lf 138551552344140) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 1135006070465986612) (lf 4362543157) (lf 4362543157)) (node (lf 1013431976446263456) (lf 8781713109969049321492) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326217)) (node (node (lf 88255274414891845003001860) (lf 138550545711156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 950357388916310052) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 107764757299268) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884139) (lf 954846689524023320) (lf 130304812884139) (lf 130304812884139)) (node (lf 123159329751240) (lf 855771899526365196) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507192107185) (lf 801734195918815274) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9463480452) (lf 1144003926154002462) (lf 9463480452) (lf 9463480452)) (node (lf 1466419) (lf 9371756729744811786280) (lf 1466419) (lf 1466419)) (node (lf 14564270233) (lf 1062937482922655764) (lf 14564270233) (lf 14564270233)) (node (lf 17114816755) (lf 1062953972912341048) (lf 17114816755) (lf 17114816755))) (node (node (lf 119307817394313) (lf 94568200896536) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414197357364789290) (lf 1144019866924712000) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1990891) (lf 1098968479770247204) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 15503532199) (lf 139651399532616) (lf 15503532199) (lf 15503532199)) (node (lf 15503794375) (lf 14966718512) (lf 15503794375) (lf 15503794375)) (node (lf 16846266603) (lf 1071986464424575084) (lf 16846266603) (lf 16846266603)) (lf 3375445))) (node (node (node (lf 2617368583) (lf 14228414548) (lf 2617368583) (lf 2617368583)) (node (lf 11879669927) (lf 7084306415907579953182) (lf 11879669927) (lf 11879669927)) (node (lf 134704738771141) (lf 6567806579146423091212) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 8707664940288851722288) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 1008913530458210348) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 9298167911833444024360) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 765693304271880212) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 15570796648) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 10603823134) (lf 1302559) (lf 1302559)) (node (lf 69823350956063) (lf 1080987063388209228) (lf 69823350956063) (lf 69823350956063)) (node (lf 7852564517) (lf 855777398426681386) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 31338833158153) (lf 131956428636256) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 1827004) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 110016824881924623630630956) (lf 93469494558756) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375457))) (node (node (node (lf 79791760605869319544422404) (lf 878296495538143256) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819161231) (lf 7084360459103108497438) (lf 12819161231) (lf 12819161231)) (node (lf 974871) (lf 9002812825677532119052) (lf 974871) (lf 974871)) (node (lf 16980549845) (lf 104465416306736) (lf 16980549845) (lf 16980549845))) (node (node (lf 117108257235091) (lf 1008911880586788928) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 8265096202707324796972) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 97866467393556) (lf 778319) (lf 778319)) (node (lf 9408965512754617893054) (lf 134156257230956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 105563922088088) (lf 105564659515436) (lf 105563922088088) (lf 105563922088088)) (node (lf 175926222979120) (lf 116011094343692) (lf 175926222979120) (lf 175926222979120)) (node (lf 6912794663) (lf 11812470832) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 128104984289417) (lf 9371657641756916432920) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 10738532360) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 103365099323428) (lf 69826572574799) (lf 69826572574799)) (lf 3309933)))) (node (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 8264952076524132401176) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 666609714423037964) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 1044926379994841126) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403029131) (lf 878296495940796446) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333661736) (lf 9371900839435329765406) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5973385241) (lf 792721504877281294) (lf 5973385241) (lf 5973385241)) (node (lf 16510779608) (lf 104465550524466) (lf 16510779608) (lf 16510779608))) (node (node (lf 711652314142883974) (lf 1080980471888609364) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543129) (lf 9371900851529957670964) (lf 4362543129) (lf 4362543129)) (node (lf 942183) (lf 747687708834709540) (lf 942183) (lf 942183)) (lf 3162383)) (node (node (lf 125905692598437) (lf 113262583201856) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 1062965521542905892) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241481) (lf 936853186835775550) (lf 15638241481) (lf 15638241481)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 13087637548) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 1143997876692156440) (lf 130304007577765) (lf 130304007577765)) (node (lf 131956429430984) (lf 1098966279404814348) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 97867943788586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11543879812) (lf 954870334661230632) (lf 11543879812) (lf 11543879812)) (node (lf 133602810945683) (lf 8855301938875533361192) (lf 133602810945683) (lf 133602810945683)) (node (lf 12765696389844770111562) (lf 6493992585651732906004) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 68727732084845) (lf 1062977062656868408) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 972861642219094152) (lf 10201169944) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139100905971885) (lf 8265096213702441074752) (lf 139100905971885) (lf 139100905971885)) (node (lf 1990819) (lf 801732003874881574) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 31338833174565) (lf 16107044940) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 1098994319501459506) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 16375873652) (lf 16040943819) (lf 16040943819)) (lf 3490133))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 12819243175) (lf 8264898036627138740254) (lf 12819243175) (lf 12819243175)) (node (lf 8117540287063797563540) (lf 8707628891700623392780) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300565) (lf 936845484885475376) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013707411) (lf 1144021519279570988) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 794717) (lf 792714902036152340) (lf 794717) (lf 794717)) (node (lf 2089087) (lf 16376103028) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 138549069316126) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 1144052852273938508) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 1062942981286101034) (lf 15638241477) (lf 15638241477)) (lf 3162411)) (node (node (lf 57728186064937) (lf 139654083887216) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 630578718380752904) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 7010555471708161441828) (lf 139104127639725) (lf 139104127639725)) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 878307490654584856) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697633505422) (lf 8264952079822667284510) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1777863) (lf 9395699724) (lf 1777863) (lf 1777863)) (node (lf 16443416757) (lf 8707908134668730171440) (lf 16443416757) (lf 16443416757))) (node (node (lf 117110136283269) (lf 1135012670153392192) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 9371954890327439704108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827023) (lf 1062930883168108564) (lf 1827023) (lf 1827023)) (lf 3219847)) (node (node (lf 123158188531864) (lf 116559775957036) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115557105825) (lf 87970863112212) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638257831) (lf 936846589766008882) (lf 15638257831) (lf 15638257831)) (lf 3227961)) (node (node (lf 1044928033423917192) (lf 756688305382555672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 7010510420318724866056) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1098968476816965668) (lf 132507192090831) (lf 132507192090831)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41363ed8733902e1cca825c6910d1a150a824c1431fc9207e410881f0d89411e3548fdca08b1abc7eec3551fba3f9a7c8cf91105140ae27c84df2055410e280836502ce134c3784ffd9ffa1d02820c4a309ea1cbc0ac503f8d721adc2a1503d88921adc32c472b888a1caa81dc82b0e823c2281cc44508c140de1a68372a06b137427a878b0fae20741b9850b0c561b12819c55b0bd540c6056815088bb111422e502f8fbe1f727bdc5b50c663dea816c0df058140ae2518ff50a1140a624f80eb20361cdc4108731204f043c095501b89ca406a812c14f20473e6c3985021821a3e240ac472f8e5e04aa80fc4d91e021f644108737203540760868fd0a03703ac0a750198a020d9c1dcc6090de9023e08e83b9092d02360468009011d405e27786d8a02b04341a78fd10e8220ac3c5831f06e13e9e2ce8fa6a0271d04415878b06e51df62bc855b0ef9404674c8e07059a3ac2807c2b91d314036336867b2017183c3098542a01319bc33e8542a00f1824377500581d63ec62208fb0a0070ae43a383310fbe1e12301c6ad0d8517f62fe86030a85400627a8f010fae20ac3a08efe9fff12e409e4fb589f23ed27fec82b0fad3ed628487d710561d044148fb49fb713e47ed4ffb89d63f527dbc4eb1f6d3f8627e8fe09ff30ae41984fbb893e11047dd4ff79e023fd61b88ff38fba1f7c3c94ff1896a168c3514fef8fae3fb641588289fd720ac4148fe49fd31aa47f3c4f90d160d543714fe589f21a2c1af86e29f6f0d5c7db4fe3894614227f0c4ab09da144a7efc6e31fbb20a4415878b06e13f6e26e8f8d1f82207c23488210fb214227ecc6ad1faf13ec08882b906b20cc43c188210e8605627eac68b06aa3f027d9c4fd1f653f4e410881e9fa313ec1a781589f9f208c3dd84549f9b1f647804fcb8f7e1f7c41286c2878f0f1c3dcc7b910421e927e4c6ad1f8f1b0c7e2c7b51e013eb625c8fac8f77205c3dd4f1b89ca110478d4fc3868a19e41a04f1b8936115478d8f009f8313e43548f8d0dc63efe40f8fbd904220b27ddc45502563ee63dc88210e613ede27c86a91f1a207c4108743105a3ed60ac84770dc53ece2588f989f6311547d7c7bb102e1ce40a74fad82de045c09e4fab8af21bba7d4c6c30a121ed63da881e9f4f1a3c28085950a861ae42fe86ee9f4b111433d85bf0a853e8e32d86c29f4319ac33a85429f3f1f7c3a34f9d9e023c5c0a74f9b90421cda7ccc4ef0a253e5e24a869e9f2b0d4c78483711f271d047c8c82b0f153e3e280868f0de13e3635486c29f173c247c4c14f1f0f1d047c2c82b0e693e0e3478f818cfe1d56255869e832b00ec0ca458580ea1d5440c870e8b0716142c1849680d3062c2c280689eff011405e4f7d814202d27bdc55b0bd93de62dd80a10472083a3f8c2950fe21d3256fc6cf0ac617c205fc5630db102ee05d800b017d2ab656f831d15593dde24a813e85df063c1774f758b663dca287c47f0902143a177c0df05de0b1a7b9c099040d3dc627684609edf12d42d486a09edb0e341fb839e9ed73cec3a547a18faa1e827b4cf490e953d9e06f804502013d961c6844f07393d8e3a687f1052d3bf60c78efc9ec312a424b4f218aba16aa3bec6330b5501a603481b88d4b0134790469d8d3a1204352475f8efa1d7a3f5c8150fd51c6e40d871a8df31be40034f5f8eaa2064407c76905291bf637e8006901b159c2f547f5901e20543fa46ff8dfe20343324f5d8da61b340514f5b901a206c3f44f599e820a72409c38d0aaa113c1cf47098312012c17881b08dbb1c2440946d78dae131436e406580ca125a1d6c39107593d5e03484969eab15e42d54f538f3e20463ff88108baf175c14b8f518fe21fca7a7c6510e0b1e7c38288110cc93d360c48047048a06a237dc5b1030a1bea7a5c75f10321e623fcc71b0fe3206c3b546fb812a0fdc37d45f3831217ca37dc5d90fe21bec3af82068e171c2c3fc4f4990321d523acc189009e15b40d747038e061d627a3c5e91e8b16dc2dc84d49e870a5c7a0c75510321da2798c1891e613cfe3ab876190361d823bec8190ef91c6679d87189e7b0e44027856d07511cae25584628e131c243954f3b90321d7a79cc5bb0bd91e7640a879c9e6f0624027856d03591d3e40a874e8333154c01b81989e6b1714055820e9e67037c163c653058d3cc62b58653058e00340d847e58e061f9429145f385820b0c0068529036117be2f785270be53cbe0c2805703693cb641587409e573cb4795842708322722796cf2b136610744d64f2b937226fc21089aa9e5301542b881b48a1f13f428786ef099e1032793c4fd0962144a792c4ff1e293c8e050822b01693c2e785816d07bb051c01243d787ba11fc1eb4f218722116c2b483ac8b7f16fc2de84d49e3f12dc09f4f1d896e050278dc7d90b2720843dc45918b2614642c84f198f76205c39c4f178e6e1ed641087d887cf0f9c20a470d8e1a1ed2239c47708e61b8a78ac3b508252fee5fd8c05039a3022397c74110561cba789c4b902813c4637181438e8e1f7c41841398286120c09c4f0f8152083a786c56f0b6617ea785c11b028a05b2784c4fb1e05177e2ef85e70a853c1e18b834d05720c4a782c2b905c53c0e1a98efe9e0313d424d84d90a113bfe08881588147027c05184d49dfb037c1624efb8302065277cc045016d) (ReplayFast.packedGroup 6 0x6240d641a9831206a20dcc18b0371145627e85148a2713f4289451189fa1442232c44508c9117e222845e88c7111423143a787220e9a1d4c3910751103e27f840e8a2f13f428b43bb87260eea107c18d041d104627f8410881b13fc206441389fe104a20ac4ff08291bde28086f68ddf140437746f38a021bca164c18f05910b160c782c48583063c16042c3831e0b0a0b5c50302d50596281816482cf140c0b341698a0605a2378c5010de11bd628086f4a07b1ac47c746938d2640f27bcc18d1ef13cd60c68f34a0cb161c34e505f8d3e1a74853868d20c905b6281816c877314041a583b8876f0edc24b505b896a168c34d4fab8d2a3eaa6fbc2dd05be37da82cd0830e852bb63308aec8e831d044159094a08b13f425a84330a2d410627a83212145401e27586028a1313ac27a85090fb21cde41087371fcf13ac0a747478cc21d1a576c44109d62bb27e7c7bf10493f0e2b085aa9f531aa427586c295f313d47d44aed8d8603c47e74a718d1e1a7c351866f1f4d1f7627a90588e8f13ac85f432989ea14220aac8210e6e0552096c96312ee3f0c0968747095612c425a83288f4f13ec0868158825b3f0c3d386b1025a25dc4b18f8f06961f7424c84ab096a0c7426f84f514e20a4c1b78ff30a1129c65088af922122bb23eec6b11f1e0d2c26f84f5063a29c41b7878d0f2620843ef87370fba053c072905b20b23c045064a71863a1ac47c7834b052628441b38a71021a410407280eb20b62be27e1c4b90e8d23660c4905e8e8f1e9c3588f8f0a021a3c377826712ee258c3a388d9052639ca46cc12d0f4e236446d86b10a021a3c377860f0c263e8434f4f038cf21a7a3d3c96312ee0c744bb9045130d1e0e07290388ef3039409e447d8d6a1acc2a1412d92ee258c096847d0902126425c84ab096212d419487790d62401a3bdc8170f4d0ca65758af7141e01bc19491068ef31de41948fe714251de63bd910a825b43dc09647479f861a7a191c5e1220104b609691050b4625dc4b190dd06461d1c57f8ae506a242b434590df05721e0c3c0882110561e343bc877106de0c440de82e086470c8c4b147478ef6261a096c74712ee258c18e893712f225ec252806f09d2043c883812d12fe1cc482d8aef90420394845477b86a244323a3c97712c60c744c3896312ee2bbc27c86af221e1d1c27e84ef0a2210c44be894f12f63c0c27483e10e863e2c41080e50f9a416c25f844112fd1d1e1a884f914de1d1c781828b211d1d1e53783510d5e13e41b4868b1e0604443a187450e8e208440b87df0f061dec4188333062a1ba410281b30bea0a02887c97712c62bbc86b898095df0c741a68aef09423f9c4c34aef95de44363578fe708d23f7a39fc7970e7d442e5098aef15fa4426037910789ca03ac812d025024d44162779078a20701bc4bc51018bb6150a78ac60b1e2943fe35890faa1b71ac486d4829905613e441486e2a1fb13f47cc50db8a02182486d50fb8a02401a7f3c4df09ea1abc2848fe70fad43e627a90ef20b143de35890f58a021a3c80350f38b6a17b2878c4b90d3d43be3eb90ed905620a4871c6af09f20d6c8714fbd9f7a1e0a875c4df21d31abc873c35d1f6b3ed4872c46b08d23c42871c68b0dc543860a7873510561e0486fc6af06b63fe286ec6790d3911862568460a1b70d9c37950d98a06131c1b381669e2b140c0688f1488a7110422950d78a0613bc25981710a25435627e81770a252ab60758fba86470c8c55650d39f361e32868c82b0e823bfa867c0e5219b12ac82d50cb86a642ea864cf7b0dad3ec62728fb086eb0c74149837495c719e433b8ae2a18f062417d50c58d4615f424b50c38d1e1a7a860c0f1029d42d617d90b505f942fe0788fb08e0f001c3ea8706a17b0c741ba50bb89be415e27d905688c31a0c23050b98ab6150a85bd03b0fad3bfe27d835f1dfd42d602581aca1670394056814c8f7f1f7c3df47b190561ec2858c293130504be051907e824f04bc2358126a153140485450af8976053a856c0e501e2416c57b50ab82561ccc3c7505b888a416a854c6090de5201640388049f2f120c7cb50a78d22165434d50a5892e1a6c2d183baa147043c827505b8cee416a83ac49f20e9118622284f108c12fee70c81e317f542862228460a13f0dc47c98fd0a13b3f4c3c6509b89d603a484cd063204604aa84bc6af06ba3c4627c8f109fbf13e47ef507189ea13743549070a12b1cd40a850938e7a1f7c4124f119e220562848c4ad027941de2809076a11f3e4c1ba4f919f220dca846c0e5029d422e39b814ea1131ab47e5508786260cc4842c779210720843c1508188820e64228507f807a02e23bbc82b0eed41f6307907a8f870ec441587c308f141ee34986950a8541e627e8433095e14423cac7970f2941de35886f0a0eb03ac095504989f60d7c824507386760e2a838c6e31fde1422837c34d06e1118607e8460a0db15fc2d5506b81460092834c6b30db1419e3548fe4a0cb16748308542a0c703a40a74fe389f2137c7f187d710561d041af8158a0c3176c35a86d4a0bf15840d54f85829e3e1441450498d52412477f505d89be053a82dc4f108c13f9e41588291fcd416626f8fe29ee311147b850579fc604343f081590e931e5c3a45055863e4112829c4d30db1414640b877aa09f137c2518fe30256)) (q (ReplayFast.packedGroup 6 0x2c0c53a810f220e1cd23dbc4b1093e03ac27281730f6e465c22a47b78f6e1f04796873f1fce44f45394a6992ee47645348ae29f13469439a4ae395ee137c50691870c320ca43eb87d91fda3e6c57190e315f92b8e7c4906315c544e602380b4a0ef156c36b4f89a07a0dec34e86d70ab61b5c358868f21e61bba534c97723b2461c5348f89141e03ac5358aff1f0b13947c290e29f133c043eb8fed14d6407c8718a128c63161c145863094d70d9481e4a6989ca29a45078a6f01d63e2489e4a6989ca3c043ec87db0b261ccc83b89e501d6043c8208455100e04a44b1865b227229a43868a6aa0ef3c043eb901f1e5a3bfc83b868f1425476e0688414a3b325fc8e9d1d3126d475e205843ca3ab1aa457645238a46163a8e9c981130a474607591cc901b16ec40651cf86b242ea581cfe7160547367f391cb9e2e1f728e4c0eb09ca0d6440051c78862182c32651c586363eea8e1c4c30a2147068de86d682570c6c09551bfa1a21f5a8dec6410d3946ee02183aca3730e5426a51b78d160d6c83851b585660e0a8d9c6090de9425684a8328a363136428351af8c0e10328d6c10d212f1a2c84b51938d621a3c81e86ef06f6430c35186db0cea19ac2bc9192a357168434e51a98cc2180a8d3c3630c2a1bd28d2cf2d2279468e2bc903ea343166c81f519f8de21bd486186a30d721adc8cec5790aba150a883cf2d220d466e780909586b21f5c7969094a0ef3bfc5099077069642528ccc0470361465e32d90c2a32b158c8c9c5b50a8546461b186f0a31f16a4351513980d6048c89c8f32a31b0a9c1c1518b835a15fc00481b8a313074c7345187a30e28342518af6a30f127c24d8a0e8c231e8c3a9460d8c2218342a151858776125a8c1c67f207146060788d088f7b044484b43fd88a21ef41fe517f8ad20e928bec3310f0e209a8bdcf17065145e68178328a2ef04640454aef95de1f628bac41709220f6a8b9c3b50819442e3ec8f9b1fa6442a8b8c4bd07f545be412916da05e142a8b5c07d0232451a8b4c3e10f89459e25c915d22cb125409e51638b4a43728b0c5690755457e1d89004a2bb12e48adc5a50d451c3626c849b084a0e643864809901211528acc16d22af032c0678024a2ab1a3c35151539ffa141a8a8c6b1229f1a3c377514d8d16443a8a5d143228d45262d08542a28f12e409f51458ada0eb28a1c11702f9450624a8140a27f045c0a0513d86b2425289dc3b5087544e61cb8452a26f184c3078fa0a26b01740fd43c7873213841e38452a2670d743d3513180920ea2897c49502cd44b62d2869ca257138c076866108a91ebe33b845c8e771ebc39d51298d3a16a42d083a89f73124435141279f72049a370c4bd0dc117fe1f285ff0819449e2d785470b1a17643e787e8a24b00fc0445123803604023dcc7b908a11e0e32d8782a243429c23e86d88a47148c3f443a780860e9a88fc48302d944762b186a0a23713bc28a40bd813a02f288cc4ef2229445e4188f9f02b944562588510a2271b3426a4fef9fde0ca2404c5930fb20ca23dec7af0f791c3622985930fb2141a202c4050c5e1c34404511182360092887c6a90dc544362688414a21742bc361510986ce40f2883c35902b144062588516a17f3d8c77d50b18236038a7a7c4e901d641d41cc8f4ea15b157c1d450a3895240e2847c76f0529413e027856d0361408635886eea00b0f842024fc789be423a7d2c4ab0d3a117481c85a11ed93dce22e903901fe0ea21fcc3f9097a1b127b6c04d07513d3e7dc84529e6712d42d483d909221a82794c55f07493c2e1da83d2903712ac40d4f058aca0ea2415c03f0086117a02fc05f092d20860728462903713b428848198cda3e9240bc4b914e1205626e8fc6900f13d4827480189f640823ffc4e520091fee1688f4e8fe7140c78547ef89d6418a37dc21d0df51f8e18b8f048fbf0a3485841958ab20652047c503011d1f560c18f728fa715447b647d185ce3cca3cbc1cf1e5106660c0819882b713ec0ad450d89ea14320dac1830369081e0c2820687370e341cd439d871a0e721cfc38d073d1156220845488a31104228450b89ea142a371c4f90dc5057627d815c8dcb13e437246e189f21b82374c4f90dd1102627b8408880b13dc202440789ee101a0cbc181032d064e0c081928f0f1e5c3c347758f2e1dd23e3c7df0f8d1cf63ef873c800f20540034727902a1c9a389c8150e251dfe40a877e8a47206c29146fd90361bf23cdc81b0f351d3640d874c8f9f206c3f947af900e1eba392c8170e491dce40b87728f5320843d440d9904203623d6c8210f591f1641587c48f0320ac3c047898f1220023e6c7890fdd1e8e3c487a28e471f5439147158faa1c52394c7ff0e511be640c86f88f9720643fd471f90321c7a291c7e30a4512fe3e984be8f931f3c25f47c78fa212fa3e2c7cb097d1ea63e684be88f31f2423c47258f8e11e2380c7c508f10f8e3d483e281b31c9406c40078e02001a84ac11102b313ec0ac508f8946141e27a8506a117006c162502d822e059a373c4f90dcd3eae2808faa9e2b10bc78a4f99831e40b27bac5011f31204e01c88129e6306147ba42c7831e0b1a176c2ed1e610f9e27f83e6836306240d841af831206ba1d2c39107490eae1c883aa8cb3112432c4f0f831a3c3a071c44b01c506ae0c481aa835b) (ReplayFast.packedGroup 6 0x3e8c14d52a780a601c20a1c1430dd13da67b4929e9653128459450e789d61ab4873529b80aa4a6a952c099040d4a8e2d98206a543188c2b7858ca53f015c94d529d80ae06d294dc57303694a662d9927ca52f16cc944529580ae15c40da51b1893646c2949c4fd0a0605f2948c68b093641c2947c7130ed94a362c6928b8f9a1d72944c09924fb49f414a4f6b9ed6081a943c4b30a25381625c86a286230b64702430f862211dc187528584264a0e0168efaa4ff025493f403380663bea940c3cd1e7949fe2d9829924fb3e8c103527b80ae49ea3fcc2990ff202ca93dc5711e830a647a081b4a4f3146428e85d89d1f1e8c38b4cfd812a081a189c31b062533266648cfd1bf20b4c7474def807a48a2678c2d9059e3762664ccc919e20b646f74cc9859a0b3c6645277a4ee0b641678df0a4ef37f41698e9096a710a4211842b16a538362da85e89a23344470682d91d791ebe25584f10f5d010e1e7855f00860eaa1fec49d07f949d62ad911ca4e7128420f8506814b037405280249feb137c7fa8328a4e3319c6ee82251cdd49be2d086a0a4db1a8409f926b8086157c1e783a89b6f16ec2b382330bd936c66db8d730c5236c2934c2312271499e007801d016949962b285690dad498e7398e07043e322292ad2551c0d4986180925f81be0b22927d25f249e316c10d8c4aa49f0874927525f990a380c10c8e46a4bb002c00d8102a4b7002400a8102a4b304d4043491b8ace06b2486c2ad0705242e485891b121a10a4483491b8856109448a490b924a242c210891aa4af05bc0b347c189361f0292acc8904323922929c17521f949462b581aaa49f08946e8524d808e06a2925ce9f060a389a745c0a31efd397672e8e6905a20b3c1668e8b19d2477c6f44e0f831206346eb4c5198a2383c1118de6a49337a462982231c21491e6dd821d1ac549161968d62a4870b3469c52419c8a0b346eb523f9e6a1704726cf0f09a9323e7268e770426085c10a8e0b1dc6426c647523d861a388291dc08100fa009291ccd8b059a34aa91bc1f103513a4e72e8df504423aaa6f9c3591d3d33d667a8df31cae084c6f84df3842e086c6ec4dcd8036041a67ace3b1c5608846e64cc19d2633d46f982dd198133d616d82d919e93a4e7498ceb05be37aa91ac567035501160228106a46713a40588152a463251c214893ea45f1bcc37a86958d2a40fa916c4db0a0d48ae26d84290a0d48a604e80b6a44f028405b52258c9e102c32352238176322258bc04b08c92b9e025804f08bd2b8657385d10b9e2b82573cb170ba62b9a0aac1550e85487622e921d207148868118fe6a43f40e422e80df243b013408044d19f3e3bfa209c4130822124c268816ca4370114024845e87bb156c0fe411da41e05ac0b4811d07b941ee83d86f4a137011c84d5219a07e41f6378907d0de5485e2518328a42b1abc57552138906124c1ec52118d1641c2907c1450236059a404c4d910114836308839aa1630514858520b8e2a1fb2904c7d90fb9481e0878806a40b102c21d5203807a02da888c11d22214806075849f0e5d47fe86f908323fb20b4871512fa25e144c2408483208544be26384c506ca44bc8fdc3650de147e61b0816a8f8713dc3e151f781d632f2556c4e5021e2ab28fac5cf0d5a1b128f9cf2d1fda438c89e8a84a3e30e646d451ef8a6e17b274bc2b906b23a5a8f6c3630de90ff6270839907f947ae3e388249f973f2c22a512b841e09d435c86f6a113127c2718661211244aa8f4c5d50d89479e2418512a3c347848f491e71c5d47a6109821f18b5479e10c8c66a3c337748f08dd0a3cb084c1108e46a3c7086c73751e1842a312a8efc04b23a715ac0d851c586b235f2397c10d0e5e1e9a8c3c57d0af6125a883c40f04fa103283bc55d20ed43b676f8e9905aa381a575caeb0a0d426e2b38249036142161cc84529f9f3f3c7c65019a05e141a411c8230d8d145621885149ffb0ab412a4fcd895e144a7ddd0ed10390c4e08782b906b61a2c86f908506253e8e3b0876a9e9f13ac0a847758eea25fa57ec31b213529ce3a08efe900f03a440348d18d021b5a44ec70b0bb120f634790188f6f3cec103412b81d204aa3bac93712ee1dd40b987b7130620f488384b111a2472453a889d113e29c2468c0eb09ca472453988d114cd1dd63ba893695d720a43eb4a698b2a1a72506c73d0f091f067fe91b08eeb474c8c38a69141904267cd8fcc820b0424006810485c711543e0877505c529a6534810f15d60c6c1908ae522c6258a575c0eb09ca3eec32d869d0b462bac7a78af095f703ac4034a6982f2043c07584e514d2196c33c8fbb063625d2534c69d0b4a258c19084e520ea1ccc3ed850712f63d3c20d89791e2a25f2506c7b71305234e25a85a307a52346087866123891ede4bb8a690f6e283457d817314da043446888d32326425c57e4afb82e629b457d8fa320922bf28eed00723b33f4c3a151a5904a1cf43f74fa382e629b457d84eb09621a3c356913d0e863f4c7d1869e8f6f25dc3db8a6890eb1f1439a47b782e61edc41e89e510ea284c3dec68b0f7921d63db883d10ee21d48c9483d907a3e160758f84a32f03ac272835f1001464e2779192907b13bc41e883f130e464e25891928f6f24dc0b987b7220f2b8c4a74b03a1a21cd2571d04913091ede07581730f6e))) (q (q (ReplayFast.packedGroup 6 0x43c57e53b58d1e4c2a987c4dd261e4d3a7dcc47f1f714e9608893a4a73f142c780939ea7670c5c1b853b18b461a72414c8290f154ebe35483171fb9312e1118c4aa75b1a4435153ab809606c29d4c5990d454e9e35486c49fc704347f153a58d163c428b6d16d10614e8e2ce869ca743159c0cd85eca73f108c4e251b9888e46e29cec74f00654e6e4cd842b13494c160c79304a733269c23089a080ff01fc78f47298e521e7a9cbc4d908a14e5635693938ba21b129c8c5d11db54e3e0428f1ea71b108c4a0538b8f361fa28ecc3b123b141ae244811920d545062409140a71303ac22a538781d641729c2c00f00420402996c33f26594e0e81c846509523cf29c0c00d0a520b129bfcfdf26fb4dcc1b8537b8096041a1d5c04d07554de61488372a6ef08946b847898f121d728bcd1790f254dd602581a882bb04441a9815ca6e71e347cd90aea6e342dc780536f8d0624529b6c65b12294dae0e3929aa6d31314378536781ca3f9a031c06303714d962b2856308b945c626290fa8e77424c9aa873b22e1424e27585d526aa424c362536386b2415a8e5d1cb1e9d3c3e2dd8f0ea6c31724976821d044638b2076c4e301d9415e26e9056a0b34164199535f86e64d768698150a6b700b40cb535993a626d41cc89c0a6af020407c8138a6ab13a40588150a6a70adc1985321842a1fe297ec5cf26411f7e3ef92fd12dd4d462ea80b118790dde1488376a437486c05b5013a0260562287c50f0c0e10c426184c5081a1244377515f8832457a9a7c4dd065124f649e842112814d361b583431b394d2e30a843887f3139c1fc5349a12605429a3c60b0c8d4d161498376960f0f845834b618c1218545b0534396ce11845924f7d84623df2340c565074919ce34086730a854d06257842d0a214cfe1028332a3b30e5c1e24f71a3b244f248ac4a71ee1145615089768a1f181c21885150a1e14422fec5fd0ddd03b60768914a67b084c703533b8cb60bf28f4c4e723d116163cb80550b0940163408673201511b61f087b10f8a11b48025339808e4c4a8bed17d0c054cde0279144a66b1ee441653338e4a1f22998d26507490cde02581ae830f06140c38336a65f012c98b532d83360c02930d26105f520ae1e6882b075147be29491eea65716ec10753298312063412553278336092a1f2c3e509a93ff60cd8ffca15b0f2c85653258ada1c22991c5bb0bd14c862ea8b009d873b0c6c8531f8ad608f45c44ec3996e048c5f94ebf9cc63afc3118ec2a63b0b34679531b85460e0298cc2ab07154c5e2b381b087d70fac3e253158b920942989c56b035d4c461b18ecc9ec31ac436d44ff89fe0ed47b05067903a3fb4833530f8f6a180a986c2b1070547a635691e88bbb17742a15135a5be066c89a8088a6170d8c8d953098836271289dc36307050f5e1ec913b07ad10462088415076a10fa983c2a307054c160c482f8a60710944d9413b905604ea980c29312e14bfe1498934a5fb0a4c1488962a2e312ec8b846c18b9e1b02318c1f90c6207fa97dc19b03f14be61078527036145961c98447092d39c623d8489027539ae240916499c339ac738844f19c14bde1ed83d50abe0eb297ac05b007a022a20ec429083a271a3dcc44109c21ea203dc7b9078901e603c800100f54b8618082f90ca60b221f3c0cd07cd479e0b4816b098e479a842c4e1210949ee0e4927aa3eb139c8fa512b814e44aa095c10f02550f1e24e83c6a50b16ec9705259842a33f28f1c03f24b1243619c890c8887074c942431185ba0c421f1c21323c5036622180d8871f0e3c1f152138a02484a979c33b1f950eae2b483aaa4af045c92b5269814249a291bc041246d065625890c2830306040ca47d3806a1f4a3e8c18f0fa14b5e25392d6a4a712cc929512f82e644ba8efc2f723bd4bc615b8335040a0944172824ea327464c7d94fb58d520d5c7da52ef82ea3f827b0c4451ec1484e223839309721a3c24b501986c640f27e5c6790dad2376251849f1239233e46788dd122e174c49749158cc23f2a46dd0191049233e46785cf0baa236a467c9150ba2233a78ec4a709da1172775c33907153ba63478e049a033ba473c861f1dd5332e6608d01059a332a488c1f1035924269098f1c920f105c46989070836109448449079222107c48352ed98ca31ec10b8c58a35f0e541c991ae91a70e441c988d2a5d707cc85a52e983e62e3a973c4ab08bd4b9608b8ffea5c73f1c78b90628f831f040ac52e1845a17b296fc19b055a080a96ec0f109ca3e2a96dc67925b312e48614f0b83360bea2dbce0d0bd216dc377442f885e3c2a96bc4ed08bd0eae22d83aaa293166c8a447ff893e1ffa2dec5790b7a150a96ac4b10d931a3c8cf46c18d8212ec36452d3810a16a410152d18012004c05c52cf809215941d646058c0a18042a152cd83e606b2965c27904013d0602b8f408f2f060c3cb52c9831a083c29c80249237011c48d4b8f8ac22e2602381ac970f2e1c5c7822117114a4e5d78223178d2e465c8836b25254b1e17a869ea58b15840fa92c3808206b295ac1ef25694b0629785eca4ff085493f52bf83ee191415a52bd8c820ad295dc3d1011548061909200a5730d341ad835915214ade3a781988df7154437d52b58afe4ace02e81b8a56316c410352af8b5e1762956c4011e194aae01f808aa553) (ReplayFast.packedGroup 6 0x275481e89d309ba26bc4e886ad09ea201c42a885912861f743eb87d91f363f4c7a78fe7272a47d436290070062039c4bf8339121a2f444b587c5012e02cc38e874f000e0664028806d1c0e304c0208086935f12dc4ea8413276a268225bd0e3106240bc345835b0d5e104c4d0885b10ae43ac26f87dd12b2250c1b0816f022e495c0b593f301a2126425b89c515d6107c4d747b58f6a48b29fad3f502d5473607491cc932313ac7e548079322201c20989a1226e47fc4ea519385460e2a403c9910826268442d885712860c6c087940712b2201c1898fd9139e27548c989d2a80f26444a1810f0636104c4d088070626273c89789d4a61310c44e2509589be425278ac6ad06611ece75c83791cd1104ea1789d1280e104ca1d89cf0f66142c19484a1135e168c86e8991062e3e544ac8f15261226ea3d9c7b321de2752a17c7b313aa43bc209943b139e142c21489ba8f67501c20989cf207a0d2ca1789590f6642ec4a145e58bca3472a1dc41309be273a8bcd17906e540168418793905a1b8a209c41312b21e4c3de89d48f271e4c4e986b10826256442d88571f2a0c5c258868f229e1a7c80289908f27104c4ac87931f263c22a1cd00701ca0adca1bc65b05fd50d60cd914903f5436686c9286a8671aa4286536782e212cc9b393d0a8631a2c1aa937e882750bc4ea841313a6435c82a8942a85f4424a03c41313a54e7e7d386b7229d104e1a6841313aa453441987950f254d9e9f981668827104c3c687928827104c7e991bfa00e45d632d81948f27104c1a6906f280e0c5c18e8943132225ac3c989d50f7a45344ac882d022e05c47cd93671ffd1e4e42d88570d1e06543378e0522921ae4307914e88270d34356885b10ae273c26e917d1286457c4c8841320de0dcc18e828b12d61e4c4d784a106521f5c3ec87811fda3e6c7e990e30d8a27542e4881713a24edc7a7897f066602b40cd8205049d1e4e25c828b09ba216c42b85a9010a080c0cd897f0522274440b89d5229a3f54418865b205e3dbc8ba850a8827137442d88570f161e4c7968fed205e44f4871934f12b2275424c8a71082627428bec4dd094645e4a03515f862e0d343568ff921061e3483744138a164e7c20b8412a26f410c4ac92d910b6215c3d989d3226e273c1b192d4a26f1374356865b1ee21b0a84cc6ad22f9408635682b922f91ece96c885b10ae1e1e347913720411c1e89e86ad1e5a40d2203c4070fad15ee36c869d0d3e15ec23e450d863e3f720aecedb1c0e086c72440d5a37e1432061c0e9064a4262057c34f07c213a427d87c5097e1ea439a87490f0e1ecc0a8814f02ba3f44199915f006202bc06a80c31e621c1c3b2542da6aa40ee81d8734a8573e6c9aa542984d205b2a13c67d284b156c34e5423883648b426d87d6a8430a5c3b68703253d507e34786f48cd3155433452a58b624a927b4c3f3077e0e6a7a9c4b30a2d328610885ec8cd3113c7b28f530cd11c1622787051ec901a6169941d0b62086c3a58f3b065a081c04c8ca080cf01a40dc8067092d066616f8198832f3da40cb541d84360662a0dcc170cce30c2a0cc41508714af612092bca82f02d404f8164a82b004c005808aa827187c95754118c3a4abaa07c0d701e51d9e3ae8767281b06d40028206a81736746d283791aed5026269816c88270d9c30a80d10825501e18f906ea04f0c7c8135405828a0592922c175250d049e0939084a2ef04f48bb81388dbb36949228d86848b09145c7466781ae113c32880f30dba199a394c0f30e520e7a9ffd3ff05b20b4c74a53ff9a060b3467b43d7a7fe0f5c21f54039c0e34241698e98a803304c1e08ed2a7ff12d4258843e9deb188c3148ef4a7fb03740a453fb8312062c0fc53f98c2e0a129eccf9b0fb2142a9ead3d527b14fde6c58d53065a35e2821c16f022e1a3c82153f589724fce0a0813d00b600fc05253f1808206be2b081ae9ad735ac1868d64a7df112c2228106a7db0d841c451138da6444a8fcc11702de47e209dc4ad01f604ea9f5c65305850cde17b8336a7d3014c9f3c02900e94f962a385710786189c2c652718a961e5c1cd879b0ead312e9388c4aa14312b48504b8d82ea1dd22e1c5c3041d20a65c58b8d09a91ec6354835720260dcc23b8828880f1ec47f68406a6db13ac7cd8fd31fce4db430153e38e6a20747f3900726db03949b653a38d221a342a18fa127454f869738686a7bf0b9411793cf058a006c97c53dd83aa00ca9edc093016537ee6ed8dfb0392370a9eccd231a4e077c69853d799860b5c6ff5271a7ae49c410f8c84a7af08941108c669897380c6259270a7ab4f540ea81d11b1d4f566b781d91acd34b669b8ca5089e34b22c1c58323090c563458314a7a70a948b4c6050c8d3f2e07488009a3b0cfc7e544db89ee136c8b446e19a3a3b2416c8e1288eb03740804409888a112434344078812101c23a86e0a7a3045c0b8816aa79f0034005822f041e14dc16253cd8052151c1fb83c107354f2e11993169f230d547c88fe8a7930d4c0889012a78f1e5483753c58d1e45729e1c49d15d94f062348fc0a77f03ac40053bd8d1e469a872c31706dd167e2cf8599207d143635790e50a194eee26e850aa7731f647e993b789ba4e52854c36321514e5e24d9396a10b127484250a5a14e42927dac4dd1f6939761658e5c95fb)) (q (ReplayFast.packedGroup 6 0x23440f28db91abe32dc6d390a31d8635240c28095071a015403b870f0df2035c1768d829b7308746548d591aba354c69d83c1279a048c02a87a30e2e01da6b9c1bb0422305c8e18c3d18722f6c46881e50aa230ec6158c33078215c402a812300ee1c4438b8d438f361f341cd85d30b192c5e58b8c349963113c6d446418ae23daa2a2ccb10c8215241088d73162e2fcc02081f1246e2444a1d8f3705e20b942a28d43043a35846ac8d7b995235446a9844f0ff61f4a6a1cda71b7232dc6c18d91006a350a5f9cbf3043a2faa6b9c6410a9208442b3891117ed350e22787fb01620e7a488c041122119063208cb19ac6086469c46ff816226fa320c5490422190458b85670dfe012c6a146ff8c8201ac6588d8902724c92320c6ff1ae64cdc2a48211146e35ec997869d0c8223440f992bd067617ba997c5670d9e0bcc2f891458a6e1a1a6bdc21d266e00a403582111b4e35ec17988d124a23b0c6d790a3037607942a58d490ae201542c7920b00ed35ee10e8cb7266e369ca208db8946f084451b46ff9ae64cdc2a482111aaa1bfc51bc70905e215142b391448dff35546b993371ab200a42a48211195228dc37f94411ac128de99b8d591abe28dc2a882f311a249440dd81e5100d350e99781ad05d607946bd8d89060a350a9c1d28b0b1d4c9609191bca48f1c3c7a48796a37b02c449f4a3780d604e46af8ca91ac2354c6ac812307ee113c51b514584222344014804b035206ec0f28807043a36bc8518d490ae201542c787ed0e2a01d2403cd5f1aba356469d93cd078215c44034d739ae615ac2a482110cfe19dc0d58347162e0aa42f74d738a9208446b98b17095645142318f37009e44a28a2c567009606b40f9869ca14736bc1e08da69ae708442558d7309e215241089247237a17ba6b9d383264a117258bcd9b043a355237fc56705e61b3c92885ef0be206ec30c85370d0e16942268b171ab9169e2d38c2d042630a22d3c21f042a34822a4d43f18820eb410a8d62875b50fca1e82111a9e30bc10c8d691a46159c3848cab00620eb436985ef0be218642da8d73214635d49c58f3d1e6e013c8a283bd0b4e06ec98b844d1ade0b2c17285490ade35942c686510dfe1fa29c5c2111ad2086469185670e1232ac01886d30bde17c48518d751ada113c02882191a4635a410885670e121caa851c5370c320bcc928943b0d0e06ec02780410b4a11346b68bed1ade2c5e2a583c1073a115e9c58590875b30bc10c8d230ace35a410883ad0d9e115c29b85f0875b08442b3870919562c5ca2183ad21463cf2a21cd75195635b42329440962f35d458b804f288235b222bc70905e650ec34393e108ae2b9aa20c44f00a150fe10880baa87b0844a1780bb238550ee17991d2a85f50bc111821d1a9d50be6af82151ae1470e6178c3d042e30b23c7c3710f1e1ccc8134f11a2ae1fca2ffcf3708c511c62559038885f168c1da842f09fe17fc1d0904a88df11c42378f10a2e712bc21691c322e511ce41687430d5e11cc7e846118c22060258bc04f162d200627280eb069e2002888d111092d101e20391b0a81b03ac229540786ae42ea89bc4ed094e19fc78e91371ee54fce0cd82fea71313949c4531b86724c6a0a6c4e501d605329c9c5a907b54dbe25881730a2d4da60b990fc81f712cc27785110cee1ebc86680fb26cf42b434e535b829e1b8e39a8f9b1fda1f643718469065134762ef8d1ca62304e473583d11c090f1e34e90f10b0e0f1a984c6910d1a177a916c081027d479633f90a0a1b3045c0b890d8a31f0d8c25c919ea26f157c34d43db896a0f6a860c11726cd0cde2b58336a0d71a3c9b48f269f7f15cc2d9940c8fab3d2479d8f2f0a3a1f52245c48b08fe124c242918703ee0f242d54f6b836a4a2c2c54f5386ce034437b84cf09a61054249816c9c9b045407a8ffe878f39ac8a080e500d60f1a35acf350b7639321d4c33b0d0613c49b78f1d0dae1b6407f85650d6a0ea483c85ec9d5f128c701c7dd0fb604ae399812a813f027c05b4df7859a3aa26eec5b1096e02547b54dd183ee04e26e5c66120411f7e3ef897712ce0a3c4d2405f8232017a5bdcb7b1a4533e610e8dca96f7353c10c8c2e8aaf155c9ad4b798316063414149d5822a41aa4e9c3570d523f7c4e8c477213d0f8e4e891e507c638ba4e8cddd1c06085c6e849cf895613c42bd49c59d62381c0df8e22937718ec9cf49af828e05924d0c00d059125fe67c8df71d5d23460f988d88bc31784468496b9c0a157496c4959862e3e524a1c4e52181216e0b88f5290b312e48c7485789be3e2a42ac02b0a920f04227839d100f4e2c2c7471d847648da25bc553044a00ca209c4eb272501b61908eb080a3014420989a1100e01b41518eea81cf3efc8fa405181ce275402889cf082626840b9817512b246b44a140e788262684403806d067201444e7912f12b20d642099311134101b64bf8051139e201c20989a110b6215c258808713a61ab4275806d0a2e26ec05d91e90baa02c440e8b7b16f2324c3e285ef07c24c22036c85710b6104c4d0880700a2273c04389d302e605d44ac894300da0d2c1ae92d513a9021e25884ef06764bcc33c94270af501b627586ad0f4e1d0c7cd90831fa63d3c199821d0d89014602884b713aa104c1b189a080a3104c4d084b713aa44dc20989a1096e) (ReplayFast.packedGroup 6 0x7cc16582e51ace32ac6ba8d650246113c2c4c0d70cce148e2ea87288a3f0024122821d042e084428f852317da2f6c9748bf08a470844962943f187500e63e585fa80133674122821d042e358c1088009078200e44848523017630ba291c2f10e3a02ec5ed403980120f041de8d9d048a085c6b18039194a2f946578cab03e2010438e808b05ca01746568089860a329a01ccd63048a00e40048211043a30a41e08be7077a161c01e80b50026022422bce6b1c0900e62e4803917e6419205ec72b143900e600483c1077a3674122821d042e084417980391aea2fd405e8c3e807300241e083bd048a087410b821100722fbc6b38c33017b07c40208db88073113c6ce82e5059600e400483c1077a1544122821d142e50fc5ed8c3103e21fec046839f02421754a0d40099b3a091410e82171ac6084405e80091a4630bc0238f4d28760b2c1788d750b1232aa004c0bd1b3a09142d881850422147c00480471e9a4c7c0d682cb05e20b942928457256616442918d85060a364a291c551071a16246568caf0ca215c40e6852288af147c6ce80bd00123d3417282f105964c7c2c78bef08ae2fd22c7c51f1b3a02f40048f4d05e20b2c98f87050b1e1642382c0bd0a3e002498f8d9d1e9a0b9412f87051b4636141818d928e0b02f428f80091b3a3d3416582f105ca115c9fb4009848a367405e851f0aa208742e482110e0a2fcc0d4871d035630fc004804b17b6149460b87a30f323d243cb81b918551c1616582f105e6305c2c48c3e88af16245f28cad0ca2115a2c8cca70b12352a2c7c1cf0b21147e6b18245043a50fc61440bd8aa2091410e8d63042206ec28f8027005e1c5c3ae85710e0a30a405e858f19311c1638b875d0ae206ec2a8821d03e2163c38247178376154410e82171a462fb40f387171a7a15c42c7d3831e5d147e6ce8245043a085c6b182110b1e147c2b887571a4630bc69e804703ce50ec6b38bed1aea115c16582dd05a2466465587ed1ac91d5e2c785710a3e3674122821d1ac608443ae875703ca350461580472876352c22b82cb05ba0b448cc8ca71a7e1fb62948efc8eaf358c2c785710ade201a2c7c1bb1b3a1544122821d042e358c10887570fda348c6178717008e1c14a1d8d7510aa163c65587e905e227f23f6c7570fda091410e8211102207946158669193520466b187570fda32641308d1e8eaf06ec3ab8245043a358c1088f2f142e20440f28909817630a2408c0bb1855201e68f82631a691d763ae8be903ca2f9a3aec1eb03e2347a3abc5510eae350c3ae47ed83761644122821d042e358c10887050e2e07c46148c990f3f00f405e47178422348c6178c9f008202f2382c21117ce2f6c5f18669808e02f22c8c571078200bc2a892710f2e174c9464589807215443d186690e0a1e842e8851f0fda162222bc551005e078c22b839b0baa174c3318f5b0b21115e3cf87a110221fb433185d10b2109166a987171ab2154412283bd1ac634842e48211100e28dc6b08d5508ae06a40d5804b008215846548beb1212357416e81e3024627e251bc21117e615ac22b81ad008e2c5a403cd5503761c5c6ac8551048a0ef46b18d210b92084422b8a1717e6234438e81e51ac235745f58d3b0ae2201c2c78855185a1fa4654804713f9285e2e4943c8f4700e47b2445788ae0bc401c8ca88e2f358c69082110ada013c79b81b11aa61e8c5f581e70e2e34ea3d1cd531ac6348402782110ada3cdc0dd8245077a17243d18d3b03ca07a4a178d4f1aba470c3148d550b221c243f68ca90e2a00ac0918c9c8f47358c690804f042215b40d88717860a35441728d54848b358c69087a3048a358c690871703e635740f28d3b0ae235ec2a381bb0b9235545f583c1005e0e5c108845717e6358450b804b146e163c61687e913fb1e6c761445785e20bcc6548d6108ae3d9238bc2451ac634842e482111e6e35642a887171aba15844688b8f035a2c5c616804b05e60fdc6548d6108ae204a38bcd631a42084438b804b03520bc46aa47179af62fac6b18d2104223cdc6ac83c1005e154412285c919521c5c58b8c2d07ee4f344fe800d08ae49440d58d610a522c4c16b82c51aa1285e6548beb1aa604e409182dd142d115e179845693fb3cdc6ac81a92876115e6b0844f08ad1c5e79b8d590aa2011c98f81a91ac2113c7b28d5508af0b946a887fb1aa509166bd8beb1ac634842e48211285e353c8e180471aaa115c1228f37035235746ac82f1078207846548d530272048c4fe44578422358c69085c9285e470c0238d4f1aaa50ec6b0854f1af62fac0dd87170e120bc42b0856d1aba35641e0862908ae3b0e01783c1073a1134083801b1efd1c5e6b18d211af62fac65487170f473cf46ac4717805606ec1088d631a421724a1791c3008e3554a1d8d610a9e113c76187a30e2e354c09187fb193a35441e082e51aba15848cc4ec3805608446b18d210b9250bc8e180471aaa50ec6b0854f1eca204c1e085d51aba15840d88d5305960b9409186671aa135ee2e4943d1ac6348410892c51aba151c02085c9246e24440f8856b0ada35846ac8db9162e30b417282f11af536e6a0a80b49b4f15c402b8f6a9b0707b48364d738ae201547b54c9d80ee014c05e8c9c9ac7086c6b14bf3842249448ef856b23a646640dd8027009e01046b9942f17e6)))) (q (q (q (ReplayFast.packedGroup 6 0x221c20d84db0fae4eea395c16107221cac26e88cb112e0d447ed865b21c64844416849909363e6c497888a91971374356853d004612e4164891f0fae1f643f08fed1f363f4c3ca86c50d86438c32d8d21124646a4476834d09ba3d3c0a7906f06e6088c072831d11be0bfc0cd88ca9a430e44497d08d08c5247e26e86ad07223c0448f87350e7e1e047f688270d860d34871865b124634847fc88ec923f12e426e8391029e03944358fd50cb6118c028472b8e5624c48718831205e137c472c8530a16108c48389dc917f214c211890711211cae42983910f5e1cac48e84df0d5e438c8ff8fdd1062239418e902f117e142c8b18de08e573c043eb8fed21c621aa239c391123e1ebc49744338866234a0b0c1610e5511be1a8847308de1ea26f0c423123d2486496900112451cae39589fd20aa24761c889230f5e24c246ec39112391cae4fe86ad0e5650cc8be892c8e57048470e850d12450586090836b02c2237449088b50e561f643ee88af1c3a1fbc455472b87223e6c7e9901b1fce401c39588aa9243140409083910022008c35887af0eae22ac08184ef01d605ec65e48dd87220d3c46e8921100242ec48ec9290f5e2472490c68f0a020484258881091bb40743a18fd3237e0d3c82b901d0e863f4c7cd839120363f9c803891d0e57039432d872a82c327f40b047efa2ea1ffa0b0ce310d1e23746f0831f069a41bc3c5878d0f023e6c7e9816112421ab42758f151e9e1fbc80383330d8a0af404a821d1c3716c42a787b78cca1edc4054161a07a05847d948dd9c62247446e8e5f1c36248272fd17d123938c634784ab0a0245941c887af02420dac00880231f0604041a1845f098a36740b086f09c3b0e44008802325ae3c7433f810081db127c0764e1ba07a0d2c18f8ff49c2f045c9094dff8cfe34826fcc3391ff934862568d209997330466582cf05a637fa6f0c4fd096245926e2c1f527e136e618d8cea9b670d941c24da381d634226c2c49d0e8d1d0626f838906961d043d34c6998d2087c10c8e3098d331a41098c5c9b0301bc8124d7b84762fb26bac4f108b9178e05889c28bbb178c2ee4d6d89de14426b2cf452065358e02582f10351155e16d85569ac312c434d4d5d8fba03a48854d59845e0b9497c4d5584e20e0a6a9c5b124b10fee27b83e10f8a0fea62ccc651892084c62c4d51a05e4eea6a7c0fd21211e663cc83910f5d352e9a78469221d1e6625587989a8f2f6c69fd0c7216926be93b8cfe92fb40bc3ee497583a2386a203c4230bee101a07ac07d01ea1b9e0129157135d0ea64c286e70751242606884388dcf3ecc0b9897702e224248829119085a24dc18f898312fa44244c3868b06aa17dc37393c7106524267d98171126e3ecc0b9897702e20c7c484897512c602348818c1092eb19dc2778fa49213043c7d9817312ee0c7c48480508753261469f897524a60ea41b58d438b121dd24bac9851a7e253c4bb895902ee25d496d87bd130d34fe7d98984987f0da41a68da4875305dc1d48c3e9a7b06fc73040af8d5e02ba69dc205066934d678b814a9a4303f42314d1f8962456a65ac67f12291eae91c8d7c87f71eac1fd4c9da3d647d24bccc9d12f1327e2fb868b0dcd32767e68c9d09de261430c84ef0bde36ec2e7897a993b41144c14c9b84d20e2264cc4310a2d30fe0bb836b0ee90f4e25890790866168c7f884ed0d3a12441e94ae795ce474a2b4c18b031207ea1edc017003a034c5bc43d387a60f6c2b491ba8b073d5c2c1407b893a0e6420c83b100f530ee34e80ff21592ab618f8aac987305d4619c36320d530b640d89151e3a01348564c2ba0ba3e1c0ac4bf587a210fa5f9c68b0d5e437c7de86e88c0345742d282a92746176c300864697e3351c0ec8d1e97df1a442ca86a297db0bcc9284be98d221a345f44beb97d6397c70e81bd1bf12fae5f58de1038a37125f5c1bf03a2385a5f4c64f232a19325f3c2ab27d92f8e3bb8f068b1313c422287af0cee433434e87550722157c0269385091a1a4434684750a8611f42c44bdba4be0b24180800d25992c5e97582fa942f19e450b4b13813a3be251bc4f1095619dc82f4a17a3820e2a4fec31f2051242680d8855a04641d2408c0190046047c8b2459f8d1e12d42cf86a2900f387c0ea8e148ff71a3ca0f91a30de11fb6347939f1c091e8e347918e8f331ebc33b84f124ca44823aec16b02d2125426991fa8eaf007c011814923711ca686f87850e7a250a38bd23524a21b5a382c4e5277d199e0bb8fe08c6f0dbc7f991b08b2311a4843458fa09a409a2c4cf450da9148e2ad86330bd5147e02b8f2f018a1c8c3ad43ad8b6a18dc2f642458abe44c2004cd631a720024122821d042e147c1d68d6d18720844023943b25d21a721d6c51f048a085c1d6804f042215b40d882e51e6e08740f280bb186630c41828c2a8a3f172410880bb162d02f62b8858d25163cba004cd631a72147c0048d9d048a087410b82110a4635bc61d8d8f017a1c2417885291e9a07946a38efd060a360205ec211008e50ec6d98d8f005e01ac1cb8cb50272048c16e844f0b12360417280bc8b13113c2a885888a47147c0178d9d0aa2091410e82170b9208442b087090b1e470c6198c1711a2048c16582f305ca30fc618844f2836035c291458f84221584384802f0aa2011c5c791992876) (ReplayFast.packedGroup 6 0x128c2c744f3a3ea107c4128467205e48aa22fc4f10722004401184f308bd1f1e1b292568d0713ac7f3873f104e180a279c45d0d06040220fc6ad09ee0f8464e434f9c9239cc10b8eda82174b5c8ef8f1c81ab13cc4358853069e042c20f80d489b70ae467b441f906e217c26d8a6b10ce107c8e68846883f128c7c1805101d63ec47f3865b1f36430c3ec84b51f8e107c42644db906e217c26d8011004605e43e388471f06014408191f68f8f4b8c21193b510c517de6658cc105a20b549eb44f389e643e41a7885e89e720dc085c34f10a613dc1c884b901aa136c08585032086045c8b2868910d61abc1ad84f30dd22fcc41688471bfe014422087a907c22142279d04310d6214c2fb87c910c5042e41d810b069e217c875886a8217042c06a84f30f0b0d8c98344f381aa4064008801f016a14e410780d5021613cc3c2924f107d1e1677480110a5606b40f9913a8d771a3c8f644f38a7214ac2f84289898a453a085c0d505120d8c279810b0512035477480230a7a0b2429c941f071240f431d852304c6233c35d8e9b1d6e0c1471246bb86b220ea279c01102160a2490980d51dd2008c29e82c909720d3c29c839306f604cca0f903d0a460d1c7c193b50876233c97b890b1d423b841818eba82170a24909868f01aa042c25c83910a7a14ac19e83390d0e13cc1bd81310de2131422f44f381aa0a24239c36305460e22144c10b003e008c0a4834f09b603544298873051211cc3c2887706f213cc77587c7227a400c43d44f38a7a14e435d801f004605241c884f290ef14f429c801f0046052443982890d760e441c4887709e70d1c6ff82f51ffe123c27991b890ef21cc011853d059208ec19c87ab10f51f1e45191ff11711e1629e847310e6008c16484f706f60dfc43b833910f60ae41988bbb0f0a1f1c7cf83e1227a229a43bc0110a72007c10780b5287621bc46b88df21d6227a437cc691bbe374c10a8c4c85130e440088395088e008c3d786790da21b2c08384d5091e3ffc1bd8bd882170354011853d05920e44008852b25b221cc7cb810b0f5e0cf419d81b1020e3ffc1bd8e0b27fe211a085c0d525b23e5c34e88730032007c06984b90a7214cc239828906f20dec0a0886f256a185c141820506661e148418f9f02150a2606a92d91f2e1a7400c801f01a612e429c853310ee0dfc0a0886f256a185c151820f051121de06a92d908e621cc1a784db004614f41648877067221ec15c83311d1a3a743c282dd0e7a053a43dc8ed11d641244514877a5b2007c34e801901a614e4299820f10ee16940dc827e90ef007c29c820f0032034c29993f890e70d641ad88b890df12e400880190b4a168c045814081ab035442547f5a2da438a3e4c16f17cd1e4e8a981588e330b646bc44db89be13ac27288dc88df099c378434f81aa212c1a79245098e10cc23788a718721ef448c446f869e4914263843324a6214c27b83e108de30e423987b90e86042e416913d021511be97788ab25de30e43de892288670d8492b434f9c3a01441a780d5109610cc0b9883a88670d3c41d885301aa0d3c425885108de004470e8023020612c487e912f08e6138422083e109ee14e429580eb097e1f2439f87bb210a10cc2f480eb09c2127ca06815307ee346a219c4331fce243a237c3e11c3a12c427b888b10de44bc9b48473112e1ee41ad868b0f250d3e4298851069e13bc1c887af02ae13f43ab86a70d6220dc02883e109ee1ee43a1913310d50d3e41b80111c3a008c0818391069e10cc4268051073203ac687434f8a5614e42f4886710c601442e780eb1a3503561a780d509b620ec42984f702221c641f088671e12425c23787428e33245c08884fd09de1d5c84b86b1123111be27e84ef0eae1a9c35887b912390d3e06a84db1076214c1a7885081671ab42758f4f1fce1b14018809501661c64958434f8d5a13dc1f0834f0f721d0c784434f89ce01441c892d702c303947c540d589b620ec06a816110a6223c3fa846f125a0d3c49293c511860c747ca446f8d5e0f8427b887311ba139c23748738d5e0f8427b84e108dd1fd606a8912869f14f41a78023022244f43de89591f2a0b248098743125a23a418e82911f363f4c96d88c311ae24a40cd8fe7200e0394a1b47378d1e45c226dc0d502c2214c41b84db10bd1cae39b882c8ccb19847ea44db9c2e05c47d9847309ee21ac42883e11fc2219c02893351fd111ce35786ad1261035642984db0e5619941c880d5116a1ebc4558f010fae3fb423988b10fea22e481e92db0696228c18b8ff68feb0d4464f4473a1ee042e87188b881ab214c26d872b0cca0e4406a87f50d1e484c0858fd11e5a1f5c78084df11ca142c3d790ff1bc103561a7885309b6199406a90e90846241c26c84728feb0d3c282839112621ebc49046659076044426e86ad069e427c7e890130e863cb48418fd30fae40d419883330d8a180c780850b0ca20b442d882170a9e106c33287f50bb11cae26d816110a621bc39584dd216e49cc441850a8e57058426d886f069e0e4444a88bf0f5e222c08887c089b70584429872b1c2e136c884889489b713743568e170a7a008c1a682c909b63fd49a78317063a1f5c3ec87e110f621cc3c08f9b1fa61e541998f4f029e1b0c1b9821501ca196c9f988769107220c20b842311a6224226dc4670d5a)) (q (ReplayFast.packedGroup 6 0x356415c86b70586224c44a86eb0dda14045b18105148a2d6407889f506b233ba5b1c4d3098a12ac3aa86a30af220625acc46d0d6204ac6ac82b90d6e0b0c44988950dd61bb42698105148a03c46758cef0612333c8cf827b223d11b65ac846d0dda356435b86b109a61314280925725b23ba44b585790d0e2d8c6de8819124e22cc0c48dc185860ae41ac81111d1a30ac16c8dec9b7b0e44909813125cd2d8e37686b107120e14151834696b3025c35889a688db04ac3768d59012e1adc35884c516b20d0c5188d0708da2a3a5acc12b0dda1ac42629245112a224c96a446d85863a5a095cdbd0d6204ac04b8b491b82356435886eb0bea1a9c8d38b6316b213a4236873520c5357629284cb098a487422e801501b60e848c2412b8256048426281950cf6357435b86b110ca402a095c6b11ab21bb404b812b11fe240496a412b81d21ac4897812b0b222a72095c49f128604ac39c4dc19ab236f404b84c5082e445407486b1169237042c88aa29b8344bc4ec4dbd9d5e35663588996812f1ac46ac8097132d36b6251831f069a3fd204bc0970d620dac1a18dac9b630c147114d0782e24a1a04bc34d1b621ac41b583431a0e3b745ea8bd10d4e025a6d8cd5912a136be1b583430ff305f46ce409789d63e549e48f091f160c743a18f9b1fa61ea40a886c5012e0fc4018861f04461fe26d6c367069a3b326c8c367283d35e612e8e489adf1a3c25881951ad715743514d67859e3422506cfe7141a3c526b0d1a5200d35760118011072204049734783a70a500a0b3c11702e2059a361c4eb0d4e13147cd8fd3029e1e0c3614d5986d634f635b82c30d620d0c8074d218eb215ac9f04d0f809606ba683c6ed1d990f762b383dc99ef1e043c54cc5998a196c25c8cf70d1e341c4bc8f270a2e0ef426286ef21f64d2a683c3a902e2243c4a74cf7930e331432d8ffb075133166628963063a0ea435e836b068a3ac2665c61f17e533160ca912d130e0d541d48987130645344168fd323ea25ea395c72b21c53306082918082c7058c0be43a7879a0e9a64fc223179d31a60d6800b2655111e0c68449088e31a264ec445266d31a62dd90b898cf072494a4c5f8892111c8ce4c598eda1fac2c54c4f8996121c3774c438e2a423a618c44508964dea5fdc54d038615c42c643c187822fea3c4c05300e917ee2b9929f0f1217ea60cc211042e316c3848c18985339bc633821d1c5d30969b092ed042a390260fd3611cc5307660e821f044608546ea4c1d981e313c1098c5e981f085c1108c42973f087c1118b9e98130b6c6fb497f893a4202188c97f0622331416d8d06980b2cbc1cc8b42980316cc94d8f3f040d2ff606f810296f731645bd8ddb042a373a5bdc21f043238b22d3c5a716f518f631e920497f700bc93848d38076234a5fbc029254d202624d880897e713ac9d3407b89c201ea3aec3650eb92f6624f940c977715447b4496b8d1e25aa2acc21f27b90e7e2ac839e95bf085c952480d846620322abc1d70aad29ae4978d58927b1a3c6b045238b6a148a498c49f271124be17293ce924b08f49744923846e3c3a48dc249123524868d780d4923f035485244f7855a44d2236c4f708d9247649e89469233138c8d4491785e2012c080439f80760e7a489c3630d1e410c25c941f0c2a03548cf818f031622841ac924b1d71243e8ee913c921736546bb81dd12164ad45fb490b9aee36540e28d4c920f05bc1c4479389be1e4a472c33b0696239459288eb20022c7a475d0cd01ca23a60888c2a91cb494c7f08a230e0a2c7a46fc0eb144523765f685fe91a715649068180919f154c77d48a78442088c614430d9ca637b410f8c72806f00dc9f642879bfa088c6244037919e0a1c01b8f3506f2097490788a7041e0aac12d853723f2479c16484111a9a10ec46988b10642362c1868d7891a73af40df8d2e919f0a1c0dd803717da0d841c4825b1f2e05aa403c807119e2fec0ef81dd1801233e4038bfd1c2a078470f4807900e233c0e381c9181d233e4038c05039e3982403c1c5039a072c60441d983b2233c6fd81c5039a378a0ecc8d3100e07440ec8e1891a7370c6e081df1b8d233e0de81c31a79232e0c6920f114e4b2400c80cf023922fe2dd8ade9173149c8a248b588362722458d2311289229e0c6800b003e029c08e489f835606a4293800b041d225e60f8c2505a23072448c5532505222e8ff894a850f0a1c1b0825b0711221e6d888870c3e188c6d748879ae2186c6b7428786c200dc281816902d6131c26684d31e1e48fc14382a70556479c79a8493082a10ec443896e806f353401b8339045e0d84907888a806f35344488229067208dc117823504220d8490782c1006e30c41868c36806f483c160836b006d223e55889f921f22ada01bc88f037e00dc3a6876b052a35aa447cd67111e364238cc2d30e3122461148237045e08d41088ca719560dac60b8cb7194a223e2a981bd0fe200ca01bc037032612dc93b488b9a560c341608d24910f36f46d6861d1b75220e30a8f5290f747d405948778c2a045c1b380d11ea605b4248910c8e5f12e40b7913e8b230ae41ac811106363f2c39784bb0b2121ce072923290a71aa4849485189be3572404c0eb101121369778e1c908f0f8427b87b88ccb138c332414386be1a2c0a18efe907f004400f80b68b1f) (ReplayFast.packedGroup 6 0x40b2079c0f314be226645e8a651176278c356889b1132230452b88c314aa205c5308a5b119313748fa842922dd230e1a68ff919ee4eca460c8bb13c622f4532889b11321e8a45ec4dd09ea1ab4345835b221e1fd490886e3105a119c7a787a907da296a45dc4dd1d5e128c0878a55117646dc53248bb89461a3c7c08a5d01d64e1c3ff87391f36196c39987bb0fb21a7c09484530a0e12d41df8a58911f420c78a480187e202ca396c3390f0912fe34780e3232103ce35e80f30e5a200425f86ad1fae379a25fc4bf20922b6225fc3590d5a13ac08884fb227a30ac82487430e9203947cd8f4f111e2b4c22087c1097e0fb4566488f9bfe19fc34e8f9724d6451a400d2d90cb6243a396c359111e1cb44b1880106b21ab42758111227a3f5c615874301ca3e6c8418fd31e9e3c5415b905713f20ce47c182fd1402196c3e086c707ea27fa447c3590d5a044445d913d1fae30ac8248743111e039450390830e0a3c5456982b7095619fc17e82ff0672237245dca03235a2b62396c3590e5a200650189910e0a2ac47c18ad08e5b44f43a18f9b1fa64d549db93b5159103ce7ec88c915660d1410880f31182230c55e8f090e9220cc7f48ad90d1e1c2c56a8817140643ec40084c515a22254255867f1fe23dca385c6ad06b23c243a1908306663f4c7cd887a81e7412408883591856039407988bd11762b0c347870b157e205c4fd90fb0e0a1314557470ba27a1d0c7e991f5157103ce0888359185644f43a190831e2a035c7cd8f4f00621ab41998f2d0fae3f4c275917d206a4eec80086030d8a0fd4079854f0b6217662ec870b0e592ace4648ab3157a28161ac8f090e86420c78a82b71fa613ac7c580e514092ace27581110d5a0d6489e8c2b0e8603948418fd306620adc5024aaf957612ac8c14a05a676180a464cfd915622abc26e913d0d5a0d648748f2d156e40d434780e321f62aca463ca6315ae3abc7eb8a050d5e2b7446389591581231e46488c70f45379e8248ab69bcb103420785f50182445c374465585864fac32a90f09bc742bc3624de1a47604e26eacdd5228d377e09f8dd5a28604e2635cc1d1bca38cc10c8c6a9a973fb48178d4a9ba74d741b74dcf98f237d410c8e3e9b8f137c7ce4dc3859a0b447094d9186f240f25fec10517fa0bea646c37b20793176a1791c2989b323462e8dd3043a313262ec22504363172646cc8d1c1208647254d619ac2364472d82cd1bcd364616d82d11bb135867338ddb05aa394269ec4870b7e412a5f4d12d05662fa43514ceda2921a72664cf1d1eda2452590c43122012c760b892e4962b03c44a18a1d9e3242124bec4b91e05244e30d92ae8737154401a839a91c7186c89341db8a9a076c77d48a18a4a4b0243cc0950382086460045858052161240cc009187a357c10c8d328e1315840f985aa8dd7035490c86168d0b159c12387088a6b085c56f8fa3053111b626f93d90295069e6f78c1282571a1481c40e38d6e134c04b8d3d06c61a3ca0f91a702560b0c29a80d510da11b440c8105114221e4358859f0dd610f40b680e304d245641c18347034e3cac664412b812e0d8c29a868f234e11b4a0f8819020a228443c812b0d6e1a9c16188e309d6053c39a8f2d227a244c4f78ccf13e1238e07480f11fae27ba450c8790a6a025c1b1846d025644bc450868f283e370c8d38819020a34240748fd913dd228604b88790a6a11b4226810501e244bc35b8dc305860ae467648798a6a025c1b1846d10f244bc6c848798a6a025c34791a701aa0d8ca0f8613207e11b440c8d3d025621e44508b21203e2c72450c10509d6238c32d88a101d62c6c25187b51629238e3ff9007163625f441248a19a1232f40a7837f1f361a746818ce90fb215842d087dd199a074455848798a6a025c34791a706c6507c23688190d4e287450d8a1f0882126ca118a1890db1adc35c900b20f514d6236886d10f2025c29a88e31142407c47348a1a25e47244504535812e1a3c8d3846d10da21e49c2812b098a12ac97386c311ce14d4351486d88da04ac43691cd106921b6095809708da35844364535804214d400b84cb098a14048978511023e0f2c8c24d61825611b49c28dc7098a12ac81c865b1ac1371e0c4852d031e1adc35886870bed21b6446912f1fb221b26e1c4c51e4e0dec6c84dc19aee0dec739432d865a49023d9c7b31c160b3474f4db989d64d248034d9189621404347881125a935ae0c5818d050134f69da8096922703a415c8db8807700ec85f459181d21642236c12b012e244c23684eb0d6e34f26aece01059e37d269ed2d90cb6365480382c3104a361c39e82cf029d1ed621487b523e9244e48980968f8f0d646d2446d86c6357469e84d30f8e1adc23681891b8220e269ecd5d098a491426987c71a7a11b26aec84308db1adc35884c525b225ac2368dbd0d0d34f67ec88ac812f34f404b4d21866e34826acd3b710f5025e04b8988999f126c3a34b638b9e2d1a361c6c324112d6607880e914552bf60059122948b129457e48958956117433d869a903312ac30980d50d1e1adc26984c50a02402c40c8d5d20711bb630a91728dd7120c6b58f968b7b4d9422e864688db1adca0f8ee912d616f2095c46d012e1ac43758a8f06c604aca0f445d8abe157422e46eb9ab21a9c7eb446d9b2204ae23686b10256))) (q (q (ReplayFast.packedGroup 6 0x5345be8b7f196632a45c087351eba0cbc3e283df16ea052488942138e8203ac6968cab042632a23a0ca7d0e822c6a453c009120e229c6b849078012357a453c2131a650c36357830c864f0c9c4538d33043e30f2193cd2326ee30ba01bc907004e0cec193810516e60de44fc8257006d2dce01393ec96e300f43cf9416920f009c19d8361120d03de60e80f6920f3eb4397803f022e483c0b58907020e016c3d786770d3a07dc1e792aa8be7034406a432d820a47da193c33b0b11009e19d8b7102de009c4a8833b191a009c3de8998804f2dc40b7833d0676009c2f98c8d06f60c9c5b9833d0676009c2f9837f06f60ae47298bf115920cb41118c7296e72dc40b78c8d06b60d644b04b7197420d6c5d7833b16e604141bd8b7119f603ac0284b71975e0cec5b98105067a009c2f9837b16e22ecc0918bb517fe0c146064bb580824b148e9869c976733bc1828cd096e32ebc19d837b16e604145b881231a192dc619d833d004e2dc41bd8c14975f2ebc19d8938975f47fc5d04ba781d2340a5d0cc8d16e60cec19e8999148e041401385f3057233ac18d894a96e70cf419d8027209e1eba573c4f1209e2b9c6ba446589e21192523c0f101d2291a5b8c04103ce06a2569c2231c552b465688cd71c860b5c71b4ad195a2336c1678e3c95a30b741688cd4935f26bc10a821d19c926be60d82171845233e698892f03611f4e6128c1e865b009c1bd833d0d9e3ae48ef8d0b059e3a6a013cc8d067a0cec35e8027065a0ea45748ae521d6299c0b790f914110cb60138c8d06762664345832d06fe0dec19d86af191e08148028332865b009c646833b06591b4e10982171c211b36109821f18c116b65b98de8865b0d6c4cc40f798d603dc1128cf881ef311410d8c54804f009c19d8f990676009c9f586e0804f03dc013837f06f604041968cf517862f146e786d3179503de01380f703760dec19e832d1bea3a5471f82db1d5a1b3c5d38ddd017631e2196c32d1c160cb41668eb883232b4c5d08b70804f0cf419d8191156a009c57e8100804f0cec19e8ab5004e040223ac22124ee4c744d74101a7fe35746664027867a083c2e085ad0676064455a8ad10d9e1b2c3688f3501ee06ec1bf8c8d06f60dac35e810508b6113422286cd09aa11d47458027020239743e982b91be91f4e5d38553119e175c3a8861f0f4232543e98ee6974f3b1c1668eaa82030cf419d8191156a2b443678101174d2eb61108c75059a31ea5d3c6cf06fe4922366cab50a061b345d38ba1974208845de82cd178d2e865d782cd17592b4e9498ad31742088c5ca4ad3859a08945de4ad18bee041457e84f12656170c36a4191867a32341bd833b02de0644366cab5064f47fc53a82b91be506460b78c8d0322258419386b59f12250a193cf890322494c64689db20ba0394866805083230dfc1bd833d06760642186c35d1985064615c8ab506b60c32097cf9b206104061bf833b1bae4fac1668e9281ef323419d812f133204bc646897301ee04bc646837b020205bc193819112c2433402880f106b2331a193c10102de03dc0978c8d06f60cf453a83591b1d040607b812f067a0dac08090cd0ee90406646819102020c9c07890cd148d0c9e0c88ccc820303a419340f7867a323409786b5020203dc5da813517522b4436640f7820204bc646833b15a603dc2c44ad395a604145d98942976b0cec2c48104820304bc646833d15a20cec08086b5025e32346f389730d9b1b3462481d317bd1b360e881dd17b91ad6097837f191a0cf436686b497671cd40b78f2d227a2992169cbb3176a337c1698e50976b0b641668cdc9767376c6788cbe9753006c5bac00d01691b3605d86cd15a3178c4c346cd988a319416682db05b2318c63682ef18351ad619d812f191a2662097c37b025e0d6c705412fa3fe0cf419d836b0d7a04bc1d48ae521d6299c0b78d42825f47fc19d89651afe1ad47bc86cd0da60cf456881d10426074c5d48bab025e300a568cd7f0d6a2b441bf81d7176e1b34369837f06f60cf41ad8bb3025e301a35acd7f0d9a1b4c1bf833d1bf61ad45bd81d116e738d410c8c6e8d6b2dcc5da8bb70d692dce0e8821f16ea2dcc35a4dfba3fe0cec4b24d7fa3fe0dfc19d8d7f1bce25940e88df79d0e37b61128c6e9bcf0cf405d430d861a394a6ebc37f1afd37360058dcc98a702847bf4b9785a22e5a5e6cc531bd208546eb4bcb8d9a0cf47454ad186fe0cf45e58e011cd22f341098ad11c8a1b4c36686b4820304d401f81009b1f3ae468682d91c1535fe5688e689a83088c6fe46e18dc2350416d82dd1999350668182df1c0134c629385292116083a67bc6050b8d330e82c913c861b37b4186822104263a6c7bc8e3897e30dec7728eb905a23a7a56ec66b0cea16948b44327864e330a568cec704423802564c56b23312aee72e8e450426085c10a8e011d8e426c63f4ab783d2236255ac2c3058214dc00d820e9567158434e4aaf85164924110821f192529866dd837f1d0d297698d88bc8387070c5f88d408387070c6c781bf1a61070e0e181cd1a4d295e09e811525c10f1e32d83c6940325bc214896893ff34bc6c682cd1afd27e690782c10db9231e07988c71569243e92b88c1898e341a45ec68f01c61bc203fc11900fd039e07390e291773eb407281091fcd226e0b7811727ea) (ReplayFast.packedGroup 6 0x44244ee474781ca02b41b9c5c9180503be24d92db13ba4d3c3f087950fb23e6c3eb878109ca110443b89c9029e05441a6906f0d5a03bc1b9831d0666508c5fc458385ce32342c1885d0936139419487e10f2a1f5c7968747207a0d2c62acf09276625423a3c49b09ca0ca43eb8f2d1e12257c3a3895090bb126c27283290fae3cb43c087d91f363f4c3f08795206e4b6c1488f0918aa257a2c1c2e70b06442424d84e506521f843ca87d91fa63e6c3eb8781176e0d344cb937918a9160e64682e70b06126c27283290fc21e5481b45838936139419487d91fa63e6c3eb878105224b6c2c18c552601160e96d8cb905160d9c70b84b90d1e160c37b8d6b10b932e61488c551309160e148828b25b6385c62a898510ca160a173c2e713ad32de7e985cc90bb1ae435b885c8b0721dc08b84b90d1e1404309860f201221747b784490b06125c97d807d07750b9e1738cb712b64b744c94cb786ce22f24e3c31d138d31ce1a68c729957457c4c949c7862e2ac2173cc8d05ce4b6c27289c725b62002654cfd318b5271e14889d90e16256a42ed1490542271a173c36725b6385c25c868f09ca0b9c37b86b90d6e21742728ca910030d344004ca985160a446b589812292271ea1a86a1036e4022173d2db09ca0b9c42ec34d0fc6200643d89d88fc70a4c4b642e7869a183c309836710ee385c08b84b90d1e140442e89c720121a847b79149087a26c422486930842125c76583bb05ce45aa3dbc21510011dc67cd90831fa61eda171c2b90fc60b8c3b88be388d611a45f14ca79ab21ab419a487b8d5a0dcc3c5878d0f023e6c7e98333272a21ea64ac0f315ad298e0798a62991b05a44fe894713fa32341b581771e4e13148a7906b09623dd41338d77191f0a44499870b129132364fe83670d1e220c06a883525a905a64fe816909ca251424d83290fae3cb4784893298e7250c86990e482d31a3c1b5817f06ce1bc437a920f09a61adc0b482c904ea0dac0bf86dc98db19e49964c6b863a4d1262dc34d0b993156464834d01661ab4199473181d6127c27290270e623e6c7e98de298a34f24148870a988f1ab41a68d590665311633c81948f1f0c7c3c747b78336173678a94391fcd0dde27586ad069a0ddc83788c30f161e343c08f9b1fa63c541998f4f200e1b1415e85b1012a17343db437789d64e5484e8376985f066c6fc890fa44e0932447c88f1059145e1b0890e885b10b428b4c2b82e60d8406891e6985305cc5f345b78d1e49d42db4c25882210ea611c3610705307e26184cf0db130760bc8d9c8d0f1a74346868698370bf4859825096cf1ef45b3437d9ce60df47664c1786c23b32608ceb11a122dd416e82c71dbd3036907915702d517662a78333066216c42ec940e981302146ea4c0781c642a2601d2f105fd2ffe87c8dad16892fe604a932097e34d4c17e4be9804e0e225f2c0e3229d07660e881d897bf105406a4bdd9f363f4c0a886c5015a4c525e5cd5110492f0e347941f0de2184c30786b717852f1e18f835520552f161b288bc978740246764bbd8b4a2fa25dbc317069a3fd4837846b08d22f8c3c5470786a61c1a3bcc7791fcd2b2e2e98aca8c230954125936526450e7e308839e835f011c0d74bb399123b6c10e8e48975f3e8436b4ba19f42417a5c3c317063627ea022cba900892e065c08b7f044230225c0c2cd05a2314258fcb1f1d2a37d416d8eac96ff311c6ec82231be12df60e8896296eb359c74c4b739a72361c9f58f991b7e0b7c65e4b1f9b86380416a8ec896373d6494a4ae99ce6233e4678e4892eb15fc03141d195d2074495a89751cd206f47104975837e25d2574ce011bd207740e28bf9256a372253ec96314d307447008de903ba2fe20e8ca69182207446054a6983ae46224fcc0c70e461dba4bfce49267a39ca206c393072a103406a490786b20d6c55244e189c225fa466d13d13ed19c627886b30ce21b623c1c18f0f062332302c60b01aa181242ac00f0042040c982410d821a21540a648e58cf229a2467c2151911229e61488a7119e085464248cf9c8e229e111821718b5202e16e8d368e832b9457490eb14cd1ba60078021020d155678c9232880712e45f78fa1274643c20adc6e90806056a109c0b1131900de109833b006e494c49c4037867600dc3a085550676264a3a0d019006e009c19d8a8511ca084c5119253164a2a1432a811106b247146158d8b01ca0c1409c8e6b1a8a4ad47024685914e028419346639ca237ac1108e90823b455c08e4651895a2b9a2aad0eb12a10c366e693fc8427048401b802706763ecc1098d910b120cb43a04213842608140908037004e0cf419d86bd0d0a041418684e501d61ffc0a78cab0e721eec5ec8555120e3294467889f195a06ec3288389176a198c135827317ca202c6538cb91e924a6a483c21f0442305c7bc8cb68d0b3cd422284f10f5e43348278afd27fa4cac2e1832f970e1352186ca7d20320c3458f4213804e3ecc01b833d0676084c19785a718ba413c34287af120e03ac80c8740920f32a46558215182d0cbe10980271f66048401b833d067636442c481050e8203ac3ff8ca9182e196c10c869d11a23292109c027001236ec19d81210b12041405680271f6600dc367909b259e084c1bc8d91065e1d0653e8b1b21d62c7a197c0ad004e0cf422084e501d6)) (q (ReplayFast.packedGroup 6 0xb9c51f84e5069a0c949d88374864b17948968a13140e18c4089c0b102250b9e32d867919f23ec2089c28d1ba503b604b8113064a03b4173432587660c9452943b38766474466d43b3949a2db48448b248227025c2354007800e1f9408983b30e4911ae23582e706aa13941b586a91faa50cc7f4865b1fba20b44188f9b21063f4c8178f0104ce1cc60b485cd0d7f066c1a2446b99ba13944fe8a4d0d5a0d3424d934f1fee45e43eb87d90c621e047cd8fd306663d3c2e682150336284a192ca23199e2932076c0ed19720d5434594330e62287c235907081db03b45298b6d164e0c9490340ed81da333c398810f144503b65928a4d0d7e03b23bcc49509063f5432d86a08c630c7c18e8a06893f47fc4c941698d5e0d44318814e81eb03d43bc8169012e127c86b89df0f7a257224fc169012e33541aa849f128d1de60b4809713be332c4eb463181ca2fc21baca23147e2c5451a416981ea025c272816906ea435c318873f0e521ef44a8473f93324b744b04631a232105c86b86bd06d643741b4834d1d9a0cfc1d4829126f24d7c73b8791056a07b495f81f3100a18c41128e0a86eb025c1ba873f0ee33c043eb87d91fda3e6c4a190e313311cfe4c9872913b50dd607a809706ea3c043eb8fed21c60dd478087e10f2a1f647cd867909ca053c072834d18d64de44b9932d130d0dd6272867913b61abc1a890e31fba20b4419831d1f361e544b6814f26f20dd2373ccb914fd0dd6072932d130105a607a809702d227f44a586af06a220d441b84b10d7a438c8ff8fdd106624e418e87950cf21a7449a93790d3e166c1d4868d1a3905a607a809713fa13941ba81688d8f0cfc78543759e021f843ca87d71fda31ac8718f010fc21e543ec8f9b09ca281c1a6814f176e4de407288df18da284a0b4ca4d069a438c35791ff105a20cc7ee8a1f1f361e541338679029e4de4072932d141d03d607a89dd01ea025c3f1816906ea277a228c82d1f361de21bac35119a2265466f886310c21b9c58e896f01ca0a4e18e8aac82d303d404b8cd52866251a07ac1690fc6025c22889e106a2219c43284b121c647fc4188833132e3e7c3ca8f0906ea257c4b88b1d022e05c478986c701e905a63b881690fc60d4466884e510f60a4c1489049198a1b940a780e5163a25444a6819b21c632a441646e58d521cd439f86e48dcf045c0b893571e26393403e86e68ee305a41a88cd109ca209c43d893925fe0a4487189370ee220b20b4c0970fc6139448c816912c124664fe894b0d5a348c4cc891915da2f8c40e4d2382e2045c4358869163a393407c9157118323040b24d0d813a0a0a685c2a1264d337e824895c988f41244a647e3812e1f8c04b89d91003332c4f047e38fc6275c78087d71fda3fa44ef47e38fc63c043ec8fd31f361f5c3c08c468fc71f8c332c66513b51f8e27289db1002438c14887e3105a26040cd8cde8ccb1e3c33289929a0741244ad4cfb84b6392267cc0f111bd33c618e8fdc99df1ef46658aa299d7211c4164cdf9f3632a68418ca899bb27f452942e785ce332e8778f008f6f1edc8bc48278d52139480d83510e6a1cfc43d86e59fda209c66586e499b72db480f8a5299af1a7c79086a299ab27f45284cd189ca19849e091d4998f3ebc84244559f9e115265fca83197303c465bc31728612ab6345937e8e631cc45118a21143e1e3e1aa92908e630c7c24f8afb06aa2c9224fc0eb093e1e3a35fc6a9149a1cc435f8aac991b066c3b0c7430e173e6c8418cb68de70a3485e436d9d9a0db475846c781f248b20b4cf090e863f4c9ca870a81df1bd437984952811025e077836b02d21d8486c86c7012d2de601e9415016d1b1e28780d5278a1a3c40b83d31c0a005c00e800f0312063414480d30d8e453c2628b790c8a4452363c63b0d8d1d86077816906d61d8404b4c03831a06240968bf9a4ce03da0d7c24d035e094253ec015022a4612490c24d267209423b0c7610d1e43c41b584b9278a38147f8815721f6133c4908817001e13947c580e5136705f48bb49218726004406a89210c0e05f431f8645236610548bb827105ea0bdc12683e316f91d869e292db107a298c41d8817115a0d342c146c7816e022c07b824f14f905a6077816909621a3c1b5883d22e24352144c63f0c660a2488a4583863a3fda171c51f01e20b8a28fc317143d025e04b90f488a327f44a442e793fa292a133c31d1405040e0c7800f0042062408182fe81df3234077826721b20b9c86c84b90d1e4b6c0ca8d6f0d462574430886313ba19bc3fd834b032a196c43188611ade1394805914f0d5a3c242cf8cc30e8626cc7cd85931fa612740a886c70df61142133cc8d01de160c1b5809721b2140428f826709de1d5c39092dd1085099e64680ef06d6160c28f868f012e1bbc45e826706d60d0c73982910e162fe228fd0d90a3e20ec41c87218f0e065228fc68f06d6160c04b86ef117a0d0c139827d04f2099c7398e2319463924148829300ae026428f80c50a3a1c843b0820697f34b744cb485d8c2a0354805458389ca436496d8d6f032a196c34784b90d4619bc2c18c5110ce219480593c9229e46849804583907620e44af900b0c060d348a788270d721e548a4837512990b9e4ae92dd132903be64682e70b0603bc42e49c9a07e453a42ed37112b903be0778995199e) (ReplayFast.packedGroup 6 0x173408b827e865319fc07e8dff228e49ac34e427f89be12ac4f0886910d61ab41a68bb7133219fc850858f1386130c26286910d1a09fc19490930fb2261c152870b0bba11ac0d2822f19ee412a2e6c42f09f6147c4f0917d1295147e21789db09f713ec34785cd022e163c41e887706ce0dac1a68bb7132a263c211851e8b9b1a3c4418367107a0dac0bf834d0876367c6d6938d128d163e255867f01fa49b46ff4583a4d61a8228fc34308763b2a27dc9d90d1e13ec41e89d689f712ac07a8cab128a19fc07e8dff022e49b2217c09700a1106e0728c08865321ac43484ab0652142c2508417083626dc21789cc84ff13a44f0827f13bd0e8e1d1846288ef4db44164469a3fe287a228d0cd01ca0fe61aa84df0d5e4d6a1f6c4610f5e0e4486680e50cee13c425586af111a0d54345937f21c6099c416883320be420c3ca8a4906624de415b86c7141d0ece26f835509f21aa47c88fd51fd24844371882d1fda119c0a781510fea420c7e990350f5200c41998bf307da08542ec437186aa292c823837104cd0e86525851f208d0dde86687af009a19dc894435186aa0c7c1a8437189d619fc1b58f810d12443c4168f9b07650d469be835086af1a2c1aa831f28664dfc07280e9219a2c8a1a8cfdf06e211dc23490aa864b11149b28f46836706cc86680e50cee137c089814f147e3e6c1a687d9064a142c2148a5084ff10a428587d91f361eb47e9827e863b12ac33b90c284ff1b0432d85cf04fe1b1218ac40f01a909fe1fc90af072e20820dec3a108c506ce6d68bb7144504b60c5818d04fd044e2c787dc81eb025c18f837681db3d142f540af89ca331a04bc0f5022606f4096809701da4b7407681b3223210c488286bd062a0844220898d108221144c580af131d0c561d48f090e8650ac4c641b3836603b2146c4311bc906ce784874910663fa44cb40ed8e52254204bc12d037a03b408980f5012e0a341ab9001051a1394357835706d60da478481111f16050c66187451e5a03942fa820520a21e2c18e89c706de0c5414581b2863b05f48b3428d869a0a3418e85830e5229fa18eccbf063a32e452a431d889a0dac8ae912d0cb605f473580e50dd23c6c4578600851b1e3c373412d812e03d408980ed037a04b41b5828d08a20f4c226836906a213ec2e6869d22fe0c722e6c44d0b3a0e9418ec357063a4d6475944fb86ae3edc3d889d30cb607740e2869d182a4ad47134351812e03d408980ed037a04b41b5828d08a213ec4b8836b051a12e45f785a51a3e1a34357835102860ea42fa886510ce0abc2ee864689f706f404b80f5022603b4096836b051a4124228428d89722fbc33c85e521ba458c146445186d60da41a685cd09ca257c4a68d1f225a1a2432d8fc0825b06f408980f509ca0dac1a684510c6213ec67785e5025a3c243a18f2d1f361e2c9aa86f321d22b1a0d9c1b3050118c62288113037a03d427d916319dd13ee82481bc88a3044c04b834d06d60da40de80f509ca114467790dd0b46458c27d85cd863a3ae227dca5f14b2296c21287f488a3044c0de86bd09f60dac089817d01da06f425c80f509ca16947f4877908a113ee1738a6286a33c243a1942b138106f608980970e7e025c07a811301da12e41b583510cf2179486e916311ca168c1a681bd051b446427784310c7e191483080d518062e820dec36b22c61794096828d285a06f4566428d86d6458c2f2812d154a2a4c532831d051a2a64212863686a303b404b80f5022612e41a88bef12c20dac1b4834d13c213ec27284410d5a173478487431f361ea40a889c3108e0fb44b989cd063a10c475a45cd9a3e44b4346867d0b9a40ec7a745cd8b4a178c4c3886b10d217749e94351812e044c1a8834d20020d345b68f090e863f4c8418f9b06d63e5450285cd063a0d140cd80f286a3025c0898aab154a139404b86ad1e021f647e986c51f363d3c3eb878109360d347fb91790b9a0c741118899033629d2187c6910d1a17720decf091f261bca0b4d4331545052e075814a8227025c07a80ed02d206f408990d70ee21ca44c942e38c0a0e548ed80d485c3089461a41bd822621ac434899901e2250c39a87390eee1dcc1a6831718e60ae418782e1037a18044b9411389ca0b8c1b591630bca04b486b84e506aa332c4b689bd063a044a171c36b22c617940968973063a0a341a685e31ba505a607680f502d205c49a6811702e2341c2638165208a12e458e913f00b64aac89682f51b3905a604b816906a2200424d934f0fae3fb47f482e288d7420c99f8bdc86a319944ec416986a2332c0b489d88767420c7e9873082d313941b590e31faa411c416865b063a3e6c8418fd302d225b435f8c5a86a3025c1a889e10882139424d934f0fb23f4c7cd87d70f0213d43568151069a0ccc3e287b70d890d4604b89da85c72784667899881db03d404b80ed05c627f41a8911908621af44a5894106aa1ca43578939108e17948b1878d07521bcc49a4351a23210c406a84b109de28fc4428729143219e482f42e381ea025c4fe894b05c62524354835086eb1aa49e1414b943a052a1a8ccf112690b9e3548cf085c744b432d894909ca3f52076c0f5012e03b41738ccb13fa139417189fd14720b9c1a884e50e52287c2f2912d141e099c0898a0285c7196c33c82e3143d0b9e4fe8a4d0936))))) (q (q (q (q (ReplayFast.packedGroup 6 0x368a217c32d06262582196c12102e63f84196805082cf1aa47f08051131a039c8718995105a2c84423898e819f00844c491ff014b00844d44097812e033c23480a5012e059c067c0cf24a6435c2fe40cf896217749b48606812f025c06783758a3e2bfa067c097130a00844bb80cf25de49140ba84c712f210cc5338a7506ea29b2067c02112ee284c4f28a0902e63f844bc837500a1025e04b816708d2029623b8fad086647e439780d1019e10bc01f80d5014911de53f91ff154910be49591ff11cd059e0108b0b23fe2d2a04bc0970546059c25981751fc20e2422e805106960d8421791ff150629e435690e301ce20b45408847193229ea217caab1b962a120b3c60702e60d849078fe1058230ac028816702761aa48ff8a19143633ac8714167820a288c52384da827747fc51040978bba17f40b8809708ee04ec217834b02ce131c793442f8d5213ac27c8171022e00848ff8b09229a110441687a91e4e131c0b28b0501a22c1a09dc62f02e2045c276842f02760d2c9e885f3181918be01091ff11c111de01091ff161d10be23b914c812f00845888b5112060ae43178b450cc2025c1a5842e8c5f008458886ad120a240c0b8811709da04ec606834b0c5d17f601085fc88d311a4526462f9ff21e049f1460793ee47fc4f345fd952247fc53b45dd804228548ff8a328bb3330402845cd961a19845a045838b9e289a2acc85d0509147e8ff8ae48a1b1c2c41644fb8f3e027489c81f8897b1aa420944bb87ee3b6a235c27903f51176272805088a303ac057442fa7a217cc860441b8cfa49ba202c54712250fe61118c0e87db358c46e43a18c424ab21cdc1cf27c90dde138912a84cf0e4c1334235846a314a0edc02d03b50dbe1fb839a846f08dc45f435789ca2f621aac02f17750d4e2a6855880930124856435197b60b0a1a6c677139d0c7e24789d4862f47bc36b42e38ade238a149c4ed094e095412680a124350a46827810a84cf14ac29e82e282d340fc37b416187260e545ef40f590da41f2061c68f08ba19fc336868f01c617f204bc4eb21310086010842f0186025c07a816101f613b48f28959132d0586784936d0e8503d60b080fb09da479407a4161832a1a3c27691e501c61bbc18e8f271b7a0584459900c82c313b48f288bd06964db43a1878d18a9025e217802101860dac33340218186008404b842f02d2137c0b090cd01ca19dc1338461225a0c741488317052650c445b42938f5e0e4451b4291863a43340728a8514aa0d54149426786d605ec1b590f7187d05a686680e50cee099c230912d063a271c0b48353069a43340728f8b09d22d6a133c16906d605ec1bb90f704ce0d641b48d8a82d31ebc1c888ad146d044e1678d86812f030c0108097022601440b48291063d05860b090cc863f0c7486680e507f2106a0b4c31d219a039418f8168869b27449bf431f863a11ac1a990cd01ca3e2c25d93a482d329fc65b8aa4822705a40d9805102260a4686680e510ad044e86680e508c2114408989f683671a3c7c0805082d305a40d9829108c20c7c80a83ec863f4054526429188c243340728aa506a227c20d9c16916ce2a6a0b4cf8325b62d9454d8a431e120c7c796878b06d64b6c0bd903d06960dbc1488af7067e3622010c0c3004236ba07ac96112be4ebc4a8402181860dac0be809701ea0d5c010816903663ed4a03894883671b7c1a6416980421b7c0b48405286624ca010c1b300a212f426f8021202a252a010c67f095611145c8868f1022117485383a1002e008408f891f0c0e453c2628161207112f67c189da836706cc7c1896083672a7c45581b3153503d6061836b02fa025c07a835780a20ca625c867f01fa37fc09c8e6b0b0503d606180f506520d5c08883532176404c6478a4e86af0ca48658707128d0ca64ec8c51065103d6061835701e904be097874288d72564592445d895619ec2ce869a88372edc54242e78cfe0b9a202cbc713e9099e18f8266869b0d347ca831f209229321d9c60917c90e8681f90fa86e318bc2028803097a207a0b4c9f102d22a921abc3571b5a27cc46489ea86af36b44fa434da02a292a194d01514910b9e7cb832881eb030c4f88aa301ea2a820d9ca9d1152205c8be89ee8187025c0d980c300a2446486687af009a19dc9b340c38366025c06181711fc20142061c1b3085e030c1ab89e120aa2522061c0c3085d09fe27691150cfe245461d8f1c818706cc1ab827f09da41e4061894b05ce19fc1a640c3a86613b483c84eb136e0c7c08784a50186266433f8915225a03946c0897284ff06cc1ab83a101ca245433f837104fe252a1d0c4eb06e2252c4a3835507410dc6a19837087433f9c372887a86e303d44ef435786ce22f433f8c2d12790d3627684b11992117434e42e7a86609fe9d789388367025c0d9827f05ce114402842e7893e014423086af0a1a251213fc1b3012e09fc1ab834d05ce2edc4cb42e786aa137c1b586a924220b9c9d786e3094225947f3841b13150d5e1a68bc723fe24e21a6c05106ae0b2c5e383b3129109fe04b81b300a20d3413f8357822e0ca213fc27f20aa0dc21a6c9d9275e264a13fc357074106ce04b827f00a20c740d9834d08c22edc4cc434d80a20c740d99343219a03941a688c326e64eca0d9c46b063a06ca235c31d13b509fe21784fb0a3e) (ReplayFast.packedGroup 6 0xa2c7588841039a08441138ed71c9215846e28437012a122c76a83f51b3a204c184837c90272f5c5e9817f026a04cc17392b11a121a5c02187631dbe3b4c3ce88128e7f388c0e58c13138a388c422873f1dad211615292c49083244496288338ad61a72237c68f08de453a40fc021168d08f640f823d054602ea11ec2b5047a2714413c02112cd207e40f822b0175207e40f8821847a02ea40fc81f05623b6c7248e07043627144b1481f854a3b6c7248e070042086c4bb480584c6097ca0f48038ac23d52400cfb927251ff638987fc8eab15843aa413784e603d2032c1e700c904ce09b8133092d1fde0c685c1175d1d5630a80d5031a09cc3fd466d8cda1d523f4cb8f035206b433e869c81a7140c8884065a5960e0a030c0d300c20192332c1710cc9018603080d28fc73d0c9b547e184d60e0a1e0c3c11da51e6e1de871327cd1bf613287ac81af06141c6879b0dfa204c06b8edf05da3a623e6d2b518251ede02980c68f63028475882d91efe34223d6c3091d991e8613a8e4886db08c4139836c8f3f016c045439b87a20e6a3b3c5b1113a1d9a14cc62b1e820a647a892788f2b09cc766478d80ba07bc3c6479184f21baa2a7d41326d610142a8854f1c463b5c7698edf03d2013c1e593130cfe45821b6ce7306da0e0c4bb478f861209f47664771848602ea352c6a51a111cfe0e68eb08d830fdc76983cb1e7918f60f18eb08397072c758439b8c721cfa0e0c0bb047a381c1158e490422141460981c11daa1b1c448874b1e760e6c05d8211047a381c448874b1e763d241158e490c7a3b747df86c08e9b077475840018a9a15c45fd87e70fd23d243a681b500023bea001d2a300063bea2bbc63f17e9152e6098ed3280200bc2a5878924164a8221bc64517e902f60ef8eb0807339cc01e8edb25023b4c2a88f7d1c920d3c21b83bd07a200e476b8ca30c522b7c05e87631e76388c3f5876925420a5c76e827906d910de76d843f086e0ffc3b88ca3268e18640fa878d0c7201742bb478d807a4aea05cc3f311a5027645a89be80733b6c76b85471ce618a4023809d017208c472485b10ea6388c13d8edd0c8e4a842b7843b0fce0ffc01c47538ae216343e687668d8f381c3b98c1287374a9465141c19c0e304c0e08ed30ee6154c609802d11221d443a987150f9a1b1c2af8ed70786189c1cd858d1c4615bc3c546c7982644c41de807500a6015436341c19c0e154c60983bf07e60d5446987a103821fdc71194110f17098c76e47798ace08fc488477784ea3b723b9c1d71d611dc6020805b244a07d4045473f8af207d47e1473984da328a215c42b08524c0a398c21103b51b9e04a80930dcd10ae4df842b13551c1e9358ed2848b3b5476d864f07e60912379c565226109161228ed28dd302b476d825507ee1a6a373ccfb19451b961fa83f71daa0f3476946c799461b061308e228d7f04d47588d0905b2507235ac27519451a6e79e8ed28bf71e5c60945779dba388c2d785fa80b315dc02c81b48cf707140ee8e230ccf4acc60944bb84220ad2257ced309763222216c4af0859199608b88c0884f109c4de466184c6388a320c4e7274d18de54385cf151d18c65b18b328c5f18a42a386408c0f02c44e0450d804213a42758b3487df03ac22084eb23ea207441287c50e7a1efc0a983ef06ad11de871835b111d0b86871835b0a19084e6b48c35043e34a2074cd9b05c234a204bc0e90bfa025c1088213244503a607484770bfb025c10886070bfa00dc1a0460781d20c6c07481210c0e04145d3460781d204842c485fd812e08441a345f3984e088c67445dd84220d0224fc21f1a810cb61088037068d03a6074849e82cf2c0c9aa40e982ce025c108832d0bba494c0748037143202c491140e9a4a603a22eed1ff132e214c4c645d98bb2293c2ea8a3a8bb317442e98a3c86930b34631432d82ce025c2ec8349065a11742198a72865b03ec19645d9812e00842ee83491f6605c44a9434984220d2428fc211017610cc64444d78042254a219c021016226720b3c09702ce276a1fec4b90cee2b9c32a8b1e82cf02944a5899902ea494c10881670bde08444f085e3138602ec1bac5d51925059e88084171fc2014482289e10bc6270c4db8661027717541fe40e989ae033e0138fb2812f025c09d80cf130e0dd457290490751033e04b87bd01d2025c09d812102ce2c942198b27067a1624067443388664724028443382ae47cc9f14167812e164409d40e9812e04ec0b38021209210cc07280e901d62c3c234d0cd16110dd6074843282cf04ec04b80210b222c4209dc13b06ea059c09d809708d21ef459282b90a3e2db419e86551d31147e7ec8b2489b7340c4ec41678276025c010816716162cfc07884da82cf059c86680e50042136e5a584338866434439a90ae82cf00845a49049169504ee04b813b0d7a0ea40b39253067a24e426bc5890bb110ce1af93a482cf059c01091ff13110cb67d9815702ed059e0108a3300422c4407d86b5168904ee04b832d086604ec0b391ff132d059e0ba8fe100a2059c33090671f5104ee824813a8867266404b832d129627849778051248a135c330835920410cb601080a52092269a067c121086501be4b3806f1335025e04b80cf065a127e24f89da88ef0c6c758442f86363652196c32d085e2542219c051020a)) (q (ReplayFast.packedGroup 6 0x49676d8e490422087464480d9808e1fa203ccedb1c920004703821b00f239cc126896300b3074c0ea805880f33924703803900021e2c76d821b000200f402ec2a312c500f6758821b03ae097c1308c13070a328c02e91e31e6234243b182d9256d00e60008039037600f40f281e9069e0c24651827b1db63b5c2a38e730376008476e856f18b20a5a01ec0391db6392401080011c0e086c4bb8253049a07ac15781c1168d00e672480211db6000401e8e73069e00e402bc27b19464aa456f4039807200f4010834f12ee09447248eb1004239cc0008057157e077c0ee80598f9a3b5a02bc0471ce63b6c00086470c961e3460981dd0a6a48a4651403d807200844d280011c92008476d82a512ee08746448b8925a214940dc40398042392476d8e07043625dc12680211db6086c4bb800104c20a946518abf1d624a940eb87631b3a304c3a786bf02fd00a601780291901000600081bb1db6388c0108039007a39cc03c81a71912088c02b8ed70c521cfc0b140579db639cc64481630446060c0108bd117aa06ec02b8093052a1db43b4874f0e061c4c38f84b7253a01640628e070a4215d408881f518263ac40148bf7060a1be4092812301b21c020d3ce23034e49a40fd41a7814239cc76d81bb034e187c3158edd1daa17040f8836d1ce6012476980210456381a0f8c211041d069e73981f702c735546514079807a39cc0108edb000206ec724834f0b6201e4644809524f901e601e834f1ce600847118edb000206ec03c8ed70c52069c39f8c131bde328a03cc03d00f209347118e73069e00e40108edb000206ec0fa8c1307060c241aa8ca304fa3b7203cc03d000201e427d8ca280f306ec184403d80720a9c00040399c463b6c03c8ed7007a39cc31480391912088c93d8ca31d6236740b187ac807301e476b8edb007a39cc3148e23000206ec0f881ff0072193c76a881f24d23b6c73986290a8e15c4724834f0b621d9c212875283ff01e401e81fb000107c603c8ed71db600f473986290a8e388c00081bb1ae6304a0d3cedb1ce618a4010834f047900f601e8c8900f2008476d800103e207fc0d38e4883ff3b5c76d861b04ba3b720f8c2a90055069e10e8514807b01e40108edb0002069c0f8803d1e46381c724821b0a29069e41081fe80f3008476d8001037616a403c8e73034e187c76e82e31912088c4bb825504a207d413a8c13194600a414a876b0e361ba49ed42e39db601e473981a70c563b5430f8edd000216a42d281bb05c649a418491d719450c2673980211db639241a785b12511069e03c8e73000216842cd85a50042388c76d81bb11fa207c47d81a71912088c4bb825504a2066c0fa8b0d1826015401487e3053e3b743b687f70b821c4c5a69149209601c433685cd10a1069e7398e231db606ec0fb81a7194607d47588c1324d239cc010834f0fc61e3c76e42e380923b4c73980211db600040dd8e07044208ae3f88180834f3b6c7118e7303ee328c01081bb1c0e08844bb824d034e088401083550eed07de01081bb03ee381c0fa8c131d6214d4724829d0eda1c0c9b58edd06121e520fbc0210442154c14b876d0e9e4a0c0c08707182501e60108edb000207cc70380791912089428a40798002388c03c81978dfa3ac203cc1f31c0e07dc609802d1db6154c0dd8ca300f2392412e822b1dba1ec40cb4079843601e2122cf5926d507363ea880e83934fa41de843e81df03bc5a740b98e3e1c3a03cc7d50e962242015c021134900060e68edb1c4639cc0158ed70c52072405c800100820f3c4b180791912094493d8ca304ea1e7c76e83bd0dca0b8a03cce731dae07244b182451db618a405c800115aa151c01c82311daa392403c85b1077a1d4a1e7c1cd1c4600ac76b80b91ce63b6c000834f0533088c9348c88800339cc0e48edb0c520084703822112c609540008297077a1db497a870318ce328a05cce731826072402a862f1db500ae0e68e23048a39cc76d8437108a00ac60980b91b8a089c315861f1daa0e6c76e4227859639cc0108abf15aa0a5c89d876d1d622b6c3bf90f9065502e60158c131db639cc21b8245108a258c703825501723b541e88b78817310dc3158ad500f20ef41e780b91da501e63158ac525ea109414c8ca28057091473988451db610dc010848b00563b541aa8edd10060ef41e58ed300f232241138e8f06dd01e60158ed5004210dc42283551dba258c1188e490b624a249028ca2805701544228437004218ac56a87e3053e3b743b688030e261e6c1de807500f200ac69a87dc89173b6c7398437108a008470387f111210d5630f87e2848b39cc76d8619048a3b5c32786470ae2151c0e48da70b16328c3f38f491e7617ec4098275007239246a98c88848b39cc76d80210b4610dc422896306aa304c24586391daa0914644825107ea0a6435a42459daa39cc76d92f51946091414c43558b46211421b86190fc63b7431c8ed5053e1db43a7879d11220d5434d8e06908b071475848139ce6072476d80211c0e08844b1824d04ea328c39fcf4318cd122e76d8e73086e258c30c80210c963b741e8942119461e7c97a804104a910de1088223044232245c78e0686fb0104989423d9e861e5a0e6c1cd047a32241be82a3104d0df64b180b112d1089e02a93e6839b08f4711873f138a3b6c64481cb1826) (ReplayFast.packedGroup 6 0x328c12d8e49039e08c63b88c88839f073c37388791802381c10880b11e6e0f02115c1cf00aa4a7c103875b1daa1c541e18074844f09a460981cf00aa328c0f38ed50786491c03a41e780021dc464486e71826073c02a87970b0a1d6c1de8723039707fc06341978372388c0cb80010ab606e47118c131946079c76e82271daa072c200805500024a6c3ad8723018e02649428e48844f072c103c0010ee23224373805525361d6c38a872327d2031c1de81ff87fe10f20f3c0010ab606e415183ac837301dc7118c13004239cc0e381b903ce3b749b581d50eb63b5438a82071dae188c0ff87e2840f39cc0e38055005d07fe10880bb03ef00045748db724c5079e71180770372304c73981c700aa008400081e71dae01649028ed50c5a0f0c14f928f00e906d67af81b480b309d44bf8059119d079e73981c700aa0084000855b0efa0ef40f58c4300eb00049f38075191200b448d8e068373304c73981c70042000465181e71dae156c0dc8edd26d607543ad8f491daa1c543b48199052a16ac10888a083cf39cc60981c700420004633875b1e921c543b4829503c6246c7bc897e83c708446098c8924c64fa479b9400837300042da8ca31ce6304c2ad877d0af2075c0f18079096a16d41da840f21e638341ea8c1f037219dc967932883af071c010800103321c543b7829504223dea03bc2a703ae06ec6098e23004239cc03b8ed503aa079c76e41eb8002084487941e784fa0e0a03bc0011ce6075c0dd8e231826008403b8ed703fa01640f38edd26d6188c7ac41e79ce6008413a879715d23d7a03bce7300aa00040f38edd26d61d6c38a81bb005f10ec21f80d1077a0f2c769802f00ee048460e41e78b6a102c2bc81e3a276185a0ebc2a7023500ee01d85ee83ab18941224199877a0f2c3c4802f1da5046e6518e730376388c00081f927f608042cd81990506046c0e641998b7608cc107801f033220320e6c0211c92233c0e641c1890216f204ec09d13ad06e67d08c1e834f16040c586150f2103be2b3909b01de150a0ccc03d1f4233b20c2c61504fa1baa09bc61501aa063409b41838e0a01420b1c5b50312159c37540e181c20b0208dc5b503f204369d0909a81df19cc18b40bf8236501203cc393072a0c52039c2330ab6169463440678cde43c202ec5a50b46022a02cc2011235015e6108c81089e321a01dcc250076130c26780be807b19ac18b403b8bda16e461240038ac65092000c001000609bc000800304ae1f8401d8001007a07a476b8edb0006095c3238e730c521ce401088fd03d23b5c76e81e70376095c739818b0a9615b4135922f1d9a0d6c5a7403d800600041358001000600ec12b838304de015c1188c890422008476d82571ce63b7430f803d157e082c14d876b0f9e016476b81e1080a304c37286e880b3008447e8bd717a6062c2bf85610b5612d4825806680af008476d82571ce60a644bb403d9db6095c7398edd0c3e0084323864b086e25dc1188c8905361db43b587030f9e4ad460986c10a9d00ee01d803d00061f84000403b80060004137803d1db639cc00180011dba187c01d8049804209b41358ecd06b20d6c0778a8c80773b6c01e8e731dba187c01d81bb1c0e088401080010c8e07bc6098f63112100ee7038edb007a39cc1108003000209bc76e861f0092258c12a80ad00762b5426f8e730442154c1378edd0b5e187c0108bd117aa0a5c2eb876d0ed61d3c3e786ad1e9e36e40cc94130e6a0fac236403b9db639cc2a9822104de3b7430f80210075012602b8e068077191c325804900763b4a02bc0591ce500f60018257000100e61128c888007008476d80011c9216c40018619007200f4739834f0c5618a430f8ed51dae3b741cd81e9100609ec60983bd0796328c0298ed301322b7c9448551005e1d8c3b281dd0f3a1c4c391836f073a01cc08680c4807b00e40018e491db600043c586190b62186c30e8ed71daa15fc13089250e12328c64483bd0796026410e8ed3040e3d2c1b74039800639240108edb0002381c10d80391ce6093430f816312ed00e600080391db607b476b80030c361e2a01cce491db6381c10d803900ba00043c580391c923b6c703803d000100e67248edb1c0e086c0018021000225dc1298039157a1e2c30d861d1dae3b543c681c0807300847248edb1c0e086c4bb825300021e2c76d80030002186c30e8ed71daa1e343634003800200e402b81bb000607941c1830904ee328a001c057037600e476d8e4900420004703821b0aa601e4739800302c7049476e4003852e1db43b4874f1e76000a092c279070502f63b6874f088501e615682b31305015e72480211db600040928e73069e015c13d8ca315be01e479d8ed70ed202f414b4057824a3b6c7248e73069e015c2d8818500422f4476e80791dae151c2b7816315aa23142eb82970eda1da43b587eb0fca1f2c3e7858d0d563c34a0984a12845058e05e8e7280f3000476d8e4900f20494739834f02c6015c2bf81af044e19ec75841639e6e258c7698163171e2e2476b852503c2199a02bc125069e39cc03c80391c92008476d80010306015c1288e730c8e192c3c68eb10706304c13b81dd0612328a0c1cedb1e6e3b4c37d9222824b3b6c724803900f2049402e82a31d623cdc76981831dae078c4208c12830724940b1c6fb1911))) (q (q (ReplayFast.packedGroup 6 0x5c4002402d89c61152002c4b3227d00060028001005a00a401082b512ce08fc363402d800a00b41308e2318260014000802d04b639240dd80290ee2322437382691dba10cc600402d800a00a46098021194600b471181ed1dae00cc76e802f1daa18841e18401165a3c9459d402f806600140168e2303da3b5c0f28e070a9a328c000802f1c9208b401d4033800a00b4330402f800a06ec0198c12805b06ec0168ed7000a304c0178ed5078600042c28230805f328c0f38004805b304c65180530376001401481f31c0e00b40248ed5005e3b74200929f0eb61c543918071019204846ce815702f500be0028d79000a07cc70380010ab600a40178c8904860eb2024c00503e6381c00081bb0052304c3b8820719123b746bc802f8042086428a40059ce6304c3a680050052209a002c02f000a3b547398ed70c5a00a40108c1307862004596402f809206ec01781e91d6209b47038e73182600844bf87f1005a06040c985571da60b643528ede805f00042ad80051daa01240dd8e730052304c0108e2303aa3b740f589770f4201540108001052a06d43b687690a3214743a78f3b088649647038249191100160248e7300520084027827b1dba001476b862313490016024804f04da013c0f4804904f63b740dd8e7318260084724897f25320a54002876d0e2600ba027c049037639cc60980011c4601540278ed703fa15c46db8021036a084433488ce809f304c711805500020f7402481bb1ce600a4010804f1dba15cc0da82111e72084427d88ce809f16d42bc840b0c2e21240c2404980923b5c7398c131946014c0dd8029004200040278edd0c46152c2b78b47053a15943b687690e9e1c7c3e581b91c9216cc04c85f921d60312027c11b1826328c1378581000216d402981bb00b2159c08683ff034e185a024cca3037639cc0148c13009e3b7403281e900b201d476a8625009101d600080590b76156c03a82390bd901d67398053004232249318295044e1db41ff8713033210d2032ce7319463b74000855b1826014c0108e23253e07542b9875b1daa06d438a87230422066479c8e490132072a027cc13194606ec0278e2303d209bc02cce071ce60084724897f25120a5428d80bc809f15e400085b50ab639cc6098ca300a606ec027807900ca063402c8543007a148a032c579000216d473980211c920734032821112fe148c0c480ee80cb06d428e9288809f39cc00085b51826014c0dd81d7009e3dec02cc0210002084411c8233036a0a546448e070a324e743b6404f837607fc0864029809e0aac027805904c2016402782571c9200a460980650c7a3b5a032c065009e016460980010ab601d43b98e0680eb0a8c8c54029982601640278065194601dc76e80291dae014c0498ed507860e843fe80748127013c1518077007500a602980010ab6360c1de82571c9202640148ed5080201d405c87b6805302641de80010ab6014c3b883cb19123b4c01493e90e1e1c4479d8f31042208640588e0701ae06b40258d0880ef013c131805880cb0a9c027403b80760002019c0010ee2322410c80330ea21c540e4404f80b2304c01080011ce6049430c804f00ca074c0f08e071dae246c319863f19123b7476a8077194609b472488cf0b664aa467e407792361864010805301261004063871f0ed20a6c03988ce80cb013c092805900ca328c13d8edd0c3225d4326826d12da137c20b850b0fb23e6c7398e4924fe0542032c04f024a18647398c13004200040328edd00ee0a743b687690e9e1c4c38f81631dae152c0e38e07005a076c3c481cf03c5071e1198f3682c7014c000855b0c7e3b542008075018e0ef41df80931da644c4644406580a6186401080010c6a18cc76a8ed7078601d438a876f0539013e02c81c70376049430c8e7300b2304c01080011946058c76b80651dba152c14e823d0eda1d3c389804f1c0e00b41a987891912073e1de86f2809f16ec2b2804f04664cdc1c58383279617c4230819786c205e2032cca300ca058e0dd80010c66065c76e41259ce6016460981251dae0784115816304f63b74311896e82c708ac7398c13024a3b5c0f080590042000465181631dba188c2a5829d0aca1db43a780770373091400040779ce60004724807724fe246c64441639ce6014c0f080210b0209bc13c8e49013206e473980210002246c0b181f707fe073a115c059038e39cc60981251dae0784651822b1dba152c73981e10042188c14e876d0e9e00042b2823d048b16ec6db85ed0e62381a11ece730042392404c9299042202ec467422b982604940328058844f024c0e7c9f90529043673980210002392404c80c70e3e1da414a88cf021a25fa032ce731dae0784010826f00ca06e64bf8e070fe2076a092ce7318261d3402c8c13024a06e40e781c700b1073e7398edd1daa1894000855b0afe328c2008197159e3c942d541b98372328c0e3c277070506e60928edd0002156c2bf8e730042065c2d581990e2a1dbc14a821103ee246c2f685bb00ed065e0f4838304d601de73980211c9225fc94b405980ee0aac03b86191c46304c0108e73038e01641228edc80b3388c60980771ce6065c76b8571038e186402a802100022c6c65180590369065e0e38021000218cc31f8edd03aa3b5203bce231826000403b81b9032e3b5c1138edd0456) (ReplayFast.packedGroup 6 0x126c099934e82771ab426f87dd02671f5c3ec87811f363f4c7f38f4f200e1b1407280ad0cb60dca07dc68f0542066c19c867f1ede03ea093cf010e161f6207dc6ad09be03ec3eb87d90f023e6c7e98f4f1fce1d1c36240fb8fba4d3c2508a2481df04b40d2822f0ab103b622084e30f51035e26e93b70846236a067cd952816242c0ef8db4817b12a41d1409989ce107a03dcf71082501e630483631ad618248548363236603d426281c080eb00144c087dd0fb23f4c8fa898280df12a40de406598fe39a41118ec680674ee43ee4005800a00cc2588065004e3dd2032c033000a12fc0028033187200cc19c84b100de00142db868f225e13f405d8811186600cc258800521860bcc7c1833900420dfc1bd877501324b52019c4fd00ca13bc002803301c601e403a87570042212439040799f6644240bb4065868600ce032833f000a1ac4277803280cb01e40378005021a3e0c0ca866f05e60bd4093806500a2065432d802b1ade1434010807b1092212c4d3899b0c1a173c270914f0f761a9c411407b9ade12cc34784fd0872440428884c1098a453c3788fab1eaa45ac1dd813304f211bc0fc40659ade06542cc86ed00420354424806480f301e40d9800480f301e4010807b127611444cd407b83260084002893b021a16a44b3810f064200ea03cc021000a289c7c187ef00a101d686b834280df01bc1d9800480df01ec010800500ea0ce47c18b8d00dd01d603d80050a1e00844bb833f021a3e0c03a85870b4601e447f88ef11e623d41d883990832127435688470f4a0f1203dc00500f6038c85485dd00f7001428780cf01ae02f402880ed0962043403780752186161c2d18175110201ec44440ed817a01443f78004817b02f406bc211000a31141a240cf909e01d205ec005225e143c06a8fe1094e13b41bf860921524c2c2de83db0d29024e108834480eb001428780d5096229c2038c64507b501be0028f27021a44042628639229d0196804860f139100ce08691510cf23dec36a40058a0a17f40028339012600cc7f080512202105c032807100de11444f0898700ea252a049c5050bfa00cc002833912f23f84028844108ba440420b806500e2178c03789e1136e175421686ad07f62732019c5050bfa01bc002817500ca00cc1b5833904fe1dd44b08f8926a901be4e180658a0a17f4032806f00e2001419c827f030a0144220809323e2440420b84e912f202c405e85ef01760dd44da40bd964226d44d686a90baa0fea049c00504fe0144037833900ca00cc1b581750eea02c40b38955029624ca032c5050bfa02f40498071000a0ce44e086a9137e01944bd40bd8066255a049c06f00e200144d589c10126263405e8fe11b0a014205ec175148a24fa049c071000a270435484eb0066255c03789ab09f209fc028919706ba110424e893f02ea2c844dc868b02220ec423c872526661d24417815a80eb0f1c09d4071819e0012037c005096214141e9806f00ea44047d98097067201c40ab407580de0f4c002850502ea009c076815680e34c4417a869d0d3e0f448a0406f89f201bc0498fe100a201d435483ef00e101d60498fb300e9024e002802700de04841b5850500e201d40178097017a209419c827f0e7a48cc3ba40758a0a17f4019827f01ae0142038c5050bfa00cc1e9895d04fe465c028406f8a0a01bc13f85fc80df0144019919712ad00ce01980751296145c0024033800a4dbc019806f0a0a17f41de8033000a01d404980ef09624da40b98339017617bc97e807112f103be258936913c1024e03a800502e612c49b48b5f1fc201448448b19067202ec57a85e3188101d6002807526de00cc03740758a0a17f40028173208a0ef42589369067202ec2f7897900ea4d444df85d106b60d847714075877a00140b9833912f212c49b480bb0c0e0d6c1b08c3680df30ac21c40339852001601089a900de00147d9817701f6024c0198127004226240288b1500e9024e002806f0066049c010833f04fe43741b4835b00a202ec4bb8f290866322c1cc807480df001428280330bfa435c010833f04fe25dc093893b00a2058c03a4033800a03bc277934100420cfc13f897708ba049c02884f9004211044cf83e10d5e21d49aa4005804226a428285fd00de0014019809307a6014409384d703261aa422084f900421a2c088835f1dfe01d43a18745093a211c3dc8725133e0f7c1d7828c800b216c3328181000a2422037c06f006506661908ac0806700844d380330055049e010899c80df00841e9893b04fe014403780b98cb61ffa037d12d004201bc07580b900ea049c1908966832700844d340b981d6143401080b9204901ee32d807a830b45fc794869c800b199458e800500b60bd489692aa8303216c58e800505ea0f4434e413b816204ea0b1c39901d615541ab41578bde02ec49b85d9237a324a092ccbd196236fa08ec0211679046e0108a8e821b1a3c25886a281df14142fe40ed867217f206bd19712bd03268718b36818f17442ea8a94818b1abc19940bd81ca03ac65a805081730c8455c4099831a03da049c4ed23c901e601088f080ef008454440758042266a038c5e31879019625e8feb103901668248a8c80ab3eec25e40538b0628c2027cd65223a03b2024d20f023900ee075922120e900ce4d480e7133900be2e78640800b)) (q (ReplayFast.packedGroup 6 0x40bc9d380351f5a0b9c0728051093646c422983f3018a054c10e8af2806b1374871882d1fa64e9c8418f9b06b60ce487c80c5142208747a74007815e3eb417380e500a2126c3da86ad09ba13d434590e306b62bac41684231fa64e9c2e590e3105a164c229838d21063e6c417835b0d16115432f865d08821ab423b80ed02a6061c06282bb013600d4003838e815f0ce4048d0e3105a3f4c9db91f521f2282a03dc017015e01ec554936306b2294480082e700a101ee19c807b05ce01440c2919b14e901ee356809113ee01ec50940af8672005c0578b010d5a424c5ae40af815e05bc19488bb00a102be19c80170122284c0ad8a3e8123128c01987b515e901a600b89a900d201848718a2f10620b9c8178f01168101a64d48067859600c626e90e3105a3f4c9d3835b210603142d88831205e3e6c073847721f21ab427a92110fea05440a78f0108ce108c04a8031281e1ea4393838e80c343e45a7403b8cfa46aa00bc021002e00ec96c82e912d6410c774868f097214048d383630d7603543fd86f1026e00742658061025a0dfc36e40178076019c9e2800509721a3c7f890f105ea005c4d9800f0022205a00bc68f1fe24f1425c81171c2e04fc40b8017001e022a033c00500ce2d240578005151644f43a184eb0d5a3f4c31886c480cf02bc033818911fe02444524067934e00ec057834500ce00140be80f306521a3c25c80ef0d42196c337867d05ea0ba4179885d03864f5405c82290482097c1308cb31a56355c6d080691af903be002817d01e64b6417a82f3027234e46ca92b5037e3532066c49b165102e61a586f70d4e046c24d835900ed019e0338005015e04ca048c359017101f61f28a7c80cf02bc347803b0972106c0dd8501000a0b2c1a2819b05424b4c0be939b065239349ab80ef00ce01f435082f51ffe212c048407da736212c03e40678d1e019c42e407d8b360a8425c81bb01223c4c03e81ef004a082414180cd087a0eec5c5849681230844090849302320094048820907ce10f46d58d8d1ab64a8c3af832a81df23fc45288f5017b0d6409340b98ec244f2059c4b90d42196c98740af800a00ec43b81170d1e163c0288441015e00ec08b868f0b1e01441a289a70d5a136424d84f50882084470b8f01261e1f5c3ec865b0f021f147cd8fd302a23f9c36280ad01ca17241f880b904760bfc15b80b3066902e60ab836725e242c434982ff0346455c07740af96922d1c59c84e3083e2cca01dc0bd276a00ea027c359198500ee0b380bd015e013c34783630de21adc35d83391f06014408e8005007622345258a49140627c442e83590ba20a3ca138e7506fe368201dcf8300a20ce400280b900764724551403ba18612d435d800501e604ec5aa803b16c104ee2e8828f0d76430c34e84b50a46200c09d837f100a36546a481bf1a6504ee1908e62823b001409d8a0e809f02f41b2941f0d1e47ec2698f8300a20ce405791a7023a060430980d506fe1dd40278cd7090605b41bb80b902c506167e293b682cf02f47c180510d1e0ce48d381670302035c52089f5149e0d6408884230f81035e1b1868f234e014424d8185212a27cc06b89ec830b1dd43e389e4830302f434783630de2134c35d860f0c26469c06a8f83067202bc002811d06fe1dd40278cd7123a10f4241816d04f60ddc0b182f320122fac438404f89a6132c262868f0a0212d42cf804f031206345fc41679f06040a0b1c37f0d760ce434e8523100602ec07b411d86c6326c3ae411b89ba2be205ec00513461a3c05e811b146227a408e8a2f1f0628ac1dc900082b7174405884290e75047689e87431fa647d4513411b817a04748e7811a823b0474251934f0fb23f4c7cd84dd0d1e3f9c30190fb01ca196c262847101f5047605e84a3269e1f647e987d71e5a137435686c5023a44f4546411da6c618da05ec163017a20f451740bd82c628c405e868f02b604720b1c0bd0d1e040c0adc67f09561a8205ec68f015e02f443f887d13f6056c2ce859514e23e9c4dd81d1207e1a64172865882b702f45178a310d1e056c4418a2882b713742798a26817b02bc4d3883d02061a3c44180d506ce12ac33f80050fba1b0c3ec86f71f3615e47f380e508c6157c2d580bd0296055e0c7818905fd052e0bf8048823b28ac24d87b5144d040e3ee87d91f3603ee9c38050815f001407d80af0206249c08e41038206196c7c1805109c6001430188250f7e052c446811c82973e0c4988050827700148e48a6e815f03ec00280af02672a2c0028b49068a44f41ac8c8c815f001407d8a2d015e196c33f87ff167d02be07d800502662cfc3478f6f165628b40758005015e2cca01dc6ad01d61104252810f00763f9c39a87810f860c1c18583308267001407d8b4909d644b43478f6f165612ac20d86a10b0e23e447b859b207e00145a3868f06ce220c37b8b390bea10841d8863106e103ee7c180510266196c07d813b1012466c4fa413b9f06014426c8fc881f703ec099865b1f06014434791fb02762024449811c82771a9c40a413381f6040e7c18103023b1a3c8d3836301aa2f0a07dc3450672137c07d8a310d1e128c3ee87d70fb21f6c7968f9b0ef644f480d814f151e2d0c072883d110619fc2558b4d023a3dbc350846316a62cbc2c391d881f7137c150819b06721ab407d813b1456) (ReplayFast.packedGroup 6 0xcc03b4075805e0186010893a806b131c8294017804200bc00b80610069005e017807b004225dc03a801680f700844bb80070a0a00040c2807b020600d203dc02100f605a20c2c67f03261a7496281c682d328c45198fbb276d02568a890c90d3901ee80f802100662d0a00bc02f0042442400b8a3280ef4d5459a402f805e0aac1b081a680df3e6c8418fd300dd00be03d8077005e251a046c1b704de05a203dc07b00ee00be1b280070d1e507c01786f107063e5c269942880f701dc282807b06ca001c3478f81121a1bc40d988370b3e0234014407b80ee0d9481e800700421a3c7c08db300a21dd40c2894880ef01dc04a807b094627749a787d71fda438c4ef409580f60252076c22301d9071e00392608387001c97041c190560e9a0dfc0071a7d01e61558078837b001c19641b9800e17f20dac0071a1506ce0038854834f001c1c141a588c219420c9c68d0cd9061e00385e08303001c17e416b800e0c020b3c00705f5058e00382f882b7001c1a34157800e0d020a9c007068505462a082668287001c38e413b800e4c12099c0071e9904be0038c2e825b084455d41278596304208ec2cb16e5046e1458b808223001c58b40fb83121e0a079c48d1a7903b660c83f881a31a4486240c586c61b22060c33b142d025603b809513c21f743ec8fd323ea270a04ad0f900ed024606880d522ad01de4a3807700f70d84003867921ba46341c19077054600f46a34077800e0d841c182a3129202444a5406f8d52001c78a8f8d274e0ccc15b865b0b92081460d402f8cb619fc4048050800f0014003833b00de0084017800706760cfc4bb807b08c201dc87592db168a025459b4077950e025403b40bd88c22d0204ac10926a901ee003802f067601d44f490eb146640f41a588e901ca43348008a2a80eb1f7478b805c80c7014424d804e805f00bc003846109be014403192db000d018e003833b0936013c4d4405d89be053c86780fa805f00bc003833b067e25dc02e80630fba1f647cd9355000e0cec86d8b3680c7017401780070676436c519405da1f2001c19d893a805f001c19d910900ba001c19d90f9005e00d202ec4df14661f743ec8f9b270e053c8678b44805f001c19d833f12ee005e871882d10623e6c8178017093628ac8668873144d005e9158a26800f00bc00289d9002e00bc4f08021005e001c03d8094800f00bc03d8339130a01d400384b905ce0174028837b12be126c5f782ab0d5e0d74088814319861e4c43388650bea081420b8281050a2ef40314095a1d62a3a03dc02f134e01d43e4800680eb43e40178948809f3fbc871402f809e005c002802f13b5013e017804f000a01be01089a280cf008447c404f80f6013c03384eb05960d6c8718477105a0af47cd90831fa63d3c0628fa9274e025470d4067805e013c033800500423e14516404fa092013a033c00506722602027c02f000e0014108834512b61aa4849804f225a1a745f385a306fe0dec046835b1d7239dc60a81dd12d1013e17982e0805f008403a8021005e439c0278067000a05f41948ccb00ed00be0338117005e013c4bb8007097202f42d18ccb00a203f42c78dff0cfe04fc0ab806f0d1a0e441e6830f054a181432440bd817237fc79e82e08173332c02840678042019c03ac017009e26a2033c021009e019c35684dd06b6016e37180750fea05449d383f5144d013e01780170672016c027816f00f629d417380f3017a014203dc33901e60b82027c05b06fe00bc19c836b000e1dd419c804e80b7001c03d805b05560ce4076405b80f600bc00381170672030402d80f30b4a05ac1bc8b7c80f700bc19c801700f602e4509936314e902e626e90e921f2279203dcbe7000d013e33f84ab225a1a741f68b7c805f08441a280b9005e01ec108801701e605bc1bd837f02360814356804f12c1046e0b784dd12c20d6489e812f10dd03ce17982f10d3a3e5c9629146817301ec003805d842202e406085a50b464b14a0a907f055608442d3932b064d016e3978fad0182016c07c805c819f0e241a580ce81df49245578ded14c103b600280b90182169496292b503b203ca060ce050d3a0bd473540b9897245049638138815f2abc6fb9248813716b43668bcc80f700bc00b807b09464d3c3ec8fd323d2270a03dc6ad212628fa03ac81d1a962092033c4a3236d00be003821121de4d3c780849900a219fc89683ed05c1001e003800513b200bc00b8005000e276a017c007005e019c3de800500d30084545402f805e001c00289d680ab4124537402f8672019c0038055000a29bc868881d005e2bc2033c007000a01a4033881e80d3019c003806880cf019c0b78339022e001c0028fad0e5e03e4178836123f22dc446580d101aa226c296853b11aa17ac1ad8c4c80cf00140038067103e01a68fe8021000a3f4c0178b3280cf0ce4003800500ce283c03a8af080cf001c3548005212626f2003c067000e064a033c007002e2784033800721d6257a033c007002e2784033800713ba045c0b78d4f00a2045c0b7836102d6030420380d11395019e0038339130a005c0338a5309be128c8bd935516bd019e00390f9129100d60108a2e800f0084034807b000e019c8718831205e00d41738f0100a100d687590f913e5001e19c84dd000e438c1ad882d10623e6c84185931fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1bd88bd021101b6036816d0f0a033c0b981751266252c824894882db060c06780530f0a05bc036816c830b1a4425a93a88307022c3c284db13b5053e1b0930c82974f8c0c1413b92e2311c4b940cf8276033c151814f0116052c0c2414f819e04a41b28a5c819f022c23980cf02da0c840a7418583720e020b6ca4d149611dc8ff84eb21c60adc50f882d02d33e6c7e990070cb642340c0414f83723622067c2a3019e0536002838a819f033c0a68007118e3eb482180e501162b5c56c8ab109d643820a6c0cf05460e040a5c361025104ee0029192819f0a8c067412981163252084c08b012d040e189859114c9013600b80968067111425584f10cee1ebc866867108be1b6436b921d270a01342ef84c91e0a036c01940f9802a025a06bc505012d034e00e800f016e4ca2066d21b0c21027e04f8324817303f4256867f00b602e49c784951edd02e60b5818105d617fa045c0170116013e02780b921d6278205cc04f002a257a027c04f21d6005c05c82e71fb2266205cd0eb002a141405c93631fb2288a05cc0071839013e00a80b9009e005c00a8505000e19fc89680291d621a745318185256a4c341588e23038a3702065d1ff155102e600a895712c2039c4ae40b39a4a0b3c693408f802e022e7c184be8107088c736407fa1e24c2436b407781f204e4031c041007e05aa018c6790131005e018801680bf0cdc1be8138809f25448ff8960802f005c02893b50936005426f804f12c1005e02f84bf002d017e00b805100be466c96c865b1dd225ac96d8007002a137c282883b1072257c3fd834b00523ac484c92b51b61017e02890192336014480f8007002a27d43c280150042035a02ec2db194900c68cd8050802f005c028919b00a202e400a80771509005e00b805109360054018897d0d1201748cd896080bb005426f90eb12ba0d6c4ab8429242900c605c80512336014424d801515562aa43da8a98802f005c028801519963c043eb87d91e5a3e6c02e88cc802f014400a80171292257c7f189e0802f00548e8893321ce252a00ac01500a6005c010884900c6014402f8031273219fc07e89a903020adc23b406380a600844248015002e137c24d8077009e262401889a880bf00844c491ff076626a202dc0fd0cfe37fc79e816a8063212c40b401580621a3c00a805f2212014c00b8117004226244d289a700ee014427f899d00b6267a02fc0152212137c01080532736142c3ec8fd31f361f5c3c08021131226944d382b9194d005600b81170d1e163c0818015002e045c8a3808300fe04ec90992db0d1e163c25c80530042014424d83670fe6023c065844b01a60f2405989a6802b005c08b868f0b1e040c00b81170d1e163c96d8503002a196c029802109be4e6c06685070fb23f4c803859300a24e5c6028b34802b451c25c816b0d4207d400a403180a6137c01080630062022c86680e500be053a045c4df0042022c028849b01e2013c588403180a6005c282802102a600046ce81351d6219545ba8b0d162200c4587410381ca022a02fc05f0e69023e281916501223c440b684cd011d017e7f6805e8133063c0c4816680c7005c26f809905ce018a064c90f04a9022e26f814f0212014202fd0e31351005625c914702d60604020808b002a0b24224868d00bd026602980a4811b008c1c887af020d014e00b904300a501ee9218d8680930d8402440759b2a361c1828d4c80d7186c73e4053802e3eb40b784b90e5e014c0358f991b2a361c1b083031b49014e00b8fad0e5e00fc0b7805306c247e4907809100ea210a029c0171f5a1cbc01f80e502de045c7268d4f00a2126c029809123f101d68ff886880d741cc78192f30cf21a343bc81c680a7062429f886910ca071c32d802c80671a441db40178066128c7018016806701d40304017802e00cc1d98052806701d40108017142a00cc0354053802e014c03ac017178a01ec03a84a3002e137c027899880f73abc03ac017178a222c03a407781e2371a03ac017127100ce3ee87d91f3600ca035c021161a1f743ec8fd3161e47d4582405b8132119c3da40538042285487c8b108067137c0a7802101ca03ac234402f800e367200bc02f002e01d433c91090066433426f8aef0fb900ce87c87dd0fb61ccc3ec85930fae3fb4251802117fe03ac1ab810f208204a41cb8ac300d63ccc064870d1661005e0198017005e1414010805311fe240487c8b5106ce016c5a1867f02fe01240d180ff02d5016e3478021021e240447f87dd0fb61ccc3ec8f9b094603ac0a68afb025202b40cc806b0542066c0da81f90406168404640538fba1f647e987d70f02128c00b802f000e137c28286ad2396401c28486c5015a196c08180e50b9212ac231839100a6063c15b8f15066a0d2c10282530346052a029c4a30a1203943ee87d91fa6401c32d8180806700bc0108a31006620f4519835b0d5a137c010805a806700840178a310d5a137c5178a3100a6289c36284291795005e019883d002d00ce03b8021005e25dc017803280ef005c0a88021005e001c26f887d14661abc03b8a310cf21e640c386d71456176c24d904b144e0d6c82d868b15d610945124077804200bc4bb86af2126289a019c7dd0fb23e6c3eb8fed00424d540644017804200bc4bb8017005e00848848075134a1f743ec8f9b0042) (ReplayFast.packedGroup 6 0x9c79a800504b603062088c25012a27fa05ac0330d0a00d204ec0330bde47bc00382c3006600d401b82b9004e361a04cc2a7113d025604e841d012a108c4de4095883a26e2046c005202d022e69c8d8705aa36fa02ac02100aa212203fc2a1006900f605b803c80eb140c26a406f831a062499491e1006901b612683e30069015602a806d006600d401b818d0312063c58f86cf00de0a2c1bc87b300ea37d471f821b1d5501d60c58303247901be0368055006600d401b8189031e2c7c367818d025a397467a82cd0da6383a036c06300ab210c0c4818f2021014e0108b0a809f00cc5748034805f071c0df89a10359008e00886d7000613bc258857a803f00cc01a801f06fe01b200fc03301de00d200cc5e50069004602780330022007c05a80350a5600640118053054e0152011c02f006614e429585ec803300640118033003e0044964402f8066007c01a802f01aa14e4155860b02a210342188179041e152202ac1ad00aa019e1bf881880a700cc01a80110a56010c07b8007036100be029802f00ce014c008853d00460b140468e6b0272381495a807480cf014c6ce804f00c700cc0ad405380a605c40b7801500cd014e06a804f00c64ef40294063809e05d442f83910f5e005a029c04f02ea20fc03183911bfe014c00b88af209224a2031c52b006614e42f88035002206c402a837f01dd015601a803d00fe312a027c0211095012625c8f771c09010e4538251006900f6129924f006b035c01a802112ee00f446a80490372025c02180551309010e86e804f008600a202ac4eb006a035c024809715fe438c23b882d056e05a2027c39124ca0d3201ac02112ee023c00b84ab088a00f41c8804f0cee13c402a80071e064bcc9328035013212347a2904a80ab00844bb8017011e013c00a80d70e820ff42c4403d804225dc01e8049002e1ebc04540498092001c010897701ae01544c280291f06014427288d511ae018c32d8603104a1efc49887a3141d018e7c1800725b21a7403192c500de2ff40e14055800e19e404a4049804212fc4bb403d804225dc0248017012e035c01089770092005c57f803d0eea05bc02a403d809201440108977002e035c57f81b911aa00f44c284e521c620b46cb8f9b1fa63f9c2278602807b4bcc86e8679018241cc01e81250006497c08840558f7a29ba024c0d709561ebc07d80fd15fe025c33f846301fe261406b805501ae235446b8021009225da07ec7af0042022c4bb40fb81ae03ec05c8179002a2bfc33f84ab08c603943d7872b130903ee04b8015130e253c3d78ae281af00844bb80fd109a4bbc25880050242049c07d80c501ad049e40d8cb50cfe30ea090c3a901fa3c7432d92d701ca1a0a07ec02101fa00146ce41038116118400b40fd971a25da073c1731fc1033614580cd019d01ae0358e791cfe1874740406b80d6189c3108e8480d701ac73d40cf9a0218943158eee819b188c3168eec819302ec625405d80ba32ba03fc25d04b6058201ccedb0072381a036cd391b760894620405b82aa1e9a026c42b1362109c4eb403b89de446c7e68438806700ec019804d25e6179c33c809921ba179419e84ef010e01b429980d503364d042d5404d806600ec33c8099067a0a8c1c183612032016c0bc8461009a01fa029c0171259013602987bd107500ce01d80330cee4064026403380760cf4151838306c2406402d869d20ee034c064925309de12c4019857b020a008c09388a30f7a23b2064c6d71f2e307c34e8179097243c403f84910022035404691070aee04fa04fc115058d01b683481c680b700ec19e919280a7005c4ed403b8206014c156806d121a00ec68f85a501fa471c06a403b80da014c081819b055a027c0368053055a040c486805b0076066c00381b302424974094803f019203342f4406d80b6014c08182ad01cd016e0298103033601b415692d300b6005c06789d881cf3bac0cb890c819f05d40a640cd8b76033a036c0e700a60ab4066819b025e01b440d812b01fe027c40d84ed033600141569079052618fc27b412b89da129c0cd81c325ae04ac00690ad03824b7a036c4a7000a05d4036412f80a603340738005055a3bac1c18175036600ec090925b24ba04a4892803f07a604bc77c85e90b7606d2094c19b055a07e41358ef903690486258810f0076066c0b181c3057e006c00680230a86082c05b81b4819b039c2828097030e039a04fc4ed094e001404f800b0199043e2cd93ac82131a1c351409f89da001427e8293013e1842073c0530206039c1b0890c81cf040c00387850116014c483819b01cd040e04584bf012d03f634685a50ad20c3c9e98647033e11aa073c0fd01ca039a07eca0d0d060adc32d816681cf1ab40cd816302d60adc32d90071b72207405687811a7606d2067d203049501be0b580df02cd01b607e8a5680a701b4067805302e6061c09d405380de05b409480530372053a037c06d12e2039c067806d02e60424275800503060a8c1c1834b021e2994345910f020620b40378a54821f043c0ac8f2d029504260c380e78306048403680cf02f2014c56a810915b2039c5634109819e04243c2418380da033c0c1817502e6278c0c39049140d061e0028784830701b40678183025301b4094418382de014c501416d8e5a301a084c00706f622f2036c0cf00da)) (q (ReplayFast.packedGroup 6 0x2e62b081c70382010a035c06b019a18a4067405998f2309c16b8c96805700ac05d84df002e00cc05e80590172294490b87d91f364d545ae40b986be3f8c82488e9219e293a02cc0bd00b2265401580bb002e141423080b8817b01644ca802b0176005405e810313e502f601580bb002a43e45544059805602ec00a80cb00b2277c82489dc80b300ac05d8059219a005a02cc02b0176039402c835911d1016601580bb002a032a015c02b012e008405e8b4d02ce005402c40bd804200ac5868167017a00545468eff06be1d0c7cd88eb12862d0205ec097005700840b381e5151a079c0158fe306be400405e8a2e83cf00840f28a8d02ce079c268883083cf059c0108b4d0d5207947f28a8c83cb005401540d3842241fa017c211005d032610880c8806b034c01a4033806600d20f1c2112585078610893aa81b3084406c41df84220a420d7c1af0069077649080348217084408541db84222b220ecc2111769075e1088ab483ab08443ef41d384224caa0e8c21111b1073e108943a839b08445f641cb8422413a0e4c21106a1071e10888d0838b084492841c1842246620dfc2110b8506de10891d2836b084498b41b184222e3a0d6c2111cb906ae1089234835308448ef41a784223dfa0d2c2111e6d068e1088f34833f0844176419d848e00d20cdc19d0069066610881b0832f08ec01a4193841a00d20c8c19b0069063e10881aa831708440d64187855e00d20c1c2a5006905be10885ee82db08442f84169849e00d20adc21102b5055e1088156804719e4011402b817600aa0b3c021169d02ee019803501761bfc01980052445058e1ad8c168177207c01980bb103e2d5c019803501620024644411d854e00da05cc0330172005c5b5904916d102b60198035003e02b49318037806600dc33c9250806f00cc08e8567006e058c359802e82c7007c08e856700664b0c0468028823b4bcc01b40998822309404a8d98806f007c0198716803f001c013801f013200cc01a8037004e0ae408e4099806600d491a924d113e317200fc163013202d40198035006e007c58f41638132009c0198035006e001c06b86531f32017206bc0070585026605a8007006606ac0d49381006600d401b80071e6e35ec04c923526ea119456880d700a20874078889682c30aac004405799c2015c1118d051da2113c76c40c58b82046a008c011018901e6008807882b300444e440c38022030a0aac011080505460088adc829f004482540f3802203ca07ac01101e905360088322829700442cf414980221fea0a0c0110c0104ee00887ec8267004418f40878022021a097c01125a904b600887868257004440b4129802211f2093c01114e104960089008824700447d04121802240fa08dc0110a8500960088024803f1b3c00f411188f612240a040ff8596025a074c319170d035621f804d1a21017602e80d505b2202a06acd9305be349a059c0d50e3202ca06accad195e0b34652405d80ba32ea063cefd163d027604e8b9b17920b545dc409d813a2e5c5d1409d859a0b6c5df406780ce31f416a8c7080cf0b3416d8c76808b00cc0748034801b031c06a400980c60274019803501fe001c022800d0222012c97c8008801b00cc0038045209e0034033805101fe0492033c00d013a03fc0338033000e01148278035085e119423184ad0bb102660198098801b01140198bed054e004407f80450066477ca1d800b17da001c02a800d1bc200d404e811b0bb21b2c368800502423cd410785c107120d841388149184a22c4414412181fe00cc01a8009013903b60908123059e03b4669412395a6315a090c9af042e08741678c62823703fc022809d00662fb40038ac923be50ec0208033006a365415385f302462f841118c0a822337340d28afc81fb1f4c08882cf01f9035e06b811b1d220b5c762411b81ae0b741678ea88223395c63a82151c75027607f809d1b7503fe013806281fb26bc66c40d79a3233cc1688cfe80cf035c0198007006a00dc4ca8ae1008a027403380ff17da50ec020811119263b1c10a8e4f01fa3bc4100826f1de904460198007006a00dc5708a6081ff02740228007132a035c0198007006a00dc57080671d0e324c10a8e4f1d8e1a7407ec0070ac22adc0d88e29125e0c1475540d7802201140998033000e2b248cc85270a52015467640c196fe395c10f8c74808b0114053c033006a00dc0ad406785162982022c0a700ce0274003803302b62ea416282c70cae1b5427880450dc1029e04e801e80cf02740198035014e02d403380f6816b00cc05d40a7806600d404e80a701fa097412d837f1e6a001406040a78066029c12e825b06fe3cd405a40a7814e00cc5f4815a814f029c0198f35013a00d41bc837b02b61b4436580fd0222035c07f8ba901420d840a48b85065d03fe019803501f72dfc07d8ccc81af00cc01a837901fa3cd411a819101ae03fa088c0331e6a2e4c5ca82d301ff1354054836127f903f607e823501fe0444112834918c9044672b82cd1cc503fe10f8bac81fb11d416940fb859e0a1a06bcb93173e2dba06acaa70ba62a5a05ac0050822309404a8d2e814f00cc79a809d000a056c01380d509e21b542e180a7016a097406040d58bee08d404e8033006a03546b0811b0cc6127c63e82d51891035601985f7000e37340ad820f0b82) (ReplayFast.packedGroup 6 0x1c48aa4035800a043431c863b220205dc095818d01b600d200cc3b300e6018c2588005003201e409591550312063447f8289022501e607b812680e71cdc83c406786d6019c28784b121ea182441e83b3098a0f6c09590d480cf12c487a84c50a2219148aa40638d1e13b444a913719920154061406180c2016e02d894b106a0d8c031812f1289018e02d808f1295016e010893b0066013c02d8949127e000c2ea8eda80b7018402d90191295016e031805b126643ac7d9894480c71b7c010893b00b605e428280ff006224e202dc04f0042058c49d404fa3fe014a018c031010d01262e08646802312c40084001993a000201dcb77193e2ec2000c03b0092013c019800100a630c402d8e7108f612141ec85a901d239c4031400180b611ec24283d90982168c2898000809f11ec242804f07b1016e5e9847b090a0f646188005009e016a031c445170600845ac405b8066122478f817e809f16a40e840499b8a121c23d86a28077001c5e94003809200cc0b4803b009200cc05a800306fe047492a4049807601240018033009e009c02d404f8092000c05a803302de01e404d81ab008244b2024c0b50006001c0274003816a00cc2dd800302de05b403182ab009200ca001c03b004e019c1b083830076009c0398c1f0006019c0b980b50556096c04c40738b7600cc2b18ca1055608dc6118066800716ec01980030076019c0138361015646d415580ac80cf16ec01980a900e6019a001c00302d901ce00280b5006601ec25885bb031a159c039814f0d45019e2dd803b016a00cc053802706fe05b42b38066814f029c05585bb0066159c0b6803b02f206340aa40a7814e02ae2dd80330153000c650409984ba309404a8c9080cf056c931403b806600ec0ad816b0b7600cc01d816d0ace02d4109803302d200ee0b58067001202d40198db701520e1c01d825b0272097404c403b84b60024019813921fa00ec23f825d082902a6019825924c5029e05a803300f70aac931406782d616ec03780a90156002c0199319000e014c11b801f27960acc5f480cd014e165c223806700f6444a0b5c033016a15146204169855605ba00bc16b0622005a04ac417012a3c940264153940225b20a8c1f10a4e14dc017414d837e135209cc16f0b72307c2b18ca0825326d42ea89aa8227057401941038b76159c0b640e78ba22b2a058c5bb00dd01e6019805b92fe0d3c84d8ae8802f008402989890066005c4a8805b01ce05cc4c6943f00a24114058898b073201e44cb85d5190a1a04640407980a226344c58399006602c402993311901016e00b8951002a264a00bc021131201e44cb901900f2265c0108989002e264c9298939131a26641af803300a601543cc805108ba02c402d401780f2265c010898900a601543cc8016812f25fc0e08ae880f300844c48c07012e00844c48017209201e44cc40b38d7202ca06cc0d9006502760c6809c81ef06cc02a408d81ee05a2037c1f10065006625880051ada19e400c808d0dae50fc321806e811b12c4002808d0dae429c359814c81fb04a436d40db8a5a062429d816d07c5027e5d58bb1042e2f3a02dc0eb00b50196a1f80388093159c931404181da024c00480070352027c06d8065039e01040ed81cd00a61694100819f01fa07a413780490c8e06d418d894681db1b3c0e6818902ae054400440db81b61724032800703b6014c0d4856b033e03b206dc1cf001629ac032800703b606a402981030446036a081c1ad00a5036e63c82cf184d031663082171925019600381db00ca027e367815a813b15e40624089802a268a03dc07b05b60b345e0407b974a0b445cc4067a1da03946b0807b0142019c055809d12462e74889815b21d901ee87680e5287e2dea033c21f00cd017e0348007033a017c019815327d60154029812d020501a6003819d01b601a404f807a80d3008432d8053000e0014019808900d228b43ff8b3f0cee2d244c8834b117a06e2044c11301b6251c044819d01ca36d46dd862900fe35da089ceaf00a5036e0c380e5000e0154019815102a501ee044819d01ca001c019807b032e15ac06d84570226221c5f2802a8227001c02a803302a619dc368830d01e6381206dc0db00a6044c65e40db800e041433b815280f7067403d805281130674019808901b61f440a98053000e16240de40db800e027e177809f1ffd0226044819d000e014c09c80bd0cee036a09cc053000e04e46e2810081b7036c03dc07b1b29036e0cd8dc5020e036c78940898b52001c0198089020a0eac3d78152816714042df914e8113067402980b303d20224089c1131b2902266568089195d06f60108b59197906d60da81bd1cc6395c1678ce4837b06f40e382cf19ce186c67141c79cc2186c73241bd9cb2186c72a41b5836a187c3148d151d4a0b3c76041b59d7e06d41678d130c46345a0dacea30c463a9a0cec033000a05f20b3c05113360e644ce413b8202014a081d2b906d21eaa072c0bd033a1b3c003805301ca3e6437040e5963e014a067cb3f0e522d2a05ec03302a5029e00381d680a702f40028007014e014a05ec021014e001c05e80cf21d62c42067c0a7017a008400380cf207a0d2c18e90011611033e0538152819b074c135800b036a07ea05ec0150179032e304813a817b001c05e81bd000e00cc05ec02114ed))) (q (q (ReplayFast.packedGroup 6 0xb746ca4019800a00540bd80530032433402c805c8033001400a817b1a7206ec255844d00a6001c00c8da90f5e024c0728069073e36ec04583f71ece3102024c005002a05ec00389170096037c6c38049036e01a2024c0531b7e0b446ca4045800a00540bd80730956005402980070cee13c43d7921f0eb2022a01fc049008500ae002802b007e00cca1f8003008900fe01580031f6612c47f0803f006600140f0804d01720422015c0330056077c00280b5011100ae0ba803f00660014082802b031e01341538096809b00fc01981990016013402b80b100a9015e01f80330332002c45c806e80ab00142778070809b00fc019818f0332002c0e081cb00a2001415380330162015a023c00509de03f201fc0670057000c00280650065009e01e8e72804b14a429885aa8033116c22c921f011500560128015000e4faa00ac027004a0064039801f005619dc00a4027804e001c02a80ca804f00240398025000e1b2c015802708de03e2013c019000a12e40138ddf004a0cdc015913f000a29a40108046805700940ab805e804f009400c8053000e0df401380e500e6017c08081170a06009436586d10cee001c00c837d0972015409a803f27de041c06880dd017e048c26a85c51626018c04640278032014c004807703aa06b200ac053000a008400a80ce804b006425c800700a643c434e8f970d1a009468780c6804b014c003813f1b8a0b0c2fb40198972014c01580190d3a3e5c09f81f50dc10066039802b004e0134035807500d20394040916b00c212e400380550da2048c36586750cd6035c8588025028e0fa40c985c7027603cc00c4075800e024c0ec86cf287e02ba035c04d0056014c0039147022e045403482c700820402026c02700560014035914b00560134042814300a6001406a40278056009c1bf806b9ba2115a013c033009a00ac25c8053000e010403586cf004e021ca1f807a80d701ac019404d80e6001c02a8140805700ac153802b02ae01fa015c04d00e61a3c0159141004e0042015c073009a1a340038efd00c2014c042808100561a740fa8b1e80571a3c2468487000e015400286970cee1b4409186cf020e03742df8647087e00aa026c04d00e501660498068809b216425c869f0756001c3d78dcd1df212e434f86cb0d9e0184003805502461b4442c83ab0f5e457400280790102006421f93ef020e0234004804d01ba037c2e2807500b101e6003885909721a7c1d587af0d96018402a81230da238142d0808f004e055c02f850300f2012c6188107028a01f203cc4b90d3e1b2c367808d00f20042047c0071b9a1b3c36884b91e26044489f848f00d203b4046830d0346053200fc01f00e502260018038810f038409e407b80f60b4a02cc053000a05f44ff403d85162abc01e80c51912001c0298041192e01640cc852927be31e41688c7e807b0a2c11182151db6393c02980411dee021c025892f0079021e1118edb000e0a2c0208ef700a6085472781990a524f7c75582d11d8d0166029804b125e016203dc0fb043e088463d82cd018101ae0048092805701ac0154079826e1bba03bc01d0975018625c810e8047018402980230ff1018603089a700463f644a94061806a000481e89a306960c74028802301e223a44a940358046254c3de89a8804721240448035135201e4011817121c620b47e98fb3134e401c332865b1c9a01dc0484023806a008c044403580020222011c03500463eca01ac07b00c1008e030817702fe26a403c80351092008c03dc9a921c620b47cd8fed134e4f8c80d805080f31b7c07c407382b602f2038c1bf0db5019e2b58ab280c7045c0b282652059013e005818a803b00740c182ab0a3d011e0be8015157900f675582d71a3500d602789a8803b060c15581568023013c052400f86b20032000c001032a003c258846f098a1adc07185110cfa03d442e8265008d00060ca800f000213148a78063000213148a78f8f00ce0654002801d0022071413981dc80333714351401189621a3c3518001003a13b42628005266e453c00880190b52185421c8f2b0042059c767401d80ce0004262914f1f1e001400e400180ce06540078005006a01b4000803d00c719bc33e885c807b09cc45e4001806a000479384b100220654007868f0dea453c1b3803c808f453c267800f00321a3c2588d6f0d46052c0ac857d283100f635c850101c6049403180d0806b12c434786a3032a15ac0008067001e001428080350b36056409087550086011c05180b6806b00d40ca856b001e019c01e80051a4207140d785310eaa056201ac1950ad6003c0a4800109621444793806700220064002866f05ee00d408d8fab0af215f40c284cf00e209c4a0c4071832a003c2b5866f000a12c400880671e4e144400082f7006a046c0a4857906ce14048c3857f0086011c0bb8119022a34340124035829214bc35c80b302b2057c1cd809d0086011c0bb8133027d0006033803d032a003c00c80050892313c086855d18be02742048035013e06440008802807b001401e4067832a003c00c84b1025a16da031c0e302ee045409881c28023003c008403d89de3d8201ac5c10b6a01b200ec27300d9003e02a8c45003212c4002818d0312003c00e85b700790066033883d00321af434783b32616143c2588035229e131428890d50256) (ReplayFast.packedGroup 4 0x7a01fc03100aa007e00f89e080770a9c0174005800a00fa01cc005071500c60028042805f00141c1402d805e00140418c82802300440194029800a00ea012c0250065009e0148003004e00140648032804f0014001803300520d3c9348026805300a40018033005a004415380d8805b001401981a304b6097400e8095184a3b52014c005000600cc0ae80390142034c0144009808200c40208033287e000c01583d3001219fc33e83a500a200140018033005e04a424e802d095e2702016c00500060004017865b006617544e1802d01d636740ba805a808300040204031806200aa020c021006900be0028eda804b00149c8401f8f7a257a00bc0051b39002634e80050b4a00240d8801d00da02840d380168013002400cc005007100262ce85a50316012c0044011800a2eca004c011003a0014008800903a206042b08019004a072200cc00903a2158425a869f0d1a00ba008c005001207442b0818b00160544021400983e6001e0138005800a0024019800706ce0042002c0090066001200ac0151de63bc430f8e828013055c0b08157000602d4004804101dd002600f912d0011001e00388bd0021005677a8e870c3618a47444005802a014c003800502f6006408281bc80330114002801502f6014c00c8049219a32f404980691b7e)) (q (ReplayFast.packedGroup 3 0x176400680e7001e4802002c009006600142b0818b0022002c05881b1000d00160048011003e006c00180050026201c135802e800b00cc002869d002a15ac02740138006007c00d8011001200cc0d2818900521414258869d0d4615ac0a785c1002500a61eb81530059007e00480331066078a00dd2690023000c00480d9002100560378030801300ec15380270a0a02d4001803104e600243238013802a02ea004c03b016a0a9c00180310066009c01581a100720024009801b00aa181c01e8c6e80270d8c0138003006600240ba83610962004a004c0270a0a009400480ba802700a427e8189007e004c08f9187008e) (q (ReplayFast.packedGroup 1 0xd2002c0230007000c0028033287e0062002c0270012001406c80330022005c0d280370a0a042c0ba81730206014400e80bb004a007408186071926) (ReplayFast.packedGroup 0 0xa00840008002800b008400240038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28500 : (runProg 6 (evenMask 217) (s28500,get4 s28500 0) p28500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1040 u92 92),Z4946,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨(R u87 Z2817 87),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z181,Z4086,Z181,Z181⟩,⟨(R u87 Z1196 87),Z5243,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u107 Z2229 107),(R Z7002 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2990,Z7679,Z2990,Z2990⟩⟩,⟨⟨(R Z506 u78 78),Z4584,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1359 u92 92),Z5505,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7255 u92 92),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4808 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1672 u92 92),(R Z6172 u16 16),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2614 113),(R Z7348 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,Z4989,Z1108,Z1108⟩,⟨Z2055,(R Z6908 u30 30),Z2055,Z2055⟩,⟨Z2846,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z226 65),Z4202,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1228 87),Z5303,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u43 Z2247 43),(R Z7060 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7719,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨(R u27 Z1421 27),Z5643,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2497 49),(R Z7294 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3384⟩,⟨⟨Z924,(R (R Z4862 u8 8) u72 72),Z924,Z924⟩,⟨Z1771,Z6336,Z1771,Z1771⟩,⟨(R u124 Z2669 124),(R Z7373 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3997 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1136,Z5040,Z1136,Z1136⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,(R Z7593 u92 92),Z2879,Z2879⟩⟩,⟨⟨Z300,Z4294,Z300,Z300⟩,⟨(R (R Z1301 u91 91) u93 93),Z5380,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 Z2314 109),Z7191,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7760 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4744 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5775,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2520 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3460⟩,⟨⟨Z992,(R (R (R Z4881 u8 8) u72 72) u102 102),Z992,Z992⟩,⟨Z1853,Z6528,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z7399,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4034 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1180 87),Z5204,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2204,(R (R Z6970 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2965,(R Z7647 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1328 u30 30),(R Z5435 u102 102),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u45 Z2334 45),(R Z7229 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7804,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z756,(R (R Z4783 u8 8) u72 72),Z756,Z756⟩,⟨(R u87 Z1606 87),Z5843,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2552 113),(R Z7330 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3519⟩,⟨⟨Z1008,(R (R Z4903 u8 8) u72 72),Z1008,Z1008⟩,⟨(R u45 Z1892 45),(R (R Z6730 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2771,Z7428,Z2771,Z2771⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1071 87),Z4953,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨(R u87 Z2822 87),Z7464,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z189 u72 72),Z4094,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1200 87),Z5271,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2234 107),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2999,(R (R Z7686 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z511 u78 78),Z4596,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1365 27),Z5611,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4828 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6248 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R Z2649 u60 60),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,Z5014,Z1123,Z1123⟩,⟨Z2063,(R Z6917 u16 16),Z2063,Z2063⟩,⟨Z2853,(R (R Z7563 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z237 65),Z4230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1234 87),Z5309,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2270 107),(R Z7175 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3108 45),Z7728,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z587 u16 16),Z4704,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,Z5755,Z1430,Z1430⟩,⟨(R u113 Z2508 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3417⟩,⟨⟨Z930,(R (R Z4867 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1780 u102 102),(R Z6412 u92 92),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2674 124),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5047,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6936 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z4308,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5393 u102 102),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u109 Z2320 109),Z7196,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4749 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1571 u78 78),Z5781,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2524 49),(R Z7316 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3467⟩,⟨⟨Z996,(R (R Z4885 u8 8) u72 72),Z996,Z996⟩,⟨Z1873,(R Z6562 u92 92),Z1873,Z1873⟩,⟨Z2734,(R (R Z7410 u64 64) u128 128),Z2734,Z2734⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4046 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1184 87),Z5213,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u43 Z2213 43),Z6974,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2972 u60 60),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4452,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1340,Z5442,Z1340,Z1340⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7237 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3237,Z7833,Z3237,Z3237⟩⟩,⟨⟨Z774,(R (R (R Z4791 u8 8) u72 72) u102 102),Z774,Z774⟩,⟨(R (R Z1621 u91 91) u93 93),Z5864,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 Z2556 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3545⟩,⟨⟨Z1019,Z4927,Z1019,Z1019⟩,⟨(R u109 Z1936 109),(R Z6765 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2781 u102 102),(R (R Z7433 u64 64) u128 128),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z4962,Z1095,Z1095⟩,⟨Z2046,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2046,Z2046⟩,⟨Z2830,(R (R Z7485 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z194,Z4108,Z194,Z194⟩,⟨Z1216,Z5276,Z1216,Z1216⟩,⟨(R u107 Z2238 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7693 u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4624 u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1382 27),Z5616,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R Z2482 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3352⟩,⟨⟨Z894,(R (R Z4832 u8 8) u72 72),Z894,Z894⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2653 u60 60),(R (R Z7358 u16 16) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5019,Z1127,Z1127⟩,⟨Z2083,(R Z6921 u16 16),Z2083,Z2083⟩,⟨(R Z2866 u64 64),Z7570,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z4240,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1242,Z5347,Z1242,Z1242⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7179 u16 16) u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3134 109),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z592,Z4732,Z592,Z592⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5760,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u113 Z2512 113),(R Z7302 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3433⟩,⟨⟨Z934,(R (R Z4871 u8 8) u72 72),Z934,Z934⟩,⟨(R u43 Z1789 43),(R Z6458 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2688 49),(R Z7389 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3680⟩⟩,⟨⟨⟨Z88,(R (R (R Z4020 u8 8) u72 72) u102 102),Z88,Z88⟩,⟨Z1145,Z5053,Z1145,Z1145⟩,⟨Z2176,Z6944,Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z7633 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4346,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1311,Z5403,Z1311,Z1311⟩,⟨(R u109 Z2326 109),Z7207,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3203,(R Z7778 u30 30),Z3203,Z3203⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4771 u8 8) u72 72),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1576 29),Z5788,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2528 49),(R Z7321 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩,⟨⟨Z1000,(R (R Z4890 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1882,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1882,Z1882⟩,⟨Z2749,(R Z7414 u30 30),Z2749,Z2749⟩,Z3739⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4058,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1188 87),Z5218,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2218 43),(R Z6982 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2978,(R Z7658 u30 30),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z478 14),(R Z4558 u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1350,(R Z5483 u102 102),Z1350,Z1350⟩,⟨(R u109 Z2361 109),Z7242,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3260 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4797 u8 8) u72 72),Z810,Z810⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6044,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R Z7339 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3563⟩,⟨⟨Z1027,Z4932,Z1027,Z1027⟩,⟨Z1953,(R Z6774 u16 16),Z1953,Z1953⟩,⟨(R Z2785 u102 102),Z7440,(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R Z4983 u102 102),Z1101,Z1101⟩,⟨Z2050,Z6904,Z2050,Z2050⟩,⟨Z2840,Z7507,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z206 1),Z4190,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5291 u102 102),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2242,(R Z7053 u16 16),Z2242,Z2242⟩,⟨(R u124 Z3092 124),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4648 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1415 27),(R Z5631 u102 102),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u49 Z2490 49),Z7288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z908,(R (R Z4837 u8 8) u72 72),Z908,Z908⟩,⟨Z1742,Z6308,Z1742,Z1742⟩,⟨(R u124 Z2662 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3982 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R Z5031 u102 102),Z1131,Z1131⟩,⟨(R (R Z2098 u72 72) u102 102),(R Z6925 u16 16),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2872,Z7580,Z2872,Z2872⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4252,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5374 u102 102),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7185 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3145 109),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4738 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1556,Z5769,Z1556,Z1556⟩,⟨(R u113 Z2516 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3454⟩,⟨⟨(R Z986 u91 91),(R (R (R Z4876 u8 8) u72 72) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u107 Z1819 107),(R Z6494 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2713 113),(R Z7393 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4027 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1176 87),Z5199,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2199,(R Z6961 u92 92),Z2199,Z2199⟩,⟨Z2942,Z7640,Z2942,Z2942⟩⟩,⟨⟨(R Z429 u13 13),Z4354,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1321,Z5411,Z1321,Z1321⟩,⟨(R u45 Z2330 45),Z7223,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),(R Z7792 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4778 u8 8) u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u27 Z1584 27) 29),(R Z5830 u102 102),(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u49 Z2532 49),(R Z7325 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3501⟩,⟨⟨Z1004,(R (R Z4896 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1887,(R (R Z6628 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2757,Z7423,Z2757,Z2757⟩,Z3759⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4070,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1192 87),(R Z5239 u102 102),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2225 43),(R (R Z6991 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2985 124),Z7673,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨(R Z1354 u92 92),Z5495,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7248 u30 30) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3317⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4804 u8 8) u72 72),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1653,(R (R Z6097 u64 64) u128 128),Z1653,Z1653⟩,⟨(R u113 Z2602 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩,⟨⟨(R Z1036 u92 92),Z4939,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1964,(R (R Z6792 u64 64) u128 128),Z1964,Z1964⟩,⟨(R Z2809 u23 23),(R Z7447 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1041 u92 92),Z4947,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2012,(R Z6808 u92 92),Z2012,Z2012⟩,⟨Z2818,(R Z7457 u30 30),Z2818,Z2818⟩⟩,⟨⟨Z182,Z4088,Z182,Z182⟩,⟨(R u87 Z1197 87),Z5245,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u107 Z2230 107),(R Z7003 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2991,(R (R Z7681 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R Z507 u78 78),Z4586,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1361 27),Z5508,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4809 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6194 u92 92),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2616 113),(R Z7349 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1111,Z4990,Z1111,Z1111⟩,⟨Z2057,Z6913,Z2057,Z2057⟩,⟨Z2847,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z227 65),Z4204,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1229 87),Z5305,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u43 Z2249 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),Z7723,(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨Z1424,Z5645,Z1424,Z1424⟩,⟨(R u49 Z2505 49),(R Z7295 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3388⟩,⟨⟨Z926,(R (R Z4863 u8 8) u72 72),Z926,Z926⟩,⟨Z1772,Z6342,Z1772,Z1772⟩,⟨(R u124 Z2671 124),(R Z7375 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3998 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,Z5042,Z1137,Z1137⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6933,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2882,(R Z7595 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z318,Z4296,Z318,Z318⟩,⟨(R (R Z1302 u91 91) u93 93),Z5381,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 Z2315 109),(R Z7192 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7763 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4745 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5777,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2521 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3462⟩,⟨⟨Z993,(R (R (R Z4882 u8 8) u72 72) u102 102),Z993,Z993⟩,⟨Z1856,(R (R Z6530 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2725 113),(R Z7401 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4036 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1181 87),Z5206,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2205,Z6971,Z2205,Z2205⟩,⟨(R Z2968 u60 60),(R Z7648 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z455,Z4446,Z455,Z455⟩,⟨(R Z1330 u30 30),Z5437,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2335 45),Z7233,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),(R (R Z7814 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,(R (R Z4784 u8 8) u72 72),Z758,Z758⟩,⟨(R u87 Z1607 87),Z5845,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2553 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨Z1009,Z4921,Z1009,Z1009⟩,⟨Z1913,(R Z6732 u16 16),Z1913,Z1913⟩,⟨Z2773,Z7429,Z2773,Z2773⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1072 87),(R Z4958 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2032,(R (R Z6828 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R (R Z7467 u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z190 u72 72),Z4100,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1201,Z5272,Z1201,Z1201⟩,⟨(R u107 Z2235 107),Z7009,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7687 u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨(R u27 Z1367 27),Z5612,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7268,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3328⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4829 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z6270 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R Z2650 u60 60),(R (R Z7354 u16 16) u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,Z5015,Z1124,Z1124⟩,⟨Z2066,(R Z6918 u16 16),Z2066,Z2066⟩,⟨Z2856,Z7567,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z239 65),Z4232,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1236 87),Z5312,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7176 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u45 Z3111 45),(R (R Z7729 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z588 u16 16),Z4706,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1439 u60 60),Z5756,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u113 Z2509 113),(R Z7299 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3418⟩,⟨⟨Z931,(R (R (R Z4868 u8 8) u72 72) u102 102),Z931,Z931⟩,⟨Z1781,(R (R Z6446 u64 64) u128 128),Z1781,Z1781⟩,⟨Z2677,(R Z7385 u16 16),Z2677,Z2677⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4012 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1142,Z5049,Z1142,Z1142⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6937 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2890 u128 128),Z7608,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u87 Z340 87),Z4312,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1307,(R Z5395 u102 102),Z1307,Z1307⟩,⟨(R u109 Z2323 109),Z7200,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3191,(R Z7770 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4750 u8 8) u72 72),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1572,Z5782,Z1572,Z1572⟩,⟨(R u49 Z2525 49),(R Z7318 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3488⟩,⟨⟨Z997,(R (R Z4887 u8 8) u72 72),Z997,Z997⟩,⟨Z1875,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1875,Z1875⟩,⟨Z2736,Z7411,Z2736,Z2736⟩,Z3733⟩⟩,⟨⟨⟨Z141,(R (R Z4048 u8 8) u72 72),Z141,Z141⟩,⟨(R u87 Z1185 87),(R Z5214 u102 102),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2214 43),Z6978,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2973 124),(R Z7653 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4464,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1341,Z5476,Z1341,Z1341⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7238 u92 92),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3248,Z7834,Z3248,Z3248⟩⟩,⟨⟨Z775,(R (R Z4793 u8 8) u72 72),Z775,Z775⟩,⟨Z1625,Z5865,Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R Z7335 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3546⟩,⟨⟨Z1021,(R Z4929 u102 102),Z1021,Z1021⟩,⟨Z1946,(R Z6766 u16 16),Z1946,Z1946⟩,⟨Z2782,(R Z7434 u92 92),Z2782,Z2782⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,Z4965,Z1096,Z1096⟩,⟨Z2047,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2047,Z2047⟩,⟨(R u87 Z2831 87),(R (R Z7488 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z195 1),Z4114,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,Z5284,Z1219,Z1219⟩,⟨(R u107 Z2239 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3037 107),(R Z7695 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4632 u102 102),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1383 27),(R Z5617 u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R Z2484 u128 128),Z7283,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3353⟩,⟨⟨Z904,(R (R Z4833 u8 8) u72 72),Z904,Z904⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6302,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2654 u60 60),(R (R Z7360 u16 16) u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5020,Z1128,Z1128⟩,⟨Z2092,(R (R Z6922 u16 16) u92 92),Z2092,Z2092⟩,⟨Z2867,Z7574,Z2867,Z2867⟩⟩,⟨⟨(R Z270 u8 8),Z4246,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1245,Z5348,Z1245,Z1245⟩,⟨(R u107 Z2275 107),(R Z7180 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3137 109),(R Z7741 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z596,(R (R Z4734 u8 8) u72 72),Z596,Z596⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),(R Z5763 u102 102),(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u113 Z2513 113),(R Z7303 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3434⟩,⟨⟨Z936,(R (R Z4872 u8 8) u72 72),Z936,Z936⟩,⟨(R u43 Z1804 43),Z6462,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2694 49),(R Z7390 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4024 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5056,Z1146,Z1146⟩,⟨Z2177,(R (R Z6945 u64 64) u128 128),Z2177,Z2177⟩,⟨(R u113 Z2928 113),Z7635,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z348 u72 72),Z4348,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1315,Z5407,Z1315,Z1315⟩,⟨(R u109 Z2327 109),Z7215,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3204,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4774 u8 8) u72 72),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u27 Z1578 27),(R Z5789 u102 102),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2529 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3496⟩,⟨⟨Z1001,(R (R Z4892 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1884,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1884,Z1884⟩,⟨Z2750,Z7415,Z2750,Z2750⟩,Z3741⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4060,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u87 Z1189 87),Z5220,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2221 43),Z6984,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2979,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z483,Z4562,Z483,Z483⟩,⟨Z1351,(R Z5484 u102 102),Z1351,Z1351⟩,⟨(R (R Z2381 u78 78) u102 102),Z7244,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3261 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z813,(R (R Z4798 u8 8) u72 72),Z813,Z813⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6062 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7340 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩,⟨⟨Z1028,Z4933,Z1028,Z1028⟩,⟨Z1955,(R Z6775 u16 16),Z1955,Z1955⟩,⟨(R Z2786 u102 102),Z7442,(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,Z4984,Z1102,Z1102⟩,⟨Z2051,Z6905,Z2051,Z2051⟩,⟨Z2841,(R (R Z7511 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z213 1),Z4192,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5298,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u43 Z2243 43),(R Z7054 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7708,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4656,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1416 27),Z5638,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u49 Z2491 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3373⟩,⟨⟨Z920,(R (R Z4859 u8 8) u72 72),Z920,Z920⟩,⟨Z1754,(R Z6310 u92 92),Z1754,Z1754⟩,⟨(R u124 Z2663 124),(R (R Z7366 u16 16) u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3984 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,(R Z5032 u102 102),Z1132,Z1132⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6927 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2873,Z7584,Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4274,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5376,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u45 Z2300 45),(R Z7186 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3153 u93 93),(R Z7755 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z613,(R (R Z4741 u8 8) u72 72),Z613,Z613⟩,⟨Z1558,Z5770,Z1558,Z1558⟩,⟨(R u113 Z2517 113),(R Z7307 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3455⟩,⟨⟨Z989,(R (R (R Z4877 u8 8) u72 72) u102 102),Z989,Z989⟩,⟨Z1833,Z6501,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4028 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1177 87),(R Z5200 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2201,(R Z6962 u30 30),Z2201,Z2201⟩,⟨Z2946,Z7641,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,Z5414,Z1322,Z1322⟩,⟨(R u45 Z2331 45),Z7225,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4779 u8 8) u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R u27 Z1585 27) 29),(R Z5831 u102 102),(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u113 Z2549 113),(R Z7326 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3505⟩,⟨⟨Z1005,(R (R Z4897 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1888,(R Z6715 u16 16),Z1888,Z1888⟩,⟨Z2762,(R Z7424 u92 92),Z2762,Z2762⟩,Z3760⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4072,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1193 87),Z5240,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2226 107),(R Z6997 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2986 124),Z7674,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,Z4574,Z500,Z500⟩,⟨(R Z1355 u92 92),Z5497,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7249 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3318⟩,⟨⟨(R Z826 u78 78),(R (R (R Z4805 u8 8) u72 72) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,(R (R Z6099 u64 64) u128 128),Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨(R Z1037 u92 92),Z4942,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1967,Z6794,Z1967,Z1967⟩,⟨(R Z2810 u23 23),(R Z7448 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z4950,Z1042,Z1042⟩,⟨Z2017,(R Z6819 u92 92),Z2017,Z2017⟩,⟨(R u87 Z2820 87),(R Z7459 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z187,(R Z4090 u102 102),Z187,Z187⟩,⟨(R u87 Z1198 87),Z5246,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u107 Z2232 107),(R Z7005 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,Z7682,Z2992,Z2992⟩⟩,⟨⟨(R Z508 u78 78),Z4588,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1362 27),(R Z5609 u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2435,(R Z7261 u30 30),Z2435,Z2435⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4811 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6234 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2617 113),(R Z7351 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5012,Z1114,Z1114⟩,⟨Z2060,Z6915,Z2060,Z2060⟩,⟨Z2850,Z7542,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z231 65),Z4214,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1231 87),Z5306,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u43 Z2251 43),(R Z7173 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),Z7724,(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨Z585,Z4696,Z585,Z585⟩,⟨Z1425,Z5646,Z1425,Z1425⟩,⟨(R u113 Z2506 113),(R Z7296 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3403⟩,⟨⟨Z927,(R (R Z4864 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1778 u102 102),Z6344,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u124 Z2672 124),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3999 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z5045,Z1138,Z1138⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6934,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4299,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1304 u91 91),Z5386,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2316 109),(R Z7193 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7764 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4746 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5778,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2522,(R Z7312 u16 16),Z2522,Z2522⟩,Z3463⟩,⟨⟨Z994,(R (R Z4883 u8 8) u72 72),Z994,Z994⟩,⟨Z1858,(R (R Z6532 u64 64) u128 128),Z1858,Z1858⟩,⟨(R u113 Z2726 113),Z7405,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4042 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1182 87),Z5207,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2206,(R Z6972 u92 92),Z2206,Z2206⟩,⟨(R Z2970 u60 60),(R Z7649 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z459,Z4448,Z459,Z459⟩,⟨Z1338,Z5438,Z1338,Z1338⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7234,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3235 u64 64),(R (R Z7817 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z772,(R (R Z4786 u8 8) u72 72),Z772,Z772⟩,⟨Z1608,Z5853,Z1608,Z1608⟩,⟨(R u113 Z2554 113),(R Z7332 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3524⟩,⟨⟨Z1016,Z4922,Z1016,Z1016⟩,⟨(R u109 Z1930 109),(R Z6748 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2775,Z7430,Z2775,Z2775⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1078,Z4960,Z1078,Z1078⟩,⟨Z2043,Z6831,Z2043,Z2043⟩,⟨Z2827,(R (R Z7478 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R Z192 u72 72),Z4102,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1212,Z5273,Z1212,Z1212⟩,⟨(R u107 Z2236 107),Z7012,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7689 u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4608,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1371 27),Z5613,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7271 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4830 u8 8) u72 72) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6272 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,(R (R Z7356 u16 16) u92 92),Z2651,Z2651⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z5016,Z1125,Z1125⟩,⟨Z2080,(R Z6919 u16 16),Z2080,Z2080⟩,⟨Z2859,(R Z7568 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1238,Z5314,Z1238,Z1238⟩,⟨(R u107 Z2272 107),(R Z7177 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7732 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z590 u16 16),Z4708,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),Z5757,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2510 113),(R Z7300 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3420⟩,⟨⟨Z932,(R (R Z4869 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1782 u102 102),Z6452,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2681,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2681,Z2681⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1143,Z5050,Z1143,Z1143⟩,⟨Z2155,Z6938,Z2155,Z2155⟩,⟨(R Z2891 u128 128),(R (R Z7611 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u87 Z342 87),Z4318,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,(R Z5396 u102 102),Z1309,Z1309⟩,⟨(R u109 Z2324 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3193,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4768 u8 8) u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u27 Z1573 27) 29),Z5784,(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩,⟨⟨Z998,(R (R Z4888 u8 8) u72 72),Z998,Z998⟩,⟨Z1876,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1876,Z1876⟩,⟨Z2745,Z7412,Z2745,Z2745⟩,Z3735⟩⟩,⟨⟨⟨Z149,Z4054,Z149,Z149⟩,⟨(R u87 Z1186 87),Z5216,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2216 43),Z6980,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2975 124),(R Z7654 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z475,Z4468,Z475,Z475⟩,⟨Z1342,Z5477,Z1342,Z1342⟩,⟨(R u109 Z2356 109),(R Z7239 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,Z7837,Z3252,Z3252⟩⟩,⟨⟨Z776,(R (R Z4794 u8 8) u72 72),Z776,Z776⟩,⟨Z1630,Z5868,Z1630,Z1630⟩,⟨(R u113 Z2558 113),(R Z7336 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3547⟩,⟨⟨Z1022,Z4930,Z1022,Z1022⟩,⟨Z1947,(R Z6767 u16 16),Z1947,Z1947⟩,⟨(R Z2783 u102 102),Z7436,(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z4981,Z1098,Z1098⟩,⟨Z2048,(R (R Z6862 u64 64) u128 128),Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R Z7502 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z200 1),Z4116,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5288 u102 102),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2240 107),(R (R Z7035 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4636 u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1385 27),(R Z5626 u102 102),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R Z2485 u128 128),Z7284,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3357⟩,⟨⟨Z906,(R (R Z4834 u8 8) u72 72),Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6304,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2659 124),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3974 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5028,Z1129,Z1129⟩,⟨(R Z2096 u102 102),(R (R Z6923 u16 16) u30 30),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2869,(R (R Z7577 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4248,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1253 u72 72),Z5350,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7183 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3139 109),(R Z7742 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z602,(R (R Z4735 u8 8) u72 72),Z602,Z602⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z5766 u102 102),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u113 Z2514 113),(R Z7304 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3451⟩,⟨⟨(R Z959 u23 23),(R (R Z4874 u8 8) u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),(R (R Z6490 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2708 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4025 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,Z5195,Z1147,Z1147⟩,⟨Z2178,Z6959,Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7638,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z5408,Z1316,Z1316⟩,⟨(R u109 Z2328 109),Z7216,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4775 u8 8) u72 72),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R u27 Z1579 27),Z5807,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2530 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3498⟩,⟨⟨Z1002,(R (R Z4893 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1885,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1885,Z1885⟩,⟨Z2754,Z7419,Z2754,Z2754⟩,Z3756⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4062,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1190 87),Z5221,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2222 43),Z6988,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2983 124),Z7663,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z488,Z4566,Z488,Z488⟩,⟨Z1352,(R Z5487 u102 102),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7246,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3262 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z822,(R (R Z4800 u8 8) u72 72),Z822,Z822⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6064 u92 92),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z7341 u16 16),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3570⟩,⟨⟨Z1031,Z4935,Z1031,Z1031⟩,⟨Z1959,(R Z6777 u16 16),Z1959,Z1959⟩,⟨Z2787,(R (R Z7443 u64 64) u128 128),Z2787,Z2787⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z4985,Z1105,Z1105⟩,⟨Z2052,Z6906,Z2052,Z2052⟩,⟨Z2843,(R Z7525 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5301,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u43 Z2244 43),(R Z7055 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7710,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4676,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1418 27),Z5639,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u49 Z2495 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3375⟩,⟨⟨Z921,(R (R (R Z4860 u8 8) u72 72) u102 102),Z921,Z921⟩,⟨Z1755,(R Z6312 u92 92),Z1755,Z1755⟩,⟨(R u124 Z2665 124),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3990 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R Z5034 u102 102),Z1133,Z1133⟩,⟨(R Z2100 u72 72),(R Z6928 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,Z7586,Z2876,Z2876⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4276,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5377,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u45 Z2309 45),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4742 u8 8) u72 72),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1560,Z5772,Z1560,Z1560⟩,⟨(R u113 Z2518 113),(R Z7308 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3456⟩,⟨⟨Z990,(R (R (R Z4878 u8 8) u72 72) u102 102),Z990,Z990⟩,⟨Z1837,Z6520,Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4030 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1178 87),Z5202,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2202,Z6963,Z2202,Z2202⟩,⟨Z2952,(R (R Z7642 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,Z5417,Z1323,Z1323⟩,⟨(R u45 Z2332 45),Z7227,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3210 u128 128),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4780 u8 8) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1588 29),(R Z5834 u102 102),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2550 113),(R Z7327 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3506⟩,⟨⟨Z1006,(R (R Z4899 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1889,Z6716,Z1889,Z1889⟩,⟨Z2764,(R Z7425 u30 30),Z2764,Z2764⟩,Z3762⟩⟩,⟨⟨⟨Z175,Z4082,Z175,Z175⟩,⟨(R u87 Z1194 87),Z5241,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2227 107),(R Z6999 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2987 124),Z7675,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,Z4576,Z501,Z501⟩,⟨(R Z1356 u92 92),Z5498,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7251 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3319⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4806 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1659,(R Z6170 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2604 113),(R Z7345 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩,⟨⟨Z1038,Z4943,Z1038,Z1038⟩,⟨Z1969,(R Z6796 u92 92),Z1969,Z1969⟩,⟨Z2815,(R Z7449 u92 92),Z2815,Z2815⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1065 u23 23),Z4951,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2020,Z6821,Z2020,Z2020⟩,⟨Z2821,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z188 u72 72),(R Z4092 u102 102),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1199 87),(R Z5269 u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u107 Z2233 107),(R Z7007 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,(R (R Z7684 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R Z510 u78 78),(R Z4592 u102 102),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1364 27),Z5610,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2457 u16 16),(R Z7263 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4812 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1675 u128 128),(R Z6236 u16 16),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨Z2628,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2628,Z2628⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1122,(R Z5013 u102 102),Z1122,Z1122⟩,⟨Z2061,(R (R Z6916 u64 64) u128 128),Z2061,Z2061⟩,⟨Z2852,(R (R Z7545 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z232 65),(R Z4224 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1232 87),Z5308,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2269 107),(R Z7174 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,Z7727,Z3105,Z3105⟩⟩,⟨⟨(R Z586 u16 16),Z4702,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1427,Z5652,Z1427,Z1427⟩,⟨(R u113 Z2507 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3415⟩,⟨⟨Z928,(R (R Z4866 u8 8) u72 72),Z928,Z928⟩,⟨(R Z1779 u102 102),(R (R Z6348 u64 64) u128 128),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2673,(R Z7379 u16 16),Z2673,Z2673⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4000 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5046,Z1139,Z1139⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6935,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2888 u128 128),(R Z7601 u30 30),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4306,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1305 u93 93),(R Z5392 u102 102),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2317 109),Z7194,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3183 u30 30),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4747 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5779,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2523 49),(R Z7315 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3465⟩,⟨⟨Z995,(R (R Z4884 u8 8) u72 72),Z995,Z995⟩,⟨Z1863,(R Z6556 u92 92),Z1863,Z1863⟩,⟨Z2731,Z7406,Z2731,Z2731⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4044 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1183 87),Z5209,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u43 Z2210 43),(R Z6973 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2971,(R Z7650 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u14 Z460 14),Z4450,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1339,Z5441,Z1339,Z1339⟩,⟨(R u45 Z2337 45),Z7235,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3236 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z773,(R (R Z4789 u8 8) u72 72),Z773,Z773⟩,⟨(R u87 Z1618 87),Z5856,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2555 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3525⟩,⟨⟨Z1018,Z4924,Z1018,Z1018⟩,⟨(R u109 Z1931 109),(R Z6764 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2778,Z7432,Z2778,Z2778⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1093 u93 93),Z4961,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2044,(R Z6843 u92 92),Z2044,Z2044⟩,⟨(R u87 Z2828 87),Z7484,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z193 u72 72),Z4104,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1214,Z5275,Z1214,Z1214⟩,⟨(R u107 Z2237 107),(R (R Z7015 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7691 u92 92),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4616,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1381 27),Z5615,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2479,(R (R Z7277 u64 64) u128 128),Z2479,Z2479⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4831 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6280 u16 16),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2652 u60 60),(R (R Z7357 u16 16) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,Z5017,Z1126,Z1126⟩,⟨Z2081,(R Z6920 u16 16),Z2081,Z2081⟩,⟨(R Z2861 u64 64),(R Z7569 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u14 Z256 14),Z4236,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1240,Z5342,Z1240,Z1240⟩,⟨(R u107 Z2273 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7739 u30 30) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z591 u16 16),Z4716,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1481 29),Z5759,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2511 113),(R Z7301 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3432⟩,⟨⟨Z933,(R (R Z4870 u8 8) u72 72),Z933,Z933⟩,⟨Z1784,(R Z6456 u92 92),Z1784,Z1784⟩,⟨(R u49 Z2682 49),(R Z7388 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4018 u8 8) u72 72) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1144,Z5052,Z1144,Z1144⟩,⟨Z2175,Z6942,Z2175,Z2175⟩,⟨(R Z2892 u128 128),(R (R Z7629 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4340 u102 102),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z5399,Z1310,Z1310⟩,⟨(R u109 Z2325 109),Z7204,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,(R Z7776 u30 30),Z3202,Z3202⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z4769 u8 8) u72 72),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1575 29),Z5785,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2527 49),(R Z7320 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3491⟩,⟨⟨Z999,(R (R Z4889 u8 8) u72 72),Z999,Z999⟩,⟨Z1879,(R Z6586 u30 30),Z1879,Z1879⟩,⟨Z2748,(R Z7413 u92 92),Z2748,Z2748⟩,Z3737⟩⟩,⟨⟨⟨Z161,Z4056,Z161,Z161⟩,⟨(R u87 Z1187 87),Z5217,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2217 43),(R (R Z6981 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2976 124),(R Z7656 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u14 Z477 14),Z4554,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1343,Z5480,Z1343,Z1343⟩,⟨(R u109 Z2358 109),Z7240,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u128 128),Z7843,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z809,(R (R Z4795 u8 8) u72 72),Z809,Z809⟩,⟨(R (R Z1646 u16 16) u30 30),Z6042,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2576 49),(R Z7338 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3550⟩,⟨⟨Z1025,Z4931,Z1025,Z1025⟩,⟨Z1950,(R (R Z6769 u16 16) u92 92),Z1950,Z1950⟩,⟨(R Z2784 u102 102),Z7438,(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1099,Z4982,Z1099,Z1099⟩,⟨Z2049,(R Z6901 u16 16),Z2049,Z2049⟩,⟨Z2834,Z7506,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z201 1),Z4120,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1223 u23 23),(R Z5290 u102 102),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2241 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3080 124),(R Z7697 u30 30),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4644 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1414 27),(R Z5630 u102 102),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R Z2486 u128 128),Z7287,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3359⟩,⟨⟨Z907,(R (R Z4836 u8 8) u72 72),Z907,Z907⟩,⟨Z1731,Z6306,Z1731,Z1731⟩,⟨Z2661,(R (R Z7363 u16 16) u30 30),Z2661,Z2661⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3976 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1130,(R Z5030 u102 102),Z1130,Z1130⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6924 u16 16),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2870,(R Z7578 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4250,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1254,Z5351,Z1254,Z1254⟩,⟨(R u107 Z2277 107),(R Z7184 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3143 109),(R Z7744 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z609,(R (R Z4736 u8 8) u72 72),Z609,Z609⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5767 u102 102),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u113 Z2515 113),(R Z7305 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3452⟩,⟨⟨(R u87 Z969 87),(R (R Z4875 u8 8) u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u107 Z1818 107),(R (R Z6492 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2712 113),(R Z7392 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4026 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1175 87),Z5198,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2195,Z6960,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z7639,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z5410,Z1317,Z1317⟩,⟨Z2329,(R Z7217 u92 92),Z2329,Z2329⟩,⟨(R Z3206 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z724,(R (R (R Z4776 u8 8) u72 72) u102 102),Z724,Z724⟩,⟨Z1582,(R Z5828 u102 102),Z1582,Z1582⟩,⟨(R u49 Z2531 49),(R Z7324 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3500⟩,⟨⟨Z1003,(R (R Z4894 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1886,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1886,Z1886⟩,⟨Z2756,(R (R Z7422 u64 64) u128 128),Z2756,Z2756⟩,Z3758⟩⟩,⟨⟨⟨Z165,Z4064,Z165,Z165⟩,⟨(R u87 Z1191 87),Z5237,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2224 43),Z6990,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z2984 124),(R (R Z7666 u64 64) u128 128),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z489,Z4570,Z489,Z489⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7247 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3263,(R (R Z7851 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4803 u8 8) u72 72),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6066 u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2591 49),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩,⟨⟨Z1034,Z4936,Z1034,Z1034⟩,⟨Z1962,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1962,Z1962⟩,⟨Z2795,(R (R Z7444 u30 30) u92 92),Z2795,Z2795⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,Z4986,Z1107,Z1107⟩,⟨Z2054,(R Z6907 u92 92),Z2054,Z2054⟩,⟨Z2844,(R Z7526 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z225 65),Z4196,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1227 u8 8),Z5302,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2246 43),(R Z7056 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7711 u64 64) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z559 u91 91),Z4680,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1419 27),Z5642,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u49 Z2496 49),(R Z7293 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3382⟩,⟨⟨Z922,(R (R Z4861 u8 8) u72 72),Z922,Z922⟩,⟨Z1756,Z6334,Z1756,Z1756⟩,⟨(R u124 Z2668 124),(R Z7371 u16 16),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3992 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,(R Z5035 u102 102),Z1134,Z1134⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6930 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2878,(R (R Z7587 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4292,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1290,Z5378,Z1290,Z1290⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7190,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3163,(R Z7759 u92 92),Z3163,Z3163⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4743 u8 8) u72 72) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1563,Z5774,Z1563,Z1563⟩,⟨(R u113 Z2519 113),(R Z7309 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3458⟩,⟨⟨Z991,(R (R (R Z4879 u8 8) u72 72) u102 102),Z991,Z991⟩,⟨Z1850,Z6526,Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4032 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1179 87),Z5203,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2203,Z6967,Z2203,Z2203⟩,⟨Z2963,(R Z7646 u92 92),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z440 65),Z4368,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5433,Z1327,Z1327⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7228 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3211,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z753,(R (R Z4782 u8 8) u72 72),Z753,Z753⟩,⟨(R u27 Z1591 27),(R Z5837 u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2551 113),(R Z7328 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3517⟩,⟨⟨Z1007,(R (R Z4900 u8 8) u72 72),Z1007,Z1007⟩,⟨Z1890,(R Z6721 u92 92),Z1890,Z1890⟩,⟨Z2769,Z7426,Z2769,Z2769⟩,Z3763⟩⟩,⟨⟨⟨Z176,Z4084,Z176,Z176⟩,⟨(R u87 Z1195 87),Z5242,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2988 124),Z7678,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z505,Z4582,Z505,Z505⟩,⟨(R Z1357 u92 92),Z5502,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7253 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3320⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4807 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1665,(R Z6171 u16 16),Z1665,Z1665⟩,⟨(R u113 Z2605 113),(R Z7347 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3583⟩,⟨⟨(R Z1039 u92 92),(R Z4944 u102 102),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,Z6798,Z1996,Z1996⟩,⟨Z2816,(R Z7451 u92 92),Z2816,Z2816⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28500 ok28500)
